/-
GenericCompletion.lean

Accompanies the note "When can one identify r parameters with r+1 experiments in which
the first r are predetermined?" (note/generic-completion.tex in this repository).

Compiles without errors or warnings with Lean v4.38.0-rc2 and Mathlib commit
0da687ccd4a49a248f756f61bdae3163d5adebb6 (2026-12-23).
Theorem numbers in docstrings refer to the note.
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Identifying r parameters with r+1 experiments, the first r predetermined

Notation, as in the note:
* `b : E → U → ℝ` is the response, written `β` in the note, normalized so that the base
  point is `0`
  (the normalization `b 0 = 0` is never used in the proofs);
* `u : ι → U` are the prescribed inputs;
* `meas b u` is the map `F x = (b x (u i))ᵢ`;
* `indist b` is the set `I` of parameters indistinguishable from `0`;
* `Z b u` is the set of parameters distinguishable from `0` but not by the prescribed inputs;
* `bad b u` is the set `B` of bad completions.

"Generic" is formalized in the Baire sense (the good completions contain a countable
intersection of open dense sets) and, assuming that the zero sets `N x` are null, in the
measure sense. Not formalized: that zero sets of nonzero analytic functions on `ℝ^m` are
null, analytic thinness, and the submersion argument of Lemma 5.2 (local constancy of
`x ↦ b x` on `Z` under the rank condition), which enters `good_of_locallyConstant` and
`bad_null_of_locallyConstant` as a hypothesis.
-/

@[expose] public section

open Set Filter Topology

namespace GenericCompletion

section Definitions

variable {E U ι : Type*}

/-- The prescribed measurements `F x = (b x (u i))ᵢ`. -/
def meas (b : E → U → ℝ) (u : ι → U) (x : E) : ι → ℝ := fun i => b x (u i)

/-- The set `I` of parameters indistinguishable from the base point. -/
def indist (b : E → U → ℝ) : Set E := {x | ∀ v, b x v = 0}

/-- The set `Z` of parameters distinguishable from the base point but not by the
prescribed inputs. -/
def Z (b : E → U → ℝ) (u : ι → U) : Set E :=
  {x | (∀ i, b x (u i) = 0) ∧ x ∉ indist b}

/-- The set `B` of bad completions. -/
def bad (b : E → U → ℝ) (u : ι → U) : Set U := {v | ∃ x ∈ Z b u, b x v = 0}

theorem mem_indist {b : E → U → ℝ} {x : E} : x ∈ indist b ↔ ∀ v, b x v = 0 := Iff.rfl

theorem mem_Z {b : E → U → ℝ} {u : ι → U} {x : E} :
    x ∈ Z b u ↔ (∀ i, b x (u i) = 0) ∧ x ∉ indist b := Iff.rfl

theorem mem_bad {b : E → U → ℝ} {u : ι → U} {v : U} :
    v ∈ bad b u ↔ ∃ x ∈ Z b u, b x v = 0 := Iff.rfl

/-- A good completion distinguishes from the base point every parameter that can be
distinguished from it at all. -/
theorem mem_indist_of_notMem_bad {b : E → U → ℝ} {u : ι → U} {v : U}
    (hv : v ∉ bad b u) {x : E} (hx : ∀ i, b x (u i) = 0) (hxv : b x v = 0) :
    x ∈ indist b := by
  by_contra h
  exact hv (mem_bad.mpr ⟨x, mem_Z.mpr ⟨hx, h⟩, hxv⟩)

/-- Lemma 2.2: `B` is the union of the zero sets `N x`, `x ∈ Z`. -/
theorem bad_eq_biUnion (b : E → U → ℝ) (u : ι → U) :
    bad b u = ⋃ x ∈ Z b u, {v | b x v = 0} := by
  ext v
  simp only [mem_bad, mem_iUnion, mem_ofPred_eq, exists_prop]

/-- Corollary 4.5: if every parameter other than the base point is distinguishable from
it, then a good completion identifies the base point. -/
theorem eq_zero_of_notMem_bad [Zero E] {b : E → U → ℝ} {u : ι → U}
    (hI : ∀ x, (∀ v, b x v = 0) → x = 0) {v : U} (hv : v ∉ bad b u) {x : E}
    (hx : ∀ i, b x (u i) = 0) (hxv : b x v = 0) : x = 0 :=
  hI x (mem_indist.mp (mem_indist_of_notMem_bad hv hx hxv))

end Definitions

section ZeroSets

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Lemma 2.4, topological part: the zero set of an analytic function that is not
identically zero is closed with empty interior, so its complement is open and dense. -/
theorem isOpen_dense_compl_zeroSet {g : U → ℝ} (hg : AnalyticOnNhd ℝ g univ)
    (hne : ∃ v, g v ≠ 0) : IsOpen {v | g v = 0}ᶜ ∧ Dense {v | g v = 0}ᶜ := by
  have hclosed : IsClosed {v | g v = 0} :=
    isClosed_eq (continuousOn_univ.mp hg.continuousOn) continuous_const
  refine ⟨hclosed.isOpen_compl, ?_⟩
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp h
  have hev : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    simpa using interior_subset hy
  have hzero := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (univ : Set U)).isPreconnected (mem_univ z) hev
  obtain ⟨v, hv⟩ := hne
  exact hv (by simpa using hzero (mem_univ v))

end ZeroSets

section Isolation

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Lemma 4.2: if `f` has an invertible derivative at `x`, then `f` does not vanish at
the points near `x` other than `x` itself. -/
theorem eventually_ne_zero_of_hasFDerivAt {f : E → F'} {x : E} (e : E ≃L[ℝ] F')
    (hf : HasFDerivAt f (e : E →L[ℝ] F') x) : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  refine hf.eventually_ne ⟨‖(e.symm : F' →L[ℝ] E)‖₊, ?_⟩
  refine ContinuousLinearMap.antilipschitz_of_bound (e : E →L[ℝ] F') fun z => ?_
  simpa using (e.symm : F' →L[ℝ] E).le_opNorm (e z)

end Isolation

section Countability

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]

/-- If `g` is locally constant on `S`, relative to `S`, then every value of `g` on `S`
is taken on a fixed countable subset of `S`. -/
theorem exists_countable_subset_eq {α : Type*} {S : Set E} {g : E → α}
    (hloc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → g y = g x) :
    ∃ D ⊆ S, D.Countable ∧ ∀ x ∈ S, ∃ d ∈ D, g d = g x := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D, ?_, hDc.image _, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    exact d.2
  · intro x hx
    have hnhds : Subtype.val ⁻¹' {y | y ∈ S → g y = g x} ∈ 𝓝 (⟨x, hx⟩ : S) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (hloc x hx)
    obtain ⟨d, hd1, hd2⟩ := mem_closure_iff_nhds.mp (hDd ⟨x, hx⟩) _ hnhds
    exact ⟨d.1, ⟨d, hd2, rfl⟩, hd1 d.2⟩

/-- Lemma 4.3: a set all of whose points are isolated is countable. -/
theorem countable_of_isolated {S : Set E}
    (hiso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → y = x) : S.Countable := by
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_eq (g := id) hiso
  refine hDc.mono fun x hx => ?_
  obtain ⟨d, hd, hdx⟩ := hD x hx
  have hdx' : d = x := hdx
  exact hdx' ▸ hd

end Countability

section LocallyConstant

variable {E U ι : Type*} [TopologicalSpace E] [SecondCountableTopology E]

/-- Theorem 5.3 in Baire form, with the conclusion of Lemma 5.2 as hypothesis: if
`x ↦ b x` is locally constant on `Z`, relative to `Z`, then the good completions contain
a countable intersection of open dense sets. -/
theorem good_of_locallyConstant [NormedAddCommGroup U] [NormedSpace ℝ U]
    {b : E → U → ℝ} {u : ι → U}
    (hana : ∀ x ∈ Z b u, AnalyticOnNhd ℝ (b x) univ)
    (hloc : ∀ x ∈ Z b u, ∀ᶠ y in 𝓝 x, y ∈ Z b u → b y = b x) :
    ∃ S : Set (Set U), S.Countable ∧ (∀ t ∈ S, IsOpen t ∧ Dense t) ∧
      ⋂₀ S ⊆ (bad b u)ᶜ := by
  obtain ⟨D, hDZ, hDc, hD⟩ := exists_countable_subset_eq hloc
  refine ⟨(fun d => {v | b d v = 0}ᶜ) '' D, hDc.image _, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    have hdZ := hDZ hd
    refine isOpen_dense_compl_zeroSet (hana d hdZ) ?_
    by_contra h
    push Not at h
    exact (mem_Z.mp hdZ).2 (mem_indist.mpr h)
  · intro v hv
    rw [mem_compl_iff]
    intro hvbad
    obtain ⟨x, hx, hxv⟩ := mem_bad.mp hvbad
    obtain ⟨d, hd, hdx⟩ := hD x hx
    have hmem : v ∈ {w | b d w = 0}ᶜ := (mem_sInter.mp hv) _ ⟨d, hd, rfl⟩
    exact hmem ((congrFun hdx v).trans hxv)

/-- Measure version of Theorem 5.3, assuming that the zero sets `N x`, `x ∈ Z`, are null
(this part of Lemma 2.4 is not formalized here). -/
theorem bad_null_of_locallyConstant [MeasurableSpace U] (μ : MeasureTheory.Measure U)
    {b : E → U → ℝ} {u : ι → U}
    (hloc : ∀ x ∈ Z b u, ∀ᶠ y in 𝓝 x, y ∈ Z b u → b y = b x)
    (hnull : ∀ x ∈ Z b u, μ {v | b x v = 0} = 0) : μ (bad b u) = 0 := by
  obtain ⟨D, hDZ, hDc, hD⟩ := exists_countable_subset_eq hloc
  refine MeasureTheory.measure_mono_null ?_
    ((MeasureTheory.measure_biUnion_null_iff hDc).2 fun d hd => hnull d (hDZ hd))
  intro v hv
  obtain ⟨x, hx, hxv⟩ := mem_bad.mp hv
  obtain ⟨d, hd, hdx⟩ := hD x hx
  exact mem_biUnion hd ((congrFun hdx v).trans hxv)

end LocallyConstant

section Jacobian

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Lemma 4.2 used on `Z`: under the Jacobian condition at `x`, no point of `Z` other than
`x` lies near `x`. -/
theorem isolated_of_jacobian {b : E → U → ℝ} {u : ι → U} {x : E}
    (e : E ≃L[ℝ] (ι → ℝ)) (he : HasFDerivAt (meas b u) (e : E →L[ℝ] (ι → ℝ)) x) :
    ∀ᶠ y in 𝓝 x, y ∈ Z b u → y = x := by
  have h := eventually_ne_zero_of_hasFDerivAt e he
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with y hy hyZ
  by_contra hxy
  exact hy hxy (funext fun i => (mem_Z.mp hyZ).1 i)

variable [SecondCountableTopology E]

/-- Under the Jacobian condition, `Z` is countable. -/
theorem countable_Z_of_jacobian {b : E → U → ℝ} {u : ι → U}
    (hJ : ∀ x ∈ Z b u, ∃ e : E ≃L[ℝ] (ι → ℝ),
      HasFDerivAt (meas b u) (e : E →L[ℝ] (ι → ℝ)) x) :
    (Z b u).Countable := by
  refine countable_of_isolated fun x hx => ?_
  obtain ⟨e, he⟩ := hJ x hx
  exact isolated_of_jacobian e he

/-- Theorem 4.4 in Baire form. -/
theorem good_of_jacobian [NormedAddCommGroup U] [NormedSpace ℝ U] {b : E → U → ℝ}
    {u : ι → U} (hana : ∀ x ∈ Z b u, AnalyticOnNhd ℝ (b x) univ)
    (hJ : ∀ x ∈ Z b u, ∃ e : E ≃L[ℝ] (ι → ℝ),
      HasFDerivAt (meas b u) (e : E →L[ℝ] (ι → ℝ)) x) :
    ∃ S : Set (Set U), S.Countable ∧ (∀ t ∈ S, IsOpen t ∧ Dense t) ∧
      ⋂₀ S ⊆ (bad b u)ᶜ := by
  refine good_of_locallyConstant hana fun x hx => ?_
  obtain ⟨e, he⟩ := hJ x hx
  filter_upwards [isolated_of_jacobian e he] with y hy hyZ
  rw [hy hyZ]

/-- Theorem 4.4: when the input space is complete, the good completions are dense. -/
theorem dense_good_of_jacobian [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {b : E → U → ℝ} {u : ι → U} (hana : ∀ x ∈ Z b u, AnalyticOnNhd ℝ (b x) univ)
    (hJ : ∀ x ∈ Z b u, ∃ e : E ≃L[ℝ] (ι → ℝ),
      HasFDerivAt (meas b u) (e : E →L[ℝ] (ι → ℝ)) x) :
    Dense (bad b u)ᶜ := by
  obtain ⟨S, hSc, hSod, hsub⟩ := good_of_jacobian hana hJ
  exact (dense_sInter_of_isOpen (fun t ht => (hSod t ht).1) hSc
    (fun t ht => (hSod t ht).2)).mono hsub

/-- Measure version of Theorem 4.4, assuming that the zero sets `N x`, `x ∈ Z`, are null. -/
theorem bad_null_of_jacobian [MeasurableSpace U] (μ : MeasureTheory.Measure U)
    {b : E → U → ℝ} {u : ι → U}
    (hJ : ∀ x ∈ Z b u, ∃ e : E ≃L[ℝ] (ι → ℝ),
      HasFDerivAt (meas b u) (e : E →L[ℝ] (ι → ℝ)) x)
    (hnull : ∀ x ∈ Z b u, μ {v | b x v = 0} = 0) : μ (bad b u) = 0 := by
  rw [bad_eq_biUnion]
  exact (MeasureTheory.measure_biUnion_null_iff (countable_Z_of_jacobian hJ)).2 hnull

end Jacobian

end GenericCompletion
