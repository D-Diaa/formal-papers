/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Modulo-Null-Set Measure Isomorphisms, Rescaled $L^2$ Transfers, and Bi-Infinite Partitions

This module develops measure-preserving isomorphisms modulo null sets (`TauCeti.Mod0MeasureIso`)
between atomless standard Borel spaces, rescaled modulo-null-set transports between finite nonzero
atomless measures (on arbitrary conull measurable subsets and on topological supports), induced
unitary $L^2$ composition equivalences, bi-infinite half-open interval partitions of atomless finite
measures on $\mathbb{R}$, and orthogonal $L^2$ Hilbert-sum decompositions over countable measurable
partitions.

## Main definitions

* `MeasureTheory.Lp.smulMeasureEquiv`: unitary $L^2$ equivalence under positive scalar rescaling
  of the underlying measure.
* `MeasureTheory.Lp.weightedCompMod0Equiv`: unitary $L^2$ composition equivalence induced by a
  rescaled modulo-null-set transport.
* `MeasureTheory.Lp.restrictLp`, `MeasureTheory.Lp.extendRestrictLp`,
  `MeasureTheory.Lp.hilbertSumIcoEquiv`: cell-restriction and zero-extension isometries together
  with the induced orthogonal $L^2$ Hilbert-sum equivalence over a $\mathbb{Z}$-indexed measurable
  partition modulo null sets.

## Main results

* `MeasureTheory.Measure.nonempty_mod0MeasureIso_unitInterval`,
  `MeasureTheory.Measure.nonempty_mod0MeasureIso`: modulo-null-set measure isomorphism from any
  atomless standard Borel probability space to `(unitInterval, volume)` and between any two such
  spaces.
* `MeasureTheory.exists_mod0MeasureIso_rescaled_on`,
  `MeasureTheory.exists_mod0MeasureIso_rescaled`: rescaled modulo-null-set transports `G : β → α`
  and `G_inv : α → β` landing inside prescribed conull measurable sets (in particular, topological
  supports `Measure.support μ` and `Measure.support ν`).
* `MeasureTheory.Lp.coeFn_smulMeasureEquiv`, `MeasureTheory.Lp.coeFn_smulMeasureEquiv_symm`,
  `MeasureTheory.Lp.coeFn_weightedCompMod0Equiv`,
  `MeasureTheory.Lp.coeFn_weightedCompMod0Equiv_symm`,
  `MeasureTheory.Lp.integral_mul_norm_sq_weightedCompMod0Equiv`: almost-everywhere action formulas
  and weighted quadratic integral change-of-variables identities.
* `MeasureTheory.exists_biInfinitePartition_Ico_of_noAtoms`: bi-infinite strictly increasing
  partition `a : ℤ → ℝ` of `(α, β)` into positive-measure half-open intervals `[a k, a (k + 1))`
  covering `(α, β)` up to a null set for a finite atomless measure on $\mathbb{R}$.
* `MeasureTheory.Lp.isHilbertSum_extendRestrictLp`,
  `MeasureTheory.Lp.hilbertSumIcoEquiv_apply_coord`,
  `MeasureTheory.Lp.coeFn_hilbertSumIcoEquiv_apply`,
  `MeasureTheory.Lp.hilbertSumIcoEquiv_symm_single`,
  `MeasureTheory.Lp.hilbertSumIcoEquiv_symm_apply`,
  `MeasureTheory.Lp.hasSum_hilbertSumIcoEquiv_symm`: Hilbert-sum orthogonality, coordinate
  identification, and unconditional series reconstruction.
* `MeasureTheory.exists_mod0MeasureIso_Ioo_real`,
  `MeasureTheory.not_exists_mod0MeasureIso_dirac_volume`: modulo-null-set isomorphism between open
  real intervals and nonexistence of an isomorphism between a Dirac measure and Lebesgue measure.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* D. H. Fremlin, *Measure Theory, Vol. 3: Measure Algebras*, Torres Fremlin, Colchester, 2004,
  ISBN 0-9538129-3-6, MR2459668, Zbl 1165.28002.
* P. R. Halmos and J. von Neumann, *Operator methods in classical mechanics, II*,
  Ann. of Math. **43** (1942), no. 2, 332–350, doi:10.2307/1968872.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.

## Tags

standard Borel space, mod-0 isomorphism, L2 space, unitary equivalence, Hilbert sum
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal unitInterval

/-! ### Standard Borel Modulo-Null-Set Isomorphisms -/

namespace MeasureTheory

/-- Any atomless standard Borel probability space `(Ω, μ)` is measure-preservingly isomorphic
modulo null sets to `(unitInterval, volume)`. -/
theorem Measure.nonempty_mod0MeasureIso_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Nonempty (TauCeti.Mod0MeasureIso Ω unitInterval μ volume) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := μ.exists_mpModNull_equiv_unitInterval
  exact ⟨{
    toFun := f
    invFun := g
    measurable_toFun := hf.measurable
    measurable_invFun := hg.measurable
    map_toFun := hf.map_eq
    map_invFun := hg.map_eq
    left_inv_ae := hgf
    right_inv_ae := hfg
  }⟩

/-- Any two atomless standard Borel probability spaces `(α, μ)` and `(β, ν)` are
measure-preservingly isomorphic modulo null sets. -/
theorem Measure.nonempty_mod0MeasureIso
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    Nonempty (TauCeti.Mod0MeasureIso α β μ ν) := by
  obtain ⟨e₁⟩ := Measure.nonempty_mod0MeasureIso_unitInterval μ
  obtain ⟨e₂⟩ := Measure.nonempty_mod0MeasureIso_unitInterval ν
  exact ⟨e₁.trans e₂.symm⟩

/-! ### Rescaled Modulo-Null-Set Transports on Conull Subsets and Supports -/

private lemma isProbabilityMeasure_normalized_comap
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {s : Set α} (hs : MeasurableSet s) (hs_ae : μ sᶜ = 0) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ.comap (Subtype.val : ↥s → α)) := by
  refine ⟨?_⟩
  have hμ0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
  have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hsub : (μ.comap (Subtype.val : ↥s → α)) Set.univ = μ s := by
    rw [comap_subtype_coe_apply hs, Subtype.coe_image_univ]
  have hfull : μ s = μ Set.univ := by
    have hle : μ Set.univ ≤ μ s + μ sᶜ := by
      simpa using measure_union_le s sᶜ
    rw [hs_ae, add_zero] at hle
    exact le_antisymm (measure_mono (subset_univ s)) hle
  simp only [smul_apply, smul_eq_mul, hsub, hfull]
  exact ENNReal.inv_mul_cancel hμ0 hμtop

private lemma nullSingletonClass_normalized_comap
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [NullSingletonClass μ]
    {s : Set α} (hs : MeasurableSet s) :
    NullSingletonClass ((μ Set.univ)⁻¹ • μ.comap (Subtype.val : ↥s → α)) := by
  refine ⟨fun x ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  rw [comap_subtype_coe_apply hs, Set.image_singleton, measure_singleton, mul_zero]

private lemma map_subtype_val_normalized_comap
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hs_ae : μ sᶜ = 0) :
    Measure.map (Subtype.val : ↥s → α)
      ((μ Set.univ)⁻¹ • μ.comap (Subtype.val : ↥s → α)) =
      (μ Set.univ)⁻¹ • μ := by
  rw [Measure.map_smul, map_comap_subtype_coe hs,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs_ae)]
  exact measurable_subtype_coe.aemeasurable

/-- Given finite nonzero atomless measures `μ` on `α` and `ν` on `β` concentrated on nonempty
measurable sets `s ⊆ α` and `t ⊆ β`, there exist measurable maps `G : β → α` and `G_inv : α → β`
taking values everywhere in `s` and `t` respectively, pushing `ν` forward to
`(ν Set.univ / μ Set.univ) • μ` and `μ` forward to `(μ Set.univ / ν Set.univ) • ν`, and mutually
inverse almost everywhere. -/
theorem exists_mod0MeasureIso_rescaled_on
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : μ ≠ 0) (hν : ν ≠ 0)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hs_ae : μ sᶜ = 0) (ht_ae : ν tᶜ = 0) :
    ∃ (G : β → α) (G_inv : α → β),
      Measurable G ∧ Measurable G_inv ∧
      (∀ y, G y ∈ s) ∧ (∀ x, G_inv x ∈ t) ∧
      Measure.map G ν = (ν Set.univ / μ Set.univ) • μ ∧
      Measure.map G_inv μ = (μ Set.univ / ν Set.univ) • ν ∧
      G_inv ∘ G =ᵐ[ν] id ∧
      G ∘ G_inv =ᵐ[μ] id := by
  classical
  let μs : Measure ↥s := (μ Set.univ)⁻¹ • μ.comap (Subtype.val : ↥s → α)
  let νt : Measure ↥t := (ν Set.univ)⁻¹ • ν.comap (Subtype.val : ↥t → β)
  have hsb_s : StandardBorelSpace ↥s := hs.standardBorel
  have hsb_t : StandardBorelSpace ↥t := ht.standardBorel
  have hprob_s : IsProbabilityMeasure μs := isProbabilityMeasure_normalized_comap μ hμ hs hs_ae
  have hprob_t : IsProbabilityMeasure νt := isProbabilityMeasure_normalized_comap ν hν ht ht_ae
  have hnull_s : NullSingletonClass μs := nullSingletonClass_normalized_comap μ hs
  have hnull_t : NullSingletonClass νt := nullSingletonClass_normalized_comap ν ht
  obtain ⟨e⟩ := Measure.nonempty_mod0MeasureIso μs νt
  obtain ⟨x₀, hx₀⟩ := hs_ne
  obtain ⟨y₀, hy₀⟩ := ht_ne
  let G : β → α := fun y ↦ if hy : y ∈ t then (e.invFun ⟨y, hy⟩).1 else x₀
  let G_inv : α → β := fun x ↦ if hx : x ∈ s then (e.toFun ⟨x, hx⟩).1 else y₀
  have hG_meas : Measurable G :=
    (measurable_subtype_coe.comp e.measurable_invFun).dite
      (measurable_const.comp measurable_subtype_coe) ht
  have hGinv_meas : Measurable G_inv :=
    (measurable_subtype_coe.comp e.measurable_toFun).dite
      (measurable_const.comp measurable_subtype_coe) hs
  have hG_mem : ∀ y, G y ∈ s := by
    intro y
    by_cases hy : y ∈ t
    · simp only [G, dite_eq_left hy]
      exact (e.invFun ⟨y, hy⟩).2
    · simp only [G, dite_eq_right hy]
      exact hx₀
  have hGinv_mem : ∀ x, G_inv x ∈ t := by
    intro x
    by_cases hx : x ∈ s
    · simp only [G_inv, dite_eq_left hx]
      exact (e.toFun ⟨x, hx⟩).2
    · simp only [G_inv, dite_eq_right hx]
      exact hy₀
  have hμ0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
  have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hν0 : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hν
  have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  have hmap_s : Measure.map (Subtype.val : ↥s → α) μs = (μ Set.univ)⁻¹ • μ :=
    map_subtype_val_normalized_comap μ hs hs_ae
  have hmap_t : Measure.map (Subtype.val : ↥t → β) νt = (ν Set.univ)⁻¹ • ν :=
    map_subtype_val_normalized_comap ν ht ht_ae
  have hG_comp : G ∘ (Subtype.val : ↥t → β) = Subtype.val ∘ e.invFun := by
    ext y
    simp [G, y.2]
  have hGinv_comp : G_inv ∘ (Subtype.val : ↥s → α) = Subtype.val ∘ e.toFun := by
    ext x
    simp [G_inv, x.2]
  have hG_map : Measure.map G ν = (ν Set.univ / μ Set.univ) • μ := by
    have hsmul : Measure.map G ((ν Set.univ)⁻¹ • ν) = (μ Set.univ)⁻¹ • μ := by
      rw [← hmap_t, Measure.map_map hG_meas measurable_subtype_coe, hG_comp,
        ← Measure.map_map measurable_subtype_coe e.measurable_invFun, e.map_invFun, hmap_s]
    have hsmul' := congrArg ((ν Set.univ) • ·) hsmul
    rw [Measure.map_smul, smul_smul, ENNReal.mul_inv_cancel hν0 hνtop, one_smul, smul_smul,
      ← div_eq_mul_inv] at hsmul'
    · exact hsmul'
    · exact hG_meas.aemeasurable
  have hGinv_map : Measure.map G_inv μ = (μ Set.univ / ν Set.univ) • ν := by
    have hsmul : Measure.map G_inv ((μ Set.univ)⁻¹ • μ) = (ν Set.univ)⁻¹ • ν := by
      rw [← hmap_s, Measure.map_map hGinv_meas measurable_subtype_coe, hGinv_comp,
        ← Measure.map_map measurable_subtype_coe e.measurable_toFun, e.map_toFun, hmap_t]
    have hsmul' := congrArg ((μ Set.univ) • ·) hsmul
    rw [Measure.map_smul, smul_smul, ENNReal.mul_inv_cancel hμ0 hμtop, one_smul, smul_smul,
      ← div_eq_mul_inv] at hsmul'
    · exact hsmul'
    · exact hGinv_meas.aemeasurable
  have hG_inv_ae : G_inv ∘ G =ᵐ[ν] id := by
    have hνinv_ne : (ν Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hνtop
    have hsub_ae : (fun y : ↥t ↦ e.toFun (e.invFun y)) =ᵐ[ν.comap Subtype.val] id :=
      (Measure.ae_ennreal_smul_measure_iff hνinv_ne).1 e.right_inv_ae
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ht_ae)]
    change ∀ᵐ y ∂(ν.restrict t), G_inv (G y) = y
    rw [ae_restrict_iff_subtype ht]
    filter_upwards [hsub_ae] with y hy
    simp only [id_eq] at hy
    simp only [G, dite_eq_left y.2, G_inv, dite_eq_left (e.invFun y).2]
    exact congrArg Subtype.val hy
  have hG_ae : G ∘ G_inv =ᵐ[μ] id := by
    have hμinv_ne : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hμtop
    have hsub_ae : (fun x : ↥s ↦ e.invFun (e.toFun x)) =ᵐ[μ.comap Subtype.val] id :=
      (Measure.ae_ennreal_smul_measure_iff hμinv_ne).1 e.left_inv_ae
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs_ae)]
    change ∀ᵐ x ∂(μ.restrict s), G (G_inv x) = x
    rw [ae_restrict_iff_subtype hs]
    filter_upwards [hsub_ae] with x hx
    simp only [id_eq] at hx
    simp only [G_inv, dite_eq_left x.2, G, dite_eq_left (e.toFun x).2]
    exact congrArg Subtype.val hx
  exact ⟨G, G_inv, hG_meas, hGinv_meas, hG_mem, hGinv_mem, hG_map, hGinv_map, hG_inv_ae, hG_ae⟩

/-- Specialization of `MeasureTheory.exists_mod0MeasureIso_rescaled_on` to the topological
supports `Measure.support μ` and `Measure.support ν` on hereditarily Lindelöf standard Borel
spaces with measurable open sets. -/
theorem exists_mod0MeasureIso_rescaled
    {α β : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [HereditarilyLindelofSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [TopologicalSpace β]
    [OpensMeasurableSpace β] [HereditarilyLindelofSpace β] [StandardBorelSpace β]
    (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    ∃ (G : β → α) (G_inv : α → β),
      Measurable G ∧ Measurable G_inv ∧
      (∀ y, G y ∈ μ.support) ∧ (∀ x, G_inv x ∈ ν.support) ∧
      Measure.map G ν = (ν Set.univ / μ Set.univ) • μ ∧
      Measure.map G_inv μ = (μ Set.univ / ν Set.univ) • ν ∧
      G_inv ∘ G =ᵐ[ν] id ∧
      G ∘ G_inv =ᵐ[μ] id :=
  exists_mod0MeasureIso_rescaled_on μ ν hμ hν
    μ.isClosed_support.measurableSet ν.isClosed_support.measurableSet
    (μ.nonempty_support hμ) (ν.nonempty_support hν)
    μ.measure_compl_support ν.measure_compl_support

/-! ### Unitary $L^2$ Composition Equivalences -/

namespace Lp

/-- Reversing a positive real measure rescaling preserves `MemLp`. -/
theorem memLp_of_memLp_ofReal_smul
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    {g : α → E} (hg : MemLp g p (ENNReal.ofReal c • μ)) :
    MemLp g p μ := by
  have h : ENNReal.ofReal c⁻¹ • (ENNReal.ofReal c • μ) = μ := by
    rw [smul_smul, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_smul]
  exact h ▸ hg.smul_measure ENNReal.ofReal_ne_top

/-- Rescaling an `L²(μ)` function by `(Real.sqrt c)⁻¹` lies in `L²(ENNReal.ofReal c • μ)`. -/
theorem memLp_smulMeasure_fwd
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {c : ℝ} (f : Lp 𝕜 2 μ) :
    MemLp (fun x ↦ ((Real.sqrt c)⁻¹ : 𝕜) • f x) 2 (ENNReal.ofReal c • μ) :=
  ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).const_smul ((Real.sqrt c)⁻¹ : 𝕜)

/-- Rescaling an `L²(ENNReal.ofReal c • μ)` function by `Real.sqrt c` lies in `L²(μ)`. -/
theorem memLp_smulMeasure_bwd
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {c : ℝ} (hc : 0 < c) (g : Lp 𝕜 2 (ENNReal.ofReal c • μ)) :
    MemLp (fun x ↦ (Real.sqrt c : 𝕜) • g x) 2 μ :=
  (memLp_of_memLp_ofReal_smul hc (Lp.memLp g)).const_smul (Real.sqrt c : 𝕜)

/-- Scaling an `L²(μ)` function by `(Real.sqrt c)⁻¹` gives a `𝕜`-linear isometric equivalence
`Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 (ENNReal.ofReal c • μ)` for any `0 < c`. -/
@[expose] noncomputable def smulMeasureEquiv
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {c : ℝ} (hc : 0 < c) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 (ENNReal.ofReal c • μ) where
  toFun f := (memLp_smulMeasure_fwd f).toLp _
  invFun g := (memLp_smulMeasure_bwd hc g).toLp _
  map_add' f₁ f₂ := by
    refine Lp.ext ?_
    have hadd_smul : (f₁ + f₂ : Lp 𝕜 2 μ) =ᵐ[ENNReal.ofReal c • μ]
        (f₁ : α → 𝕜) + (f₂ : α → 𝕜) :=
      (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne').2
        (Lp.coeFn_add f₁ f₂)
    filter_upwards [MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) (f₁ + f₂)),
      Lp.coeFn_add ((memLp_smulMeasure_fwd (c := c) f₁).toLp _)
        ((memLp_smulMeasure_fwd (c := c) f₂).toLp _),
      MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f₁),
      MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f₂),
      hadd_smul] with x hx1 hadd_out hx2 hx3 hadd
    have hadd' : (f₁ + f₂) x = f₁ x + f₂ x := hadd
    have hadd_out' : ((memLp_smulMeasure_fwd (c := c) f₁).toLp _ +
        (memLp_smulMeasure_fwd (c := c) f₂).toLp _) x =
        (memLp_smulMeasure_fwd (c := c) f₁).toLp _ x +
        (memLp_smulMeasure_fwd (c := c) f₂).toLp _ x := hadd_out
    rw [hx1, hadd_out', hx2, hx3, hadd', smul_add]
  map_smul' a f := by
    refine Lp.ext ?_
    have hsmul_smul : (a • f : Lp 𝕜 2 μ) =ᵐ[ENNReal.ofReal c • μ] a • (f : α → 𝕜) :=
      (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne').2
        (Lp.coeFn_smul a f)
    filter_upwards [MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) (a • f)),
      Lp.coeFn_smul a ((memLp_smulMeasure_fwd (c := c) f).toLp _),
      MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f), hsmul_smul] with
        x hx1 hsmul_out hx2 hsmul
    have hsmul' : (a • f) x = a • f x := hsmul
    have hsmul_out' : (a • (memLp_smulMeasure_fwd (c := c) f).toLp _) x =
        a • (memLp_smulMeasure_fwd (c := c) f).toLp _ x := hsmul_out
    simp only [RingHom.id_apply]
    rw [hx1, hsmul_out', hx2, hsmul', smul_comm]
  left_inv f := by
    refine Lp.ext ?_
    have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have h1 : ∀ᵐ x ∂μ,
        (memLp_smulMeasure_fwd (c := c) f).toLp _ x = ((Real.sqrt c)⁻¹ : 𝕜) • f x :=
      (Measure.ae_ennreal_smul_measure_iff hc_ne).1
        (MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f))
    filter_upwards [MemLp.coeFn_toLp
      (memLp_smulMeasure_bwd hc ((memLp_smulMeasure_fwd (c := c) f).toLp _)), h1] with x hx2 hx1
    rw [hx2, hx1, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hc), RCLike.ofReal_one, one_smul]
  right_inv g := by
    refine Lp.ext ?_
    have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have h1 : ∀ᵐ x ∂(ENNReal.ofReal c • μ),
        (memLp_smulMeasure_bwd hc g).toLp _ x = (Real.sqrt c : 𝕜) • g x :=
      (Measure.ae_ennreal_smul_measure_iff hc_ne).2
        (MemLp.coeFn_toLp (memLp_smulMeasure_bwd hc g))
    filter_upwards [MemLp.coeFn_toLp
      (memLp_smulMeasure_fwd (c := c) ((memLp_smulMeasure_bwd hc g).toLp _)), h1] with x hx2 hx1
    rw [hx2, hx1, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hc), RCLike.ofReal_one, one_smul]
  norm_map' f := by
    simp only [Lp.norm_def]
    congr 1
    change eLpNorm ((memLp_smulMeasure_fwd (c := c) f).toLp _) 2 (ENNReal.ofReal c • μ) =
      eLpNorm f 2 μ
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f))]
    change eLpNorm (((Real.sqrt c)⁻¹ : 𝕜) • (f : α → 𝕜)) 2 (ENNReal.ofReal c • μ) =
      eLpNorm f 2 μ
    rw [eLpNorm_const_smul]
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (f : α → 𝕜) 2 μ,
      smul_eq_mul]
    have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [h2, ENNReal.ofReal_rpow_of_pos hc, ← Real.sqrt_eq_rpow]
    have hsqrt_nonneg : 0 ≤ (Real.sqrt c)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg c)
    have henorm : ‖((Real.sqrt c)⁻¹ : 𝕜)‖ₑ = ENNReal.ofReal (Real.sqrt c)⁻¹ := by
      rw [← ofReal_norm, ← RCLike.ofReal_inv, RCLike.norm_ofReal, abs_of_nonneg hsqrt_nonneg]
    rw [henorm, ← mul_assoc, ← ENNReal.ofReal_mul hsqrt_nonneg,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hc), ENNReal.ofReal_one, one_mul]

/-- Defining formula for `MeasureTheory.Lp.smulMeasureEquiv`. -/
theorem smulMeasureEquiv_def
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {c : ℝ} (hc : 0 < c) (f : Lp 𝕜 2 μ) :
    smulMeasureEquiv μ hc f =
      (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).const_smul
        ((Real.sqrt c)⁻¹ : 𝕜)).toLp (fun x ↦ ((Real.sqrt c)⁻¹ : 𝕜) • f x) :=
  rfl

/-- Almost-everywhere action of `MeasureTheory.Lp.smulMeasureEquiv`. -/
theorem coeFn_smulMeasureEquiv
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {c : ℝ} (hc : 0 < c) (f : Lp 𝕜 2 μ) :
    ⇑(smulMeasureEquiv μ hc f) =ᵐ[μ]
      fun x ↦ ((Real.sqrt c)⁻¹ : 𝕜) * f x := by
  have h := (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne').1
    (MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f))
  filter_upwards [h] with x hx
  change ((memLp_smulMeasure_fwd (c := c) f).toLp _) x = _
  rw [hx, smul_eq_mul]

/-- Almost-everywhere action of `(MeasureTheory.Lp.smulMeasureEquiv μ hc).symm`. -/
theorem coeFn_smulMeasureEquiv_symm
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {c : ℝ} (hc : 0 < c) (g : Lp 𝕜 2 (ENNReal.ofReal c • μ)) :
    ⇑((smulMeasureEquiv μ hc).symm g) =ᵐ[μ]
      fun x ↦ (Real.sqrt c : 𝕜) * g x := by
  filter_upwards [MemLp.coeFn_toLp (memLp_smulMeasure_bwd hc g)] with x hx
  change ((memLp_smulMeasure_bwd hc g).toLp _) x = _
  rw [hx, smul_eq_mul]

private lemma coeFn_comp_smulMeasureEquiv
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β} {G : β → α} {c : ℝ}
    (hG : Measurable G) (hc : 0 < c)
    (hG_map : Measure.map G ν = ENNReal.ofReal c • μ) (f : Lp 𝕜 2 μ) :
    ⇑(Lp.compMeasurePreserving G ⟨hG, hG_map⟩ (smulMeasureEquiv μ hc f)) =ᵐ[ν]
      fun y ↦ ((Real.sqrt c)⁻¹ : 𝕜) • f (G y) := by
  have hmp : MeasurePreserving G ν (ENNReal.ofReal c • μ) := ⟨hG, hG_map⟩
  have h1 : ⇑(Lp.compMeasurePreserving G hmp (smulMeasureEquiv μ hc f)) =ᵐ[ν]
      ⇑(smulMeasureEquiv μ hc f) ∘ G :=
    Lp.coeFn_compMeasurePreserving _ hmp
  have hsmul : ⇑(smulMeasureEquiv μ hc f) =ᵐ[ENNReal.ofReal c • μ]
      fun x ↦ ((Real.sqrt c)⁻¹ : 𝕜) • f x :=
    MemLp.coeFn_toLp (memLp_smulMeasure_fwd (c := c) f)
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp hsmul
  exact h1.trans h2

private lemma comp_smulMeasureEquiv_roundtrip
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c₁ c₂ : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h_prod : c₁ * c₂ = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c₁ • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c₂ • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id) (g : Lp 𝕜 2 ν) :
    Lp.compMeasurePreserving G ⟨hG, hG_map⟩
      (smulMeasureEquiv μ hc₁
        (Lp.compMeasurePreserving G_inv ⟨hGinv, hGinv_map⟩ (smulMeasureEquiv ν hc₂ g))) = g := by
  ext
  have hmp : MeasurePreserving G ν (ENNReal.ofReal c₁ • μ) := ⟨hG, hG_map⟩
  have h1 := coeFn_comp_smulMeasureEquiv hG hc₁ hG_map
    (Lp.compMeasurePreserving G_inv ⟨hGinv, hGinv_map⟩ (smulMeasureEquiv ν hc₂ g))
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    ((Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc₁).ne').2
      (coeFn_comp_smulMeasureEquiv hGinv hc₂ hGinv_map g))
  filter_upwards [h1, h2, hG_inv_ae] with y hy1 hy2 hyid
  simp only [comp_apply, id_eq] at hy2 hyid
  change (Lp.compMeasurePreserving G hmp
    (smulMeasureEquiv μ hc₁
      (Lp.compMeasurePreserving G_inv ⟨hGinv, hGinv_map⟩
        (smulMeasureEquiv ν hc₂ g)))) y = g y
  rw [hy1, hy2, hyid, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_inv,
    ← RCLike.ofReal_mul, ← mul_inv, ← Real.sqrt_mul hc₁.le, h_prod, Real.sqrt_one,
    inv_one, RCLike.ofReal_one, one_smul]

/-- Given measurable maps `G : β → α` and `G_inv : α → β` that are mutually inverse modulo null
sets and satisfy `Measure.map G ν = ENNReal.ofReal c_fwd • μ` and
`Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν` with `c_fwd * c_bwd = 1` (`0 < c_fwd, c_bwd`),
`weightedCompMod0Equiv` is the unitary `𝕜`-linear isometric equivalence
`Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 ν` acting almost everywhere by
`y ↦ (Real.sqrt c_bwd : 𝕜) • f (G y)` (equivalently `((Real.sqrt c_fwd)⁻¹ : 𝕜) • f (G y)`). -/
@[expose] noncomputable def weightedCompMod0Equiv
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c_fwd c_bwd : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc_fwd : 0 < c_fwd) (hc_bwd : 0 < c_bwd) (h_prod : c_fwd * c_bwd = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c_fwd • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id)
    (hG_ae : G ∘ G_inv =ᵐ[μ] id) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 ν :=
  LinearIsometryEquiv.ofLinearIsometry
    ((Lp.compMeasurePreservingₗᵢ 𝕜 G ⟨hG, hG_map⟩).comp
      (smulMeasureEquiv (𝕜 := 𝕜) μ hc_fwd).toLinearIsometry)
    ((Lp.compMeasurePreservingₗᵢ 𝕜 G_inv ⟨hGinv, hGinv_map⟩).comp
      (smulMeasureEquiv (𝕜 := 𝕜) ν hc_bwd).toLinearIsometry).toLinearMap
    (by
      ext1 g
      exact comp_smulMeasureEquiv_roundtrip hG hGinv hc_fwd hc_bwd h_prod hG_map hGinv_map
        hG_inv_ae g)
    (by
      ext1 f
      exact comp_smulMeasureEquiv_roundtrip hGinv hG hc_bwd hc_fwd
        (mul_comm c_fwd c_bwd ▸ h_prod) hGinv_map hG_map hG_ae f)

/-- Defining formula for `MeasureTheory.Lp.weightedCompMod0Equiv`. -/
theorem weightedCompMod0Equiv_def
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c_fwd c_bwd : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc_fwd : 0 < c_fwd) (hc_bwd : 0 < c_bwd) (h_prod : c_fwd * c_bwd = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c_fwd • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id)
    (hG_ae : G ∘ G_inv =ᵐ[μ] id) (f : Lp 𝕜 2 μ) :
    weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod hG_map hGinv_map hG_inv_ae hG_ae f =
      Lp.compMeasurePreserving G ⟨hG, hG_map⟩ (smulMeasureEquiv μ hc_fwd f) :=
  rfl

/-- Almost-everywhere forward formula for `MeasureTheory.Lp.weightedCompMod0Equiv`. -/
theorem coeFn_weightedCompMod0Equiv
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c_fwd c_bwd : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc_fwd : 0 < c_fwd) (hc_bwd : 0 < c_bwd) (h_prod : c_fwd * c_bwd = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c_fwd • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id)
    (hG_ae : G ∘ G_inv =ᵐ[μ] id) (f : Lp 𝕜 2 μ) :
    ⇑(weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod hG_map hGinv_map hG_inv_ae hG_ae f) =ᵐ[ν]
      fun y ↦ (Real.sqrt c_bwd : 𝕜) * f (G y) := by
  have hsqrt : Real.sqrt c_bwd = (Real.sqrt c_fwd)⁻¹ := by
    have hcb : c_bwd = c_fwd⁻¹ := eq_inv_of_mul_eq_one_right h_prod
    rw [hcb, Real.sqrt_inv]
  filter_upwards [coeFn_comp_smulMeasureEquiv hG hc_fwd hG_map f] with y hy
  rw [weightedCompMod0Equiv_def, hy, hsqrt, RCLike.ofReal_inv, smul_eq_mul]

/-- Almost-everywhere inverse formula for `MeasureTheory.Lp.weightedCompMod0Equiv`. -/
theorem coeFn_weightedCompMod0Equiv_symm
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c_fwd c_bwd : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc_fwd : 0 < c_fwd) (hc_bwd : 0 < c_bwd) (h_prod : c_fwd * c_bwd = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c_fwd • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id)
    (hG_ae : G ∘ G_inv =ᵐ[μ] id) (g : Lp 𝕜 2 ν) :
    ⇑((weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod
        hG_map hGinv_map hG_inv_ae hG_ae).symm g) =ᵐ[μ]
      fun x ↦ (Real.sqrt c_fwd : 𝕜) * g (G_inv x) := by
  have hsqrt : Real.sqrt c_fwd = (Real.sqrt c_bwd)⁻¹ := by
    have hcf : c_fwd = c_bwd⁻¹ := eq_inv_of_mul_eq_one_left h_prod
    rw [hcf, Real.sqrt_inv]
  filter_upwards [coeFn_comp_smulMeasureEquiv hGinv hc_bwd hGinv_map g] with x hx
  have hsymm : (weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod
      hG_map hGinv_map hG_inv_ae hG_ae).symm g =
      Lp.compMeasurePreserving G_inv ⟨hGinv, hGinv_map⟩ (smulMeasureEquiv ν hc_bwd g) :=
    rfl
  rw [hsymm, hx, hsqrt, RCLike.ofReal_inv, smul_eq_mul]

/-- Weighted quadratic integral change-of-variables identities for
`MeasureTheory.Lp.weightedCompMod0Equiv`: for any measurable bounded `φ : β → ℝ`,
`∫ y, φ y * ‖(H f) y‖ ^ 2 ∂ν = ∫ y, φ y * c_bwd * ‖f (G y)‖ ^ 2 ∂ν` and
`∫ y, φ y * ‖(H f) y‖ ^ 2 ∂ν = ∫ x, φ (G_inv x) * ‖f x‖ ^ 2 ∂μ`. -/
theorem integral_mul_norm_sq_weightedCompMod0Equiv
    {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} {ν : Measure β}
    {G : β → α} {G_inv : α → β} {c_fwd c_bwd : ℝ}
    (hG : Measurable G) (hGinv : Measurable G_inv)
    (hc_fwd : 0 < c_fwd) (hc_bwd : 0 < c_bwd) (h_prod : c_fwd * c_bwd = 1)
    (hG_map : Measure.map G ν = ENNReal.ofReal c_fwd • μ)
    (hGinv_map : Measure.map G_inv μ = ENNReal.ofReal c_bwd • ν)
    (hG_inv_ae : G_inv ∘ G =ᵐ[ν] id)
    (hG_ae : G ∘ G_inv =ᵐ[μ] id)
    (f : Lp 𝕜 2 μ) {φ : β → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ y, |φ y| ≤ C) :
    let H := weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod hG_map hGinv_map hG_inv_ae hG_ae
    (∫ y, φ y * ‖(H f) y‖ ^ 2 ∂ν = ∫ y, φ y * c_bwd * ‖f (G y)‖ ^ 2 ∂ν) ∧
      (∫ y, φ y * ‖(H f) y‖ ^ 2 ∂ν = ∫ x, φ (G_inv x) * ‖f x‖ ^ 2 ∂μ) := by
  intro H
  have hH_ae := coeFn_weightedCompMod0Equiv hG hGinv hc_fwd hc_bwd h_prod
    hG_map hGinv_map hG_inv_ae hG_ae f
  have h1 : ∫ y, φ y * ‖(H f) y‖ ^ 2 ∂ν = ∫ y, φ y * c_bwd * ‖f (G y)‖ ^ 2 ∂ν := by
    refine integral_congr_ae (hH_ae.mono fun y hy ↦ ?_)
    dsimp only [H]
    rw [hy, norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg c_bwd),
      Real.sq_sqrt hc_bwd.le, mul_assoc]
  refine ⟨h1, ?_⟩
  obtain ⟨C, hC⟩ := hφ_bdd
  have h_int_μ : Integrable (fun x ↦ φ (G_inv x) * ‖f x‖ ^ 2) μ := by
    have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    exact hsq.bdd_mul (hφ.comp hGinv).aestronglyMeasurable (ae_of_all μ fun x ↦ by
      simpa [Real.norm_eq_abs] using hC (G_inv x))
  have h_int_map : Integrable (fun x ↦ φ (G_inv x) * ‖f x‖ ^ 2) (Measure.map G ν) := by
    rw [hG_map]
    exact h_int_μ.smul_measure ENNReal.ofReal_ne_top
  have h2 : ∫ y, φ y * c_bwd * ‖f (G y)‖ ^ 2 ∂ν =
      c_bwd * ∫ y, φ (G_inv (G y)) * ‖f (G y)‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hG_inv_ae.mono fun y hy ↦ ?_)
    have hy' : G_inv (G y) = y := hy
    dsimp only
    rw [hy']
    ring
  rw [h1, h2, ← integral_map hG.aemeasurable h_int_map.aestronglyMeasurable, hG_map,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc_fwd.le, ← mul_assoc,
    mul_comm c_bwd c_fwd, h_prod, one_mul]

end Lp

/-! ### Bi-Infinite Interval Partitions for Atomless Finite Measures on `ℝ` -/

private lemma measure_Ioo_toReal_sub_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ] {α t₀ t₁ t₂ δ ε : ℝ}
    (h₁₂ : t₁ ≤ t₂) (hlo : t₀ - δ < t₁) (hhi : t₂ < t₀ + δ)
    (hδ : (μ (Set.Ioo (t₀ - δ) (t₀ + δ))).toReal < ε) :
    |(μ (Set.Ioo α t₂)).toReal - (μ (Set.Ioo α t₁)).toReal| < ε := by
  have hsub : Set.Ioo α t₂ \ Set.Ioo α t₁ ⊆ Set.Ioo (t₀ - δ) (t₀ + δ) := by
    rintro z ⟨⟨_, hzt₂⟩, hnot⟩
    have ht₁z : t₁ ≤ z := by
      by_contra hlt
      exact hnot ⟨by linarith, not_le.mp hlt⟩
    exact ⟨by linarith, by linarith⟩
  have hdiff : (μ (Set.Ioo α t₂)).toReal - (μ (Set.Ioo α t₁)).toReal =
      (μ (Set.Ioo α t₂ \ Set.Ioo α t₁)).toReal := by
    rw [← ENNReal.toReal_sub_of_le (measure_mono (Set.Ioo_subset_Ioo_right h₁₂))
      (measure_ne_top μ _),
      measure_sdiff (Set.Ioo_subset_Ioo_right h₁₂) measurableSet_Ioo.nullMeasurableSet
        (measure_ne_top μ _)]
  rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (Set.Ioo_subset_Ioo_right h₁₂)))), hdiff]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt hδ

private lemma continuous_measure_Ioo_toReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (α : ℝ) :
    Continuous (fun t : ℝ ↦ (μ (Set.Ioo α t)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioo (t₀ - 1 / ((n : ℝ) + 1)) (t₀ + 1 / ((n : ℝ) + 1))
  have hA_anti : Antitone A := by
    intro m n hmn
    refine Set.Ioo_subset_Ioo ?_ ?_ <;> gcongr
  have hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) μ := fun n ↦ measurableSet_Ioo.nullMeasurableSet
  have hA_inter : (⋂ n : ℕ, A n) = {t₀} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff, A]
    constructor
    · intro hx
      by_contra hne
      have hpos : 0 < |x - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hxn := hx n
      have habs : |x - t₀| < 1 / ((n : ℝ) + 1) := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      exact absurd (habs.trans hn) (lt_irrefl _)
    · rintro rfl n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ (μ (A n)).toReal) atTop (𝓝 0) := by
    have hμ_tend := tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ (A 0)⟩
    rw [hA_inter, measure_singleton] at hμ_tend
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hμ_tend
  have hev_lt : ∀ᶠ n : ℕ in atTop, (μ (A n)).toReal < ε := (tendsto_order.1 htend).2 ε hε
  rw [eventually_atTop] at hev_lt
  obtain ⟨N, hN⟩ := hev_lt
  have hN' : (μ (A N)).toReal < ε := hN N le_rfl
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  obtain ⟨ht_lo, ht_hi⟩ := abs_sub_lt_iff.mp ht
  rcases le_total t₀ t with hle | hle
  · exact measure_Ioo_toReal_sub_lt μ hle (by linarith) (by linarith) hN'
  · rw [abs_sub_comm]
    exact measure_Ioo_toReal_sub_lt μ hle (by linarith) (by linarith) hN'

private lemma Ioo_eq_Ioo_union_Ico {α a b : ℝ} (hαa : α < a) (hab : a ≤ b) :
    Set.Ioo α b = Set.Ioo α a ∪ Set.Ico a b := by
  ext x
  simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
  grind

private lemma disjoint_Ioo_Ico {α a b : ℝ} :
    Disjoint (Set.Ioo α a) (Set.Ico a b) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact not_le.mpr hx1.2 hx2.1

/-- For any finite atomless measure `μ` on `ℝ` concentrated on an open interval `(α, β)` with
`α < β` and `0 < μ (Set.Ioo α β)`, there exists a strictly increasing bi-infinite sequence
`a : ℤ → ℝ` in `(α, β)` such that every half-open cell `Set.Ico (a k) (a (k + 1))` has positive
measure and their union covers `ℝ` up to a `μ`-null set. -/
theorem exists_biInfinitePartition_Ico_of_noAtoms
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {α β : ℝ} (hαβ : α < β) (hpos : 0 < μ (Set.Ioo α β))
    (hcompl : μ (Set.Ioo α β)ᶜ = 0) :
    ∃ a : ℤ → ℝ,
      (∀ k : ℤ, α < a k ∧ a k < a (k + 1) ∧ a k < β) ∧
      (∀ k : ℤ, 0 < μ (Set.Ico (a k) (a (k + 1)))) ∧
      μ (⋃ k : ℤ, Set.Ico (a k) (a (k + 1)))ᶜ = 0 := by
  -- Step 1: Build the continuous cumulative mass profile `F t = μ (Ioo α t)` and target values `y`.
  let F : ℝ → ℝ := fun t ↦ (μ (Set.Ioo α t)).toReal
  let M : ℝ := F β
  have hM_pos : 0 < M := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  have hF_mono : Monotone F := fun s t hst ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ioo_subset_Ioo_right hst))
  have hF_cont : Continuous F := continuous_measure_Ioo_toReal μ α
  have hF_alpha : F α = 0 := by simp [F]
  let y : ℤ → ℝ := fun k ↦
    if 0 ≤ k then M * (1 - 1 / ((k : ℝ) + 2))
    else M / (2 * (1 - (k : ℝ)))
  have hy_pos : ∀ k : ℤ, 0 < y k := by
    intro k
    dsimp only [y]
    split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      exact mul_pos hM_pos (sub_pos.mpr hlt)
    · have hk0 : (k : ℝ) < 0 := by exact_mod_cast (not_le.mp hk)
      have hden : 0 < 2 * (1 - (k : ℝ)) := by linarith
      exact div_pos hM_pos hden
  have hy_lt_M : ∀ k : ℤ, y k < M := by
    intro k
    dsimp only [y]
    split_ifs with hk
    · have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have hlt : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 hdiv_pos
      simpa using mul_lt_mul_of_pos_left hlt hM_pos
    · have hk0 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hden : (1 : ℝ) < 2 * (1 - (k : ℝ)) := by linarith
      exact div_lt_self hM_pos hden
  have hy_mono : ∀ k : ℤ, y k < y (k + 1) := by
    intro k
    dsimp only [y]
    split_ifs with hk1 hk2 hk2
    · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk1
      push_cast
      have h1 : 1 / ((k : ℝ) + 1 + 2) < 1 / ((k : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by linarith) (by linarith)
      have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 - 1 / ((k : ℝ) + 1 + 2) := by linarith
      exact mul_lt_mul_of_pos_left h2 hM_pos
    · omega
    · have hk_eq : k = -1 := by omega
      subst hk_eq
      norm_num
      linarith
    · have hk0 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
      push_cast
      have h1 : 2 * (1 - ((k : ℝ) + 1)) < 2 * (1 - (k : ℝ)) := by linarith
      exact div_lt_div_of_pos_left hM_pos (by linarith) h1
  -- Step 2: Apply the intermediate value theorem to obtain `a k ∈ (α, β)` with `F (a k) = y k`.
  have hivt : ∀ k : ℤ, ∃ t ∈ Set.Ioo α β, F t = y k := by
    intro k
    have hy_mem : y k ∈ Set.Ioo (F α) (F β) := ⟨hF_alpha ▸ hy_pos k, hy_lt_M k⟩
    exact intermediate_value_Ioo hαβ.le hF_cont.continuousOn hy_mem
  choose a ha_mem ha_eq using hivt
  have ha_step : ∀ k : ℤ, a k < a (k + 1) := by
    intro k
    by_contra hnot
    have hle : a (k + 1) ≤ a k := not_lt.mp hnot
    have hFle : F (a (k + 1)) ≤ F (a k) := hF_mono hle
    rw [ha_eq (k + 1), ha_eq k] at hFle
    exact absurd (hy_mono k) (not_lt.mpr hFle)
  have ha_pos : ∀ k : ℤ, 0 < μ (Set.Ico (a k) (a (k + 1))) := by
    intro k
    by_contra hnot
    have hzero : μ (Set.Ico (a k) (a (k + 1))) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hunion := Ioo_eq_Ioo_union_Ico (ha_mem k).1 (ha_step k).le
    have hmeas : μ (Set.Ioo α (a (k + 1))) = μ (Set.Ioo α (a k)) := by
      rw [hunion, measure_union disjoint_Ioo_Ico measurableSet_Ico, hzero, add_zero]
    have hF_eq : F (a (k + 1)) = F (a k) := congrArg ENNReal.toReal hmeas
    rw [ha_eq (k + 1), ha_eq k] at hF_eq
    exact (hy_mono k).ne' hF_eq
  refine ⟨a, fun k ↦ ⟨(ha_mem k).1, ha_step k, (ha_mem k).2⟩, ha_pos, ?_⟩
  -- Step 3: Show `⋃ k, [a k, a (k + 1))` exhausts `(α, β)` in measure and hence is conull.
  let U : Set ℝ := ⋃ k : ℤ, Set.Ico (a k) (a (k + 1))
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have hU_sub : U ⊆ Set.Ioo α β := by
    refine Set.iUnion_subset fun k x hx ↦ ?_
    exact ⟨(ha_mem k).1.trans_le hx.1, hx.2.trans (ha_mem (k + 1)).2⟩
  have hIco_sub : ∀ n : ℕ, 1 ≤ n → Set.Ico (a (-n : ℤ)) (a (n : ℤ)) ⊆ U := by
    intro n hn x ⟨hx_lo, hx_hi⟩
    let S : Finset ℤ := (Finset.Ico (-n : ℤ) n).filter (fun k ↦ a k ≤ x)
    have hneg_mem : (-n : ℤ) ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨le_rfl, by omega⟩, hx_lo⟩
    let k₀ : ℤ := S.max' ⟨-n, hneg_mem⟩
    have hk₀_mem : k₀ ∈ S := S.max'_mem ⟨-n, hneg_mem⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hk₀_mem
    refine Set.mem_iUnion.mpr ⟨k₀, hk₀_mem.2, ?_⟩
    by_cases hk_top : k₀ + 1 = n
    · rwa [hk_top]
    · have hk1_mem : k₀ + 1 ∈ Finset.Ico (-n : ℤ) n := by
        rw [Finset.mem_Ico]
        omega
      by_contra hnot
      have hle : a (k₀ + 1) ≤ x := not_lt.mp hnot
      have hk1_S : k₀ + 1 ∈ S := Finset.mem_filter.mpr ⟨hk1_mem, hle⟩
      have hle_max : k₀ + 1 ≤ k₀ := Finset.le_max' S (k₀ + 1) hk1_S
      omega
  have ha_mono_int : Monotone a := by
    intro i j hij
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
    have hij_eq : j = i + n := by omega
    subst hij_eq
    clear hij hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : i + ((n + 1 : ℕ) : ℤ) = i + (n : ℤ) + 1 := by omega
      rw [h2]
      exact ih.trans (ha_step (i + (n : ℤ))).le
  have hIco_meas : ∀ n : ℕ, 1 ≤ n →
      (μ (Set.Ico (a (-n : ℤ)) (a (n : ℤ)))).toReal = y n - y (-n : ℤ) := by
    intro n hn
    have hle_an : a (-n : ℤ) ≤ a (n : ℤ) := ha_mono_int (by omega)
    have hunion := Ioo_eq_Ioo_union_Ico (ha_mem (-n : ℤ)).1 hle_an
    have hmeas : μ (Set.Ioo α (a (n : ℤ))) =
        μ (Set.Ioo α (a (-n : ℤ))) + μ (Set.Ico (a (-n : ℤ)) (a (n : ℤ))) := by
      rw [hunion, measure_union disjoint_Ioo_Ico measurableSet_Ico]
    have htoReal : F (a (n : ℤ)) =
        F (a (-n : ℤ)) + (μ (Set.Ico (a (-n : ℤ)) (a (n : ℤ)))).toReal := by
      dsimp only [F]
      rw [hmeas, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rw [ha_eq (n : ℤ), ha_eq (-n : ℤ)] at htoReal
    linarith
  have hy_pos_tend : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 M) := by
    have heq : (fun n : ℕ ↦ y (n : ℤ)) = fun n : ℕ ↦ M * (1 - 1 / ((n : ℝ) + 2)) := by
      ext n
      simp [y]
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ M * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (M * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa [sub_zero, mul_one] using h1
  have hy_neg_tend : Tendsto (fun n : ℕ ↦ y (-n : ℤ)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n : ℕ in atTop, y (-n : ℤ) = M / (2 * ((n : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hneg : ¬ ((0 : ℤ) ≤ -(n : ℤ)) := by omega
      dsimp only [y]
      rw [ite_eq_right hneg]
      push_cast
      ring
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    exact tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hU_toReal : (μ U).toReal = M := by
    refine le_antisymm
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hU_sub)) ?_
    have hle_ev : ∀ᶠ n : ℕ in atTop, y (n : ℤ) - y (-n : ℤ) ≤ (μ U).toReal := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      rw [← hIco_meas n hn]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hIco_sub n hn))
    have hsub_tend : Tendsto (fun n : ℕ ↦ y (n : ℤ) - y (-n : ℤ)) atTop (𝓝 M) := by
      simpa using hy_pos_tend.sub hy_neg_tend
    exact le_of_tendsto hsub_tend hle_ev
  have hU_eq : μ U = μ (Set.Ioo α β) := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ U) (measure_ne_top μ _)]
    exact hU_toReal
  have hcompl_sub : Uᶜ ⊆ (Set.Ioo α β)ᶜ ∪ (Set.Ioo α β \ U) := by
    intro x hx
    by_cases hxIoo : x ∈ Set.Ioo α β
    · exact Or.inr ⟨hxIoo, hx⟩
    · exact Or.inl hxIoo
  have hdiff_zero : μ (Set.Ioo α β \ U) = 0 := by
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet (measure_ne_top μ U), hU_eq, tsub_self]
  exact measure_mono_null hcompl_sub (by simp [hcompl, hdiff_zero])

/-! ### Orthogonal $L^2$ Hilbert-Sum Decomposition over Disjoint Partitions -/

namespace Lp

/-- Restriction of an `L²(μ)` function to `L²(μ.restrict s)`. -/
@[expose] noncomputable def restrictLp
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) (s : Set α) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).restrict s).toLp (f : α → 𝕜)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).restrict s),
          Lp.coeFn_add (((Lp.memLp f).restrict s).toLp (f : α → 𝕜))
            (((Lp.memLp g).restrict s).toLp (g : α → 𝕜)),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict s),
          MemLp.coeFn_toLp ((Lp.memLp g).restrict s),
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x hx1 hadd_out hx2 hx3 hadd
        have hadd' : (f + g) x = f x + g x := hadd
        have hadd_out' : (((Lp.memLp f).restrict s).toLp (f : α → 𝕜) +
            ((Lp.memLp g).restrict s).toLp (g : α → 𝕜)) x =
            ((Lp.memLp f).restrict s).toLp (f : α → 𝕜) x +
            ((Lp.memLp g).restrict s).toLp (g : α → 𝕜) x := hadd_out
        rw [hx1, hadd_out', hx2, hx3, hadd']
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).restrict s),
          Lp.coeFn_smul c (((Lp.memLp f).restrict s).toLp (f : α → 𝕜)),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict s),
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hx1 hsmul_out hx2 hsmul
        have hsmul' : (c • f) x = c • f x := hsmul
        have hsmul_out' : (c • ((Lp.memLp f).restrict s).toLp (f : α → 𝕜)) x =
            c • ((Lp.memLp f).restrict s).toLp (f : α → 𝕜) x := hsmul_out
        simp only [RingHom.id_apply]
        rw [hx1, hsmul_out', hx2, hsmul'] }
    1
    (fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      change eLpNorm (((Lp.memLp f).restrict s).toLp (f : α → 𝕜)) 2 (μ.restrict s) ≤
        eLpNorm f 2 μ
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).restrict s))]
      exact eLpNorm_mono_measure (f : α → 𝕜) Measure.restrict_le_self)

/-- Almost-everywhere action of `MeasureTheory.Lp.restrictLp`. -/
@[simp]
theorem coeFn_restrictLp
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) (s : Set α) (f : Lp 𝕜 2 μ) :
    ⇑(restrictLp (𝕜 := 𝕜) μ s f) =ᵐ[μ.restrict s] f := by
  dsimp only [restrictLp]
  rw [LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp ((Lp.memLp f).restrict s)

/-- Membership in `Lp 𝕜 2 μ` for the zero-extension of `g : Lp 𝕜 2 (μ.restrict s)`. -/
theorem memLp_extendRestrict
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (g : Lp 𝕜 2 (μ.restrict s)) :
    MemLp (s.indicator (g : α → 𝕜)) 2 μ :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp g)

/-- Extension-by-zero linear isometry from `L²(μ.restrict s)` to `L²(μ)` for a measurable set
`s`. -/
@[expose] noncomputable def extendRestrictLp
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) :
    Lp 𝕜 2 (μ.restrict s) →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toLinearMap :=
    { toFun := fun g ↦ (memLp_extendRestrict hs g).toLp (s.indicator (g : α → 𝕜))
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        filter_upwards
          [MemLp.coeFn_toLp (memLp_extendRestrict hs (g₁ + g₂)),
           Lp.coeFn_add ((memLp_extendRestrict hs g₁).toLp (s.indicator (g₁ : α → 𝕜)))
             ((memLp_extendRestrict hs g₂).toLp (s.indicator (g₂ : α → 𝕜))),
           MemLp.coeFn_toLp (memLp_extendRestrict hs g₁),
           MemLp.coeFn_toLp (memLp_extendRestrict hs g₂),
           (ae_restrict_iff' hs).1 (Lp.coeFn_add g₁ g₂)] with x hx1 hadd_out hx2 hx3 hadd
        have hadd_out' :
            (((memLp_extendRestrict hs g₁).toLp (s.indicator (g₁ : α → 𝕜))) +
             ((memLp_extendRestrict hs g₂).toLp (s.indicator (g₂ : α → 𝕜)))) x =
            ((memLp_extendRestrict hs g₁).toLp (s.indicator (g₁ : α → 𝕜))) x +
            ((memLp_extendRestrict hs g₂).toLp (s.indicator (g₂ : α → 𝕜))) x := hadd_out
        rw [hx1, hadd_out', hx2, hx3]
        by_cases hx : x ∈ s
        · have hadd' : (g₁ + g₂) x = g₁ x + g₂ x := hadd hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hadd']
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            add_zero]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        filter_upwards
          [MemLp.coeFn_toLp (memLp_extendRestrict hs (c • g)),
           Lp.coeFn_smul c ((memLp_extendRestrict hs g).toLp (s.indicator (g : α → 𝕜))),
           MemLp.coeFn_toLp (memLp_extendRestrict hs g),
           (ae_restrict_iff' hs).1 (Lp.coeFn_smul c g)] with x hx1 hsmul_out hx2 hsmul
        have hsmul_out' :
            (c • ((memLp_extendRestrict hs g).toLp (s.indicator (g : α → 𝕜)))) x =
            c • ((memLp_extendRestrict hs g).toLp (s.indicator (g : α → 𝕜))) x := hsmul_out
        simp only [RingHom.id_apply]
        rw [hx1, hsmul_out', hx2]
        by_cases hx : x ∈ s
        · have hsmul' : (c • g) x = c • g x := hsmul hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsmul']
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero] }
  norm_map' g := by
    simp only [Lp.norm_def]
    congr 1
    change eLpNorm ((memLp_extendRestrict hs g).toLp (s.indicator (g : α → 𝕜))) 2 μ =
      eLpNorm g 2 (μ.restrict s)
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_extendRestrict hs g)),
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

/-- Almost-everywhere action of `MeasureTheory.Lp.extendRestrictLp`. -/
@[simp]
theorem coeFn_extendRestrictLp
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (g : Lp 𝕜 2 (μ.restrict s)) :
    ⇑(extendRestrictLp (𝕜 := 𝕜) hs g) =ᵐ[μ] s.indicator g :=
  MemLp.coeFn_toLp (memLp_extendRestrict hs g)

/-- The zero-extension maps `MeasureTheory.Lp.extendRestrictLp` over a pairwise disjoint
measurable partition covering `ℝ` modulo null sets form an `IsHilbertSum`. -/
theorem isHilbertSum_extendRestrictLp
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0) :
    IsHilbertSum 𝕜 (fun k : ℤ ↦ Lp 𝕜 2 (μ.restrict (Δ k)))
      (fun k : ℤ ↦ extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k)) := by
  refine IsHilbertSum.mk ?_ ?_
  · intro j k hjk g₁ g₂
    rw [L2.inner_def]
    have h0 : (fun x ↦ ⟪(extendRestrictLp (𝕜 := 𝕜) (hΔ_meas j) g₁) x,
        (extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) g₂) x⟫_𝕜) =ᵐ[μ] fun _ ↦ (0 : 𝕜) := by
      filter_upwards [coeFn_extendRestrictLp (𝕜 := 𝕜) (hΔ_meas j) g₁,
        coeFn_extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) g₂] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxj : x ∈ Δ j
      · have hxk : x ∉ Δ k := Set.disjoint_left.mp (hΔ_disj hjk) hxj
        simp [hxj, hxk]
      · simp [hxj]
    rw [integral_congr_ae h0, integral_zero]
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have hcell : ∀ k : ℤ, ∀ᵐ x ∂μ, x ∈ Δ k → f x = 0 := by
      intro k
      have horth : ⟪extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) (restrictLp (𝕜 := 𝕜) μ (Δ k) f),
          f⟫_𝕜 = 0 :=
        hf _ (Submodule.mem_iSup_of_mem k ⟨restrictLp (𝕜 := 𝕜) μ (Δ k) f, rfl⟩)
      have hext_ae : extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) (restrictLp (𝕜 := 𝕜) μ (Δ k) f) =ᵐ[μ]
          (Δ k).indicator f := by
        filter_upwards [coeFn_extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k)
            (restrictLp (𝕜 := 𝕜) μ (Δ k) f),
          (ae_restrict_iff' (hΔ_meas k)).1 (coeFn_restrictLp (𝕜 := 𝕜) μ (Δ k) f)] with x hx1 hx2
        rw [hx1]
        by_cases hxk : x ∈ Δ k
        · simp [hxk, hx2 hxk]
        · simp [hxk]
      have hint_zero : ∫ x in Δ k, ‖f x‖ ^ 2 ∂μ = 0 := by
        have hre : RCLike.re
            (∫ x, ⟪(extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k)
              (restrictLp (𝕜 := 𝕜) μ (Δ k) f)) x, f x⟫_𝕜 ∂μ) = 0 := by
          rw [← L2.inner_def, horth, map_zero]
        have hint_eq : ∫ x, ⟪(extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k)
            (restrictLp (𝕜 := 𝕜) μ (Δ k) f)) x, f x⟫_𝕜 ∂μ =
            ∫ x in Δ k, ((‖f x‖ ^ 2 : ℝ) : 𝕜) ∂μ := by
          rw [← integral_indicator (hΔ_meas k)]
          refine integral_congr_ae (hext_ae.mono fun x hx ↦ ?_)
          dsimp only
          rw [hx]
          by_cases hxk : x ∈ Δ k
          · simp [hxk, inner_self_eq_norm_sq_to_K]
          · simp [hxk]
        rw [hint_eq, integral_ofReal, RCLike.ofReal_re] at hre
        exact hre
      have hsq_int : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Δ k) μ :=
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
          (Lp.memLp f)).integrableOn
      have hae_res : ∀ᵐ x ∂(μ.restrict (Δ k)), ‖f x‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).1 hint_zero
      filter_upwards [(ae_restrict_iff' (hΔ_meas k)).1 hae_res] with x hx hxk
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hx hxk))
    have hae_all : ∀ᵐ x ∂μ, ∀ k : ℤ, x ∈ Δ k → f x = 0 := ae_all_iff.mpr hcell
    have hae_mem : ∀ᵐ x ∂μ, x ∈ ⋃ k : ℤ, Δ k := ae_iff.mpr hΔ_cover
    have hz0 : (0 : Lp 𝕜 2 μ) =ᵐ[μ] 0 := Lp.coeFn_zero 𝕜 2 μ
    refine Lp.ext ?_
    filter_upwards [hae_all, hae_mem, hz0] with x hfx hxU hz
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    rw [hz]
    exact hfx k hxk

/-- Canonical unitary `𝕜`-linear isometric equivalence between `Lp 𝕜 2 μ` and the external `ℓ²`
Hilbert sum `lp (fun k : ℤ ↦ Lp 𝕜 2 (μ.restrict (Δ k))) 2` for a pairwise disjoint measurable
partition `Δ : ℤ → Set ℝ` covering `ℝ` modulo a `μ`-null set. -/
@[expose] noncomputable def hilbertSumIcoEquiv
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun k : ℤ ↦ Lp 𝕜 2 (μ.restrict (Δ k))) 2 :=
  (isHilbertSum_extendRestrictLp (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover).linearIsometryEquiv

/-- Defining formula for `MeasureTheory.Lp.hilbertSumIcoEquiv` via
`IsHilbertSum.linearIsometryEquiv`. -/
theorem hilbertSumIcoEquiv_def
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0) :
    hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover =
      (isHilbertSum_extendRestrictLp (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover).linearIsometryEquiv :=
  rfl

/-- The `k`-th coordinate of `hilbertSumIcoEquiv μ hΔ_meas hΔ_disj hΔ_cover f` is the restriction
of `f` to `μ.restrict (Δ k)`. -/
@[simp, grind =]
theorem hilbertSumIcoEquiv_apply_coord
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0)
    (f : Lp 𝕜 2 μ) (k : ℤ) :
    (hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover f) k =
      restrictLp (𝕜 := 𝕜) μ (Δ k) f := by
  classical
  let H := hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover
  refine ext_inner_left 𝕜 fun u ↦ ?_
  calc
    ⟪u, H f k⟫_𝕜 = ⟪lp.single 2 k u, H f⟫_𝕜 := (lp.inner_single_left k u (H f)).symm
    _ = ⟪H.symm (lp.single 2 k u), f⟫_𝕜 := by
        rw [← H.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) u, f⟫_𝕜 := by
        dsimp only [H]
        rw [hilbertSumIcoEquiv_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
    _ = ∫ x, ⟪(extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) u) x, f x⟫_𝕜 ∂μ := L2.inner_def _ _
    _ = ∫ x, ⟪(Δ k).indicator u x, f x⟫_𝕜 ∂μ := by
        refine integral_congr_ae
          ((coeFn_extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) u).mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
    _ = ∫ x in Δ k, ⟪u x, f x⟫_𝕜 ∂μ := by
        rw [← integral_indicator (hΔ_meas k)]
        refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
        by_cases hxk : x ∈ Δ k
        · simp [hxk]
        · simp [hxk]
    _ = ∫ x, ⟪u x, (restrictLp (𝕜 := 𝕜) μ (Δ k) f) x⟫_𝕜 ∂(μ.restrict (Δ k)) := by
        refine integral_congr_ae
          ((coeFn_restrictLp (𝕜 := 𝕜) μ (Δ k) f).mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
    _ = ⟪u, restrictLp (𝕜 := 𝕜) μ (Δ k) f⟫_𝕜 := (L2.inner_def _ _).symm

/-- Almost-everywhere value of the `k`-th component of
`hilbertSumIcoEquiv μ hΔ_meas hΔ_disj hΔ_cover f`. -/
theorem coeFn_hilbertSumIcoEquiv_apply
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0)
    (f : Lp 𝕜 2 μ) (k : ℤ) :
    ⇑((hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover f) k) =ᵐ[μ.restrict (Δ k)] f := by
  simp

/-- Applying `(hilbertSumIcoEquiv μ hΔ_meas hΔ_disj hΔ_cover).symm` to an elementary `lp.single`
vector returns its zero-extension to `Lp 𝕜 2 μ`. -/
@[simp, grind =]
theorem hilbertSumIcoEquiv_symm_single
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0)
    (k : ℤ) (u : Lp 𝕜 2 (μ.restrict (Δ k))) :
    (hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover).symm (lp.single 2 k u) =
      extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) u := by
  rw [hilbertSumIcoEquiv_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single]

/-- The inverse of `hilbertSumIcoEquiv` sums the zero-extended cell components in `Lp 𝕜 2 μ`. -/
theorem hilbertSumIcoEquiv_symm_apply
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0)
    (w : lp (fun k : ℤ ↦ Lp 𝕜 2 (μ.restrict (Δ k))) 2) :
    (hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover).symm w =
      ∑' k : ℤ, extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) (w k) :=
  (isHilbertSum_extendRestrictLp (𝕜 := 𝕜) μ hΔ_meas hΔ_disj
    hΔ_cover).linearIsometryEquiv_symm_apply w

/-- Unconditional convergence of the cell expansion in `Lp 𝕜 2 μ`. -/
theorem hasSum_hilbertSumIcoEquiv_symm
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ) {Δ : ℤ → Set ℝ}
    (hΔ_meas : ∀ k : ℤ, MeasurableSet (Δ k))
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hΔ_cover : μ (⋃ k : ℤ, Δ k)ᶜ = 0)
    (w : lp (fun k : ℤ ↦ Lp 𝕜 2 (μ.restrict (Δ k))) 2) :
    HasSum (fun k : ℤ ↦ extendRestrictLp (𝕜 := 𝕜) (hΔ_meas k) (w k))
      ((hilbertSumIcoEquiv (𝕜 := 𝕜) μ hΔ_meas hΔ_disj hΔ_cover).symm w) :=
  (isHilbertSum_extendRestrictLp (𝕜 := 𝕜) μ hΔ_meas hΔ_disj
    hΔ_cover).hasSum_linearIsometryEquiv_symm w

end Lp

/-! ### Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness on `ℝ`: Lebesgue measures restricted to two
nondegenerate open intervals `(0, 1)` and `(1, 2)` are atomless probability measures admitting a
modulo-null-set isomorphism `TauCeti.Mod0MeasureIso`. -/
theorem exists_mod0MeasureIso_Ioo_real :
    Nontrivial ℝ ∧
      Nonempty (TauCeti.Mod0MeasureIso ℝ ℝ
        (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (volume.restrict (Set.Ioo (1 : ℝ) 2))) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioo (1 : ℝ) 2)
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioo]⟩
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    ⟨by simp [μ₂, Real.volume_Ioo, show (2 : ℝ) - 1 = 1 by norm_num]⟩
  exact ⟨inferInstance, Measure.nonempty_mod0MeasureIso μ₁ μ₂⟩

/-- Negative sharpness witness: a Dirac point mass `Measure.dirac x₀` on `ℝ` fails atomlessness and
admits no modulo-null-set isomorphism `TauCeti.Mod0MeasureIso` to `(unitInterval, volume)`. -/
theorem not_exists_mod0MeasureIso_dirac_volume (x₀ : ℝ) :
    ¬ Nonempty (TauCeti.Mod0MeasureIso ℝ unitInterval (Measure.dirac x₀) volume) := by
  rintro ⟨e⟩
  have hmass : (Measure.map e.toFun (Measure.dirac x₀)) {e.toFun x₀} =
      (volume : Measure unitInterval) {e.toFun x₀} :=
    congrArg (fun ν : Measure unitInterval ↦ ν {e.toFun x₀}) e.map_toFun
  have h0 : (volume : Measure unitInterval) {e.toFun x₀} = 0 := measure_singleton _
  rw [Measure.map_dirac' e.measurable_toFun, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    h0] at hmass
  exact one_ne_zero hmass

end Witnesses

end MeasureTheory

end
