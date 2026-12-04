module

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Geodesic
public import PaperLib.Probability.FreeConvolution.Multiplicative
public import PaperLib.Probability.RandomMatrix.UnitaryHaar

import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Interval
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Permutation-Product Moments of Free Multiplicative Convolution and Moment Convergence in Prob

This module connects Voiculescu's free multiplicative convolution `ProbabilityTheory.freeMultConv`
with geodesic permutation triples on `Equiv.Perm (Fin p)` and establishes the bounded-support
moment method for convergence in probability (`ProbabilityTheory.TendstoSpectralMeasureInProb`).

## Main definitions

* `PaperLib.ProbabilityTheory.permProdMoment`: product of `∫ x ^ k ∂μ` over the cycles `k` of a
  permutation `σ : Equiv.Perm α`.

## Main results

* `PaperLib.ProbabilityTheory.permProdMoment_one`,
  `PaperLib.ProbabilityTheory.permProdMoment_finRotate`,
  `PaperLib.ProbabilityTheory.permProdMoment_formPerm`,
  `PaperLib.ProbabilityTheory.permProdMoment_permCongr`,
  `PaperLib.ProbabilityTheory.permProdMoment_sumCongr`,
  `PaperLib.ProbabilityTheory.permProdMoment_nonneg`, and
  `PaperLib.ProbabilityTheory.abs_permProdMoment_le`: algebraic and bound API for cycle-product
  moments.
* `PaperLib.ProbabilityTheory.integral_pow_freeMultConv_eq_sum_geodesic`: exact geodesic-triple
  expansion of `∫ x ^ p ∂(freeMultConv μ ν)`.
* `PaperLib.ProbabilityTheory.tendsto_integral_pow_of_tendsto_of_support_subset`,
  `PaperLib.ProbabilityTheory.tendstoInProb_integral_pow_of_tendstoSpectralMeasureInProb`, and
  `PaperLib.ProbabilityTheory.tendstoSpectralMeasureInProb_of_tendstoInProb_integral_pow`:
  equivalence between in-probability spectral convergence and convergence of all polynomial moments
  under a uniform compact support bound.

## References

* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, Cambridge Univ.
  Press (2006), Lectures 14, 17, and 18.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Inst. Monogr. 35,
  Springer (2017), Chapter 4.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Polynomial
open PaperLib.Equiv.Perm (ReflectionLE ReflectionOrder ofReflectionOrder
  ofReflectionOrder_le_ofReflectionOrder ofReflectionOrder_toReflectionOrder reflectionLE_iff
  toReflectionOrder toReflectionOrder_le_toReflectionOrder)
open PaperLib.NoncrossingPartition (bianeFinOrderIso formPerm_reflectionLE_top
  kreweras_mapOrderIso le_iff_reflectionLE_formPerm mapOrderIso mu_eq_prod_of_le
  ofReflectionOrder_bianeFinOrderIso_apply prod_parts_mapOrderIso_card)

namespace PaperLib.ProbabilityTheory

/-! ### Cycle-product moments of permutations -/

section PermProdMoment

/-- Cycle-product moment of a real measure `μ` along a permutation `σ : Equiv.Perm α`, defined as
`∏_{c ∈ σ.fullCycleType} ∫ x ^ c ∂μ`. -/
noncomputable def permProdMoment {α : Type*} [Fintype α] (μ : Measure ℝ)
    (σ : Equiv.Perm α) : ℝ := by
  classical
  exact (σ.fullCycleType.map fun k ↦ ∫ x : ℝ, x ^ k ∂μ).prod

/-- Unfolding lemma for `permProdMoment`. -/
theorem permProdMoment_def {α : Type*} [Fintype α] [DecidableEq α] (μ : Measure ℝ)
    (σ : Equiv.Perm α) :
    permProdMoment μ σ = (σ.fullCycleType.map fun k ↦ ∫ x : ℝ, x ^ k ∂μ).prod := by
  classical
  rw [permProdMoment]
  convert rfl

/-- The cycle-product moment of the identity permutation equals `(∫ x, x ∂μ) ^ Fintype.card α`. -/
theorem permProdMoment_one {α : Type*} [Fintype α] (μ : Measure ℝ) :
    permProdMoment μ (1 : Equiv.Perm α) = (∫ x : ℝ, x ∂μ) ^ Fintype.card α := by
  classical
  rw [permProdMoment_def, Equiv.Perm.fullCycleType_one, Multiset.map_replicate,
    Multiset.prod_replicate]
  simp_rw [pow_one]

/-- The cycle-product moment of the cyclic shift `finRotate p` (`p ≠ 0`) is `∫ x, x ^ p ∂μ`. -/
theorem permProdMoment_finRotate (μ : Measure ℝ) {p : ℕ} (hp : p ≠ 0) :
    permProdMoment μ (finRotate p) = ∫ x : ℝ, x ^ p ∂μ := by
  rw [permProdMoment_def, Equiv.Perm.fullCycleType_def, TauCeti.parts_partition_finRotate hp]
  simp

/-- The cycle-product moment of `P.formPerm` is the product of block moments over `P.parts`. -/
theorem permProdMoment_formPerm {α : Type*} [Fintype α] [LinearOrder α] (μ : Measure ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    permProdMoment μ P.formPerm = ∏ B ∈ P.parts, ∫ x : ℝ, x ^ #B ∂μ := by
  rw [permProdMoment_def, P.fullCycleType_formPerm, Multiset.map_map, Function.comp_def]
  rfl

/-- Conjugating a permutation along an equivalence preserves `permProdMoment`. -/
theorem permProdMoment_permCongr {α β : Type*} [Fintype α] [Fintype β] (μ : Measure ℝ)
    (e : α ≃ β) (σ : Equiv.Perm α) :
    permProdMoment μ (e.permCongr σ) = permProdMoment μ σ := by
  classical
  rw [permProdMoment_def, permProdMoment_def, Equiv.Perm.fullCycleType_permCongr]

/-- `permProdMoment` is multiplicative under disjoint union `Equiv.sumCongr`. -/
theorem permProdMoment_sumCongr {α β : Type*} [Fintype α] [Fintype β] (μ : Measure ℝ)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    permProdMoment μ (Equiv.sumCongr σ τ) = permProdMoment μ σ * permProdMoment μ τ := by
  classical
  let π : Equiv.Perm (α ⊕ β) := Equiv.sumCongr σ τ
  have hL : ∀ x : α ⊕ β, (π x).isLeft ↔ x.isLeft := by
    rintro (a | b) <;> simp [π]
  let eL : α ≃ {x : α ⊕ β // x.isLeft} :=
    { toFun := fun a ↦ ⟨Sum.inl a, rfl⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr _, h⟩ => absurd h (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ match x with
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, h⟩ => absurd h (by simp) }
  let eR : β ≃ {x : α ⊕ β // ¬ x.isLeft} :=
    { toFun := fun b ↦ ⟨Sum.inr b, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inr b, _⟩ => b
        | ⟨Sum.inl _, h⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ match x with
        | ⟨Sum.inr _, _⟩ => rfl
        | ⟨Sum.inl _, h⟩ => absurd rfl h }
  have hpermL : π.subtypePerm hL = eL.permCongr σ := by
    ext ⟨x, hx⟩
    cases x with
    | inl a => rfl
    | inr b => simp at hx
  have hpermR :
      (π.subtypePerm (p := fun x ↦ ¬ x.isLeft) fun x ↦ not_congr (hL x)) = eR.permCongr τ := by
    ext ⟨x, hx⟩
    cases x with
    | inl a => simp at hx
    | inr b => rfl
  change permProdMoment μ π = permProdMoment μ σ * permProdMoment μ τ
  rw [permProdMoment_def, permProdMoment_def, permProdMoment_def,
    Equiv.Perm.fullCycleType_eq_add_subtypePerm π (fun x ↦ x.isLeft) hL, hpermL, hpermR]
  have hfcL : (eL.permCongr σ).fullCycleType = σ.fullCycleType := by
    convert Equiv.Perm.fullCycleType_permCongr eL σ
  have hfcR : (eR.permCongr τ).fullCycleType = τ.fullCycleType := by
    convert Equiv.Perm.fullCycleType_permCongr eR τ
  rw [hfcL, hfcR, Multiset.map_add, Multiset.prod_add]

/-- If `μ` is concentrated on `[0, ∞)`, then `permProdMoment μ σ ≥ 0`. -/
theorem permProdMoment_nonneg {α : Type*} [Fintype α] {μ : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (σ : Equiv.Perm α) : 0 ≤ permProdMoment μ σ := by
  classical
  rw [permProdMoment_def]
  refine Multiset.prod_nonneg fun y hy ↦ ?_
  obtain ⟨k, _, rfl⟩ := Multiset.mem_map.1 hy
  exact integral_nonneg_of_ae (hμ.mono fun x hx ↦ pow_nonneg hx k)

private theorem multiset_map_prod_le_map_prod {m : Multiset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ k ∈ m, 0 ≤ f k) (hfg : ∀ k ∈ m, f k ≤ g k) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self _ _)
    have hag : f a ≤ g a := hfg a (Multiset.mem_cons_self _ _)
    have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hy
      exact hf k (Multiset.mem_cons_of_mem hk)
    exact mul_le_mul hag
      (ih (fun k hk ↦ hf k (Multiset.mem_cons_of_mem hk))
        (fun k hk ↦ hfg k (Multiset.mem_cons_of_mem hk)))
      hs0 (ha0.trans hag)

private theorem multiset_map_pow_prod {R : ℝ} (m : Multiset ℕ) :
    (m.map fun k ↦ R ^ k).prod = R ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

/-- Uniform bound `|permProdMoment μ σ| ≤ R ^ Fintype.card α` for probability measures supported on
`[0, R]` (`R ≥ 0`). -/
theorem abs_permProdMoment_le {α : Type*} [Fintype α] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 R) (σ : Equiv.Perm α) :
    |permProdMoment μ σ| ≤ R ^ Fintype.card α := by
  classical
  have hnonneg : 0 ≤ permProdMoment μ σ := permProdMoment_nonneg (hμ.mono fun _ hx ↦ hx.1) σ
  refine abs_le.2 ⟨(neg_nonpos.mpr (pow_nonneg hR _)).trans hnonneg, ?_⟩
  rw [permProdMoment_def]
  have hterm_nonneg : ∀ k ∈ σ.fullCycleType, 0 ≤ ∫ x : ℝ, x ^ k ∂μ := fun k _ ↦
    integral_nonneg_of_ae (hμ.mono fun x hx ↦ pow_nonneg hx.1 k)
  have hterm_le : ∀ k ∈ σ.fullCycleType, ∫ x : ℝ, x ^ k ∂μ ≤ R ^ k := fun k _ ↦ by
    have hnorm : ‖∫ x : ℝ, x ^ k ∂μ‖ ≤ R ^ k := by
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (C := R ^ k)
        (hμ.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
          exact pow_le_pow_left₀ hx.1 hx.2 k)
    exact (le_abs_self _).trans hnorm
  calc
    (σ.fullCycleType.map fun k ↦ ∫ x : ℝ, x ^ k ∂μ).prod
        ≤ (σ.fullCycleType.map fun k ↦ R ^ k).prod :=
          multiset_map_prod_le_map_prod hterm_nonneg hterm_le
    _ = R ^ σ.fullCycleType.sum := multiset_map_pow_prod σ.fullCycleType
    _ = R ^ Fintype.card α := by rw [Equiv.Perm.sum_fullCycleType]

end PermProdMoment

/-! ### Geodesic moment formula for free multiplicative convolution -/

section GeodesicMoment

private theorem orbitCount_add_orbitCount_le_orbitCount_mul_add_card {α : Type*} [Fintype α]
    (π ρ : Equiv.Perm α) :
    TauCeti.orbitCount π + TauCeti.orbitCount ρ ≤
      TauCeti.orbitCount (π * ρ) + Fintype.card α := by
  have h := Equiv.Perm.orbitCount_mul_add_orbitCount_le_orbitCount_add_card (π * ρ) ρ⁻¹
  rwa [mul_inv_cancel_right, Equiv.Perm.orbitCount_inv, Nat.card_eq_fintype_card] at h

private theorem reflectionLE_mul_of_le_inv_mul {α : Type*} [Fintype α]
    {u₀ v₀ y₀ : Equiv.Perm α} (huv : ReflectionLE u₀ v₀) (hy : ReflectionLE y₀ (u₀⁻¹ * v₀)) :
    ReflectionLE u₀ (u₀ * y₀) ∧ ReflectionLE (u₀ * y₀) v₀ := by
  rw [reflectionLE_iff] at huv hy
  have hmul₁ : u₀⁻¹ * (u₀ * y₀) = y₀ := by group
  have hmul₂ : y₀⁻¹ * (u₀⁻¹ * v₀) = (u₀ * y₀)⁻¹ * v₀ := by group
  rw [hmul₂] at hy
  have htri₁ := orbitCount_add_orbitCount_le_orbitCount_mul_add_card u₀ y₀
  have htri₂ := orbitCount_add_orbitCount_le_orbitCount_mul_add_card (u₀ * y₀) ((u₀ * y₀)⁻¹ * v₀)
  rw [mul_inv_cancel_left] at htri₂
  refine ⟨?_, ?_⟩ <;> rw [reflectionLE_iff]
  · rw [hmul₁]; omega
  · omega

private def reflectionIntervalOrderIso {α : Type*} [Fintype α]
    {u v : ReflectionOrder α} (huv : u ≤ v) :
    Set.Icc u v ≃o Set.Icc (⊥ : ReflectionOrder α)
      (toReflectionOrder
        ((ofReflectionOrder u)⁻¹ * ofReflectionOrder v)) where
  toFun x :=
    ⟨toReflectionOrder
        ((ofReflectionOrder u)⁻¹ * ofReflectionOrder x.1),
      ⟨bot_le, by
        have hux : ReflectionLE (ofReflectionOrder u) (ofReflectionOrder x.1) := x.2.1
        have hxv : ReflectionLE (ofReflectionOrder x.1) (ofReflectionOrder v) := x.2.2
        have huv' : ReflectionLE (ofReflectionOrder u) (ofReflectionOrder v) := huv
        rw [toReflectionOrder_le_toReflectionOrder, reflectionLE_iff]
        rw [reflectionLE_iff] at hux hxv huv'
        have hmul :
            ((ofReflectionOrder u)⁻¹ * ofReflectionOrder x.1)⁻¹ *
              ((ofReflectionOrder u)⁻¹ * ofReflectionOrder v) =
            (ofReflectionOrder x.1)⁻¹ * ofReflectionOrder v := by group
        rw [hmul]; omega⟩⟩
  invFun y :=
    ⟨toReflectionOrder
        (ofReflectionOrder u * ofReflectionOrder y.1),
      by
        have hmem := reflectionLE_mul_of_le_inv_mul
          (u₀ := ofReflectionOrder u) (v₀ := ofReflectionOrder v)
          (y₀ := ofReflectionOrder y.1) huv y.2.2
        refine ⟨?_, ?_⟩ <;>
          rw [← ofReflectionOrder_le_ofReflectionOrder,
            ofReflectionOrder_toReflectionOrder]
        · exact hmem.1
        · exact hmem.2⟩
  left_inv x := Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [ofReflectionOrder_toReflectionOrder]
    group
  right_inv y := Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [ofReflectionOrder_toReflectionOrder]
    group
  map_rel_iff' {x₁ x₂} := by
    set u₀ := ofReflectionOrder u
    set x₁₀ := ofReflectionOrder x₁.1
    set x₂₀ := ofReflectionOrder x₂.1
    have hx₁ : ReflectionLE u₀ x₁₀ := x₁.2.1
    have hx₂ : ReflectionLE u₀ x₂₀ := x₂.2.1
    rw [reflectionLE_iff] at hx₁ hx₂
    change ReflectionLE (u₀⁻¹ * x₁₀) (u₀⁻¹ * x₂₀) ↔ ReflectionLE x₁₀ x₂₀
    have hmul : (u₀⁻¹ * x₁₀)⁻¹ * (u₀⁻¹ * x₂₀) = x₁₀⁻¹ * x₂₀ := by group
    rw [reflectionLE_iff, reflectionLE_iff, hmul]
    omega

private theorem mu_subtype_val {𝕜 β : Type*} [Ring 𝕜] [PartialOrder β]
    [LocallyFiniteOrder β] [DecidableEq β] {P : β → Prop}
    (hconv : ∀ {x y z : β}, P x → P z → x ≤ y → y ≤ z → P y)
    [LocallyFiniteOrder {x : β // P x}] [DecidableEq {x : β // P x}]
    (u v : {x : β // P x}) :
    IncidenceAlgebra.mu 𝕜 u v = IncidenceAlgebra.mu 𝕜 u.1 v.1 := by
  induction hn : #(Finset.Icc u v) using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases huv : u = v
    · subst huv; simp
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne huv,
      IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (Subtype.coe_injective.ne huv)]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hx).1, (Finset.mem_Ico.1 hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx' := Finset.mem_Ico.1 hx
      exact ⟨⟨x, hconv u.2 v.2 hx'.1 hx'.2.le⟩, Finset.mem_Ico.2 hx', rfl⟩
    · have hx' := Finset.mem_Ico.1 hx
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hx'.1.trans hx'.2.le) le_rfl hx'.2)) x rfl

private theorem mu_ncp_eq_reflectionOrder {p : ℕ}
    [LocallyFiniteOrder (ReflectionOrder (Fin p))]
    {σ ρ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p))} (hσρ : σ ≤ ρ) :
    IncidenceAlgebra.mu ℂ σ ρ =
      IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
        (toReflectionOrder (σ.1.formPerm⁻¹ * ρ.1.formPerm)) := by
  classical
  let topR : ReflectionOrder (Fin p) := toReflectionOrder (finRotate p)
  let _ : LocallyFiniteOrder (Set.Iic topR) := Fintype.toLocallyFiniteOrder
  let e := bianeFinOrderIso p
  let u : ReflectionOrder (Fin p) := (e σ).1
  let v : ReflectionOrder (Fin p) := (e ρ).1
  have huv : u ≤ v := (e.monotone hσρ : e σ ≤ e ρ)
  let _ : LocallyFiniteOrder (Set.Icc u v) := Fintype.toLocallyFiniteOrder
  let w : ReflectionOrder (Fin p) :=
    toReflectionOrder (σ.1.formPerm⁻¹ * ρ.1.formPerm)
  let _ : LocallyFiniteOrder (Set.Icc (⊥ : ReflectionOrder (Fin p)) w) :=
    Fintype.toLocallyFiniteOrder
  have h1 : IncidenceAlgebra.mu ℂ σ ρ = IncidenceAlgebra.mu ℂ (e σ) (e ρ) :=
    (OrderIso.mu_map (𝕜 := ℂ) e σ ρ).symm
  have h2 : IncidenceAlgebra.mu ℂ (e σ) (e ρ) = IncidenceAlgebra.mu ℂ u v :=
    mu_subtype_val (P := (· ∈ Set.Iic topR)) (fun _ hz _ hyz ↦ hyz.trans hz) (e σ) (e ρ)
  let bIcc : Set.Icc u v := ⟨u, le_rfl, huv⟩
  let tIcc : Set.Icc u v := ⟨v, huv, le_rfl⟩
  have h3 : IncidenceAlgebra.mu ℂ u v = IncidenceAlgebra.mu ℂ bIcc tIcc :=
    (mu_subtype_val (P := (· ∈ Set.Icc u v))
      (fun hx hz hxy hyz ↦ ⟨hx.1.trans hxy, hyz.trans hz.2⟩) bIcc tIcc).symm
  let iso := reflectionIntervalOrderIso huv
  have h4 : IncidenceAlgebra.mu ℂ bIcc tIcc = IncidenceAlgebra.mu ℂ (iso bIcc) (iso tIcc) :=
    (OrderIso.mu_map (𝕜 := ℂ) iso bIcc tIcc).symm
  have h5 :
      IncidenceAlgebra.mu ℂ (iso bIcc) (iso tIcc) =
        IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p)) w := by
    have heq : (iso tIcc).1 = w := by
      apply ofReflectionOrder.injective
      change (ofReflectionOrder (e σ).1)⁻¹ *
          ofReflectionOrder (e ρ).1 =
        σ.1.formPerm⁻¹ * ρ.1.formPerm
      rw [ofReflectionOrder_bianeFinOrderIso_apply,
        ofReflectionOrder_bianeFinOrderIso_apply]
    have hbot : (iso bIcc).1 = (⊥ : ReflectionOrder (Fin p)) := by
      apply ofReflectionOrder.injective
      change (ofReflectionOrder u)⁻¹ * ofReflectionOrder u = 1
      group
    rw [mu_subtype_val (P := (· ∈ Set.Icc (⊥ : ReflectionOrder (Fin p)) _))
      (fun hx hz hxy hyz ↦ ⟨hx.1.trans hxy, hyz.trans hz.2⟩), hbot, heq]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private def univFinIso {α : Type*} [LinearOrder α] (B : Finset α) :
    ↥(Finset.univ : Finset (Fin #B)) ≃o ↥B :=
  ({ toFun := Subtype.val
     invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_rel_iff' := Iff.rfl } : ↥(Finset.univ : Finset (Fin #B)) ≃o Fin #B).trans
    (B.orderIsoOfFin rfl)

private theorem coeff_freeMultConv_eq_sum_ncp {μ ν : Measure ℝ}
    (hμ : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure μ)
    (hν : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure ν) {p : ℕ} (hp : p ≠ 0)
    [LocallyFiniteOrder (ReflectionOrder (Fin p))] :
    ((∫ x : ℝ, x ^ p ∂(_root_.ProbabilityTheory.freeMultConv μ ν) : ℝ) : ℂ) =
      ∑ ρ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
        ∑ σ ∈ Finset.Iic ρ,
          ((permProdMoment μ σ.1.formPerm : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
              (toReflectionOrder (σ.1.formPerm⁻¹ * ρ.1.formPerm)) *
            ((permProdMoment ν (ρ.1.formPerm⁻¹ * finRotate p) : ℝ) : ℂ) := by
  let mob : PowerSeries ℂ := PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : ℂ)
  have hm := congrArg (PowerSeries.coeff p)
    (_root_.ProbabilityTheory.measureMomentSeries_freeMultConv hμ hν)
  rw [_root_.ProbabilityTheory.coeff_measureMomentSeries,
    PowerSeries.coeff_boxedConvolution hp] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hright :
      (∏ C ∈ (TauCeti.NoncrossingPartition.kreweras ρ).1.parts,
          PowerSeries.coeff #C (_root_.ProbabilityTheory.measureMomentSeries ν)) =
        ((permProdMoment ν (ρ.1.formPerm⁻¹ * finRotate p) : ℝ) : ℂ) := by
    simp_rw [_root_.ProbabilityTheory.coeff_measureMomentSeries, ← Complex.ofReal_prod]
    rw [← permProdMoment_formPerm ν (TauCeti.NoncrossingPartition.kreweras ρ).1,
      TauCeti.NoncrossingPartition.formPerm_kreweras ρ]
  have hleft_B : ∀ B : ρ.1.parts,
      PowerSeries.coeff #B.1
          ((_root_.ProbabilityTheory.measureMomentSeries μ).boxedConvolution mob) =
        ∑ τ : TauCeti.NoncrossingPartition B.1,
          (∏ D ∈ τ.1.parts, ((∫ x : ℝ, x ^ #D ∂μ : ℝ) : ℂ)) *
            (∏ E ∈ (TauCeti.NoncrossingPartition.kreweras τ).1.parts,
              (-1) ^ (#E - 1) * (catalan (#E - 1) : ℂ)) := fun B ↦ by
    have hBne : #B.1 ≠ 0 := (ρ.1.nonempty_of_mem_parts B.2).card_pos.ne'
    rw [PowerSeries.coeff_boxedConvolution hBne]
    let eB := mapOrderIso (univFinIso B.1)
    refine Fintype.sum_equiv eB.toEquiv _ _ fun τ₀ ↦ ?_
    simp only [eB, OrderIso.coe_toEquiv]
    congr 1
    · simp_rw [_root_.ProbabilityTheory.coeff_measureMomentSeries]
      exact (prod_parts_mapOrderIso_card
        (univFinIso B.1) τ₀ fun k ↦ ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ)).symm
    · rw [kreweras_mapOrderIso]
      simp_rw [mob, PowerSeries.coeff_mk]
      exact (prod_parts_mapOrderIso_card
        (univFinIso B.1) (TauCeti.NoncrossingPartition.kreweras τ₀)
        fun k ↦ (-1) ^ (k - 1) * (catalan (k - 1) : ℂ)).symm
  have hleft :
      (∏ B ∈ ρ.1.parts, PowerSeries.coeff #B
          ((_root_.ProbabilityTheory.measureMomentSeries μ).boxedConvolution mob)) =
        ∑ σ ∈ Finset.Iic ρ,
          ((permProdMoment μ σ.1.formPerm : ℝ) : ℂ) * IncidenceAlgebra.mu ℂ σ ρ := by
    rw [← Finset.prod_coe_sort ρ.1.parts]
    simp_rw [hleft_B]
    rw [Fintype.prod_sum,
      Finset.sum_subtype (Finset.Iic ρ) (p := (· ∈ Set.Iic ρ))
        fun _ ↦ Finset.mem_Iic.trans Set.mem_Iic.symm]
    refine (Fintype.sum_equiv ρ.iicOrderIso.toEquiv _ _ fun σ ↦ ?_).symm
    simp only [OrderIso.coe_toEquiv]
    rw [Finset.prod_mul_distrib]
    congr 1
    · have hbind : (ρ.1.bind fun B hB ↦ σ.1.1.restrict (ρ.1.le hB)) = σ.1.1 :=
        Finpartition.bind_restrict (Subtype.coe_le_coe.2 (Set.mem_Iic.1 σ.2))
      have hprod := Finpartition.prod_parts_bind ρ.1
        (fun B hB ↦ σ.1.1.restrict (ρ.1.le hB)) fun D ↦ ((∫ x : ℝ, x ^ #D ∂μ : ℝ) : ℂ)
      rw [hbind, ← Complex.ofReal_prod, ← permProdMoment_formPerm μ σ.1.1] at hprod
      rw [hprod, ← Finset.univ_eq_attach]
      refine Fintype.prod_congr _ _ fun B ↦ ?_
      rw [TauCeti.NoncrossingPartition.coe_iicOrderIso_apply]
    · rw [mu_eq_prod_of_le (Set.mem_Iic.1 σ.2),
        ← Finset.univ_eq_attach]
  rw [hleft, hright, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [mu_ncp_eq_reflectionOrder (Finset.mem_Iic.1 hσ)]

/-- **Geodesic moment expansion of free multiplicative convolution.** For compactly supported
nonnegative Borel probability measures `μ` and `ν` and every `p : ℕ`, the `p`-th moment of
`freeMultConv μ ν` expands over minimal transposition geodesics `π₁ * π₂ * π₃ = finRotate p`
weighted by `permProdMoment μ π₁`, the reflection-poset Möbius function `μ(⊥, π₂)`, and
`permProdMoment ν π₃`. -/
theorem integral_pow_freeMultConv_eq_sum_geodesic {μ ν : Measure ℝ}
    (hμ : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure μ)
    (hν : _root_.ProbabilityTheory.IsCompactNonnegProbMeasure ν) (p : ℕ)
    [LocallyFiniteOrder (ReflectionOrder (Fin p))] :
    ((∫ x : ℝ, x ^ p ∂(_root_.ProbabilityTheory.freeMultConv μ ν) : ℝ) : ℂ) =
      ∑ π₁ : Equiv.Perm (Fin p), ∑ π₂ : Equiv.Perm (Fin p), ∑ π₃ : Equiv.Perm (Fin p),
        if π₁ * π₂ * π₃ = finRotate p ∧ ReflectionLE π₁ (π₁ * π₂) ∧
            ReflectionLE (π₁ * π₂) (finRotate p) then
          ((permProdMoment μ π₁ : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
              (toReflectionOrder π₂) *
            ((permProdMoment ν π₃ : ℝ) : ℂ)
        else 0 := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · have := _root_.ProbabilityTheory.isProbabilityMeasure_freeMultConv hμ hν
    have h1 : ∀ π : Equiv.Perm (Fin 0), π = 1 := fun π ↦ Subsingleton.elim π 1
    have hbot : (toReflectionOrder (1 : Equiv.Perm (Fin 0))) = ⊥ := rfl
    simp [h1, permProdMoment_one, hbot]
  · rw [coeff_freeMultConv_eq_sum_ncp hμ hν hp]
    let g : Equiv.Perm (Fin p) → Equiv.Perm (Fin p) → ℂ := fun π₁ τ ↦
      if ReflectionLE π₁ τ ∧ ReflectionLE τ (finRotate p) then
        ((permProdMoment μ π₁ : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
            (toReflectionOrder (π₁⁻¹ * τ)) *
          ((permProdMoment ν (τ⁻¹ * finRotate p) : ℝ) : ℂ)
      else 0
    have hrhs₁ :
        (∑ π₁ : Equiv.Perm (Fin p), ∑ π₂ : Equiv.Perm (Fin p), ∑ π₃ : Equiv.Perm (Fin p),
            if π₁ * π₂ * π₃ = finRotate p ∧ ReflectionLE π₁ (π₁ * π₂) ∧
                ReflectionLE (π₁ * π₂) (finRotate p) then
              ((permProdMoment μ π₁ : ℝ) : ℂ) *
                IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
                  (toReflectionOrder π₂) *
                ((permProdMoment ν π₃ : ℝ) : ℂ)
            else 0) =
          ∑ π₁ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p), g π₁ τ := by
      refine Fintype.sum_congr _ _ fun π₁ ↦ ?_
      have hinner :
          (∑ π₂ : Equiv.Perm (Fin p), ∑ π₃ : Equiv.Perm (Fin p),
              if π₁ * π₂ * π₃ = finRotate p ∧ ReflectionLE π₁ (π₁ * π₂) ∧
                  ReflectionLE (π₁ * π₂) (finRotate p) then
                ((permProdMoment μ π₁ : ℝ) : ℂ) *
                  IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
                    (toReflectionOrder π₂) *
                  ((permProdMoment ν π₃ : ℝ) : ℂ)
              else 0) =
            ∑ π₂ : Equiv.Perm (Fin p), g π₁ (π₁ * π₂) := by
        refine Fintype.sum_congr _ _ fun π₂ ↦ ?_
        have huniq :
            (∑ π₃ : Equiv.Perm (Fin p),
                if π₃ = (π₁ * π₂)⁻¹ * finRotate p then g π₁ (π₁ * π₂) else 0) =
              g π₁ (π₁ * π₂) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← huniq]
        refine Fintype.sum_congr _ _ fun π₃ ↦ ?_
        have heq : π₁ * π₂ * π₃ = finRotate p ↔ π₃ = (π₁ * π₂)⁻¹ * finRotate p := by
          rw [eq_inv_mul_iff_mul_eq]
        by_cases h1 : π₃ = (π₁ * π₂)⁻¹ * finRotate p
        · have hid : π₁ * π₂ * ((π₁ * π₂)⁻¹ * finRotate p) = finRotate p := by group
          simp only [h1, hid, true_and, ↓reduceIte, g, inv_mul_cancel_left]
        · have h2 : π₁ * π₂ * π₃ ≠ finRotate p := mt heq.1 h1
          simp only [h1, h2, false_and, ↓reduceIte]
      rw [hinner]
      exact Fintype.sum_equiv (Equiv.mulLeft π₁) (fun π₂ ↦ g π₁ (π₁ * π₂)) (g π₁) fun _ ↦ rfl
    rw [hrhs₁]
    let topR : ReflectionOrder (Fin p) := toReflectionOrder (finRotate p)
    have hsub₁ :
        (∑ π₁ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p), g π₁ τ) =
          ∑ x : Set.Iic topR, ∑ y : Set.Iic topR,
            g (ofReflectionOrder x.1) (ofReflectionOrder y.1) := by
      have houter :
          (∑ π₁ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p), g π₁ τ) =
            ∑ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin p))).filter
                (fun π₁ : Equiv.Perm (Fin p) ↦ ReflectionLE π₁ (finRotate p)),
              ∑ τ : Equiv.Perm (Fin p), g x τ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun π₁ _ hnot ↦ ?_
        rw [Finset.mem_filter, not_and] at hnot
        have hnot' : ¬ ReflectionLE π₁ (finRotate p) := hnot (Finset.mem_univ π₁)
        refine Fintype.sum_eq_zero _ fun τ ↦ ?_
        simp only [g, ite_eq_right_iff, and_imp]
        intro h1 h2
        exact False.elim (hnot' (h1.trans h2))
      rw [houter]
      have hinner : ∀ π₁ : Equiv.Perm (Fin p),
          (∑ τ : Equiv.Perm (Fin p), g π₁ τ) =
            ∑ y ∈ (Finset.univ : Finset (Equiv.Perm (Fin p))).filter
                (fun τ : Equiv.Perm (Fin p) ↦ ReflectionLE τ (finRotate p)), g π₁ y := fun π₁ ↦ by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hnot ↦ ?_
        rw [Finset.mem_filter, not_and] at hnot
        have hnot' : ¬ ReflectionLE τ (finRotate p) := hnot (Finset.mem_univ τ)
        simp only [g, ite_eq_right_iff, and_imp]
        intro _ h2
        exact False.elim (hnot' h2)
      simp_rw [hinner]
      rw [Finset.sum_subtype (Finset.univ.filter
            fun π₁ : Equiv.Perm (Fin p) ↦ ReflectionLE π₁ (finRotate p))
          (p := fun π₁ : Equiv.Perm (Fin p) ↦ ReflectionLE π₁ (finRotate p))
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
      refine Fintype.sum_equiv
        { toFun := fun x ↦ ⟨toReflectionOrder x.1, x.2⟩
          invFun := fun x ↦ ⟨ofReflectionOrder x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun x ↦ ?_
      rw [Finset.sum_subtype (Finset.univ.filter
            fun τ : Equiv.Perm (Fin p) ↦ ReflectionLE τ (finRotate p))
          (p := fun τ : Equiv.Perm (Fin p) ↦ ReflectionLE τ (finRotate p))
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
      exact Fintype.sum_equiv
        { toFun := fun y ↦ ⟨toReflectionOrder y.1, y.2⟩
          invFun := fun y ↦ ⟨ofReflectionOrder y.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hsub₁]
    let eB := (bianeFinOrderIso p).toEquiv
    have hsub₂ :
        (∑ x : Set.Iic topR, ∑ y : Set.Iic topR,
            g (ofReflectionOrder x.1) (ofReflectionOrder y.1)) =
          ∑ σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
            ∑ ρ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
              g σ.1.formPerm ρ.1.formPerm := by
      refine (Fintype.sum_equiv eB _ _ fun σ ↦ ?_).symm
      refine Fintype.sum_equiv eB _ _ fun ρ ↦ ?_
      simp only [eB, OrderIso.coe_toEquiv,
        ofReflectionOrder_bianeFinOrderIso_apply]
    rw [hsub₂, Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun ρ ↦ ?_
    have hIic :
        (∑ σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
            g σ.1.formPerm ρ.1.formPerm) =
          ∑ σ ∈ Finset.Iic ρ,
            ((permProdMoment μ σ.1.formPerm : ℝ) : ℂ) *
              IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
                (toReflectionOrder (σ.1.formPerm⁻¹ * ρ.1.formPerm)) *
              ((permProdMoment ν (ρ.1.formPerm⁻¹ * finRotate p) : ℝ) : ℂ) := by
      have htop : ReflectionLE ρ.1.formPerm (finRotate p) := by
        rw [← Finpartition.formPerm_top_eq_finRotate]
        exact formPerm_reflectionLE_top ρ
      have hle : ∀ σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)),
          ReflectionLE σ.1.formPerm ρ.1.formPerm ↔ σ ≤ ρ :=
        fun _ ↦ le_iff_reflectionLE_formPerm.symm
      simp_rw [g, htop, and_true, hle]
      rw [← Finset.sum_filter (p := (· ≤ ρ))]
      have hfilt : (Finset.univ : Finset (TauCeti.NoncrossingPartition
          (Finset.univ : Finset (Fin p)))).filter (· ≤ ρ) = Finset.Iic ρ := by
        ext σ; simp
      rw [hfilt]
    exact hIic.symm

end GeodesicMoment

/-! ### Bounded-support moment method for convergence in probability -/

section BoundedSupportMomentMethod

private noncomputable def clampPowBCF {a b : ℝ} (hab : a ≤ b) (m : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ (max a (min b x)) ^ m, by fun_prop⟩
    (2 * (max |a| |b|) ^ m) fun x y ↦ by
    have hbd (z : ℝ) : |(max a (min b z)) ^ m| ≤ (max |a| |b|) ^ m := by
      have hz1 : a ≤ max a (min b z) := le_max_left _ _
      have hz2 : max a (min b z) ≤ b := max_le hab (min_le_left _ _)
      have hzabs : |max a (min b z)| ≤ max |a| |b| :=
        abs_le.2
          ⟨((neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a)).trans hz1,
            hz2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hzabs m
    calc
      dist ((max a (min b x)) ^ m) ((max a (min b y)) ^ m)
          = |(max a (min b x)) ^ m - (max a (min b y)) ^ m| := Real.dist_eq _ _
      _ ≤ |(max a (min b x)) ^ m| + |(max a (min b y)) ^ m| := abs_sub _ _
      _ ≤ (max |a| |b|) ^ m + (max |a| |b|) ^ m := add_le_add (hbd x) (hbd y)
      _ = 2 * (max |a| |b|) ^ m := by ring

private theorem clampPowBCF_apply_of_mem {a b : ℝ} (hab : a ≤ b) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc a b) : clampPowBCF hab m x = x ^ m := by
  rw [clampPowBCF, BoundedContinuousFunction.mkOfBound_coe]
  change (max a (min b x)) ^ m = x ^ m
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem integral_pow_eq_clampPowBCF {ν : Measure ℝ} {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (hν : ν (Icc a b)ᶜ = 0) :
    ∫ x : ℝ, x ^ m ∂ν = ∫ x : ℝ, clampPowBCF hab m x ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hν] with x hx
  exact (clampPowBCF_apply_of_mem hab m hx).symm

/-- Weak convergence of probability measures uniformly supported in `[a, b]` implies convergence of
every polynomial moment `∫ x ^ m ∂(μs i) → ∫ x ^ m ∂μ`. -/
theorem tendsto_integral_pow_of_tendsto_of_support_subset {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp_s : ∀ᶠ i in l, ((μs i : Measure ℝ) (Icc a b)ᶜ) = 0)
    (hsupp : (μ : Measure ℝ) (Icc a b)ᶜ = 0) (hlim : Tendsto μs l (𝓝 μ)) (m : ℕ) :
    Tendsto (fun i ↦ ∫ x : ℝ, x ^ m ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ m ∂(μ : Measure ℝ))) := by
  have hlim_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (clampPowBCF hab m)
  rw [integral_pow_eq_clampPowBCF hab m hsupp]
  refine hlim_f.congr' ?_
  filter_upwards [hsupp_s] with i hi
  exact (integral_pow_eq_clampPowBCF hab m hi).symm

/-- Convergence in probability of random probability measures with uniform support `[a, b]` implies
convergence in probability of every moment `∫ x ^ m ∂(Ξ i ω)`. -/
theorem tendstoInProb_integral_pow_of_tendstoSpectralMeasureInProb {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp_Ξ : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) = 0)
    (hsupp_μ : (μ : Measure ℝ) (Icc a b)ᶜ = 0)
    (hlim : _root_.ProbabilityTheory.TendstoSpectralMeasureInProb l P Ξ μ) (m : ℕ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
        ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}) l (𝓝 0) := by
  intro ε hε
  let f := clampPowBCF hab m
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  let Φ : LevyProkhorov (ProbabilityMeasure ℝ) → ℝ :=
    fun ν ↦ ∫ x : ℝ, f x ∂(e.symm ν : Measure ℝ)
  have hcont : Continuous Φ :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp e.symm.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  have hδ_dist : ∀ ν : ProbabilityMeasure ℝ,
      levyProkhorovDist (ν : Measure ℝ) (μ : Measure ℝ) < δ →
        |∫ x : ℝ, f x ∂(ν : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)| < ε := fun ν hν ↦ by
    have h1 : dist (e ν) (e μ) < δ := by
      rwa [LevyProkhorov.dist_probabilityMeasure_def]
    simpa only [Φ, e.symm_apply_apply, Real.dist_eq] using hball h1
  have hμ_eq : ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ) = ∫ x : ℝ, f x ∂(μ : Measure ℝ) :=
    integral_pow_eq_clampPowBCF hab m hsupp_μ
  have hlimδ := (_root_.ProbabilityTheory.tendstoSpectralMeasureInProb_iff.mp hlim) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimδ
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hsupp_Ξ] with i hi
  have hnull : P i {ω | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} = 0 := ae_iff.mp hi
  have hsub : {ω : Ω i | ε ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
      ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|} ⊆
      {ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} ∪
        {ω : Ω i | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} := fun ω hω ↦ by
    by_cases hsupp_ω : ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) = 0
    · right
      by_contra hge
      have hlt : levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ) < δ :=
        lt_of_not_ge (by simpa only [Set.mem_ofPred_eq] using hge)
      have hω_eq : ∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) =
          ∫ x : ℝ, f x ∂(Ξ i ω : Measure ℝ) :=
        integral_pow_eq_clampPowBCF hab m hsupp_ω
      have hlt' := hδ_dist (Ξ i ω) hlt
      rw [← hω_eq, ← hμ_eq] at hlt'
      exact lt_irrefl _ (lt_of_le_of_lt hω hlt')
    · exact Or.inl hsupp_ω
  calc
    P i {ω | ε ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
        ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}
        ≤ P i ({ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} ∪
            {ω : Ω i | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)}) :=
          measure_mono hsub
    _ ≤ P i {ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} +
          P i {ω : Ω i | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} :=
          measure_union_le _ _
    _ = P i {ω : Ω i | δ ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} := by
          rw [hnull, zero_add]

private theorem integrable_pow_of_support_Icc {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) ν := by
  refine .of_bound (continuous_pow m).aestronglyMeasurable ((max |a| |b|) ^ m) ?_
  filter_upwards [ae_iff.mpr hν] with x hx
  have hxabs : |x| ≤ max |a| |b| :=
    abs_le.2 ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1),
      hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) hxabs m

private theorem integrable_eval_of_support_Icc {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (q : ℝ[X]) : Integrable (fun x : ℝ ↦ q.eval x) ν := by
  have hfun : (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ ∑ m ∈ q.support, q.coeff m * x ^ m := by
    ext x; exact Polynomial.eval_eq_sum
  rw [hfun]
  exact integrable_finsetSum q.support fun m _ ↦ (integrable_pow_of_support_Icc hν m).const_mul _

private theorem integral_eval_eq_sum_support {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (q : ℝ[X]) :
    ∫ x : ℝ, q.eval x ∂ν = ∑ m ∈ q.support, q.coeff m * ∫ x : ℝ, x ^ m ∂ν := by
  have hfun : (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ ∑ m ∈ q.support, q.coeff m * x ^ m := by
    ext x; exact Polynomial.eval_eq_sum
  rw [hfun, integral_finsetSum q.support fun m _ ↦ (integrable_pow_of_support_Icc hν m).const_mul _]
  simp_rw [integral_const_mul]

private theorem abs_integral_eval_sub_bcf_le {ν : ProbabilityMeasure ℝ} {f : ℝ →ᵇ ℝ} {q : ℝ[X]}
    {a b η : ℝ} (hν : (ν : Measure ℝ) (Icc a b)ᶜ = 0)
    (hq : ∀ x ∈ Icc a b, |q.eval x - f x| < η) :
    |∫ x : ℝ, q.eval x ∂(ν : Measure ℝ) - ∫ x : ℝ, f x ∂(ν : Measure ℝ)| ≤ η := by
  rw [← integral_sub (integrable_eval_of_support_Icc hν q) (f.integrable _)]
  have hb : ∀ᵐ x ∂(ν : Measure ℝ), ‖q.eval x - f x‖ ≤ η := by
    filter_upwards [ae_iff.mpr hν] with x hx
    exact (Real.norm_eq_abs _).trans_le (hq x hx).le
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

/-- **Bounded-support moment method in probability**: if random probability measures `Ξ i ω` and a
deterministic probability measure `μ` are supported on a fixed compact interval `[a, b]` (a.e. in
`ω`, eventually in `l`) and every moment `∫ x ^ m ∂(Ξ i ω)` converges in probability to
`∫ x ^ m ∂μ`, then `Ξ` converges in probability to `μ` in the Lévy–Prokhorov metric. -/
theorem tendstoSpectralMeasureInProb_of_tendstoInProb_integral_pow {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hsupp_Ξ : ∀ᶠ i in l, ∀ᵐ ω ∂P i, ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) = 0)
    (hsupp_μ : (μ : Measure ℝ) (Icc a b)ᶜ = 0)
    (hmom : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
        ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}) l (𝓝 0)) :
    _root_.ProbabilityTheory.TendstoSpectralMeasureInProb l P Ξ μ := by
  rw [_root_.ProbabilityTheory.tendstoSpectralMeasureInProb_iff]
  intro ε hε
  let Φ : ProbabilityMeasure ℝ → ((ℝ →ᵇ ℝ) → ℝ) := fun ν f ↦ ∫ x : ℝ, f x ∂(ν : Measure ℝ)
  have hcomap : Filter.comap Φ (𝓝 (Φ μ)) ≤ 𝓝 μ := by
    change Tendsto (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
      (Filter.comap Φ (𝓝 (Φ μ))) (𝓝 μ)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hcomp : Tendsto Φ (Filter.comap Φ (𝓝 (Φ μ))) (𝓝 (Φ μ)) := tendsto_comap
    exact (tendsto_pi_nhds.mp hcomp) f
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  let U : Set (ProbabilityMeasure ℝ) :=
    {ν | levyProkhorovDist (ν : Measure ℝ) (μ : Measure ℝ) < ε}
  have hU_eq : U = e ⁻¹' Metric.ball (e μ) ε := by
    ext ν
    simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball,
      LevyProkhorov.dist_probabilityMeasure_def]
    rfl
  have hU_nhds : U ∈ 𝓝 μ := by
    rw [hU_eq]
    exact (Metric.isOpen_ball.preimage e.continuous).mem_nhds
      (by simp [Metric.mem_ball, hε])
  obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.mem_comap.mp (hcomap hU_nhds)
  rw [nhds_pi, Filter.mem_pi] at hV_nhds
  obtain ⟨I, hIfin, t, ht_nhds, ht_sub⟩ := hV_nhds
  let s : Finset (ℝ →ᵇ ℝ) := hIfin.toFinset
  have hδ_exists : ∀ f : ℝ →ᵇ ℝ, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (Φ μ f) δ ⊆ t f := fun f ↦
    Metric.mem_nhds_iff.mp (ht_nhds f)
  choose δ_fn hδ_pos hδ_sub using hδ_exists
  let δ : ℝ := if hs : s.Nonempty then s.inf' hs δ_fn else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).mpr fun f _ ↦ hδ_pos f
    · exact zero_lt_one
  have hs_ball : ∀ ν : ProbabilityMeasure ℝ,
      (∀ f ∈ s, |Φ ν f - Φ μ f| < δ) →
        levyProkhorovDist (ν : Measure ℝ) (μ : Measure ℝ) < ε := fun ν hν ↦ by
    refine hV_sub (ht_sub fun f hfI ↦ hδ_sub f ?_)
    have hfs : f ∈ s := hIfin.mem_toFinset.mpr hfI
    have hδle : δ ≤ δ_fn f := by
      dsimp only [δ]
      rw [dite_eq_left ⟨f, hfs⟩]
      exact Finset.inf'_le δ_fn hfs
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hν f hfs).trans_le hδle
  have hpoly_exists : ∀ f : ℝ →ᵇ ℝ,
      ∃ q : ℝ[X], ∀ x ∈ Icc a b, |q.eval x - f x| < δ / 3 := fun f ↦
    exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn (δ / 3) (by positivity)
  choose q_fn hq_fn using hpoly_exists
  let M_set : Finset ℕ := s.biUnion fun f ↦ (q_fn f).support
  let C : ℝ := ∑ f ∈ s, ∑ m ∈ (q_fn f).support, |(q_fn f).coeff m|
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let η : ℝ := (δ / 3) / (C + 1)
  have hη : 0 < η := div_pos (by positivity) (by linarith)
  have hkey : ∀ ν : ProbabilityMeasure ℝ, ((ν : Measure ℝ) (Icc a b)ᶜ) = 0 →
      (∀ m ∈ M_set, |∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) - ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)| < η) →
      levyProkhorovDist (ν : Measure ℝ) (μ : Measure ℝ) < ε := by
    intro ν hν hmom_ν
    refine hs_ball ν fun f hfs ↦ ?_
    let q := q_fn f
    have h1 : |Φ ν f - ∫ x : ℝ, q.eval x ∂(ν : Measure ℝ)| ≤ δ / 3 := by
      rw [abs_sub_comm]
      exact abs_integral_eval_sub_bcf_le hν (hq_fn f)
    have h2 : |∫ x : ℝ, q.eval x ∂(μ : Measure ℝ) - Φ μ f| ≤ δ / 3 :=
      abs_integral_eval_sub_bcf_le hsupp_μ (hq_fn f)
    have h3 : |∫ x : ℝ, q.eval x ∂(ν : Measure ℝ) - ∫ x : ℝ, q.eval x ∂(μ : Measure ℝ)| <
        δ / 3 := by
      rw [integral_eval_eq_sum_support hν q, integral_eval_eq_sum_support hsupp_μ q,
        ← Finset.sum_sub_distrib]
      have hterm :
          (∑ m ∈ q.support,
              (q.coeff m * ∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) -
                q.coeff m * ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ))) =
            ∑ m ∈ q.support,
              q.coeff m * (∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) -
                ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      rw [hterm]
      have hsum_abs :
          |∑ m ∈ q.support,
              q.coeff m * (∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) -
                ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ))| ≤
            ∑ m ∈ q.support, |q.coeff m| *
              |∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) - ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      have hsum_le :
          (∑ m ∈ q.support, |q.coeff m| *
              |∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) - ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|) ≤
            (∑ m ∈ q.support, |q.coeff m|) * η := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmM : m ∈ M_set := Finset.mem_biUnion.mpr ⟨f, hfs, hm⟩
        exact mul_le_mul_of_nonneg_left (hmom_ν m hmM).le (abs_nonneg _)
      have hC_sub : ∑ m ∈ q.support, |q.coeff m| ≤ C :=
        Finset.single_le_sum
          (f := fun g : ℝ →ᵇ ℝ ↦ ∑ m ∈ (q_fn g).support, |(q_fn g).coeff m|)
          (fun g _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hfs
      have hC_lt : C * η < δ / 3 := by
        dsimp only [η]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith [show 0 < δ / 3 by positivity]
      exact hsum_abs.trans_lt
        (hsum_le.trans_lt ((mul_le_mul_of_nonneg_right hC_sub hη.le).trans_lt hC_lt))
    linarith [abs_sub_le (Φ ν f) (∫ x : ℝ, q.eval x ∂(ν : Measure ℝ))
      (∫ x : ℝ, q.eval x ∂(μ : Measure ℝ)),
      abs_sub_le (Φ ν f) (∫ x : ℝ, q.eval x ∂(μ : Measure ℝ)) (Φ μ f)]
  have hsum_tendsto :
      Tendsto (fun i ↦ ∑ m ∈ M_set, P i {ω | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
        ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum M_set fun m _ ↦ hmom m η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hsupp_Ξ] with i hi
  have hnull : P i {ω | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} = 0 := ae_iff.mp hi
  have hsub : {ω : Ω i | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} ⊆
      {ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} ∪
        ⋃ m ∈ M_set, {ω : Ω i | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
          ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|} := fun ω hω ↦ by
    by_cases hsupp_ω : ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) = 0
    · right
      rw [mem_iUnion₂]
      by_contra! hlt
      exact absurd (hkey (Ξ i ω) hsupp_ω fun m hm ↦ not_le.1 (hlt m hm)) (not_lt.2 hω)
    · exact Or.inl hsupp_ω
  calc
    P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)}
        ≤ P i ({ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} ∪
            ⋃ m ∈ M_set, {ω : Ω i | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
              ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}) :=
          measure_mono hsub
    _ ≤ P i {ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} +
          P i (⋃ m ∈ M_set, {ω : Ω i | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
            ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|}) :=
          measure_union_le _ _
    _ ≤ P i {ω : Ω i | ((Ξ i ω : Measure ℝ) (Icc a b)ᶜ) ≠ 0} +
          ∑ m ∈ M_set, P i {ω : Ω i | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
            ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|} :=
          add_le_add le_rfl (measure_biUnion_finset_le M_set _)
    _ = ∑ m ∈ M_set, P i {ω : Ω i | η ≤ |∫ x : ℝ, x ^ m ∂(Ξ i ω : Measure ℝ) -
          ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ)|} := by rw [hnull, zero_add]

end BoundedSupportMomentMethod

end PaperLib.ProbabilityTheory
