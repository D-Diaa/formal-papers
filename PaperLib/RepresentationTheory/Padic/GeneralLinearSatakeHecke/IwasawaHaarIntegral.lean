/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaFiberCounts
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SphericalHeckeConvolution

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# Iwasawa Haar Integration and Haar-Integral Satake Transform for `GL_n(F)`

Over a nonarchimedean local field `F`, this module establishes the unipotent conjugation modulus,
Iwasawa Haar integration on `GL_n(F)`, equivalence and direct Haar-Fubini multiplicativity of
`haarSatakeTransform`, and a `GL_2(ℚ_[2])` witness, using standard Lean axioms.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField MeasureTheory Matrix.GeneralLinearGroup
open TauCeti
open HeckeCoset (mk_bot_eq_mk_bot mk_rep one_bot_def mk_bot_mem_smulOrbit_iff inv_rep_mul_mem)
open HeckeCosetModule (iwasawaWeight iwasawaWeight_one smul_single_one induction_linear)
open Multiplicative (toAdd)
open scoped Pointwise ENNReal Topology HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

open SphericalHeckeConv (doubleCosetIndicator doubleCosetIndicator_apply)

private abbrev powπ {F : Type*} [Field F] {n : ℕ} (π : Fˣ)
    (ν : Multiplicative (Fin n → ℤ)) : Fin n → Fˣ := fun i ↦ π ^ toAdd ν i

private abbrev cd {F : Type*} [Field F] {n : ℕ} (π : Fˣ) (ν : Multiplicative (Fin n → ℤ))
    (u : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F :=
  cartanDiag π ν * (u : GL (Fin n) F)

/-! ### 1. Unipotent Conjugation Modulus -/
section UnipotentConjAlgebraic
variable {F : Type*} [Field F]

private lemma diag_conj_mem_upperUnitriangular {n : ℕ} (t : Fin n → Fˣ)
    (u : upperUnitriangularGroup (Fin n) F) :
    diagGL t * (u : GL (Fin n) F) * (diagGL t)⁻¹ ∈ upperUnitriangularGroup (Fin n) F := by
  rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def,
    (map_inv (diagGL (k := F) (ι := Fin n)) t).symm]
  refine ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [Units.val_mul, TauCeti.diagGL_coe, diagonal_mul, mul_diagonal]
  · rw [UpperUnitriangularGroup.isUpperTriangular u h, mul_zero, zero_mul]
  · rw [UpperUnitriangularGroup.apply_diag u i, mul_one, Pi.inv_apply, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]

/-- Conjugation by `diagGL t` on `N_n(F) = upperUnitriangularGroup (Fin n) F`. -/
def unipotentConjDiag {n : ℕ} (t : Fin n → Fˣ) :
    upperUnitriangularGroup (Fin n) F ≃* upperUnitriangularGroup (Fin n) F where
  toFun u := ⟨_, diag_conj_mem_upperUnitriangular t u⟩
  invFun u := ⟨_, diag_conj_mem_upperUnitriangular t⁻¹ u⟩
  left_inv _ := Subtype.ext <| by
    dsimp; rw [map_inv (diagGL (k := F) (ι := Fin n))]; group
  right_inv _ := Subtype.ext <| by
    dsimp; rw [map_inv (diagGL (k := F) (ι := Fin n))]; group
  map_mul' _ _ := Subtype.ext <| by
    dsimp; simp only [mul_assoc, inv_mul_cancel_left]

/-- Definitional unfolding of `unipotentConjDiag` on `GL (Fin n) F`. -/
@[simp, grind =] theorem unipotentConjDiag_apply {n : ℕ} (t : Fin n → Fˣ)
    (u : upperUnitriangularGroup (Fin n) F) : (unipotentConjDiag t u : GL (Fin n) F) =
      diagGL t * (u : GL (Fin n) F) * (diagGL t)⁻¹ := by
  dsimp only [unipotentConjDiag]
  rfl

/-- Entrywise formula for `unipotentConjDiag t u`. -/
theorem coe_unipotentConjDiag_apply {n : ℕ} (t : Fin n → Fˣ)
    (u : upperUnitriangularGroup (Fin n) F) (i j : Fin n) :
    ((unipotentConjDiag t u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (t i : F) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j * ((t j)⁻¹ : Fˣ) := by
  rw [unipotentConjDiag_apply, Units.val_mul, Units.val_mul,
    (map_inv (diagGL (k := F) (ι := Fin n)) t).symm, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.mul_assoc, diagonal_mul, mul_diagonal, Pi.inv_apply, mul_assoc]

/-- The inverse of `unipotentConjDiag t` equals `unipotentConjDiag t⁻¹`. -/
@[simp] theorem unipotentConjDiag_symm {n : ℕ} (t : Fin n → Fˣ) :
    (unipotentConjDiag t).symm = unipotentConjDiag t⁻¹ := MulEquiv.ext fun _ ↦ rfl
end UnipotentConjAlgebraic

section UnipotentConjMeasure
variable {F : Type*} [Field F] [ValuativeRel F]
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma mem_leftCoset_N_iff {n : ℕ}
    (q : upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n)
    (u : upperUnitriangularGroup (Fin n) F) :
    u ∈ q.out • (integralUpperUnitriangularSubgroup F n :
        Set (upperUnitriangularGroup (Fin n) F)) ↔
      QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u = q := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, ← QuotientGroup.eq,
    QuotientGroup.out_eq', eq_comm]

/-- Continuity of diagonal conjugation `unipotentConjDiag t` on `N_n(F)`. -/
theorem continuous_unipotentConjDiag {n : ℕ} (t : Fin n → Fˣ) :
    Continuous (unipotentConjDiag t) := Continuous.subtype_mk
  ((continuous_const.mul continuous_subtype_val).mul continuous_const :
    Continuous fun u : upperUnitriangularGroup (Fin n) F ↦
      diagGL t * (u : GL (Fin n) F) * (diagGL t)⁻¹) _

/-- Right-`N_n(𝒪[F])` invariance of `rowMonotoneUnipotentSet π m` for row-monotone `m`. -/
theorem rowMonotoneUnipotentSet_mul_integral {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {m : Fin n → Fin n → ℕ}
    (hm : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j)
    {u k : upperUnitriangularGroup (Fin n) F} (hu : u ∈ rowMonotoneUnipotentSet π m)
    (hk : k ∈ integralUpperUnitriangularSubgroup F n) :
    u * k ∈ rowMonotoneUnipotentSet π m := by
  rw [mem_integralUpperUnitriangularSubgroup_iff_entries] at hk
  rw [mem_rowMonotoneUnipotentSet_iff] at hu ⊢
  have hπi : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, (isUniformizer_def π).mp hπ,
      toAdd_ofAdd]; omega
  intro i j hij
  change (π : F) ^ m i j *
    (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i j ∈ 𝒪[F]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine sum_mem fun l _ ↦ ?_; rcases lt_trichotomy l i with hli | rfl | hil
  · rw [UpperUnitriangularGroup.isUpperTriangular u hli, zero_mul, mul_zero]; exact zero_mem _
  · rw [UpperUnitriangularGroup.apply_diag u l, one_mul]
    exact mul_mem ((𝒪[F]).pow_mem hπi _) (hk l j hij)
  · rcases lt_trichotomy l j with hlj | rfl | hjl
    · rw [show (π : F) ^ m i j = (π : F) ^ (m i j - m i l) * (π : F) ^ m i l by
          rw [← pow_add, Nat.sub_add_cancel (hm i l j hil hlj)], mul_assoc ((π : F) ^ _),
        ← mul_assoc ((π : F) ^ m i l)]
      exact mul_mem ((𝒪[F]).pow_mem hπi _) (mul_mem (hu i l hil) (hk l j hlj))
    · rw [UpperUnitriangularGroup.apply_diag k l, mul_one]; exact hu i l hij
    · rw [UpperUnitriangularGroup.isUpperTriangular k hjl, mul_zero, mul_zero]; exact zero_mem _

/-- Every `rowMonotoneUnipotentSet π m` is clopen in `N_n(F)`. -/
theorem isClopen_rowMonotoneUnipotentSet {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ) :
    IsClopen (rowMonotoneUnipotentSet π m) := by
  have hO : IsClosed (𝒪[F] : Set F) := ((Set.ext fun _ ↦ Valuation.mem_integer_iff _ _ :
    (𝒪[F] : Set F) = {x : F | valuation F x ≤ 1}) ▸ isCompact_closedBall F 1).isClosed
  have hc (i j : Fin n) : Continuous fun u : upperUnitriangularGroup (Fin n) F ↦
      (π : F) ^ m i j * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j :=
    continuous_const.mul ((_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp
      ((Units.continuous_val : Continuous fun g : GL (Fin n) F ↦
        (g : Matrix (Fin n) (Fin n) F)).comp continuous_subtype_val)))
  rw [show rowMonotoneUnipotentSet π m = ⋂ i : Fin n, ⋂ j : Fin n,
      if _ : i < j then (fun u : upperUnitriangularGroup (Fin n) F ↦ (π : F) ^ m i j *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) ⁻¹' (𝒪[F] : Set F)
      else Set.univ from by
    ext u; simp only [mem_rowMonotoneUnipotentSet_iff, Set.mem_iInter]
    exact ⟨fun hu i j ↦ by split_ifs with h <;> [exact hu i j h; trivial],
      fun hu i j h ↦ by
        have h' := hu i j
        simp only [h, ↓reduceDIte] at h'
        exact h'⟩]
  refine ⟨isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_, isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ ?_⟩ <;> split_ifs
  exacts [hO.preimage (hc i j), isClosed_univ,
    (Valuation.isOpen_integer (v := valuation F)).preimage (hc i j), isOpen_univ]

/-- Every `rowMonotoneUnipotentSet π m` is open in `N_n(F)`. -/
theorem isOpen_rowMonotoneUnipotentSet {n : ℕ} (π : Fˣ) (m : Fin n → Fin n → ℕ) :
    IsOpen (rowMonotoneUnipotentSet π m) := (isClopen_rowMonotoneUnipotentSet π m).isOpen

/-- Normalized Haar measure of `rowMonotoneUnipotentSet π m`: `q^{∑_{i < j} m i j}`. -/
theorem unipotentHaarMeasure_rowMonotoneUnipotentSet {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : Fin n → Fin n → ℕ)
    (hm : ∀ i l j : Fin n, i < l → l < j → m i l ≤ m i j) :
    unipotentHaarMeasure F n (rowMonotoneUnipotentSet π m) =
      (Nat.card 𝓀[F] : ℝ≥0∞) ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m i j) := by
  classical
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let R := rowMonotoneUnipotentSet π m
  have hnc := card_upperUnitriangular_quot_rowMonotone hπ m hm
  have hS : {q : upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n |
      q.out ∈ R}.Finite :=
    Set.finite_of_ncard_ne_zero (hnc ▸ pow_ne_zero _ Nat.card_pos.ne')
  have hdec : R = ⋃ q ∈ hS.toFinset,
      q.out • (integralUpperUnitriangularSubgroup F n : Set _) := by
    ext u; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hu ↦ ⟨QuotientGroup.mk u, ?_, (mem_leftCoset_N_iff _ u).mpr rfl⟩,
      fun ⟨q, hq, hm'⟩ ↦ ?_⟩
    · rw [show (QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u).out =
        u * (u⁻¹ * (QuotientGroup.mk u).out) from (mul_inv_cancel_left _ _).symm]
      exact rowMonotoneUnipotentSet_mul_integral hπ hm hu
        (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm)
    · rw [← mul_inv_cancel_left q.out u]
      exact rowMonotoneUnipotentSet_mul_integral hπ hm hq
        (by rw [← QuotientGroup.eq, QuotientGroup.out_eq', (mem_leftCoset_N_iff q u).mp hm'])
  have hdj : Set.PairwiseDisjoint (hS.toFinset :
        Set (upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n))
      (fun q ↦ q.out • (integralUpperUnitriangularSubgroup F n :
        Set (upperUnitriangularGroup (Fin n) F))) :=
    fun q₁ _ q₂ _ hne ↦ Set.disjoint_left.mpr fun u h₁ h₂ ↦ by
      dsimp only at h₁ h₂; rw [mem_leftCoset_N_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [show rowMonotoneUnipotentSet π m = R from rfl, hdec, measure_biUnion_finset hdj (fun q _ ↦
      ((Homeomorph.mulLeft q.out).isOpenMap _
        (isOpen_integralUpperUnitriangularSubgroup n)).measurableSet),
    Finset.sum_congr rfl (fun q _ ↦ unipotentHaarMeasure_leftCoset F n q.out), Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset, hnc, Nat.cast_pow]

private lemma coweightHom_powπ {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    coweightHom F n (UpperTriangularGroup.diagonalHom (powπ π ν)) = ν :=
  toAdd.injective <| funext fun i ↦ by
    rw [coweightHom_apply, UpperTriangularGroup.diag_diagonalHom, map_zpow, toAdd_zpow,
      (isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]

private noncomputable def unipotentConjDiagHomeomorph {n : ℕ} (t : Fin n → Fˣ) :
    upperUnitriangularGroup (Fin n) F ≃ₜ upperUnitriangularGroup (Fin n) F where
  toEquiv := (unipotentConjDiag (F := F) t).toEquiv
  continuous_toFun := continuous_unipotentConjDiag t
  continuous_invFun := by
    change Continuous (unipotentConjDiag (F := F) t).symm
    rw [unipotentConjDiag_symm]; exact continuous_unipotentConjDiag _

private lemma map_unipotentConjDiag_eq_smul {n : ℕ} (t : Fin n → Fˣ) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    (unipotentHaarMeasure F n).map (unipotentConjDiag t) =
      ((unipotentHaarMeasure F n).map (unipotentConjDiag t)
        (integralUpperUnitriangularSubgroup F n : Set _)) • unipotentHaarMeasure F n := by
  dsimp only
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (upperUnitriangularGroup (Fin n) F) :=
    locallyCompactSpace_upperUnitriangular F n
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : Matrix (Fin n) (Fin n) F ≃ₜ
      (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ).symm.isEmbedding.secondCountableTopology
  have _ : SecondCountableTopology (GL (Fin n) F) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let _ : SecondCountableTopology (upperUnitriangularGroup (Fin n) F) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ := isHaarMeasure_unipotentHaarMeasure F n
  let e := unipotentConjDiagHomeomorph (F := F) t
  have _ : ((unipotentHaarMeasure F n).map
      (unipotentConjDiag (F := F) t).toMonoidHom).IsHaarMeasure :=
    Measure.isHaarMeasure_map _ (unipotentConjDiag (F := F) t).toMonoidHom
      (continuous_unipotentConjDiag t) (unipotentConjDiag (F := F) t).surjective
      ((Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).mpr
        fun s hs ↦ ⟨e ⁻¹' s, e.isCompact_preimage.mpr hs, fun _ hx hm ↦ hx hm⟩)
  let P₀ : TopologicalSpace.PositiveCompacts (upperUnitriangularGroup (Fin n) F) :=
    ⟨⟨(integralUpperUnitriangularSubgroup F n : Set _),
        isCompact_integralUpperUnitriangularSubgroup n⟩,
      by rw [(isOpen_integralUpperUnitriangularSubgroup (F := F) n).interior_eq]
         exact ⟨1, (integralUpperUnitriangularSubgroup F n).one_mem⟩⟩
  have huniq := Measure.haarMeasure_unique
    ((unipotentHaarMeasure F n).map (unipotentConjDiag (F := F) t).toMonoidHom) P₀
  rw [← unipotentHaarMeasure_def F n] at huniq
  exact huniq

private lemma unipotentHaarMeasure_map_conj_cartan {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    (unipotentHaarMeasure F n).map (unipotentConjDiag (powπ π ν)) =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ twoRhoPairing ν) • unipotentHaarMeasure F n := by
  dsimp only
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let d := powπ π ν
  have hm := map_unipotentConjDiag_eq_smul (F := F) d; dsimp only at hm
  let M : ℕ := 1 + 2 * ∑ k : Fin n, (toAdd ν k).natAbs
  let m₀ : Fin n → Fin n → ℕ := fun i j ↦ (j.1 - i.1) * M
  let m₁ : Fin n → Fin n → ℕ := fun i j ↦ ((m₀ i j : ℤ) + toAdd ν i - toAdd ν j).toNat
  have hle (x : Fin n) : 2 * |toAdd ν x| ≤ (M : ℤ) - 1 := by
    have hsum := Finset.single_le_sum (f := fun k ↦ (toAdd ν k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have hM_def : (M : ℤ) = 1 + 2 * ∑ k : Fin n, ((toAdd ν k).natAbs : ℤ) := by
      dsimp [M]; push_cast; rfl
    rw [← Int.natCast_natAbs]; omega
  have hbd (i j : Fin n) : |toAdd ν i - toAdd ν j| ≤ (M : ℤ) - 1 :=
    (abs_sub (toAdd ν i) _).trans (by linarith [hle i, hle j])
  have hm₀ : ∀ i l j : Fin n, i < l → l < j → m₀ i l ≤ m₀ i j :=
    fun _ _ _ _ h ↦ Nat.mul_le_mul_right M (Nat.sub_le_sub_right (Fin.lt_def.mp h).le _)
  have hm₁ : ∀ i l j : Fin n, i < l → l < j → m₁ i l ≤ m₁ i j := fun i l j hil hlj ↦ by
    have hbd_il := abs_le.mp (hbd i l)
    have hbd_lj := abs_le.mp (hbd l j)
    have hil' := Fin.lt_def.mp hil
    have hlj' := Fin.lt_def.mp hlj
    have hm_step : m₀ i l + M ≤ m₀ i j := by
      dsimp [m₀]; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M (by omega)
    dsimp only [m₁]; exact Int.toNat_le_toNat (by omega)
  have hv {i j : Fin n} (hij : i < j) :
      ((m₁ i j : ℕ) : ℤ) = (m₀ i j : ℤ) + toAdd ν i - toAdd ν j := by
    have hM_le := Nat.le_mul_of_pos_left M (Nat.sub_pos_of_lt (Fin.lt_def.mp hij))
    have hbd_ij := abs_le.mp (hbd i j)
    have hm₀_ge : (M : ℤ) ≤ (m₀ i j : ℤ) := by exact_mod_cast hM_le
    dsimp only [m₁]; exact Int.toNat_of_nonneg (by omega)
  have hpre : unipotentConjDiag (F := F) d ⁻¹' rowMonotoneUnipotentSet π m₀ =
      rowMonotoneUnipotentSet π m₁ := by
    ext u; simp only [Set.mem_preimage, mem_rowMonotoneUnipotentSet_iff]
    have hx {i j : Fin n} (hij : i < j) : (π : F) ^ m₀ i j *
        ((unipotentConjDiag d u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
        (π : F) ^ m₁ i j * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by
      rw [coe_unipotentConjDiag_apply]; dsimp [d]
      rw [← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
        ← zpow_natCast, ← zpow_natCast, hv hij, sub_eq_add_neg, zpow_add₀ π.ne_zero,
        zpow_add₀ π.ne_zero]; ring
    exact ⟨fun hu i j hij ↦ hx hij ▸ hu i j hij, fun hu i j hij ↦ (hx hij).symm ▸ hu i j hij⟩
  set α := (unipotentHaarMeasure F n).map (unipotentConjDiag d)
    (integralUpperUnitriangularSubgroup F n : Set _)
  set S₀ := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m₀ i j
  set S₁ := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), m₁ i j
  have hveq : α * (Nat.card 𝓀[F] : ℝ≥0∞) ^ S₀ = (Nat.card 𝓀[F] : ℝ≥0∞) ^ S₁ := by
    rw [← unipotentHaarMeasure_rowMonotoneUnipotentSet hπ m₀ hm₀, ← smul_eq_mul, ← smul_apply,
      ← hm, Measure.map_apply (continuous_unipotentConjDiag d).measurable
        (isOpen_rowMonotoneUnipotentSet π m₀).measurableSet, hpre,
      unipotentHaarMeasure_rowMonotoneUnipotentSet hπ m₁ hm₁]
  have hq : (0 : ℝ) < Nat.card 𝓀[F] := Nat.cast_pos.mpr Nat.card_pos
  have hα : α ≠ ⊤ := fun ht ↦ by
    rw [ht, ENNReal.top_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))] at hveq
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _) hveq.symm
  have hSi : (S₁ : ℤ) = (S₀ : ℤ) + twoRhoPairing ν := by
    rw [twoRhoPairing_eq_sum_lt]; dsimp [S₁, S₀]; push_cast
    simp only [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      (hv (Finset.mem_filter.mp hj).2).trans (add_sub_assoc _ _ _), Finset.sum_add_distrib]
  have ht := congrArg ENNReal.toReal hveq
  have hpow_eq (k : ℕ) : (Nat.card 𝓀[F] : ℝ) ^ k = (Nat.card 𝓀[F] : ℝ) ^ (k : ℤ) :=
    (zpow_natCast _ k).symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    hpow_eq S₁, hpow_eq S₀, hSi, zpow_add₀ hq.ne',
    mul_comm ((Nat.card 𝓀[F] : ℝ) ^ (S₀ : ℤ))] at ht
  rw [hm, ← ENNReal.ofReal_toReal hα,
    mul_right_cancel₀ (zpow_ne_zero (S₀ : ℤ) hq.ne') ht]

/-- Pushforward of `unipotentHaarMeasure F n` under `unipotentConjDiag t`. -/
theorem unipotentHaarMeasure_map_conj_diag {n : ℕ} (t : Fin n → Fˣ) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    (unipotentHaarMeasure F n).map (unipotentConjDiag t) = ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^
      twoRhoPairing (coweightHom F n (TauCeti.UpperTriangularGroup.diagonalHom t))) •
      unipotentHaarMeasure F n := by
  dsimp only; obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let ν := coweightHom F n (UpperTriangularGroup.diagonalHom t)
  let d := powπ π ν; let u₀ : Fin n → Fˣ := fun i ↦ (d i)⁻¹ * t i
  have hu₀ (i : Fin n) : (u₀ i : F) ∈ 𝒪[F] ∧ (↑(u₀ i)⁻¹ : F) ∈ 𝒪[F] := by
    have hv : normalizedValuation F (u₀ i) = 1 := toAdd.injective <| by
      dsimp only [u₀]
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
      have hd : toAdd (normalizedValuation F (d i)) = toAdd ν i := by
        have hc := congrFun (congrArg toAdd (coweightHom_powπ hπ ν)) i
        rwa [coweightHom_apply, UpperTriangularGroup.diag_diagonalHom] at hc
      rw [hd]; dsimp only [ν]
      rw [coweightHom_apply, UpperTriangularGroup.diag_diagonalHom, neg_add_cancel, toAdd_one]
    simp only [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv, hv,
      _root_.toAdd_one, neg_zero, le_rfl, and_self]
  have hcomp : (unipotentConjDiag (F := F) t : upperUnitriangularGroup (Fin n) F → _) =
      unipotentConjDiag d ∘ unipotentConjDiag u₀ := funext fun u ↦ Subtype.ext <| by
    simp only [Function.comp_apply, unipotentConjDiag_apply]
    rw [show t = d * u₀ from funext fun i ↦ by dsimp [u₀]; rw [mul_inv_cancel_left],
      map_mul (diagGL (k := F) (ι := Fin n)), _root_.mul_inv_rev]; simp only [mul_assoc]
  have hcl (a : Fin n → Fˣ) (ha : ∀ i, (a i : F) ∈ 𝒪[F] ∧ (↑(a i)⁻¹ : F) ∈ 𝒪[F])
      {v : upperUnitriangularGroup (Fin n) F} (hv : v ∈ integralUpperUnitriangularSubgroup F n) :
      unipotentConjDiag a v ∈ integralUpperUnitriangularSubgroup F n :=
    (mem_integralUpperUnitriangularSubgroup_iff_entries _).mpr fun i j hij ↦ by
      rw [coe_unipotentConjDiag_apply]; exact mul_mem (mul_mem (ha i).1
        ((mem_integralUpperUnitriangularSubgroup_iff_entries _).mp hv i j hij)) (ha j).2
  have hpreN₀ : unipotentConjDiag (F := F) u₀ ⁻¹'
        (integralUpperUnitriangularSubgroup F n : Set _) =
      (integralUpperUnitriangularSubgroup F n : Set _) :=
    Set.ext fun v ↦ ⟨fun hv ↦ by
      have hb : (unipotentConjDiag (F := F) u₀).symm (unipotentConjDiag u₀ v) ∈
          integralUpperUnitriangularSubgroup F n := by
        rw [unipotentConjDiag_symm]
        exact hcl u₀⁻¹ (fun i ↦ ⟨(hu₀ i).2, by rw [Pi.inv_apply, inv_inv]; exact (hu₀ i).1⟩) hv
      rwa [MulEquiv.symm_apply_apply] at hb, fun hv ↦ hcl u₀ hu₀ hv⟩
  have hm₀ : (unipotentHaarMeasure F n).map (unipotentConjDiag u₀) =
      unipotentHaarMeasure F n := by
    have hsm := map_unipotentConjDiag_eq_smul (F := F) u₀; dsimp only at hsm
    rw [hsm, Measure.map_apply (continuous_unipotentConjDiag u₀).measurable
        (isOpen_integralUpperUnitriangularSubgroup (F := F) n).measurableSet,
      hpreN₀, unipotentHaarMeasure_integral, one_smul]
  have hcart := unipotentHaarMeasure_map_conj_cartan hπ ν; dsimp only at hcart
  rw [hcomp, ← Measure.map_map (continuous_unipotentConjDiag d).measurable
    (continuous_unipotentConjDiag u₀).measurable, hm₀, hcart]

/-- Preimage Haar measure under `unipotentConjDiag (π^ν)` on a measurable set `A ⊆ N_n(F)`. -/
theorem unipotentHaarMeasure_conj_diag_preimage {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    {A : Set (upperUnitriangularGroup (Fin n) F)} (hA : @MeasurableSet _ (borel _) A) :
    unipotentHaarMeasure F n (unipotentConjDiag (fun i ↦ π ^ Multiplicative.toAdd ν i) ⁻¹' A) =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ twoRhoPairing ν) * unipotentHaarMeasure F n A := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  have hc := unipotentHaarMeasure_map_conj_cartan hπ ν; dsimp only at hc
  rw [← Measure.map_apply (continuous_unipotentConjDiag _).measurable hA, hc, smul_apply,
    smul_eq_mul]

/-- Preimage Haar measure of `N_n(𝒪[F])` under conjugation by `π^ν`: `q^{⟨2ρ, ν⟩}`. -/
theorem unipotentHaarMeasure_conj_diag {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    unipotentHaarMeasure F n (unipotentConjDiag (fun i ↦ π ^ Multiplicative.toAdd ν i) ⁻¹'
      (integralUpperUnitriangularSubgroup F n : Set _)) =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ twoRhoPairing ν) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  rw [unipotentHaarMeasure_conj_diag_preimage hπ ν
      (isOpen_integralUpperUnitriangularSubgroup (F := F) n).measurableSet,
    unipotentHaarMeasure_integral, mul_one]

/-- Direct-image Haar measure under `unipotentConjDiag (π^ν)` on measurable `A ⊆ N_n(F)`. -/
theorem unipotentHaarMeasure_conj_diag_image {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    {A : Set (upperUnitriangularGroup (Fin n) F)} (hA : @MeasurableSet _ (borel _) A) :
    unipotentHaarMeasure F n ((unipotentConjDiag (fun i ↦ π ^ Multiplicative.toAdd ν i)) '' A) =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^ (-twoRhoPairing ν)) * unipotentHaarMeasure F n A := by
  have hs : (unipotentConjDiag (powπ π ν)).symm = unipotentConjDiag (powπ π ν⁻¹) := by
    rw [unipotentConjDiag_symm]; congr 1; ext i
    dsimp only [powπ]; rw [Pi.inv_apply, toAdd_inv, Pi.neg_apply, _root_.zpow_neg]
  have himg : unipotentConjDiag (powπ π ν) '' A = unipotentConjDiag (powπ π ν⁻¹) ⁻¹' A := by
    ext u; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [← hs, MulEquiv.symm_apply_apply],
      fun hu ↦ ⟨_, hu, by rw [← hs, MulEquiv.apply_symm_apply]⟩⟩
  rw [himg, unipotentHaarMeasure_conj_diag_preimage hπ ν⁻¹ hA, twoRhoPairing_inv]

/-- Bochner integral change-of-variables under `unipotentConjDiag t`. -/
theorem integral_unipotentHaarMeasure_conj_diag_general {n : ℕ} (t : Fin n → Fˣ)
    (φ : upperUnitriangularGroup (Fin n) F → ℂ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
        (fun u ↦ φ (unipotentConjDiag t u)) =
      (borelModularCharWeight F n (coweightHom F n
        (TauCeti.UpperTriangularGroup.diagonalHom t))⁻¹ : ℂ) *
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n) φ := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let e : upperUnitriangularGroup (Fin n) F ≃ᵐ upperUnitriangularGroup (Fin n) F :=
    (unipotentConjDiagHomeomorph t).toMeasurableEquiv
  have hmap := unipotentHaarMeasure_map_conj_diag t; dsimp only at hmap
  rw [show ∫ u, φ (unipotentConjDiag t u) ∂unipotentHaarMeasure F n =
        ∫ v, φ v ∂((unipotentHaarMeasure F n).map e) from (integral_map_equiv e φ).symm,
    show (unipotentHaarMeasure F n).map e =
        (unipotentHaarMeasure F n).map (unipotentConjDiag t) from rfl,
    hmap, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg _) _), borelModularCharWeight_apply,
    twoRhoPairing_inv, neg_neg, Complex.ofReal_zpow, Complex.ofReal_natCast]

/-- Bochner integral change-of-variables under conjugation by `π^ν`. -/
theorem integral_unipotentHaarMeasure_conj_diag {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (φ : upperUnitriangularGroup (Fin n) F → ℂ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
        (fun u ↦ φ (unipotentConjDiag (fun i ↦ π ^ Multiplicative.toAdd ν i) u)) =
      (borelModularCharWeight F n ν⁻¹ : ℂ) *
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n) φ := by
  rw [integral_unipotentHaarMeasure_conj_diag_general, coweightHom_powπ hπ ν]

/-- Inverse-sign form of `integral_unipotentHaarMeasure_conj_diag`. -/
theorem integral_unipotentHaarMeasure_conj_diag_inv {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (φ : upperUnitriangularGroup (Fin n) F → ℂ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
        (fun u ↦ φ (unipotentConjDiag (fun i ↦ (π ^ Multiplicative.toAdd ν i)⁻¹) u)) =
      (borelModularCharWeight F n ν : ℂ) *
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n) φ := by
  rw [show (fun i : Fin n ↦ (π ^ toAdd ν i)⁻¹) = powπ π ν⁻¹ from funext fun _ ↦ by
    dsimp only [powπ]; rw [toAdd_inv, Pi.neg_apply, _root_.zpow_neg],
    integral_unipotentHaarMeasure_conj_diag hπ ν⁻¹ φ, inv_inv]
end UnipotentConjMeasure

/-! ### 2. Iwasawa Haar Integration Formula on `GL_n(F)` -/
section IwasawaIntegration
variable {F : Type*} [Field F] [ValuativeRel F]
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma iWt_cd {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (ν : Multiplicative (Fin n → ℤ)) (u : upperUnitriangularGroup (Fin n) F) :
    iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨cd π ν u, Submonoid.mem_top _⟩) = ν := by
  let d_tri := UpperTriangularGroup.diagonalHom (powπ π ν)
  let ut : upperTriangularGroup (Fin n) F :=
    ⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
  refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (d_tri * ut).2
    (integralSubgroup (Fin n) 𝒪[F]).one_mem
    (by rw [mul_one, Subgroup.coe_mul, coe_diagonalHom_coweight])).trans ?_
  rw [map_mul, coweightHom_powπ hπ ν, show coweightHom F n ut = 1 from toAdd.injective (by
    ext i
    have hdiag : ((ut : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = 1 :=
      UpperUnitriangularGroup.apply_diag u i
    simp [coweightHom_apply, hdiag]), mul_one]

/-- Canonical bijection between `N_n(F)/N_n(𝒪[F])` and the `ν`-weight fiber of `GL_n(F)/K₀`. -/
noncomputable def iwasawaLeftCosetFiberEquiv {n : ℕ} (π : Fˣ)
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n ≃
      {q : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F]) //
        iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) q = ν} :=
  have hinv (u₁ u₂ : upperUnitriangularGroup (Fin n) F) :
      (cd π ν u₁)⁻¹ * cd π ν u₂ =
        ((u₁⁻¹ * u₂ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    dsimp only [cd]
    rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (cartanDiag π ν)⁻¹, inv_mul_cancel, one_mul,
      Subgroup.coe_mul, Subgroup.coe_inv]
  Equiv.ofBijective
    (Quotient.lift (s := QuotientGroup.leftRel (integralUpperUnitriangularSubgroup F n))
      (fun u : upperUnitriangularGroup (Fin n) F ↦
        (⟨HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨cd π ν u, Submonoid.mem_top _⟩,
          iWt_cd hπ ν u⟩ :
          {q : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F]) //
            iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) q = ν}))
      fun u₁ u₂ hu ↦ Subtype.ext <| by
        change QuotientGroup.leftRel (integralUpperUnitriangularSubgroup F n) u₁ u₂ at hu
        rw [QuotientGroup.leftRel_apply, mem_integralUpperUnitriangularSubgroup_iff] at hu
        rw [HeckeCoset.mk_bot_eq_mk_bot, hinv]; exact hu)
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun u₁ u₂ h ↦ by
      have hm : HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
            ⟨cd π ν u₁, Submonoid.mem_top _⟩ =
          HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
            ⟨cd π ν u₂, Submonoid.mem_top _⟩ := congrArg Subtype.val h
      rw [HeckeCoset.mk_bot_eq_mk_bot, hinv] at hm
      exact QuotientGroup.eq.mpr ((mem_integralUpperUnitriangularSubgroup_iff _).mpr hm)) hq,
     fun ⟨z, hz⟩ ↦ by
      obtain ⟨u, hu⟩ :=
        (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep
          hπ z _).mp rfl
      rw [hz] at hu; exact ⟨QuotientGroup.mk u, Subtype.ext hu.symm⟩⟩

/-- Evaluation of `iwasawaLeftCosetFiberEquiv` on `QuotientGroup.mk u`. -/
@[simp] theorem iwasawaLeftCosetFiberEquiv_apply {n : ℕ} (π : Fˣ)
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (u : upperUnitriangularGroup (Fin n) F) :
    ((iwasawaLeftCosetFiberEquiv π hπ ν (QuotientGroup.mk u) :
        HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F]))) =
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π ν * (u : GL (Fin n) F), Submonoid.mem_top _⟩ := by
  dsimp only [iwasawaLeftCosetFiberEquiv]
  rfl

/-- Integration of a right-`N_n(𝒪[F])`-invariant function supported on `S ⊆ N / N₀`. -/
theorem integral_unipotentHaarMeasure_of_rightInvariant (n : ℕ)
    (ψ : upperUnitriangularGroup (Fin n) F → ℂ)
    (hψ_inv : ∀ u : upperUnitriangularGroup (Fin n) F,
      ∀ k ∈ integralUpperUnitriangularSubgroup F n, ψ (u * k) = ψ u)
    (S : Finset (upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n))
    (hψ_supp : ∀ u : upperUnitriangularGroup (Fin n) F, ψ u ≠ 0 → QuotientGroup.mk u ∈ S) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n) ψ = ∑ c ∈ S, ψ c.out := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have := isHaarMeasure_unipotentHaarMeasure F n
  let C (c : upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n) :
      Set (upperUnitriangularGroup (Fin n) F) :=
    c.out • (integralUpperUnitriangularSubgroup F n : Set _)
  have hop (c) : IsOpen (C c) := (Homeomorph.mulLeft c.out).isOpenMap _
    (isOpen_integralUpperUnitriangularSubgroup (F := F) n)
  have hcp (c) : IsCompact (C c) :=
    (Homeomorph.mulLeft c.out).isCompact_image.mpr (isCompact_integralUpperUnitriangularSubgroup n)
  have hsum : ψ = fun u ↦ ∑ c ∈ S, (C c).indicator (fun _ ↦ ψ c.out) u := funext fun u ↦ by
    by_cases hq : QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u ∈ S
    · rw [Finset.sum_eq_single (QuotientGroup.mk u) (fun c _ hne ↦ Set.indicator_of_notMem
          (fun hu ↦ hne ((mem_leftCoset_N_iff c u).mp hu).symm) _)
          (fun h ↦ absurd hq h),
        Set.indicator_of_mem ((mem_leftCoset_N_iff _ u).mpr rfl)]
      obtain ⟨k, hk, huk⟩ :=
        Set.mem_smul_set.mp ((mem_leftCoset_N_iff (QuotientGroup.mk u) u).mpr rfl)
      conv_lhs => rw [← huk, smul_eq_mul, hψ_inv _ k hk]
    · rw [by_contra fun hne ↦ hq (hψ_supp u hne), Eq.comm]
      exact Finset.sum_eq_zero fun c hc ↦ Set.indicator_of_notMem
        (fun hu ↦ hq (by rw [(mem_leftCoset_N_iff c u).mp hu]; exact hc)) _
  have hint : ∀ c ∈ S,
      Integrable (fun u ↦ (C c).indicator (fun _ ↦ ψ c.out) u) (unipotentHaarMeasure F n) :=
    fun c _ ↦ Continuous.integrable_of_hasCompactSupport
      (continuous_indicator_const_of_isClopen ⟨(hcp c).isClosed, hop c⟩ (ψ c.out))
      (HasCompactSupport.of_support_subset_isCompact (hcp c) fun _ hx ↦
        by_contra fun hnx ↦ hx (Set.indicator_of_notMem hnx _))
  rw [show ∫ u, ψ u ∂unipotentHaarMeasure F n =
        ∑ c ∈ S, ∫ u, (C c).indicator (fun _ ↦ ψ c.out) u ∂unipotentHaarMeasure F n from
      by conv_lhs => rw [hsum, integral_finsetSum S hint]]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_indicator_const (ψ c.out) (hop c).measurableSet, Measure.real,
    unipotentHaarMeasure_leftCoset, ENNReal.toReal_one, Complex.real_smul, Complex.ofReal_one,
    one_mul]

private lemma exists_leftCoset_finset_of_hasCompactSupport {n : ℕ} {φ : GL (Fin n) F → ℂ}
    (hφ : HasCompactSupport φ) :
    ∃ S : Finset (HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])),
      ∀ g : GL (Fin n) F, φ g ≠ 0 →
        HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ ∈ S := by
  classical
  obtain ⟨t₀, _, ht₀, hcov⟩ := hφ.isCompact.elim_finite_subcover_image
    (fun g _ ↦ isOpen_leftCoset_integralSubgroup F n g)
    (fun g hg ↦ Set.mem_biUnion hg ⟨1, (integralSubgroup (Fin n) 𝒪[F]).one_mem, by simp⟩)
  refine ⟨ht₀.toFinset.image fun g ↦
    HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩, fun g hg ↦ ?_⟩
  obtain ⟨g₀, hg₀, k, hk, hgk⟩ := Set.mem_iUnion₂.mp (hcov (subset_tsupport _ hg))
  rw [show HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ =
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g₀, Submonoid.mem_top g₀⟩ by
    rw [HeckeCoset.mk_bot_eq_mk_bot]
    exact (show g⁻¹ * g₀ = k⁻¹ by
      dsimp only at hgk; rw [← hgk, smul_eq_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel,
        mul_one]) ▸ (integralSubgroup (Fin n) 𝒪[F]).inv_mem hk]
  exact Finset.mem_image_of_mem _ (ht₀.mem_toFinset.mpr hg₀)

private lemma exists_coweight_support {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {φ : GL (Fin n) F → ℂ} (hφ : HasCompactSupport φ) :
    ∃ S_ν : Finset (Multiplicative (Fin n → ℤ)),
      ∀ ν ∉ S_ν, ∀ u : upperUnitriangularGroup (Fin n) F, φ (cd π ν u) = 0 := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_leftCoset_finset_of_hasCompactSupport hφ
  refine ⟨S₀.image (iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)),
    fun ν hν u ↦ by_contra fun hne ↦ ?_⟩
  exact hν (iWt_cd hπ ν u ▸ Finset.mem_image_of_mem _ (hS₀ _ hne))

private lemma integral_unipotent_of_fiber_finset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (φ : GL (Fin n) F → ℂ)
    (hφ_inv : ∀ g : GL (Fin n) F, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], φ (g * k) = φ g)
    (S_fib : Finset (HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])))
    (hwt : ∀ z ∈ S_fib, iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν)
    (hsupp : ∀ u : upperUnitriangularGroup (Fin n) F, φ (cd π ν u) ≠ 0 →
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨cd π ν u, Submonoid.mem_top _⟩ ∈ S_fib) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n) (fun u ↦ φ (cd π ν u)) =
      ∑ z ∈ S_fib, φ z.rep := by
  classical
  let e := iwasawaLeftCosetFiberEquiv π hπ ν
  let mapF : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F]) →
      upperUnitriangularGroup (Fin n) F ⧸ integralUpperUnitriangularSubgroup F n :=
    fun z ↦ if h : iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν
      then e.symm ⟨z, h⟩ else QuotientGroup.mk 1
  have hm (z) (hz : iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν) :
      mapF z = e.symm ⟨z, hz⟩ := by dsimp only [mapF]; split_ifs; rfl
  let S_N := S_fib.image mapF
  have hψ_inv : ∀ u : upperUnitriangularGroup (Fin n) F,
      ∀ k ∈ integralUpperUnitriangularSubgroup F n, φ (cd π ν (u * k)) = φ (cd π ν u) :=
    fun u k hk ↦ by
      dsimp only [cd]; rw [Subgroup.coe_mul, ← mul_assoc]
      exact hφ_inv _ (k : GL (Fin n) F) ((mem_integralUpperUnitriangularSubgroup_iff k).mp hk)
  have hψ_supp : ∀ u : upperUnitriangularGroup (Fin n) F, φ (cd π ν u) ≠ 0 →
      QuotientGroup.mk u ∈ S_N := fun u hu ↦ by
    have hq : QuotientGroup.mk (s := integralUpperUnitriangularSubgroup F n) u =
        mapF (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨cd π ν u, Submonoid.mem_top _⟩) := by
      rw [hm _ (iWt_cd hπ ν u)]; exact (e.symm_apply_eq.mpr (Subtype.ext rfl)).symm
    rw [hq]; exact Finset.mem_image_of_mem mapF (hsupp u hu)
  rw [integral_unipotentHaarMeasure_of_rightInvariant (F := F) n _ hψ_inv S_N hψ_supp,
    Finset.sum_image (fun z₁ hz₁ z₂ hz₂ h ↦ by
      rw [hm z₁ (hwt z₁ hz₁), hm z₂ (hwt z₂ hz₂)] at h
      exact congrArg Subtype.val (e.symm.injective h))]
  refine Finset.sum_congr rfl fun z hz ↦ ?_; rw [hm z (hwt z hz)]; set q := e.symm ⟨z, hwt z hz⟩
  have h1 := iwasawaLeftCosetFiberEquiv_apply π hπ ν q.out; rw [QuotientGroup.out_eq'] at h1
  have hk : (cd π ν q.out)⁻¹ * (z.rep : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] :=
    HeckeCoset.mk_bot_eq_mk_bot.mp
      ((h1.symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨z, hwt z hz⟩))).trans
        (HeckeCoset.mk_rep z).symm)
  rw [← mul_inv_cancel_left (cd π ν q.out) (z.rep : GL (Fin n) F), hφ_inv _ _ hk]

/-- **Iwasawa Haar integration formula (finset form)**. -/
theorem integral_glHaarMeasure_iwasawa_finset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (φ : GL (Fin n) F → ℂ)
    (hφ_inv : ∀ g : GL (Fin n) F, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], φ (g * k) = φ g)
    (hφ_supp : HasCompactSupport φ) (S_ν : Finset (Multiplicative (Fin n → ℤ)))
    (hφ_ν : ∀ ν ∉ S_ν, ∀ u : upperUnitriangularGroup (Fin n) F,
      φ (cartanDiag π ν * (u : GL (Fin n) F)) = 0) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) φ =
      ∑ ν ∈ S_ν, @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
        (fun u ↦ φ (cartanDiag π ν * (u : GL (Fin n) F))) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_leftCoset_finset_of_hasCompactSupport hφ_supp
  let S := S₀.filter fun z ↦ φ z.rep ≠ 0
  have hSs : ∀ g : GL (Fin n) F, φ g ≠ 0 →
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ ∈ S :=
    fun g hg ↦ Finset.mem_filter.mpr ⟨hS₀ g hg, by
      rwa [← mul_inv_cancel_left
          ((HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩).rep :
            GL (Fin n) F) g,
        hφ_inv _ _ (HeckeCoset.inv_rep_mul_mem ⟨g, Submonoid.mem_top g⟩)] at hg⟩
  have hSw : ∀ z ∈ S,
      iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z ∈ S_ν := by
    intro z hz
    obtain ⟨u, hu⟩ :=
      (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep hπ z _).mp
        rfl
    set ν := iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z; by_contra hnot
    have hk : (z.rep : GL (Fin n) F)⁻¹ * cd π ν u ∈ integralSubgroup (Fin n) 𝒪[F] :=
      HeckeCoset.mk_bot_eq_mk_bot.mp ((HeckeCoset.mk_rep z).trans hu)
    exact (by
      rw [← mul_inv_cancel_left (z.rep : GL (Fin n) F) (cd π ν u), hφ_inv _ _ hk]
      exact (Finset.mem_filter.mp hz).2 : φ (cd π ν u) ≠ 0) (hφ_ν ν hnot u)
  rw [integral_glHaarMeasure_of_rightInvariant F n φ hφ_inv S hSs,
    ← Finset.sum_fiberwise_of_maps_to hSw (fun z ↦ φ z.rep)]
  refine Finset.sum_congr rfl fun ν _ ↦ (integral_unipotent_of_fiber_finset hπ ν φ hφ_inv
    (S.filter fun z ↦ iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν)
    (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
    fun u hu ↦ Finset.mem_filter.mpr ⟨hSs _ hu, iWt_cd hπ ν u⟩).symm

/-- **Iwasawa Haar integration formula (`tsum` form)**. -/
theorem integral_glHaarMeasure_iwasawa {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (φ : GL (Fin n) F → ℂ)
    (hφ_inv : ∀ g : GL (Fin n) F, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], φ (g * k) = φ g)
    (hφ_supp : HasCompactSupport φ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) φ =
      ∑' ν : Multiplicative (Fin n → ℤ),
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
          (fun u ↦ φ (cartanDiag π ν * (u : GL (Fin n) F))) := by
  classical
  obtain ⟨S_ν, hφ_ν⟩ := exists_coweight_support hπ hφ_supp
  rw [integral_glHaarMeasure_iwasawa_finset hπ φ hφ_inv hφ_supp S_ν hφ_ν, tsum_eq_sum]
  intro ν hν; simp only [hφ_ν ν hν, integral_zero]
end IwasawaIntegration

/-! ### 3. Haar-Integral Satake Transform and Direct Multiplicativity -/
section HaarSatake
variable {F : Type*} [Field F] [ValuativeRel F]
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma integrable_comp_cartanDiag_mul {n : ℕ} (π : Fˣ)
    (ν : Multiplicative (Fin n → ℤ)) (f : SphericalHeckeConv F n) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    Integrable (fun u : upperUnitriangularGroup (Fin n) F ↦ f (cd π ν u))
      (unipotentHaarMeasure F n) := by
  dsimp only
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have _ := isHaarMeasure_unipotentHaarMeasure F n
  have hemb : Topology.IsClosedEmbedding (cd (F := F) π ν) :=
    (Homeomorph.mulLeft (cartanDiag π ν)).isClosedEmbedding.comp
      (isClosed_upperUnitriangularGroup (F := F) n).isClosedEmbedding_subtypeVal
  exact (f.continuous.comp hemb.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (hemb.isProperMap.isCompact_preimage f.hasCompactSupport.isCompact)
      fun _ hx ↦ subset_tsupport _ hx)

/-- The Haar-integral Satake transform `SphericalHeckeConv F n →ₗ[ℂ] ℂ[Multiplicative _]`. -/
noncomputable def haarSatakeTransform {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    SphericalHeckeConv F n →ₗ[ℂ] MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) where
  toFun f := MonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (exists_coweight_support hπ f.hasCompactSupport).choose
      (fun ν ↦ (modularHalfChar F n ν : ℂ) *
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
          (fun u ↦ f (cd π ν u)))
      (fun ν hne ↦ by_contra fun hnot ↦ hne (by
        simp only [(exists_coweight_support hπ f.hasCompactSupport).choose_spec ν hnot,
          integral_zero, mul_zero]))
  map_add' f₁ f₂ := by
    ext ν; simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.onFinset_apply,
      SphericalHeckeConv.add_apply]
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    have hi₁ := integrable_comp_cartanDiag_mul π ν f₁
    have hi₂ := integrable_comp_cartanDiag_mul π ν f₂
    rw [integral_add hi₁ hi₂, mul_add]
  map_smul' c f := by
    ext ν; simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply,
      Finsupp.onFinset_apply, SphericalHeckeConv.smul_apply]
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    rw [integral_const_mul]; ring

/-- Coefficient formula for `haarSatakeTransform`. -/
@[simp] theorem haarSatakeTransform_apply_coeff {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n)
    (ν : Multiplicative (Fin n → ℤ)) :
    (haarSatakeTransform hπ f).coeff ν = (modularHalfChar F n ν : ℂ) *
      @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
        (fun u ↦ f (cartanDiag π ν * (u : GL (Fin n) F))) := by
  dsimp only [haarSatakeTransform, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.onFinset_apply

/-- Compatibility of `haarSatakeTransform` with `HeckeCosetModule.satakeTransform` on `1_D`. -/
theorem haarSatakeTransform_doubleCosetIndicator {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    haarSatakeTransform hπ (doubleCosetIndicator F n D) =
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ D 1) := by
  classical
  let f := doubleCosetIndicator F n D
  let DC := DoubleCoset.doubleCoset (D.rep : GL (Fin n) F)
    (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F])
  ext ν
  rw [haarSatakeTransform_apply_coeff, ← HeckeCoset.mk_rep D, satakeTransform_single_coeff_eq]
  let S_z := (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) D.rep 1).filter fun z ↦
    iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν
  rw [show doubleCosetIndicator F n
        (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) D.rep) =
        f from by dsimp only [f]; rw [HeckeCoset.mk_rep D],
    integral_unipotent_of_fiber_finset hπ ν f (fun g k hk ↦ f.right_invariant hk g) S_z
      (fun _ hz ↦ (Finset.mem_filter.mp hz).2) fun u hu ↦ by
      dsimp only [f] at hu; rw [SphericalHeckeConv.doubleCosetIndicator_apply] at hu
      have hm : cd π ν u ∈ DC := by_contra fun hnot ↦ hu (Set.indicator_of_notMem hnot _)
      refine Finset.mem_filter.mpr ⟨?_, iWt_cd hπ ν u⟩
      rwa [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]]
  rw [Finset.sum_congr rfl fun z hz ↦ show f z.rep = 1 by
    have hm : (z.rep : GL (Fin n) F) ∈ DC := by
      have ho := (Finset.mem_filter.mp hz).1
      rwa [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
        one_mul] at ho
    dsimp only [f]; rw [SphericalHeckeConv.doubleCosetIndicator_apply]
    exact Set.indicator_of_mem hm _]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]

/-- Agreement of `haarSatakeTransform` with `HeckeCosetModule.satakeTransform` across
`sphericalHeckeConvAlgEquiv`. -/
theorem haarSatakeTransform_eq_satakeTransform {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n) :
    haarSatakeTransform hπ f = HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
      ((sphericalHeckeConvAlgEquiv F n).symm f) := by
  let t := (sphericalHeckeConvAlgEquiv F n).symm f
  rw [show f = sphericalHeckeConvAlgEquiv F n t by simp [t], AlgEquiv.symm_apply_apply]
  induction t using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
  | hsingle D c =>
    rw [← HeckeCosetModule.smul_single_one, map_smul, sphericalHeckeConvAlgEquiv_single, one_smul,
      map_smul, haarSatakeTransform_doubleCosetIndicator, ← map_smul,
      HeckeCosetModule.smul_single_one]

/-- `haarSatakeTransform` preserves `1`. -/
@[simp] theorem haarSatakeTransform_one {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    haarSatakeTransform hπ (1 : SphericalHeckeConv F n) = 1 := by
  classical
  ext ν; rw [haarSatakeTransform_apply_coeff]
  by_cases hν : ν = 1
  · subst hν; simp only [map_one, Units.val_one, one_mul, cartanDiag_one,
      MonoidAlgebra.coeff_one_one]
    have hf : (fun u : upperUnitriangularGroup (Fin n) F ↦
        (1 : SphericalHeckeConv F n) (u : GL (Fin n) F)) =
        (integralUpperUnitriangularSubgroup F n : Set _).indicator fun _ ↦ (1 : ℂ) :=
      funext fun u ↦ by
        rw [SphericalHeckeConv.one_apply]
        by_cases hu : u ∈ integralUpperUnitriangularSubgroup F n
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem ((mem_integralUpperUnitriangularSubgroup_iff u).mp hu)]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (mt (mem_integralUpperUnitriangularSubgroup_iff u).mpr hu)]
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
    have _ := isHaarMeasure_unipotentHaarMeasure F n
    rw [hf, integral_indicator_const (1 : ℂ)
        (isOpen_integralUpperUnitriangularSubgroup (F := F) n).measurableSet,
      Measure.real, unipotentHaarMeasure_integral, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, mul_one]
  · have hz : (fun u : upperUnitriangularGroup (Fin n) F ↦
        (1 : SphericalHeckeConv F n) (cd π ν u)) = 0 := funext fun u ↦ by
      rw [SphericalHeckeConv.one_apply]; refine Set.indicator_of_notMem (fun hm ↦ hν ?_) _
      have hw := iWt_cd hπ ν u
      have h1 : HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨cd π ν u, Submonoid.mem_top _⟩ =
          1 := by
        rw [HeckeCoset.one_bot_def, HeckeCoset.mk_bot_eq_mk_bot, mul_one]
        exact (integralSubgroup (Fin n) 𝒪[F]).inv_mem hm
      rw [h1] at hw
      rw [← hw, HeckeCosetModule.iwasawaWeight_one (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n)]
    rw [hz]; simp [MonoidAlgebra.one_def, Ne.symm hν]

private lemma haarSatake_mul_kernel_props {n : ℕ} (π : Fˣ) (f₁ f₂ : SphericalHeckeConv F n)
    (ν μ : Multiplicative (Fin n → ℤ)) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
    let Φ : upperUnitriangularGroup (Fin n) F → upperUnitriangularGroup (Fin n) F → ℂ :=
      fun u v ↦ f₁ (cd π μ v) * f₂ ((cd π μ v)⁻¹ * cd π ν u)
    Continuous Φ.uncurry ∧ HasCompactSupport Φ.uncurry ∧
      Integrable (fun u ↦ ∫ v, Φ u v ∂unipotentHaarMeasure F n) (unipotentHaarMeasure F n) := by
  dsimp only
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have _ := isHaarMeasure_unipotentHaarMeasure F n
  have hembN : Topology.IsClosedEmbedding
      (Subtype.val : upperUnitriangularGroup (Fin n) F → GL (Fin n) F) :=
    (isClosed_upperUnitriangularGroup (F := F) n).isClosedEmbedding_subtypeVal
  let Φ : upperUnitriangularGroup (Fin n) F → upperUnitriangularGroup (Fin n) F → ℂ :=
    fun u v ↦ f₁ (cd π μ v) * f₂ ((cd π μ v)⁻¹ * cd π ν u)
  have hcL : Continuous (cd (F := F) π μ) := continuous_const.mul hembN.continuous
  have hcont : Continuous Φ.uncurry := (f₁.continuous.comp (hcL.comp continuous_snd)).mul
    (f₂.continuous.comp ((hcL.comp continuous_snd).inv.mul
      (continuous_const.mul (hembN.continuous.comp continuous_fst))))
  have hKv : IsCompact (cd (F := F) π μ ⁻¹' tsupport f₁) :=
    ((Homeomorph.mulLeft (cartanDiag π μ)).isClosedEmbedding.comp
      hembN).isProperMap.isCompact_preimage f₁.hasCompactSupport.isCompact
  let KuG : Set (GL (Fin n) F) :=
    (fun p : upperUnitriangularGroup (Fin n) F × GL (Fin n) F ↦
      (cartanDiag π ν)⁻¹ * cd π μ p.1 * p.2) ''
      ((cd (F := F) π μ ⁻¹' tsupport f₁) ×ˢ tsupport f₂)
  have hKu : IsCompact (Subtype.val ⁻¹' KuG : Set (upperUnitriangularGroup (Fin n) F)) :=
    hembN.isProperMap.isCompact_preimage
      ((hKv.prod f₂.hasCompactSupport.isCompact).image
        ((continuous_const.mul (hcL.comp continuous_fst)).mul continuous_snd))
  have hsub : Function.support Φ.uncurry ⊆
      (Subtype.val ⁻¹' KuG) ×ˢ (cd (F := F) π μ ⁻¹' tsupport f₁) := fun ⟨u, v⟩ hne ↦ by
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq, mul_eq_zero, not_or, Φ]
      at hne
    exact ⟨⟨(v, (cd π μ v)⁻¹ * cd π ν u), ⟨subset_tsupport _ hne.1, subset_tsupport _ hne.2⟩, by
      dsimp only [cd]; group⟩, subset_tsupport _ hne.1⟩
  have hu_c : Continuous fun u : upperUnitriangularGroup (Fin n) F ↦
      ∫ v, Φ u v ∂unipotentHaarMeasure F n :=
    continuous_iff_continuousAt.mpr fun u₀ ↦
      (continuousAt_const (y := ∫ v, Φ u₀ v ∂unipotentHaarMeasure F n)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (((Homeomorph.mulLeft u₀).isOpenMap _
            (isOpen_integralUpperUnitriangularSubgroup (F := F) n)).mem_nhds
          ⟨1, (integralUpperUnitriangularSubgroup F n).one_mem, by simp⟩) fun u ⟨k, hk, huk⟩ ↦
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
            dsimp only [Φ, cd]
            rw [← huk, Homeomorph.coe_mulLeft, Subgroup.coe_mul]
            rw [show (cartanDiag π μ * (v : GL (Fin n) F))⁻¹ *
                  (cartanDiag π ν * ((u₀ : GL (Fin n) F) * (k : GL (Fin n) F))) =
                ((cartanDiag π μ * (v : GL (Fin n) F))⁻¹ *
                  (cartanDiag π ν * (u₀ : GL (Fin n) F))) * (k : GL (Fin n) F) by group]
            congr 1
            exact f₂.right_invariant ((mem_integralUpperUnitriangularSubgroup_iff k).mp hk) _))
  have hu_s : HasCompactSupport fun u : upperUnitriangularGroup (Fin n) F ↦
      ∫ v, Φ u v ∂unipotentHaarMeasure F n :=
    HasCompactSupport.of_support_subset_isCompact hKu fun u hu ↦ by_contra fun hnu ↦ hu <| by
      simp only [show ∀ v, Φ u v = 0 from fun v ↦ by_contra fun hv ↦
        hnu (hsub (show (u, v) ∈ Function.support Φ.uncurry from hv)).1, integral_zero]
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact (hKu.prod hKv) hsub,
    hu_c.integrable_of_hasCompactSupport hu_s⟩

private lemma haarSatake_mul_term {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (f₁ f₂ : SphericalHeckeConv F n) (ν μ : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n ν : ℂ) *
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
          (fun u : upperUnitriangularGroup (Fin n) F ↦
            @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
              (fun v : upperUnitriangularGroup (Fin n) F ↦
                f₁ (cd π μ v) * f₂ ((cd π μ v)⁻¹ * cd π ν u))) =
      (haarSatakeTransform hπ f₁).coeff μ * (haarSatakeTransform hπ f₂).coeff (μ⁻¹ * ν) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  have _ := isHaarMeasure_unipotentHaarMeasure F n
  have hΦ := haarSatake_mul_kernel_props (F := F) π f₁ f₂ ν μ; dsimp only at hΦ
  rw [integral_integral_swap_of_hasCompactSupport hΦ.1 hΦ.2.1]
  have hsw (v : upperUnitriangularGroup (Fin n) F) :
      (∫ u : upperUnitriangularGroup (Fin n) F,
        f₁ (cd π μ v) * f₂ ((cd π μ v)⁻¹ * cd π ν u) ∂unipotentHaarMeasure F n) =
        f₁ (cd π μ v) * ∫ u : upperUnitriangularGroup (Fin n) F,
          f₂ (cd π (μ⁻¹ * ν) u) ∂unipotentHaarMeasure F n := by
    rw [integral_const_mul]; congr 1
    let α := μ⁻¹ * ν
    let w₀ : upperUnitriangularGroup (Fin n) F := unipotentConjDiag (powπ π α⁻¹) v⁻¹
    have hα : cartanDiag π α = (cartanDiag π μ)⁻¹ * cartanDiag π ν := by
      dsimp only [α]; rw [cartanDiag_mul, cartanDiag_inv]
    have hw₀ : (w₀ : GL (Fin n) F) =
        (cartanDiag π α)⁻¹ * (v⁻¹ : GL (Fin n) F) * cartanDiag π α := by
      dsimp only [w₀]
      rw [unipotentConjDiag_apply, show diagGL (powπ π α⁻¹) = (cartanDiag π α)⁻¹ from by
        change diagGL (fun i ↦ π ^ toAdd α⁻¹ i) = (cartanDiag π α)⁻¹
        rw [cartanDiag_inv]; apply Units.ext; ext i j
        rw [TauCeti.diagGL_coe, coe_cartanDiag]; simp only [Units.val_zpow_eq_zpow_val],
        inv_inv]; rfl
    have harg (u : upperUnitriangularGroup (Fin n) F) :
        (cd π μ v)⁻¹ * cd π ν u = cd π α (w₀ * u) := by
      dsimp only [cd]; simp only [Subgroup.coe_mul, hw₀, _root_.mul_inv_rev,
        mul_assoc, mul_inv_cancel_left, hα]
    simp_rw [harg]
    exact integral_mul_left_eq_self
      (fun u : upperUnitriangularGroup (Fin n) F ↦ f₂ (cd π α u)) w₀
  simp_rw [hsw, integral_mul_const]; dsimp only [cd]
  rw [haarSatakeTransform_apply_coeff, haarSatakeTransform_apply_coeff,
    show (modularHalfChar F n ν : ℂ) =
        (modularHalfChar F n μ : ℂ) * (modularHalfChar F n (μ⁻¹ * ν) : ℂ) by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]]
  ring

/-- **Direct Haar-Fubini multiplicativity of `haarSatakeTransform`**. -/
theorem haarSatakeTransform_mul {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f₁ f₂ : SphericalHeckeConv F n) :
    haarSatakeTransform hπ (f₁ * f₂) = haarSatakeTransform hπ f₁ * haarSatakeTransform hπ f₂ := by
  classical
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin n) F) := borel _
  obtain ⟨S₁, hS₁⟩ := exists_coweight_support hπ f₁.hasCompactSupport
  ext ν; rw [haarSatakeTransform_apply_coeff, MonoidAlgebra.coeff_mul_apply_left]
  have hin (u : upperUnitriangularGroup (Fin n) F) :
      ∫ y, f₁ y * f₂ (y⁻¹ * cd π ν u) ∂glHaarMeasure F n =
        ∑ μ ∈ S₁, ∫ v : upperUnitriangularGroup (Fin n) F,
          f₁ (cd π μ v) * f₂ ((cd π μ v)⁻¹ * cd π ν u) ∂unipotentHaarMeasure F n :=
    integral_glHaarMeasure_iwasawa_finset hπ _ (fun g k hk ↦ by
      rw [f₁.right_invariant hk g, _root_.mul_inv_rev, mul_assoc,
        f₂.left_invariant ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk)])
      (HasCompactSupport.of_support_subset_isCompact f₁.hasCompactSupport.isCompact
        fun y hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
      S₁ (fun μ hμ v ↦ by change f₁ (cd π μ v) * _ = 0; rw [hS₁ μ hμ v, zero_mul])
  simp_rw [SphericalHeckeConv.mul_apply, hin]
  rw [integral_finsetSum S₁ (fun μ _ ↦ by
      have h := (haarSatake_mul_kernel_props (F := F) π f₁ f₂ ν μ).2.2; dsimp only at h; exact h),
    Finset.mul_sum, Finset.sum_congr rfl fun μ _ ↦ haarSatake_mul_term hπ f₁ f₂ ν μ]
  change _ = ∑ μ ∈ (haarSatakeTransform hπ f₁).coeff.support,
    (haarSatakeTransform hπ f₁).coeff μ * (haarSatakeTransform hπ f₂).coeff (μ⁻¹ * ν)
  refine (Finset.sum_subset (fun μ hμ ↦ by_contra fun hnot ↦ ?_) fun μ _ hnot ↦ ?_).symm
  · rw [Finsupp.mem_support_iff] at hμ
    exact hμ (by
      rw [haarSatakeTransform_apply_coeff, show (fun u : upperUnitriangularGroup (Fin n) F ↦
        f₁ (cd π μ u)) = fun _ ↦ 0 from funext fun u ↦ hS₁ μ hnot u, integral_zero, mul_zero])
  · rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- The Haar-integral Satake transform as a `ℂ`-algebra homomorphism. -/
noncomputable def haarSatakeTransformAlgHom {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    SphericalHeckeConv F n →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) where
  toFun := haarSatakeTransform hπ; map_one' := haarSatakeTransform_one hπ
  map_mul' := haarSatakeTransform_mul hπ; map_zero' := map_zero _; map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, haarSatakeTransform_one,
      Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `haarSatakeTransformAlgHom` reduces to `haarSatakeTransform`. -/
@[simp] theorem haarSatakeTransformAlgHom_apply {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (f : SphericalHeckeConv F n) :
    haarSatakeTransformAlgHom hπ f = haarSatakeTransform hπ f := by
  dsimp only [haarSatakeTransformAlgHom]
  rfl
end HaarSatake

/-! ### 4. Non-Degenerate Witness over `GL_2(ℚ_[2])` -/
section PadicWitness

/-- Concrete non-vacuity witness over `GL_2(ℚ_[2])`. -/
private theorem exists_iwasawaHaarIntegral_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
    let ν₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![1, 0]
    let D₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
    let N₀ : Set (upperUnitriangularGroup (Fin 2) ℚ_[2]) :=
      (integralUpperUnitriangularSubgroup ℚ_[2] 2 : Set _)
    let f₁ := doubleCosetIndicator ℚ_[2] 2 D₁
    unipotentHaarMeasure ℚ_[2] 2
        (unipotentConjDiag (fun i ↦ π₂ ^ Multiplicative.toAdd ν₁ i) ⁻¹' N₀) = 2 ∧
      @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
        (fun u ↦ f₁ (cartanDiag π₂ ν₁ * (u : GL (Fin 2) ℚ_[2]))) = 2 ∧
      haarSatakeTransform hπ₂ f₁ = HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 2)
        (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 2) (modularHalfChar ℚ_[2] 2)
        (HeckeCosetModule.single ℂ D₁ 1) ∧
      haarSatakeTransformAlgHom hπ₂ (f₁ * f₁) =
        haarSatakeTransformAlgHom hπ₂ f₁ * haarSatakeTransformAlgHom hπ₂ f₁ := by
  dsimp only; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let ν₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![1, 0]
  have hν₁ : ν₁ = (minusculeDominantCoweight 2 1).val := toAdd.injective (by
    ext i; dsimp only [ν₁]; fin_cases i <;> simp)
  have hc : unipotentHaarMeasure ℚ_[2] 2
      (unipotentConjDiag (powπ π₂ ν₁) ⁻¹'
        (integralUpperUnitriangularSubgroup ℚ_[2] 2 : Set _)) = 2 := by
    rw [unipotentHaarMeasure_conj_diag hπ₂ ν₁, hν₁,
      twoRhoPairing_minusculeDominantCoweight (n := 2) (k := 1) (by decide),
      _root_.Padic.natCard_residueField]
    norm_num
  let D₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
  have hcp := haarSatakeTransform_doubleCosetIndicator hπ₂ D₁
  have hi : @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
      (fun u ↦ doubleCosetIndicator ℚ_[2] 2 D₁ (cd π₂ ν₁ u)) = 2 := by
    have hf := congrArg (fun p : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) ↦ p.coeff ν₁) hcp
    have hfib : ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[ℚ_[2]]) D₁.rep 1).filter
        fun z ↦ iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2) (coweightHom ℚ_[2] 2) z =
          ν₁).card = 2 := by
      rw [HeckeCoset.smulOrbit_congr_left 1 ((HeckeCoset.mk_rep D₁).trans
          (minusculeDoubleCoset_def π₂ 1)), hν₁, card_iwasawa_fiber_minuscule hπ₂ (by decide),
        _root_.Padic.natCard_residueField]
      norm_num
    rw [haarSatakeTransform_apply_coeff] at hf
    conv_rhs at hf =>
      rw [← HeckeCoset.mk_rep D₁, satakeTransform_single_coeff_eq, hfib, Nat.cast_ofNat,
        mul_comm]
    exact mul_left_cancel₀ (Units.ne_zero _) hf
  exact ⟨hc, hi, hcp, map_mul (haarSatakeTransformAlgHom hπ₂) _ _⟩

end PadicWitness
end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
