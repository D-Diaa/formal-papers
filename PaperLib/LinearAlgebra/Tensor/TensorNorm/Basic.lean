module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# `(1, m)`-Tensors, Symmetric Polarization, and Induced Diagonal Operator Norms

Foundations for order-`(1, m)` tensors
`PaperLib.TensorNorm.Tensor1M d m n R := Fin d → CubicTensor m n R`,
inclusion-exclusion polarization of symmetric multilinear maps, induced diagonal operator norms
`PaperLib.ContinuousMultilinearMap.opDiagNorm`, and coordinate-bridge operator norms
`PaperLib.TensorNorm.Tensor1M.inducedNorm` across arbitrary finite-dimensional real normed spaces
without typeclass diamonds.

## Main declarations

* `PaperLib.CubicTensor.toMultilinearMap`,
  `PaperLib.CubicTensor.IsSymmetric.eq_zero_of_forall_homogForm_eq_zero`: multilinear bundling of
  cubic tensors and polarization vanishing from `homogForm`.
* `PaperLib.MultilinearMap.sum_neg_one_pow_sub_card_map_sum`,
  `PaperLib.MultilinearMap.eq_zero_of_forall_diag_eq_zero`: subset-sum inclusion-exclusion
  polarization identity and diagonal vanishing for symmetric multilinear maps over
  characteristic-zero fields.
* `PaperLib.ContinuousMultilinearMap.opDiagNorm`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_nonneg`,
  `PaperLib.ContinuousMultilinearMap.norm_diag_le_opDiagNorm_mul_pow`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_le_of_bound`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_zero`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_add_le`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_smul`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_neg`,
  `PaperLib.ContinuousMultilinearMap.continuous_diag`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_eq_sSup_sphere`,
  `PaperLib.ContinuousMultilinearMap.exists_norm_diag_eq_opDiagNorm`,
  `PaperLib.ContinuousMultilinearMap.opDiagNorm_eq_zero_iff_of_symmetric`: induced diagonal
  operator norm on continuous `m`-multilinear maps, scaling, seminorm properties, unit-sphere
  supremum and compactness attainment in finite dimensions, and definiteness under symmetry.
* `PaperLib.TensorNorm.Tensor1M`, `PaperLib.TensorNorm.Tensor1M.IsCovSymmetric`,
  `PaperLib.TensorNorm.Tensor1M.contractVec`, `PaperLib.TensorNorm.Tensor1M.contractMat`,
  `PaperLib.TensorNorm.Tensor1M.sliceMatrix`, `PaperLib.TensorNorm.Tensor1M.allModeCovProd`,
  `PaperLib.TensorNorm.Tensor1M.postMulMatrix`: `(1, m)`-tensors, covariant-mode symmetry,
  vector/matrix contractions (`B x^m`, `B x^{m-1}`), order-2 matrix slices, covariant-mode and
  contravariant-mode matrix products, and contraction compatibility laws.
* `PaperLib.TensorNorm.Tensor1M.toContinuousMultilinearMap`,
  `PaperLib.TensorNorm.Tensor1M.inducedNorm`,
  `PaperLib.TensorNorm.Tensor1M.norm_contractVec_le_inducedNorm`,
  `PaperLib.TensorNorm.Tensor1M.exists_coord_norm_eq_one_inducedNorm`,
  `PaperLib.TensorNorm.Tensor1M.inducedNorm_eq_zero_iff`: diamond-free coordinate bridge across
  linear equivalences `eA : (Fin d → ℝ) ≃ₗ[ℝ] EA` and `eB : (Fin n → ℝ) ≃ₗ[ℝ] EB`, induced
  diagonal norm, sphere attainment, and symmetry definiteness.
* `PaperLib.TensorNorm.Tensor1M.symmWitness`, `PaperLib.TensorNorm.Tensor1M.asymWitness`: concrete
  `Fin 2` non-vacuity and symmetry-sharpness witnesses.
-/

public section

open scoped Matrix

/-! ### Section 1: Symmetric multilinear polarization and cubic-tensor vanishing -/

namespace PaperLib.MultilinearMap

/-- Inclusion-exclusion polarization identity: for any symmetric `m`-linear map `B`, the
alternating subset sum `∑ s : Finset (Fin m), (-1)^(m - #s) • B (fun _ ↦ ∑ k ∈ s, v k)` equals
`m! • B v`. -/
theorem sum_neg_one_pow_sub_card_map_sum {R M N : Type*} [Ring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {m : ℕ}
    (B : _root_.MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (hB : ∀ (π : Equiv.Perm (Fin m)) (u : Fin m → M), B (u ∘ π) = B u)
    (v : Fin m → M) :
    ∑ s : Finset (Fin m), (-1 : R) ^ (m - s.card) • B (fun _ ↦ ∑ k ∈ s, v k) =
      (m.factorial : R) • B v := by
  have hpol := B.sum_neg_one_pow_card_smul_apply_sum_compl v
  have hlhs :
      (∑ s : Finset (Fin m), (-1 : R) ^ (m - s.card) • B (fun _ ↦ ∑ k ∈ s, v k)) =
        ∑ S : Finset (Fin m), (-1 : R) ^ S.card • B (fun _ ↦ ∑ k ∈ Sᶜ, v k) := by
    refine Finset.sum_bij (fun (s : Finset (Fin m)) _ ↦ sᶜ)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
      (fun S _ ↦ ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩) fun s _ ↦ ?_
    rw [compl_compl, Finset.card_compl, Fintype.card_fin]
  have hrhs : (∑ σ : Equiv.Perm (Fin m), B (fun i ↦ v (σ i))) = (m.factorial : R) • B v := by
    have hperm : ∀ σ : Equiv.Perm (Fin m), B (fun i ↦ v (σ i)) = B v := fun σ ↦ hB σ v
    rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  exact hlhs.trans (hpol.trans hrhs)

/-- A symmetric `m`-linear map over a characteristic-zero field vanishes identically whenever its
diagonal evaluation `x ↦ B (fun _ ↦ x)` vanishes everywhere. -/
theorem eq_zero_of_forall_diag_eq_zero {R M N : Type*} [Field R] [CharZero R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {m : ℕ}
    (B : _root_.MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (hB : ∀ (π : Equiv.Perm (Fin m)) (u : Fin m → M), B (u ∘ π) = B u)
    (hdiag : ∀ x : M, B (fun _ ↦ x) = 0) : B = 0 := by
  ext v
  have hpol := sum_neg_one_pow_sub_card_map_sum B hB v
  simp_rw [hdiag, smul_zero, Finset.sum_const_zero] at hpol
  have hm : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc B v = ((m.factorial : R)⁻¹ * (m.factorial : R)) • B v := by
        rw [inv_mul_cancel₀ hm, one_smul]
    _ = (m.factorial : R)⁻¹ • ((m.factorial : R) • B v) := mul_smul _ _ _
    _ = 0 := by rw [← hpol, smul_zero]

end PaperLib.MultilinearMap

namespace PaperLib.CubicTensor

private def permIdxEquiv {m n : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) where
  toFun := (· ∘ π)
  invFun := (· ∘ π.symm)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp

private lemma prod_update_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin m → Fin n → R) (k : Fin m) (w : Fin n → R) (idx : Fin m → Fin n) :
    ∏ j : Fin m, Function.update u k w j (idx j) =
      w (idx k) * ∏ j ∈ Finset.univ.erase k, u j (idx j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update u k w j (idx j))
    (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- View an order-`m`, dimension-`n` cubic tensor `A` over a commutative semiring `R` as an
`m`-linear map `(Fin n → R)^m → R`. -/
def toMultilinearMap {m n : ℕ} {R : Type*} [CommSemiring R] (A : _root_.CubicTensor m n R) :
    _root_.MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ Fin n → R) R where
  toFun u := A.multiVecProd u
  map_update_add' := @fun inst u k x y ↦ by
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    simp only [_root_.CubicTensor.multiVecProd_def, prod_update_eq, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_update_smul' := @fun inst u k c x ↦ by
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    simp only [_root_.CubicTensor.multiVecProd_def, prod_update_eq, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise coordinate expansion of `PaperLib.CubicTensor.toMultilinearMap`. -/
@[simp, grind =] theorem toMultilinearMap_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : _root_.CubicTensor m n R) (u : Fin m → Fin n → R) :
    toMultilinearMap A u = ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, u k (idx k) := by rfl

/-- Evaluating `toMultilinearMap A` on the constant tuple `fun _ ↦ x` yields `A.homogForm x`. -/
theorem toMultilinearMap_diag {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : _root_.CubicTensor m n R) (x : Fin n → R) :
    toMultilinearMap A (fun _ ↦ x) = A.homogForm x := by rfl

private theorem toMultilinearMap_piSingle {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : _root_.CubicTensor m n R) (idx : Fin m → Fin n) :
    toMultilinearMap A (fun k ↦ Pi.single (idx k) (1 : R)) = A idx := by
  rw [toMultilinearMap_apply, Finset.sum_eq_single idx]
  · simp
  · intro jdx _ hne
    have hk : ∃ k : Fin m, jdx k ≠ idx k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨k, hk⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Symmetry of `A : CubicTensor m n R` implies permutation invariance of `toMultilinearMap A`. -/
theorem IsSymmetric.toMultilinearMap_comp_perm {m n : ℕ} {R : Type*} [CommSemiring R]
    {A : _root_.CubicTensor m n R} (hA : A.IsSymmetric) (π : Equiv.Perm (Fin m))
    (u : Fin m → Fin n → R) : toMultilinearMap A (u ∘ π) = toMultilinearMap A u := by
  simp only [toMultilinearMap_apply, Function.comp_apply]
  rw [← Equiv.sum_comp (permIdxEquiv π)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [permIdxEquiv, Equiv.coe_fn_mk, (_root_.CubicTensor.isSymmetric_iff A).mp hA π idx]
  congr 1; exact Equiv.prod_comp π (fun k ↦ u k (idx k))

/-- A symmetric cubic tensor over a characteristic-zero field vanishes identically whenever its
homogeneous form `A.homogForm` vanishes everywhere. -/
theorem IsSymmetric.eq_zero_of_forall_homogForm_eq_zero {m n : ℕ} {R : Type*}
    [Field R] [CharZero R] {A : _root_.CubicTensor m n R} (hA : A.IsSymmetric)
    (hhomog : ∀ x : Fin n → R, A.homogForm x = 0) : A = 0 := by
  have hml : toMultilinearMap A = 0 :=
    PaperLib.MultilinearMap.eq_zero_of_forall_diag_eq_zero (toMultilinearMap A)
      (fun π u ↦ IsSymmetric.toMultilinearMap_comp_perm hA π u)
      fun x ↦ (toMultilinearMap_diag A x).trans (hhomog x)
  funext idx
  have h0 := DFunLike.congr_fun hml (fun k ↦ Pi.single (idx k) (1 : R))
  rw [toMultilinearMap_piSingle] at h0; exact h0

end PaperLib.CubicTensor

/-! ### Section 2: Induced diagonal operator norm on `ContinuousMultilinearMap` -/

namespace PaperLib.ContinuousMultilinearMap

section Seminormed

variable {m : ℕ} {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Induced diagonal operator norm `sup_{‖x‖ ≤ 1} ‖B (x, …, x)‖` of a continuous `m`-linear map
`B : E^m → F` over `ℝ`. -/
noncomputable def opDiagNorm (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) : ℝ :=
  sSup { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ ≤ 1) }

/-- Definitional formula for `PaperLib.ContinuousMultilinearMap.opDiagNorm`. -/
theorem opDiagNorm_def (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm B = sSup { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ ≤ 1) } := by rfl

private theorem nonempty_diagUnitBall
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ ≤ 1) }.Nonempty :=
  ⟨‖B (fun _ ↦ (0 : E))‖, 0, by simp, rfl⟩

private theorem norm_diag_le_opNorm_of_le_one
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖B (fun _ ↦ x)‖ ≤ ‖B‖ := by
  calc ‖B (fun _ ↦ x)‖ ≤ ‖B‖ * ∏ _ : Fin m, ‖x‖ := B.le_opNorm _
    _ = ‖B‖ * ‖x‖ ^ m := by simp
    _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg x) hx) (norm_nonneg B)
    _ = ‖B‖ := mul_one _

private theorem bddAbove_diagUnitBall
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    BddAbove { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ ≤ 1) } :=
  ⟨‖B‖, by rintro - ⟨x, hx, rfl⟩; exact norm_diag_le_opNorm_of_le_one B hx⟩

private lemma exists_unit_norm_diag_eq
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    {x : E} (hxpos : 0 < ‖x‖) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖B (fun _ ↦ x)‖ = ‖B (fun _ ↦ y)‖ * ‖x‖ ^ m := by
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · simp only [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hxpos.ne'
  · have hsmul : (fun _ : Fin m ↦ x) = (fun _ : Fin m ↦ ‖x‖ • (‖x‖⁻¹ • x)) := by
      funext _; simp [smul_smul, mul_inv_cancel₀ hxpos.ne']
    rw [hsmul, B.map_smul_univ (fun _ ↦ ‖x‖) (fun _ ↦ ‖x‖⁻¹ • x), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m), mul_comm]

/-- The induced diagonal operator norm is always nonnegative. -/
theorem opDiagNorm_nonneg (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    0 ≤ opDiagNorm B := Real.sSup_nonneg <| by rintro - ⟨x, _, rfl⟩; exact norm_nonneg _

/-- The induced diagonal operator norm is bounded above by the full multilinear operator norm. -/
theorem opDiagNorm_le_opNorm (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm B ≤ ‖B‖ :=
  csSup_le (nonempty_diagUnitBall B) fun _ ⟨_, hx, hy⟩ ↦ hy ▸ norm_diag_le_opNorm_of_le_one B hx

/-- Fundamental homogeneity inequality `‖B (x, …, x)‖ ≤ opDiagNorm B * ‖x‖ ^ m`. -/
theorem norm_diag_le_opDiagNorm_mul_pow
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (x : E) :
    ‖B (fun _ ↦ x)‖ ≤ opDiagNorm B * ‖x‖ ^ m := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · cases m with
    | zero =>
      have hsub : (fun _ : Fin 0 ↦ x) = (fun _ : Fin 0 ↦ (0 : E)) := Subsingleton.elim _ _
      rw [hsub, pow_zero, mul_one]
      exact le_csSup (bddAbove_diagUnitBall B) ⟨0, by simp, rfl⟩
    | succ k =>
      have hcoord : ‖B (fun _ ↦ x)‖ = 0 :=
        B.toMultilinearMap.norm_map_coord_zero B.cont (i := (0 : Fin (k + 1))) hx0.symm
      rw [hcoord, ← hx0, zero_pow (Nat.succ_ne_zero k), mul_zero]
  · obtain ⟨y, hy, hdiag⟩ := exists_unit_norm_diag_eq B hxpos
    rw [hdiag]
    exact mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_diagUnitBall B) ⟨y, hy.le, rfl⟩) (pow_nonneg (norm_nonneg x) m)

/-- If `‖B (x, …, x)‖ ≤ C` for all `x` in the closed unit ball, then `opDiagNorm B ≤ C`. -/
theorem opDiagNorm_le_of_unit_bound
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) {C : ℝ}
    (hB : ∀ x : E, ‖x‖ ≤ 1 → ‖B (fun _ ↦ x)‖ ≤ C) : opDiagNorm B ≤ C :=
  csSup_le (nonempty_diagUnitBall B) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hB x hx

/-- If `‖B (x, …, x)‖ ≤ C * ‖x‖ ^ m` for all `x` with `0 ≤ C`, then `opDiagNorm B ≤ C`. -/
theorem opDiagNorm_le_of_bound
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x : E, ‖B (fun _ ↦ x)‖ ≤ C * ‖x‖ ^ m) : opDiagNorm B ≤ C :=
  opDiagNorm_le_of_unit_bound B fun x hx ↦
    (hB x).trans (mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg x) hx))

/-- Characterization of `opDiagNorm B ≤ C` for `0 ≤ C`. -/
theorem opDiagNorm_le_iff
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) {C : ℝ} (hC : 0 ≤ C) :
    opDiagNorm B ≤ C ↔ ∀ x : E, ‖B (fun _ ↦ x)‖ ≤ C * ‖x‖ ^ m :=
  ⟨fun h x ↦ (norm_diag_le_opDiagNorm_mul_pow B x).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg x) m)),
    opDiagNorm_le_of_bound B hC⟩

/-- The induced diagonal operator norm of the zero multilinear map is zero. -/
@[simp] theorem opDiagNorm_zero :
    opDiagNorm (0 : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) = 0 :=
  (opDiagNorm_nonneg _).antisymm' <| opDiagNorm_le_of_bound _ le_rfl fun x ↦ by simp

/-- Subadditivity (triangle inequality) of `PaperLib.ContinuousMultilinearMap.opDiagNorm`. -/
theorem opDiagNorm_add_le (B₁ B₂ : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm (B₁ + B₂) ≤ opDiagNorm B₁ + opDiagNorm B₂ := by
  refine opDiagNorm_le_of_bound _ (add_nonneg (opDiagNorm_nonneg B₁) (opDiagNorm_nonneg B₂))
    fun x ↦ ?_
  rw [add_mul]
  exact norm_add_le_of_le (norm_diag_le_opDiagNorm_mul_pow B₁ x)
    (norm_diag_le_opDiagNorm_mul_pow B₂ x)

/-- Positive homogeneity of `PaperLib.ContinuousMultilinearMap.opDiagNorm`. -/
theorem opDiagNorm_smul (c : ℝ) (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm (c • B) = ‖c‖ * opDiagNorm B := by
  refine le_antisymm ?_ ?_
  · refine opDiagNorm_le_of_bound _ (mul_nonneg (norm_nonneg c) (opDiagNorm_nonneg B)) fun x ↦ ?_
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_diag_le_opDiagNorm_mul_pow B x) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · calc ‖c‖ * opDiagNorm B = ‖c‖ * opDiagNorm (c⁻¹ • (c • B)) := by rw [inv_smul_smul₀ hc]
        _ ≤ ‖c‖ * (‖c⁻¹‖ * opDiagNorm (c • B)) := by
            gcongr
            refine opDiagNorm_le_of_bound _
              (mul_nonneg (norm_nonneg c⁻¹) (opDiagNorm_nonneg (c • B))) fun x ↦ ?_
            rw [smul_apply, norm_smul, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (norm_diag_le_opDiagNorm_mul_pow (c • B) x) (norm_nonneg c⁻¹)
        _ = opDiagNorm (c • B) := by
            rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Negation invariance of `PaperLib.ContinuousMultilinearMap.opDiagNorm`. -/
@[simp] theorem opDiagNorm_neg (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm (-B) = opDiagNorm B := by simpa using opDiagNorm_smul (-1 : ℝ) B

/-- Subadditivity of `opDiagNorm` on differences. -/
theorem opDiagNorm_sub_le (B₁ B₂ : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    opDiagNorm (B₁ - B₂) ≤ opDiagNorm B₁ + opDiagNorm B₂ := by
  simpa [sub_eq_add_neg] using opDiagNorm_add_le B₁ (-B₂)

/-- Reverse triangle inequality for `PaperLib.ContinuousMultilinearMap.opDiagNorm`. -/
theorem abs_opDiagNorm_sub_opDiagNorm_le
    (B₁ B₂ : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    |opDiagNorm B₁ - opDiagNorm B₂| ≤ opDiagNorm (B₁ - B₂) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := opDiagNorm_add_le (B₁ - B₂) B₂; rw [sub_add_cancel] at h; linarith
  · have h := opDiagNorm_add_le (B₂ - B₁) B₁
    rw [sub_add_cancel, ← neg_sub B₁ B₂, opDiagNorm_neg] at h; linarith

/-- The diagonal map `x ↦ B (x, …, x)` of a continuous multilinear map is continuous. -/
theorem continuous_diag (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :
    Continuous fun x : E ↦ B (fun _ ↦ x) := B.cont.comp (continuous_pi fun _ ↦ continuous_id)

end Seminormed

section NormedDomain

variable {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- When `0 < m` and `E` is nontrivial, `opDiagNorm B` equals the supremum over the unit sphere
`{x : E | ‖x‖ = 1}`. -/
theorem opDiagNorm_eq_sSup_sphere [Nontrivial E]
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (hm : 0 < m) :
    opDiagNorm B = sSup { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ = 1) } := by
  let S₁ : Set ℝ := { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ ≤ 1) }
  let S₂ : Set ℝ := { ‖B (fun _ ↦ x)‖ | (x : E) (_ : ‖x‖ = 1) }
  have hsub : S₂ ⊆ S₁ := by rintro - ⟨x, hx, rfl⟩; exact ⟨x, hx.le, rfl⟩
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1).mpr zero_le_one
  have hS₂_nonempty : S₂.Nonempty := ⟨‖B (fun _ ↦ u)‖, u, mem_sphere_zero_iff_norm.mp hu, rfl⟩
  have hS₂_bdd : BddAbove S₂ := (bddAbove_diagUnitBall B).mono hsub
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_diagUnitBall B) hS₂_nonempty hsub)
  have hM : 0 ≤ sSup S₂ := Real.sSup_nonneg <| by rintro - ⟨x, _, rfl⟩; exact norm_nonneg _
  refine opDiagNorm_le_of_bound B hM fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [B.map_coord_zero ⟨0, hm⟩ rfl, norm_zero, norm_zero, zero_pow hm.ne', mul_zero]
  · obtain ⟨y, hy, hdiag⟩ := exists_unit_norm_diag_eq B (norm_pos_iff.mpr hx)
    rw [hdiag]
    exact mul_le_mul_of_nonneg_right
      (le_csSup hS₂_bdd ⟨y, hy, rfl⟩) (pow_nonneg (norm_nonneg x) m)

/-- Compactness attainment: on a finite-dimensional nontrivial real normed space `E`, when `0 < m`,
there exists a unit vector `x` (`‖x‖ = 1`) attaining `‖B (x, …, x)‖ = opDiagNorm B`. -/
theorem exists_norm_diag_eq_opDiagNorm [FiniteDimensional ℝ E] [Nontrivial E]
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (hm : 0 < m) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖B (fun _ ↦ x)‖ = opDiagNorm B := by
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_diag B).norm.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  refine ⟨x₀, hx₀_norm, le_antisymm ?_ ?_⟩
  · simpa [hx₀_norm] using norm_diag_le_opDiagNorm_mul_pow B x₀
  · rw [opDiagNorm_eq_sSup_sphere B hm]
    exact csSup_le ⟨‖B (fun _ ↦ x₀)‖, x₀, hx₀_norm, rfl⟩ fun _ ⟨_, hx, hy⟩ ↦
      hy ▸ hmax (mem_sphere_zero_iff_norm.mpr hx)

end NormedDomain

section Definiteness

/-- Definiteness of `opDiagNorm` on symmetric continuous multilinear maps: `opDiagNorm B = 0` if
and only if `B = 0`. -/
theorem opDiagNorm_eq_zero_iff_of_symmetric {m : ℕ} {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (hB : ∀ (π : Equiv.Perm (Fin m)) (u : Fin m → E), B (u ∘ π) = B u) :
    opDiagNorm B = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact opDiagNorm_zero⟩
  have hml : B.toMultilinearMap = 0 := by
    refine PaperLib.MultilinearMap.eq_zero_of_forall_diag_eq_zero B.toMultilinearMap hB fun x ↦ ?_
    have hle := norm_diag_le_opDiagNorm_mul_pow B x
    rw [h0, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  ext u; exact DFunLike.congr_fun hml u

end Definiteness

end PaperLib.ContinuousMultilinearMap

/-! ### Section 3: `(1, m)`-tensors `Tensor1M`, symmetry, contractions, and mode products -/

namespace PaperLib.TensorNorm

/-- Order-`(1, m)` tensor with contravariant dimension `d` and covariant dimension `n` over `R`,
modeled as `Fin d → CubicTensor m n R`. -/
abbrev Tensor1M (d m n : ℕ) (R : Type*) := Fin d → _root_.CubicTensor m n R

namespace Tensor1M

section Symmetry

variable {d m n : ℕ} {R : Type*}

/-- A `(1, m)`-tensor `B` is covariantly symmetric if each slice `B i` is a symmetric
`CubicTensor`. -/
def IsCovSymmetric (B : Tensor1M d m n R) : Prop := ∀ i : Fin d, (B i).IsSymmetric

/-- Definitional formula for `Tensor1M.IsCovSymmetric`. -/
theorem isCovSymmetric_def (B : Tensor1M d m n R) :
    B.IsCovSymmetric = ∀ i : Fin d, (B i).IsSymmetric := by rfl

/-- Characterization of `Tensor1M.IsCovSymmetric`. -/
@[grind =] theorem isCovSymmetric_iff (B : Tensor1M d m n R) :
    B.IsCovSymmetric ↔ ∀ i : Fin d, (B i).IsSymmetric := Iff.rfl

/-- Entrywise permutation characterization of `Tensor1M.IsCovSymmetric`. -/
theorem isCovSymmetric_iff_perm (B : Tensor1M d m n R) :
    B.IsCovSymmetric ↔
      ∀ (i : Fin d) (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n), B i (idx ∘ π) = B i idx := by
  rw [isCovSymmetric_iff]; simp [_root_.CubicTensor.isSymmetric_iff]

/-- The zero `(1, m)`-tensor is covariantly symmetric. -/
theorem isCovSymmetric_zero [Zero R] : (0 : Tensor1M d m n R).IsCovSymmetric :=
  fun _ ↦ _root_.CubicTensor.isSymmetric_zero

/-- The sum of two covariantly symmetric `(1, m)`-tensors is covariantly symmetric. -/
theorem isCovSymmetric_add [Add R] {B C : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) (hC : C.IsCovSymmetric) : (B + C).IsCovSymmetric :=
  fun i ↦ _root_.CubicTensor.isSymmetric_add (hB i) (hC i)

/-- Scalar multiples of covariantly symmetric `(1, m)`-tensors are covariantly symmetric. -/
theorem isCovSymmetric_smul {S : Type*} [SMul S R] (c : S) {B : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) : (c • B).IsCovSymmetric :=
  fun i ↦ CubicTensor.isSymmetric_smul c (hB i)

/-- The negation of a covariantly symmetric `(1, m)`-tensor is covariantly symmetric. -/
theorem isCovSymmetric_neg [Neg R] {B : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) : (-B).IsCovSymmetric := fun i ↦ CubicTensor.isSymmetric_neg (hB i)

/-- The difference of two covariantly symmetric `(1, m)`-tensors is covariantly symmetric. -/
theorem isCovSymmetric_sub [Sub R] {B C : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) (hC : C.IsCovSymmetric) : (B - C).IsCovSymmetric :=
  fun i ↦ CubicTensor.isSymmetric_sub (hB i) (hC i)

/-- Finite sums of covariantly symmetric `(1, m)`-tensors are covariantly symmetric. -/
theorem isCovSymmetric_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Tensor1M d m n R) (hf : ∀ a ∈ s, (f a).IsCovSymmetric) :
    (∑ a ∈ s, f a).IsCovSymmetric := by
  classical
  induction s using Finset.induction with
  | empty => exact isCovSymmetric_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isCovSymmetric_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end Symmetry

section ContractionsAndSlices

variable {d m n : ℕ} {R : Type*}

/-- Vector contraction `B x^m : Fin d → R` with `i`-th entry `(B i).homogForm x`. -/
def contractVec [CommSemiring R] (B : Tensor1M d m n R) (x : Fin n → R) : Fin d → R :=
  fun i ↦ (B i).homogForm x

/-- Definitional formula for `Tensor1M.contractVec`. -/
theorem contractVec_def [CommSemiring R] (B : Tensor1M d m n R) (x : Fin n → R) :
    B.contractVec x = fun i ↦ (B i).homogForm x := by rfl

/-- Entrywise formula for `Tensor1M.contractVec`. -/
@[simp, grind =] theorem contractVec_apply [CommSemiring R] (B : Tensor1M d m n R)
    (x : Fin n → R) (i : Fin d) : B.contractVec x i = (B i).homogForm x := by rfl

/-- Vector contraction of the zero `(1, m)`-tensor is zero. -/
@[simp, grind =] theorem contractVec_zero_left [CommSemiring R] (x : Fin n → R) :
    (0 : Tensor1M d m n R).contractVec x = 0 := by funext i; simp

/-- Vector contraction is additive in `B`. -/
@[simp] theorem contractVec_add [CommSemiring R] (B C : Tensor1M d m n R) (x : Fin n → R) :
    (B + C).contractVec x = B.contractVec x + C.contractVec x := by funext i; simp

/-- Vector contraction is homogeneous in `B`. -/
@[simp] theorem contractVec_smul_left [CommSemiring R] (c : R) (B : Tensor1M d m n R)
    (x : Fin n → R) : (c • B).contractVec x = c • B.contractVec x := by funext i; simp

/-- Vector contraction respects negation in `B`. -/
@[simp] theorem contractVec_neg [CommRing R] (B : Tensor1M d m n R) (x : Fin n → R) :
    (-B).contractVec x = -B.contractVec x := by funext i; simp

/-- Vector contraction respects subtraction in `B`. -/
@[simp] theorem contractVec_sub [CommRing R] (B C : Tensor1M d m n R) (x : Fin n → R) :
    (B - C).contractVec x = B.contractVec x - C.contractVec x := by funext i; simp

/-- Scaling homogeneity in the vector argument: `B.contractVec (t • x) = t^m • B.contractVec x`. -/
theorem contractVec_smul_right [CommSemiring R] (B : Tensor1M d m n R) (t : R) (x : Fin n → R) :
    B.contractVec (t • x) = t ^ m • B.contractVec x := by
  funext i; simp [CubicTensor.homogForm_smul]

/-- When `0 < m`, `B.contractVec 0 = 0`. -/
theorem contractVec_zero_right [CommSemiring R] (hm : 0 < m) (B : Tensor1M d m n R) :
    B.contractVec 0 = 0 := by funext i; simp [CubicTensor.homogForm_zero hm]

/-- Matrix contraction `B x^{m-1} : Matrix (Fin d) (Fin n) R` with `i`-th row
`(B i).vecContract x`. -/
def contractMat [CommSemiring R] (B : Tensor1M d m n R) (x : Fin n → R) :
    Matrix (Fin d) (Fin n) R := Matrix.of fun i ↦ (B i).vecContract x

/-- Definitional formula for `Tensor1M.contractMat`. -/
theorem contractMat_def [CommSemiring R] (B : Tensor1M d m n R) (x : Fin n → R) :
    B.contractMat x = Matrix.of fun i ↦ (B i).vecContract x := by rfl

/-- Entrywise formula for `Tensor1M.contractMat`. -/
@[simp, grind =] theorem contractMat_apply [CommSemiring R] (B : Tensor1M d m n R)
    (x : Fin n → R) (i : Fin d) (j : Fin n) : B.contractMat x i j = (B i).vecContract x j := by rfl

/-- Contraction chain for `Tensor1M`: `B.contractMat x *ᵥ x = B.contractVec x` when `0 < m`. -/
theorem contractMat_mulVec [CommSemiring R] (hm : 0 < m) (B : Tensor1M d m n R)
    (x : Fin n → R) : B.contractMat x *ᵥ x = B.contractVec x := by
  funext i
  rw [Matrix.mulVec, dotProduct, contractVec_apply, ← CubicTensor.dotProduct_vecContract hm,
    dotProduct_comm, dotProduct]
  rfl

/-- Matrix contraction of the zero `(1, m)`-tensor is zero. -/
@[simp, grind =] theorem contractMat_zero_left [CommSemiring R] (x : Fin n → R) :
    (0 : Tensor1M d m n R).contractMat x = 0 := by ext i j; simp

/-- Matrix contraction is additive in `B`. -/
@[simp] theorem contractMat_add [CommSemiring R] (B C : Tensor1M d m n R) (x : Fin n → R) :
    (B + C).contractMat x = B.contractMat x + C.contractMat x := by
  ext i j; rw [contractMat_apply, Pi.add_apply, CubicTensor.vecContract_add]; rfl

/-- Matrix contraction is homogeneous in `B`. -/
@[simp] theorem contractMat_smul_left [CommSemiring R] (c : R) (B : Tensor1M d m n R)
    (x : Fin n → R) : (c • B).contractMat x = c • B.contractMat x := by
  ext i j; rw [contractMat_apply, Pi.smul_apply, CubicTensor.vecContract_smul_left]; rfl

/-- Matrix contraction respects negation in `B`. -/
@[simp] theorem contractMat_neg [CommRing R] (B : Tensor1M d m n R) (x : Fin n → R) :
    (-B).contractMat x = -B.contractMat x := by
  ext i j; rw [contractMat_apply, Pi.neg_apply, CubicTensor.vecContract_neg]; rfl

/-- Matrix contraction respects subtraction in `B`. -/
@[simp] theorem contractMat_sub [CommRing R] (B C : Tensor1M d m n R) (x : Fin n → R) :
    (B - C).contractMat x = B.contractMat x - C.contractMat x := by
  ext i j; rw [contractMat_apply, Pi.sub_apply, CubicTensor.vecContract_sub]; rfl

/-- Scaling homogeneity in the vector argument:
`B.contractMat (t • x) = t^(m - 1) • B.contractMat x`. -/
theorem contractMat_smul_right [CommSemiring R] (B : Tensor1M d m n R) (t : R) (x : Fin n → R) :
    B.contractMat (t • x) = t ^ (m - 1) • B.contractMat x := by
  ext i j; rw [contractMat_apply, CubicTensor.vecContract_smul]; rfl

/-- When `2 ≤ m`, `B.contractMat 0 = 0`. -/
theorem contractMat_zero_right [CommSemiring R] (hm : 2 ≤ m) (B : Tensor1M d m n R) :
    B.contractMat 0 = 0 := by ext i j; rw [contractMat_apply, CubicTensor.vecContract_zero hm]; rfl

/-- View the `i`-th slice of a `(1, 2)`-tensor `B : Tensor1M d 2 n R` as an `n × n` matrix. -/
def sliceMatrix (B : Tensor1M d 2 n R) (i : Fin d) : Matrix (Fin n) (Fin n) R := (B i).toMatrix

/-- Definitional formula for `Tensor1M.sliceMatrix`. -/
theorem sliceMatrix_def (B : Tensor1M d 2 n R) (i : Fin d) :
    B.sliceMatrix i = (B i).toMatrix := by rfl

/-- Entrywise formula for `Tensor1M.sliceMatrix`. -/
@[simp, grind =] theorem sliceMatrix_apply (B : Tensor1M d 2 n R) (i : Fin d) (j k : Fin n) :
    B.sliceMatrix i j k = B i ![j, k] := by rfl

/-- For order `m = 2`, the `(i, j)`-entry of `B.contractMat x` is `(B.sliceMatrix i *ᵥ x) j`. -/
theorem contractMat_two_apply [CommSemiring R] (B : Tensor1M d 2 n R) (x : Fin n → R)
    (i : Fin d) (j : Fin n) : B.contractMat x i j = (B.sliceMatrix i *ᵥ x) j := by
  rw [contractMat_apply, CubicTensor.vecContract_two_eq_mulVec, sliceMatrix_def]

/-- For order `m = 2`, the `i`-th row of `B.contractMat x` is `B.sliceMatrix i *ᵥ x`. -/
theorem contractMat_two_row [CommSemiring R] (B : Tensor1M d 2 n R) (x : Fin n → R)
    (i : Fin d) : B.contractMat x i = B.sliceMatrix i *ᵥ x := by
  ext j; exact B.contractMat_two_apply x i j

/-- For order `m = 2`, the `i`-th entry of `B.contractVec x` is the quadratic form
`x ⬝ᵥ (B.sliceMatrix i *ᵥ x)`. -/
theorem contractVec_two_apply [CommSemiring R] (B : Tensor1M d 2 n R) (x : Fin n → R)
    (i : Fin d) : B.contractVec x i = x ⬝ᵥ (B.sliceMatrix i *ᵥ x) := by
  rw [contractVec_apply, ← CubicTensor.dotProduct_vecContract zero_lt_two,
    CubicTensor.vecContract_two_eq_mulVec, sliceMatrix_def]

/-- A `(1, 2)`-tensor is covariantly symmetric if and only if each slice matrix `B.sliceMatrix i`
is symmetric. -/
theorem isCovSymmetric_two_iff (B : Tensor1M d 2 n R) :
    B.IsCovSymmetric ↔ ∀ i : Fin d, (B.sliceMatrix i).IsSymm := by
  rw [isCovSymmetric_iff]
  refine forall_congr' fun i ↦ ?_
  rw [sliceMatrix_def, ← CubicTensor.isSymmetric_ofMatrix_iff, CubicTensor.ofMatrix_toMatrix]

/-- Covariant-mode matrix product applying `M : Matrix (Fin n) (Fin n) R` simultaneously to all
`m` covariant modes of each slice `B i`. -/
def allModeCovProd [CommSemiring R] (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) : Tensor1M d m n R := fun i ↦ (B i).allModeMatrixProd M

/-- Definitional formula for `Tensor1M.allModeCovProd`. -/
theorem allModeCovProd_def [CommSemiring R] (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) :
    B.allModeCovProd M = fun i ↦ (B i).allModeMatrixProd M := by rfl

/-- Slice-level formula for `Tensor1M.allModeCovProd`. -/
theorem allModeCovProd_slice [CommSemiring R] (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) (i : Fin d) :
    B.allModeCovProd M i = (B i).allModeMatrixProd M := by rfl

/-- Entrywise formula for `Tensor1M.allModeCovProd`. -/
@[simp, grind =] theorem allModeCovProd_apply [CommSemiring R] (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) (i : Fin d) (idx : Fin m → Fin n) :
    B.allModeCovProd M i idx =
      ∑ jdx : Fin m → Fin n, B i jdx * ∏ k : Fin m, M (idx k) (jdx k) :=
  CubicTensor.allModeMatrixProd_apply (B i) M idx

/-- Covariant-mode product with the identity matrix fixes `B`. -/
@[simp, grind =] theorem allModeCovProd_one [CommSemiring R] (B : Tensor1M d m n R) :
    B.allModeCovProd 1 = B := by funext i; exact CubicTensor.allModeMatrixProd_one (B i)

/-- Associativity of `allModeCovProd` under matrix multiplication. -/
theorem allModeCovProd_allModeCovProd [CommSemiring R] (B : Tensor1M d m n R)
    (M N : Matrix (Fin n) (Fin n) R) :
    (B.allModeCovProd M).allModeCovProd N = B.allModeCovProd (N * M) := by
  funext i; exact CubicTensor.allModeMatrixProd_allModeMatrixProd (B i) M N

/-- Contraction compatibility for `allModeCovProd`:
`(B.allModeCovProd M).contractVec x = B.contractVec (Mᵀ *ᵥ x)`. -/
theorem contractVec_allModeCovProd [CommSemiring R] (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (B.allModeCovProd M).contractVec x = B.contractVec (Mᵀ *ᵥ x) := by
  funext i
  rw [contractVec_apply, allModeCovProd_slice, CubicTensor.homogForm_allModeMatrixProd,
    contractVec_apply]

/-- Matrix-contraction compatibility for `allModeCovProd` when `0 < m`:
`(B.allModeCovProd M).contractMat x = B.contractMat (Mᵀ *ᵥ x) * Mᵀ`. -/
theorem contractMat_allModeCovProd [CommSemiring R] (hm : 0 < m) (B : Tensor1M d m n R)
    (M : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (B.allModeCovProd M).contractMat x = B.contractMat (Mᵀ *ᵥ x) * Mᵀ := by
  ext i j
  rw [contractMat_apply, allModeCovProd_slice, CubicTensor.vecContract_allModeMatrixProd hm,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, contractMat_apply, mul_comm]

/-- `allModeCovProd` preserves covariant symmetry. -/
theorem IsCovSymmetric.allModeCovProd [CommSemiring R] {B : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) (M : Matrix (Fin n) (Fin n) R) :
    (B.allModeCovProd M).IsCovSymmetric := fun i ↦ (hB i).allModeMatrixProd M

/-- Contravariant matrix multiplication `(M ∘ B) i idx = ∑ l, M i l * B l idx`. -/
def postMulMatrix [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) : Tensor1M d' m n R :=
  fun i idx ↦ ∑ l : Fin d, M i l * B l idx

/-- Definitional formula for `Tensor1M.postMulMatrix`. -/
theorem postMulMatrix_def [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) :
    B.postMulMatrix M = fun i idx ↦ ∑ l : Fin d, M i l * B l idx := by rfl

/-- Entrywise formula for `Tensor1M.postMulMatrix`. -/
@[simp, grind =] theorem postMulMatrix_apply [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) (i : Fin d') (idx : Fin m → Fin n) :
    B.postMulMatrix M i idx = ∑ l : Fin d, M i l * B l idx := by rfl

/-- Contravariant multiplication by the identity matrix fixes `B`. -/
@[simp, grind =] theorem postMulMatrix_one [CommSemiring R] (B : Tensor1M d m n R) :
    B.postMulMatrix (1 : Matrix (Fin d) (Fin d) R) = B := by ext i idx; simp [Matrix.one_apply]

/-- Associativity of `postMulMatrix` under matrix multiplication. -/
theorem postMulMatrix_postMulMatrix [CommSemiring R] {d' d'' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) (N : Matrix (Fin d'') (Fin d') R) :
    (B.postMulMatrix M).postMulMatrix N = B.postMulMatrix (N * M) := by
  ext i idx
  simp only [postMulMatrix_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

/-- Contraction compatibility for `postMulMatrix`:
`(B.postMulMatrix M).contractVec x = M *ᵥ B.contractVec x`. -/
theorem contractVec_postMulMatrix [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) (x : Fin n → R) :
    (B.postMulMatrix M).contractVec x = M *ᵥ B.contractVec x := by
  funext i
  simp only [contractVec_apply, CubicTensor.homogForm_def, postMulMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun idx _ ↦ mul_assoc _ _ _

/-- Matrix-contraction compatibility for `postMulMatrix`:
`(B.postMulMatrix M).contractMat x = M * B.contractMat x`. -/
theorem contractMat_postMulMatrix [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M : Matrix (Fin d') (Fin d) R) (x : Fin n → R) :
    (B.postMulMatrix M).contractMat x = M * B.contractMat x := by
  ext i j
  by_cases hm : 0 < m
  · simp only [contractMat_apply, CubicTensor.vecContract_apply_of_pos hm, postMulMatrix_apply,
      Matrix.mul_apply]
    have hterm (idx : Fin m → Fin n) :
        (if idx ⟨0, hm⟩ = j then (∑ l, M i l * B l idx) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
          else 0) =
          ∑ l, M i l * if idx ⟨0, hm⟩ = j then
            B l idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0 := by
      by_cases h0 : idx ⟨0, hm⟩ = j <;> simp [h0, Finset.sum_mul, mul_assoc]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  · simp [contractMat_apply, CubicTensor.vecContract_apply, Matrix.mul_apply, hm]

/-- `postMulMatrix` preserves covariant symmetry. -/
theorem IsCovSymmetric.postMulMatrix [CommSemiring R] {d' : ℕ} {B : Tensor1M d m n R}
    (hB : B.IsCovSymmetric) (M : Matrix (Fin d') (Fin d) R) :
    (B.postMulMatrix M).IsCovSymmetric := by
  rw [isCovSymmetric_iff]; intro i; rw [CubicTensor.isSymmetric_iff]; intro π idx
  simp only [postMulMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(CubicTensor.isSymmetric_iff (B l)).mp (hB l) π idx]

/-- Covariant and contravariant matrix products commute:
`(B.allModeCovProd M₁).postMulMatrix M₂ = (B.postMulMatrix M₂).allModeCovProd M₁`. -/
theorem postMulMatrix_allModeCovProd [CommSemiring R] {d' : ℕ} (B : Tensor1M d m n R)
    (M₁ : Matrix (Fin n) (Fin n) R) (M₂ : Matrix (Fin d') (Fin d) R) :
    (B.allModeCovProd M₁).postMulMatrix M₂ = (B.postMulMatrix M₂).allModeCovProd M₁ := by
  ext i idx
  simp only [postMulMatrix_apply, allModeCovProd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring

end ContractionsAndSlices

/-! ### Section 4: Coordinate bridge and induced norm on `Tensor1M` -/

section CoordinateBridge

/-- View a `(1, m)`-tensor `B : Tensor1M d m n R` as an `m`-linear map
`(Fin n → R)^m → (Fin d → R)`. -/
def toMultilinearMap {d m n : ℕ} {R : Type*} [CommSemiring R] (B : Tensor1M d m n R) :
    _root_.MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ Fin n → R) (Fin d → R) where
  toFun u i := PaperLib.CubicTensor.toMultilinearMap (B i) u
  map_update_add' := @fun inst u k x y ↦ by
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    funext i; exact (PaperLib.CubicTensor.toMultilinearMap (B i)).map_update_add u k x y
  map_update_smul' := @fun inst u k c x ↦ by
    obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
    funext i; exact (PaperLib.CubicTensor.toMultilinearMap (B i)).map_update_smul u k c x

/-- Entrywise coordinate expansion of `Tensor1M.toMultilinearMap`. -/
@[simp, grind =] theorem toMultilinearMap_apply {d m n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d m n R) (u : Fin m → Fin n → R) (i : Fin d) :
    B.toMultilinearMap u i = ∑ idx : Fin m → Fin n, B i idx * ∏ k : Fin m, u k (idx k) := by rfl

/-- Evaluating `B.toMultilinearMap` on `fun _ ↦ x` yields `B.contractVec x`. -/
theorem toMultilinearMap_diag {d m n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d m n R) (x : Fin n → R) :
    B.toMultilinearMap (fun _ ↦ x) = B.contractVec x := by rfl

/-- A covariantly symmetric `(1, m)`-tensor over a characteristic-zero field vanishes identically
whenever `B.contractVec x = 0` for all `x`. -/
theorem IsCovSymmetric.eq_zero_of_forall_contractVec_eq_zero {d m n : ℕ} {R : Type*}
    [Field R] [CharZero R] {B : Tensor1M d m n R} (hB : B.IsCovSymmetric)
    (hvec : ∀ x : Fin n → R, B.contractVec x = 0) : B = 0 := by
  funext i
  exact PaperLib.CubicTensor.IsSymmetric.eq_zero_of_forall_homogForm_eq_zero (hB i)
    fun x ↦ congrFun (hvec x) i

variable {d m n : ℕ} {EA EB : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]

private lemma nontrivial_of_equiv_fin {n : ℕ} {EB : Type*} [AddCommMonoid EB] [Module ℝ EB]
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (hn : 0 < n) : Nontrivial EB :=
  ⟨⟨eB 0, eB (fun _ ↦ 1), fun h ↦ zero_ne_one (congrFun (eB.injective h) ⟨0, hn⟩)⟩⟩

/-- Bridge a real `(1, m)`-tensor `B : Tensor1M d m n ℝ` across linear equivalences
`eA : (Fin d → ℝ) ≃ₗ[ℝ] EA` and `eB : (Fin n → ℝ) ≃ₗ[ℝ] EB` to a continuous `m`-linear map
`EB^m → EA`, avoiding typeclass diamonds across `ℓ₂`, `ℓ_p`, `ℓ_∞`, and `D`-norms. -/
noncomputable def toContinuousMultilinearMap (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    _root_.ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EB) EA :=
  let ml : _root_.MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ EB) EA :=
    eA.toLinearMap.compMultilinearMap
      (B.toMultilinearMap.compLinearMap fun _ ↦ eB.symm.toLinearMap)
  have hcont : Continuous ml := by
    let eAC := eA.toContinuousLinearEquiv
    let eBC := eB.toContinuousLinearEquiv
    change Continuous fun u : Fin m → EB ↦
      eAC (fun i ↦ ∑ idx : Fin m → Fin n, B i idx * ∏ k : Fin m, eBC.symm (u k) (idx k))
    fun_prop
  { ml with cont := hcont }

/-- Entrywise evaluation formula for `Tensor1M.toContinuousMultilinearMap`. -/
@[simp, grind =] theorem toContinuousMultilinearMap_apply (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (u : Fin m → EB) :
    B.toContinuousMultilinearMap eA eB u =
      eA (fun i ↦ ∑ idx : Fin m → Fin n, B i idx * ∏ k : Fin m, eB.symm (u k) (idx k)) := by rfl

/-- Diagonal evaluation bridge: `(B.toContinuousMultilinearMap eA eB) (fun _ ↦ x)` equals
`eA (B.contractVec (eB.symm x))`. -/
theorem toContinuousMultilinearMap_diag (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (x : EB) :
    B.toContinuousMultilinearMap eA eB (fun _ ↦ x) = eA (B.contractVec (eB.symm x)) := by rfl

/-- Diagonal evaluation bridge at `eB x`: `(B.toContinuousMultilinearMap eA eB) (fun _ ↦ eB x)`
equals `eA (B.contractVec x)`. -/
theorem toContinuousMultilinearMap_diag_apply (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (x : Fin n → ℝ) :
    B.toContinuousMultilinearMap eA eB (fun _ ↦ eB x) = eA (B.contractVec x) := by
  rw [toContinuousMultilinearMap_diag, LinearEquiv.symm_apply_apply]

/-- `toContinuousMultilinearMap` maps `0` to `0`. -/
@[simp] theorem toContinuousMultilinearMap_zero
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (0 : Tensor1M d m n ℝ).toContinuousMultilinearMap eA eB = 0 := by
  ext u
  simp only [toContinuousMultilinearMap_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_apply]
  exact map_zero eA

/-- `toContinuousMultilinearMap` is additive in `B`. -/
@[simp] theorem toContinuousMultilinearMap_add (B C : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (B + C).toContinuousMultilinearMap eA eB =
      B.toContinuousMultilinearMap eA eB + C.toContinuousMultilinearMap eA eB := by
  ext u
  simp only [toContinuousMultilinearMap_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    _root_.add_apply]
  rw [← map_add]; rfl

/-- `toContinuousMultilinearMap` is homogeneous in `B`. -/
@[simp] theorem toContinuousMultilinearMap_smul (c : ℝ) (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (c • B).toContinuousMultilinearMap eA eB = c • B.toContinuousMultilinearMap eA eB := by
  ext u
  simp only [toContinuousMultilinearMap_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, _root_.smul_apply]
  rw [← map_smul]; rfl

/-- `toContinuousMultilinearMap` respects negation in `B`. -/
@[simp] theorem toContinuousMultilinearMap_neg (B : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (-B).toContinuousMultilinearMap eA eB = -B.toContinuousMultilinearMap eA eB := by
  simpa using toContinuousMultilinearMap_smul (-1 : ℝ) B eA eB

/-- `toContinuousMultilinearMap` respects subtraction in `B`. -/
@[simp] theorem toContinuousMultilinearMap_sub (B C : Tensor1M d m n ℝ)
    (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (B - C).toContinuousMultilinearMap eA eB =
      B.toContinuousMultilinearMap eA eB - C.toContinuousMultilinearMap eA eB := by
  rw [sub_eq_add_neg, toContinuousMultilinearMap_add, toContinuousMultilinearMap_neg,
    ← sub_eq_add_neg]

/-- Covariant symmetry of `B` transfers to permutation invariance of
`B.toContinuousMultilinearMap eA eB`. -/
theorem IsCovSymmetric.toContinuousMultilinearMap_perm {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (π : Equiv.Perm (Fin m)) (u : Fin m → EB) :
    B.toContinuousMultilinearMap eA eB (u ∘ π) = B.toContinuousMultilinearMap eA eB u := by
  simp only [toContinuousMultilinearMap_apply]
  congr 1; funext i
  exact PaperLib.CubicTensor.IsSymmetric.toMultilinearMap_comp_perm (hB i) π
    (fun k ↦ eB.symm (u k))

/-- Diagonal evaluation of `(B.allModeCovProd M).toContinuousMultilinearMap eA eB` at `eB x`. -/
theorem toContinuousMultilinearMap_allModeCovProd_diag (B : Tensor1M d m n ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (x : Fin n → ℝ) :
    (B.allModeCovProd M).toContinuousMultilinearMap eA eB (fun _ ↦ eB x) =
      eA (B.contractVec (Mᵀ *ᵥ x)) := by
  rw [toContinuousMultilinearMap_diag_apply, contractVec_allModeCovProd]

/-- Evaluation of `(B.postMulMatrix N).toContinuousMultilinearMap eA' eB` via `N *ᵥ ·`. -/
theorem toContinuousMultilinearMap_postMulMatrix {d' : ℕ} {EA' : Type*}
    [NormedAddCommGroup EA'] [NormedSpace ℝ EA'] (B : Tensor1M d m n ℝ)
    (N : Matrix (Fin d') (Fin d) ℝ) (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eA' : (Fin d' → ℝ) ≃ₗ[ℝ] EA') (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (u : Fin m → EB) :
    (B.postMulMatrix N).toContinuousMultilinearMap eA' eB u =
      eA' (N *ᵥ eA.symm (B.toContinuousMultilinearMap eA eB u)) := by
  simp only [toContinuousMultilinearMap_apply, LinearEquiv.symm_apply_apply,
    postMulMatrix_apply, Finset.sum_mul]
  change _ = eA' (fun i ↦ ∑ l, N i l * ∑ idx, B l idx * ∏ k, eB.symm (u k) (idx k))
  congr 1; funext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ mul_assoc _ _ _

/-- Induced diagonal operator norm of a real `(1, m)`-tensor `B` relative to coordinate linear
equivalences `eA : (Fin d → ℝ) ≃ₗ[ℝ] EA` and `eB : (Fin n → ℝ) ≃ₗ[ℝ] EB`. -/
noncomputable def inducedNorm (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B : Tensor1M d m n ℝ) : ℝ :=
  PaperLib.ContinuousMultilinearMap.opDiagNorm (B.toContinuousMultilinearMap eA eB)

/-- Definitional formula for `Tensor1M.inducedNorm`. -/
theorem inducedNorm_def (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B : Tensor1M d m n ℝ) :
    inducedNorm eA eB B =
      PaperLib.ContinuousMultilinearMap.opDiagNorm (B.toContinuousMultilinearMap eA eB) := by rfl

/-- Evaluation bound: `‖eA (B.contractVec x)‖ ≤ inducedNorm eA eB B * ‖eB x‖ ^ m`. -/
theorem norm_contractVec_le_inducedNorm (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    ‖eA (B.contractVec x)‖ ≤ inducedNorm eA eB B * ‖eB x‖ ^ m := by
  rw [inducedNorm_def, ← toContinuousMultilinearMap_diag_apply B eA eB x]
  exact PaperLib.ContinuousMultilinearMap.norm_diag_le_opDiagNorm_mul_pow
    (B.toContinuousMultilinearMap eA eB) (eB x)

/-- Unit-ball evaluation bound: if `‖eB x‖ ≤ 1`, then
`‖eA (B.contractVec x)‖ ≤ inducedNorm eA eB B`. -/
theorem norm_contractVec_le_inducedNorm_of_norm_le_one (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) {x : Fin n → ℝ}
    (hx : ‖eB x‖ ≤ 1) : ‖eA (B.contractVec x)‖ ≤ inducedNorm eA eB B :=
  (norm_contractVec_le_inducedNorm eA eB B x).trans
    (mul_le_of_le_one_right
      (PaperLib.ContinuousMultilinearMap.opDiagNorm_nonneg (B.toContinuousMultilinearMap eA eB))
      (pow_le_one₀ (norm_nonneg _) hx))

private lemma image_diag_pred_eq_coord (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) (P : ℝ → Prop) :
    { ‖B.toContinuousMultilinearMap eA eB (fun _ ↦ y)‖ | (y : EB) (_ : P ‖y‖) } =
      { ‖eA (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : P ‖eB x‖) } := by
  ext r; constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨eB.symm y, by simpa using hy, by rw [toContinuousMultilinearMap_diag]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨eB x, hx, by rw [toContinuousMultilinearMap_diag_apply]⟩

/-- Coordinate supremum formula for `Tensor1M.inducedNorm` over `{x : Fin n → ℝ | ‖eB x‖ ≤ 1}`. -/
theorem inducedNorm_eq_sSup (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B : Tensor1M d m n ℝ) :
    inducedNorm eA eB B = sSup { ‖eA (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : ‖eB x‖ ≤ 1) } := by
  rw [inducedNorm_def, PaperLib.ContinuousMultilinearMap.opDiagNorm_def,
    image_diag_pred_eq_coord eA eB B (· ≤ 1)]

/-- Coordinate unit-sphere supremum formula for `Tensor1M.inducedNorm` when `0 < m` and
`0 < n`. -/
theorem inducedNorm_eq_sSup_sphere (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) (hm : 0 < m) (hn : 0 < n) :
    inducedNorm eA eB B = sSup { ‖eA (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : ‖eB x‖ = 1) } := by
  have : Nontrivial EB := nontrivial_of_equiv_fin eB hn
  rw [inducedNorm_def,
    PaperLib.ContinuousMultilinearMap.opDiagNorm_eq_sSup_sphere
      (B.toContinuousMultilinearMap eA eB) hm,
    image_diag_pred_eq_coord eA eB B (· = 1)]

/-- `Tensor1M.inducedNorm` is always nonnegative. -/
theorem inducedNorm_nonneg (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B : Tensor1M d m n ℝ) :
    0 ≤ inducedNorm eA eB B :=
  PaperLib.ContinuousMultilinearMap.opDiagNorm_nonneg (B.toContinuousMultilinearMap eA eB)

/-- Upper bound on `inducedNorm` from a uniform bound on `{x | ‖eB x‖ ≤ 1}`. -/
theorem inducedNorm_le_of_unit_bound (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) {C : ℝ}
    (hB : ∀ x : Fin n → ℝ, ‖eB x‖ ≤ 1 → ‖eA (B.contractVec x)‖ ≤ C) :
    inducedNorm eA eB B ≤ C := by
  refine PaperLib.ContinuousMultilinearMap.opDiagNorm_le_of_unit_bound
    (B.toContinuousMultilinearMap eA eB) fun y hy ↦ ?_
  rw [toContinuousMultilinearMap_diag]; exact hB (eB.symm y) (by simpa using hy)

/-- Upper bound on `inducedNorm` from a homogeneous bound
`‖eA (B.contractVec x)‖ ≤ C * ‖eB x‖ ^ m`. -/
theorem inducedNorm_le_of_bound (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x : Fin n → ℝ, ‖eA (B.contractVec x)‖ ≤ C * ‖eB x‖ ^ m) :
    inducedNorm eA eB B ≤ C := by
  refine PaperLib.ContinuousMultilinearMap.opDiagNorm_le_of_bound
    (B.toContinuousMultilinearMap eA eB) hC fun y ↦ ?_
  rw [toContinuousMultilinearMap_diag]; simpa using hB (eB.symm y)

/-- The induced norm of the zero tensor is zero. -/
@[simp] theorem inducedNorm_zero (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    inducedNorm eA eB (0 : Tensor1M d m n ℝ) = 0 := by simp [inducedNorm_def]

/-- Triangle inequality for `Tensor1M.inducedNorm`. -/
theorem inducedNorm_add_le (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B C : Tensor1M d m n ℝ) :
    inducedNorm eA eB (B + C) ≤ inducedNorm eA eB B + inducedNorm eA eB C := by
  rw [inducedNorm_def, toContinuousMultilinearMap_add]
  exact PaperLib.ContinuousMultilinearMap.opDiagNorm_add_le _ _

/-- Positive homogeneity of `Tensor1M.inducedNorm` under scalar multiplication. -/
theorem inducedNorm_smul (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (c : ℝ) (B : Tensor1M d m n ℝ) :
    inducedNorm eA eB (c • B) = ‖c‖ * inducedNorm eA eB B := by
  rw [inducedNorm_def, toContinuousMultilinearMap_smul]
  exact PaperLib.ContinuousMultilinearMap.opDiagNorm_smul c _

/-- Negation invariance of `Tensor1M.inducedNorm`. -/
@[simp] theorem inducedNorm_neg (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B : Tensor1M d m n ℝ) :
    inducedNorm eA eB (-B) = inducedNorm eA eB B := by simp [inducedNorm_def]

/-- Subadditivity of `Tensor1M.inducedNorm` on differences. -/
theorem inducedNorm_sub_le (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    (B C : Tensor1M d m n ℝ) :
    inducedNorm eA eB (B - C) ≤ inducedNorm eA eB B + inducedNorm eA eB C := by
  rw [inducedNorm_def, toContinuousMultilinearMap_sub]
  exact PaperLib.ContinuousMultilinearMap.opDiagNorm_sub_le _ _

/-- Reverse triangle inequality for `Tensor1M.inducedNorm`. -/
theorem abs_inducedNorm_sub_inducedNorm_le (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B C : Tensor1M d m n ℝ) :
    |inducedNorm eA eB B - inducedNorm eA eB C| ≤ inducedNorm eA eB (B - C) := by
  rw [inducedNorm_def, inducedNorm_def, inducedNorm_def, toContinuousMultilinearMap_sub]
  exact PaperLib.ContinuousMultilinearMap.abs_opDiagNorm_sub_opDiagNorm_le _ _

/-- Sphere attainment in `EB`: when `0 < m` and `0 < n`, there exists `y : EB` with `‖y‖ = 1`
attaining `‖(B.toContinuousMultilinearMap eA eB) (fun _ ↦ y)‖ = inducedNorm eA eB B`. -/
theorem exists_norm_eq_one_inducedNorm (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ y : EB, ‖y‖ = 1 ∧
      ‖B.toContinuousMultilinearMap eA eB (fun _ ↦ y)‖ = inducedNorm eA eB B := by
  have : FiniteDimensional ℝ EB := eB.finiteDimensional
  have : Nontrivial EB := nontrivial_of_equiv_fin eB hn
  exact PaperLib.ContinuousMultilinearMap.exists_norm_diag_eq_opDiagNorm
    (B.toContinuousMultilinearMap eA eB) hm

/-- Coordinate sphere attainment: when `0 < m` and `0 < n`, there exists `x : Fin n → ℝ` with
`‖eB x‖ = 1` attaining `‖eA (B.contractVec x)‖ = inducedNorm eA eB B`. -/
theorem exists_coord_norm_eq_one_inducedNorm (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (B : Tensor1M d m n ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ x : Fin n → ℝ, ‖eB x‖ = 1 ∧ ‖eA (B.contractVec x)‖ = inducedNorm eA eB B := by
  obtain ⟨y, hy1, hy⟩ := exists_norm_eq_one_inducedNorm eA eB B hm hn
  refine ⟨eB.symm y, by simpa using hy1, ?_⟩; rw [← toContinuousMultilinearMap_diag]; exact hy

/-- Definiteness of `Tensor1M.inducedNorm` under covariant symmetry: for `B.IsCovSymmetric`,
`inducedNorm eA eB B = 0` if and only if `B = 0`. -/
theorem inducedNorm_eq_zero_iff (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    inducedNorm eA eB B = 0 ↔ B = 0 := by
  rw [inducedNorm_def,
    PaperLib.ContinuousMultilinearMap.opDiagNorm_eq_zero_iff_of_symmetric
      (B.toContinuousMultilinearMap eA eB) (hB.toContinuousMultilinearMap_perm eA eB)]
  refine ⟨fun hml ↦ hB.eq_zero_of_forall_contractVec_eq_zero fun x ↦ ?_,
    fun h ↦ by subst h; exact toContinuousMultilinearMap_zero eA eB⟩
  apply eA.injective
  rw [map_zero, ← toContinuousMultilinearMap_diag_apply B eA eB x, hml, zero_apply]

/-- Positivity of `Tensor1M.inducedNorm` on nonzero covariantly symmetric `(1, m)`-tensors. -/
theorem inducedNorm_pos_iff (eA : (Fin d → ℝ) ≃ₗ[ℝ] EA)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    0 < inducedNorm eA eB B ↔ B ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (inducedNorm_nonneg eA eB B), not_iff_not,
    inducedNorm_eq_zero_iff eA eB hB]

end CoordinateBridge

/-! ### Section 5: Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma sum_fin_two_pair {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ idx : Fin 2 → Fin 2, f idx = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private lemma abs_mul_add_mul_le_two {a b c d : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * b + c * d| ≤ 2 := by
  calc |a * b + c * d| ≤ |a * b| + |c * d| := abs_add_le _ _
    _ = |a| * |b| + |c| * |d| := by simp [abs_mul]
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

/-- Covariantly symmetric `(1, 2)`-tensor on `Fin 2` with slices `I₂` and `[[0, 1], [1, 0]]`. -/
def symmWitness : Tensor1M 2 2 2 ℝ :=
  ![CubicTensor.identity 2 2, CubicTensor.symmNonDiagWitness]

/-- Definitional formula for `Tensor1M.symmWitness`. -/
theorem symmWitness_def :
    symmWitness = ![CubicTensor.identity 2 2, CubicTensor.symmNonDiagWitness] := by rfl

/-- Slice evaluation for `Tensor1M.symmWitness`. -/
@[simp, grind =] theorem symmWitness_apply (i : Fin 2) :
    symmWitness i = (![CubicTensor.identity 2 2, CubicTensor.symmNonDiagWitness]) i := by rfl

/-- Nonzero skew-symmetric `(1, 2)`-tensor on `Fin 2` whose diagonal contraction vanishes
identically, demonstrating sharpness of `IsCovSymmetric` in `inducedNorm_eq_zero_iff`. -/
def asymWitness : Tensor1M 2 2 2 ℝ :=
  fun _ idx ↦ if idx 0 = 0 ∧ idx 1 = 1 then 1 else if idx 0 = 1 ∧ idx 1 = 0 then -1 else 0

/-- Definitional formula for `Tensor1M.asymWitness`. -/
theorem asymWitness_def :
    asymWitness = fun _ idx ↦
      if idx 0 = 0 ∧ idx 1 = 1 then 1 else if idx 0 = 1 ∧ idx 1 = 0 then -1 else 0 := by rfl

/-- Entrywise formula for `Tensor1M.asymWitness`. -/
@[simp, grind =] theorem asymWitness_apply (i : Fin 2) (idx : Fin 2 → Fin 2) :
    asymWitness i idx =
      if idx 0 = 0 ∧ idx 1 = 1 then 1 else if idx 0 = 1 ∧ idx 1 = 0 then -1 else 0 := by rfl

/-- `symmWitness` is covariantly symmetric. -/
theorem isCovSymmetric_symmWitness : symmWitness.IsCovSymmetric := by
  rw [isCovSymmetric_iff]; intro i; fin_cases i
  · exact (CubicTensor.isDiagonal_identity 2 2).isSymmetric
  · exact CubicTensor.isSymmetric_symmNonDiagWitness

/-- `asymWitness` is not covariantly symmetric. -/
theorem not_isCovSymmetric_asymWitness : ¬ asymWitness.IsCovSymmetric := by
  intro h
  have h01 := ((isCovSymmetric_iff_perm asymWitness).mp h 0) (Equiv.swap (0 : Fin 2) 1) ![1, 0]
  norm_num [asymWitness_apply] at h01

/-- `asymWitness` is nonzero. -/
theorem asymWitness_ne_zero : asymWitness ≠ 0 := by
  intro h; have h01 := congrFun (congrFun h 0) ![0, 1]; norm_num [asymWitness_apply] at h01

/-- Exact `ℓ_∞`-induced norm `inducedNorm refl refl symmWitness = 2`. -/
theorem inducedNorm_refl_symmWitness :
    inducedNorm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ))
      symmWitness = 2 := by
  refine le_antisymm ?_ ?_
  · refine inducedNorm_le_of_unit_bound _ _ symmWitness fun x hx ↦ ?_
    have hx0 : |x 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hx
    have hx1 : |x 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> dsimp <;> rw [contractVec_apply, symmWitness_apply] <;> dsimp
    · have h0 : (CubicTensor.identity 2 2).homogForm x = x 0 * x 0 + x 1 * x 1 := by
        rw [CubicTensor.homogForm_def, sum_fin_two_pair]; simp [Fin.prod_univ_two]
      rw [h0]; exact abs_mul_add_mul_le_two hx0 hx0 hx1 hx1
    · have h1 : CubicTensor.symmNonDiagWitness.homogForm x = x 0 * x 1 + x 1 * x 0 := by
        rw [CubicTensor.homogForm_def, sum_fin_two_pair]
        simp [Fin.prod_univ_two, CubicTensor.symmNonDiagWitness_apply]
      rw [h1]; exact abs_mul_add_mul_le_two hx0 hx1 hx1 hx0
  · have hx₀ : ‖LinearEquiv.refl ℝ (Fin 2 → ℝ) ![1, 1]‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_; fin_cases i <;> simp
    have hval : symmWitness.contractVec ![1, 1] 0 = 2 := by
      rw [contractVec_apply, CubicTensor.homogForm_def, sum_fin_two_pair]
      simp [Fin.prod_univ_two]; norm_num
    calc (2 : ℝ) = ‖LinearEquiv.refl ℝ (Fin 2 → ℝ) (symmWitness.contractVec ![1, 1]) 0‖ := by
          rw [LinearEquiv.refl_apply, hval, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖LinearEquiv.refl ℝ (Fin 2 → ℝ) (symmWitness.contractVec ![1, 1])‖ :=
          norm_le_pi_norm _ 0
      _ ≤ inducedNorm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ))
          symmWitness :=
          norm_contractVec_le_inducedNorm_of_norm_le_one _ _ symmWitness hx₀

/-- `asymWitness` has zero induced norm despite being nonzero (since it is not covariantly
symmetric). -/
theorem inducedNorm_refl_asymWitness :
    inducedNorm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ))
      asymWitness = 0 := by
  refine le_antisymm ?_ (inducedNorm_nonneg _ _ asymWitness)
  refine inducedNorm_le_of_unit_bound _ _ asymWitness fun x _ ↦ ?_
  have hzero : asymWitness.contractVec x = 0 := by
    funext i
    rw [contractVec_apply, CubicTensor.homogForm_def, sum_fin_two_pair]
    simp [Fin.prod_univ_two, asymWitness_apply]; ring
  simp [hzero]

/-- Positive non-vacuity witness for `Tensor1M.IsCovSymmetric` on `Fin 2`. -/
theorem exists_isCovSymmetric_two : ∃ B : Tensor1M 2 2 2 ℝ, B.IsCovSymmetric :=
  ⟨symmWitness, isCovSymmetric_symmWitness⟩

/-- Negative witness for `Tensor1M.IsCovSymmetric` on `Fin 2`. -/
theorem exists_not_isCovSymmetric_two : ∃ B : Tensor1M 2 2 2 ℝ, ¬ B.IsCovSymmetric :=
  ⟨asymWitness, not_isCovSymmetric_asymWitness⟩

/-- Non-vacuity witness of a covariantly symmetric `(1, 2)`-tensor on `Fin 2` with strictly
positive induced norm. -/
theorem exists_pos_inducedNorm_two :
    ∃ B : Tensor1M 2 2 2 ℝ, B.IsCovSymmetric ∧
      0 < inducedNorm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ)) B :=
  ⟨symmWitness, isCovSymmetric_symmWitness, by rw [inducedNorm_refl_symmWitness]; norm_num⟩

/-- Sharpness witness: a nonzero non-symmetric `(1, 2)`-tensor on `Fin 2` with induced norm `0`. -/
theorem exists_not_isCovSymmetric_inducedNorm_zero_two :
    ∃ B : Tensor1M 2 2 2 ℝ, ¬ B.IsCovSymmetric ∧ B ≠ 0 ∧
      inducedNorm (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ)) B = 0 :=
  ⟨asymWitness, not_isCovSymmetric_asymWitness, asymWitness_ne_zero, inducedNorm_refl_asymWitness⟩

end Witnesses

end Tensor1M

end PaperLib.TensorNorm
