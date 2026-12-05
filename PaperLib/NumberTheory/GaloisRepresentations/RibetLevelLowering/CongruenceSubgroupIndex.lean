module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Congruence Subgroups, Projective Line Cosets, and Level Degeneracy

Classical congruence-subgroup, projective-line coset, and Diamond quotient theory in `SL(2, ℤ)`
underlying the degeneracy maps `X₀(Np) → X₀(N)` and the Nebentypus character switch in Ribet
level lowering (`\label{subsec:rll-congruence-subgroup-index}`):
1. `GammaUpper0`, `Gamma0Upper0`, `mem_gamma0_iff_dvd`, `gamma0_mul_of_coprime`,
   `transposeInvAut`, `degeneracyConjEquiv`, `degInl`, `degInr`.
2. `ProjLineFp`, `projLineFpEquivOption`, `card_projLineFp`, `quotientUpperBorelEquivProjLineFp`.
3. `elemSubgroup_eq_top`, `surjective_mod_p_on_gamma0`, `relIndex_gamma0_mul_prime`,
   `gamma0CosetEquivFin`, `ramifiedCosetEquivFin`, `relIndex_gamma0_sq_prime_ne_succ`.
4. `diamondQuotientEquiv`, `auxDiamondQuotientEquiv`, `relIndex_gamma0Gamma1Aux_gamma0`.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace NumberTheory.GaloisRepresentations.CongruenceSubgroupIndex

/-! ### Internal `2 × 2` Matrix and Vector Helpers -/

private lemma vec_fin2_ext {R : Type*} (u v : Fin 2 → R) (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma matrix_fin2_ext {R : Type*} (M N : Matrix (Fin 2) (Fin 2) R)
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma sl2_ext {R : Type*} [CommRing R] (A B : SL(2, R))
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B :=
  Matrix.SpecialLinearGroup.ext A B fun i j => by
    fin_cases i
    · fin_cases j
      · exact h00
      · exact h01
    · fin_cases j
      · exact h10
      · exact h11

private lemma sl2_mul_apply {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_mul3_apply {R : Type*} [CommRing R] (A B C : SL(2, R)) (i j : Fin 2) :
    (A * B * C) i j =
      (A i 0 * B 0 0 + A i 1 * B 1 0) * C 0 j + (A i 0 * B 0 1 + A i 1 * B 1 1) * C 1 j := by
  rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]

private lemma sl2_inv_apply_one_zero {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹ : SL(2, R)) 1 0 = -A 1 0 := by
  rw [SL2_inv_expl]
  rfl

private lemma sl2_inv_apply_one_one {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹ : SL(2, R)) 1 1 = A 0 0 := by
  rw [SL2_inv_expl]
  rfl

private lemma sl2_inv_apply_zero_one {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹ : SL(2, R)) 0 1 = -A 0 1 := by
  rw [SL2_inv_expl]
  rfl

private lemma mulVec_fin2_zero {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) : (M *ᵥ v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_fin2_one {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) : (M *ᵥ v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl2_det_expl {R : Type*} [CommRing R] (A : SL(2, R)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h : Matrix.det (A : Matrix (Fin 2) (Fin 2) R) = 1 := A.prop
  rwa [Matrix.det_fin_two] at h

/-! ### 1. Hecke Subgroups `Γ₀(N)`, `Γ⁰(p)`, `Γ₀⁰(N, p)`, and Degeneracy Embeddings -/

/-- Upper-triangular Hecke subgroup `Γ⁰(p) = { A ∈ SL(2, ℤ) | (A 0 1 : ZMod p) = 0 }`. -/
def GammaUpper0 (p : ℕ) : Subgroup SL(2, ℤ) where
  carrier := { A : SL(2, ℤ) | ((A 0 1 : ℤ) : ZMod p) = 0 }
  one_mem' := Int.cast_zero
  mul_mem' {A B} hA hB := by
    change ((A 0 1 : ℤ) : ZMod p) = 0 at hA
    change ((B 0 1 : ℤ) : ZMod p) = 0 at hB
    change (((A * B) 0 1 : ℤ) : ZMod p) = 0
    rw [sl2_mul_apply]
    push_cast
    rw [hA, hB]
    ring
  inv_mem' {A} hA := by
    change ((A 0 1 : ℤ) : ZMod p) = 0 at hA
    change (((A⁻¹ : SL(2, ℤ)) 0 1 : ℤ) : ZMod p) = 0
    rw [sl2_inv_apply_zero_one, Int.cast_neg, hA, neg_zero]

/-- Mixed double-level congruence subgroup `Γ₀⁰(N, p) = Γ₀(N) ⊓ Γ⁰(p) ≤ SL(2, ℤ)`. -/
def Gamma0Upper0 (N p : ℕ) : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma0 N ⊓ GammaUpper0 p

/-- Membership in `GammaUpper0 p` is vanishing of the `(0, 1)` entry modulo `p`. -/
theorem mem_gammaUpper0_iff {p : ℕ} {A : SL(2, ℤ)} :
    A ∈ GammaUpper0 p ↔ ((A 0 1 : ℤ) : ZMod p) = 0 := Iff.rfl

/-- Membership in `Gamma0Upper0 N p` is membership in both `Gamma0 N` and `GammaUpper0 p`. -/
theorem mem_gamma0Upper0_iff {N p : ℕ} {A : SL(2, ℤ)} :
    A ∈ Gamma0Upper0 N p ↔ A ∈ CongruenceSubgroup.Gamma0 N ∧ A ∈ GammaUpper0 p := Iff.rfl

/-- Integer divisibility characterization of `Gamma0 N`: `A ∈ Γ₀(N)` iff `(N : ℤ) ∣ A 1 0`. -/
theorem mem_gamma0_iff_dvd (N : ℕ) (A : SL(2, ℤ)) :
    A ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ A 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Integer divisibility characterization of `GammaUpper0 p`: `A ∈ Γ⁰(p)` iff `(p : ℤ) ∣ A 0 1`. -/
theorem mem_gammaUpper0_iff_dvd (p : ℕ) (A : SL(2, ℤ)) :
    A ∈ GammaUpper0 p ↔ (p : ℤ) ∣ A 0 1 := by
  rw [mem_gammaUpper0_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Integer divisibility characterization of `Gamma0Upper0 N p`. -/
theorem mem_gamma0Upper0_iff_dvd (N p : ℕ) (A : SL(2, ℤ)) :
    A ∈ Gamma0Upper0 N p ↔ (N : ℤ) ∣ A 1 0 ∧ (p : ℤ) ∣ A 0 1 := by
  rw [mem_gamma0Upper0_iff, mem_gamma0_iff_dvd, mem_gammaUpper0_iff_dvd]

/-- Level antitonicity of `Γ₀`: if `M ∣ N`, then `Γ₀(N) ≤ Γ₀(M)`. -/
theorem gamma0_antitone {M N : ℕ} (h : M ∣ N) :
    CongruenceSubgroup.Gamma0 N ≤ CongruenceSubgroup.Gamma0 M := fun A hA =>
  (mem_gamma0_iff_dvd M A).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr h)
    ((mem_gamma0_iff_dvd N A).mp hA))

/-- Level antitonicity of `Γ⁰`: if `q ∣ p`, then `Γ⁰(p) ≤ Γ⁰(q)`. -/
theorem gammaUpper0_antitone {q p : ℕ} (h : q ∣ p) :
    GammaUpper0 p ≤ GammaUpper0 q := fun A hA =>
  (mem_gammaUpper0_iff_dvd q A).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr h)
    ((mem_gammaUpper0_iff_dvd p A).mp hA))

/-- Intersection law for `Γ₀` at general levels: `Γ₀(lcm M N) = Γ₀(M) ⊓ Γ₀(N)`. -/
theorem gamma0_lcm_eq_inf (M N : ℕ) :
    CongruenceSubgroup.Gamma0 (Nat.lcm M N) =
      CongruenceSubgroup.Gamma0 M ⊓ CongruenceSubgroup.Gamma0 N := by
  ext A
  simp only [Subgroup.mem_inf, mem_gamma0_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- Coprime intersection law for `Γ₀`: when `Nat.Coprime N p`, `Γ₀(Np) = Γ₀(N) ⊓ Γ₀(p)`. -/
theorem gamma0_mul_of_coprime {N p : ℕ} (hcop : Nat.Coprime N p) :
    CongruenceSubgroup.Gamma0 (N * p) =
      CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma0 p := by
  rw [← hcop.lcm_eq_mul, gamma0_lcm_eq_inf]

private lemma sl2_transpose_apply {R : Type*} [CommRing R] (A : SL(2, R)) (i j : Fin 2) :
    (SpecialLinearGroup.transpose A) i j = A j i := rfl

private lemma sl2_transpose_mul {R : Type*} [CommRing R] (A B : SL(2, R)) :
    SpecialLinearGroup.transpose (A * B) =
      SpecialLinearGroup.transpose B * SpecialLinearGroup.transpose A :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    rw [sl2_transpose_apply, sl2_mul_apply, sl2_mul_apply, sl2_transpose_apply,
      sl2_transpose_apply, sl2_transpose_apply, sl2_transpose_apply]
    ring

private lemma sl2_transpose_inv {R : Type*} [CommRing R] (A : SL(2, R)) :
    SpecialLinearGroup.transpose A⁻¹ = (SpecialLinearGroup.transpose A)⁻¹ :=
  mul_left_cancel (by
    rw [← sl2_transpose_mul, inv_mul_cancel, mul_inv_cancel]
    exact sl2_ext _ _ rfl rfl rfl rfl)

/-- The involutive contragredient-transpose group automorphism `A ↦ (Aᵀ)⁻¹` of `SL(2, ℤ)`. -/
def transposeInvAut : SL(2, ℤ) ≃* SL(2, ℤ) where
  toFun A := (SpecialLinearGroup.transpose A)⁻¹
  invFun A := (SpecialLinearGroup.transpose A)⁻¹
  left_inv A := by
    dsimp only
    rw [← sl2_transpose_inv, inv_inv]
    exact Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl
  right_inv A := by
    dsimp only
    rw [← sl2_transpose_inv, inv_inv]
    exact Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl
  map_mul' A B := by rw [sl2_transpose_mul, _root_.mul_inv_rev]

/-- `transposeInvAut` is an involution on `SL(2, ℤ)`. -/
theorem transposeInvAut_involutive : Function.Involutive transposeInvAut := fun A => by
  change (SpecialLinearGroup.transpose (SpecialLinearGroup.transpose A)⁻¹)⁻¹ = A
  rw [← sl2_transpose_inv, inv_inv]
  exact Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl

private lemma transposeInvAut_one_zero (A : SL(2, ℤ)) : (transposeInvAut A) 1 0 = -A 0 1 := by
  change ((SpecialLinearGroup.transpose A)⁻¹ : SL(2, ℤ)) 1 0 = -A 0 1
  rw [sl2_inv_apply_one_zero, sl2_transpose_apply]

private lemma transposeInvAut_zero_one (A : SL(2, ℤ)) : (transposeInvAut A) 0 1 = -A 1 0 := by
  change ((SpecialLinearGroup.transpose A)⁻¹ : SL(2, ℤ)) 0 1 = -A 1 0
  rw [sl2_inv_apply_zero_one, sl2_transpose_apply]

/-- The contragredient-transpose automorphism maps `Γ⁰(p)` onto `Γ₀(p)`. -/
theorem map_transposeInvAut_gammaUpper0 (p : ℕ) :
    (GammaUpper0 p).map transposeInvAut.toMonoidHom = CongruenceSubgroup.Gamma0 p := by
  ext B
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [mem_gammaUpper0_iff_dvd] at hA
    rw [mem_gamma0_iff_dvd]
    change (p : ℤ) ∣ (transposeInvAut A) 1 0
    rw [transposeInvAut_one_zero]
    exact dvd_neg.mpr hA
  · intro hB
    refine ⟨transposeInvAut B, ?_, transposeInvAut_involutive B⟩
    rw [mem_gamma0_iff_dvd] at hB
    rw [mem_gammaUpper0_iff_dvd, transposeInvAut_zero_one]
    exact dvd_neg.mpr hB

/-- Forward `p`-degeneracy matrix map `Γ₀⁰(N, p) → Γ₀(Np)`. -/
def degeneracyConj (N p : ℕ) (A : Gamma0Upper0 N p) :
    CongruenceSubgroup.Gamma0 (N * p) :=
  let g : SL(2, ℤ) := ⟨Matrix.of ![![A.1 0 0, A.1 0 1 / (p : ℤ)], ![(p : ℤ) * A.1 1 0, A.1 1 1]],
    by
      have hp : (p : ℤ) ∣ A.1 0 1 := (mem_gamma0Upper0_iff_dvd N p A.1).mp A.2 |>.2
      have hmul : (p : ℤ) * (A.1 0 1 / (p : ℤ)) = A.1 0 1 := Int.mul_ediv_cancel' hp
      have hdet := sl2_det_expl A.1
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet - A.1 1 0 * hmul⟩
  ⟨g, by
    rw [mem_gamma0_iff_dvd]
    have hN : (N : ℤ) ∣ A.1 1 0 := (mem_gamma0Upper0_iff_dvd N p A.1).mp A.2 |>.1
    change ((N * p : ℕ) : ℤ) ∣ (p : ℤ) * A.1 1 0
    rw [Nat.cast_mul, mul_comm (N : ℤ) (p : ℤ)]
    exact mul_dvd_mul_left (p : ℤ) hN⟩

/-- Inverse `p`-degeneracy matrix map `Γ₀(Np) → Γ₀⁰(N, p)`. -/
def degeneracyConjInv (N p : ℕ) [NeZero p] (B : CongruenceSubgroup.Gamma0 (N * p)) :
    Gamma0Upper0 N p :=
  let g : SL(2, ℤ) := ⟨Matrix.of ![![B.1 0 0, (p : ℤ) * B.1 0 1], ![B.1 1 0 / (p : ℤ), B.1 1 1]],
    by
      have hNp : ((N * p : ℕ) : ℤ) ∣ B.1 1 0 := (mem_gamma0_iff_dvd (N * p) B.1).mp B.2
      have hp : (p : ℤ) ∣ B.1 1 0 := dvd_trans ⟨(N : ℤ), by rw [Nat.cast_mul, mul_comm]⟩ hNp
      have hmul : (p : ℤ) * (B.1 1 0 / (p : ℤ)) = B.1 1 0 := Int.mul_ediv_cancel' hp
      have hdet := sl2_det_expl B.1
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet - B.1 0 1 * hmul⟩
  ⟨g, by
    rw [mem_gamma0Upper0_iff_dvd]
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    obtain ⟨k, hk⟩ := (mem_gamma0_iff_dvd (N * p) B.1).mp B.2
    refine ⟨⟨k, ?_⟩, dvd_mul_right (p : ℤ) (B.1 0 1)⟩
    change B.1 1 0 / (p : ℤ) = (N : ℤ) * k
    have hk' : B.1 1 0 = (p : ℤ) * ((N : ℤ) * k) := by
      rw [hk, Nat.cast_mul]
      ring
    rw [hk', Int.mul_ediv_cancel_left _ hp0]⟩

/-- The diagonal scaling matrix `diag(1, p) ∈ GL(2, ℚ)` for `p ≠ 0`. -/
def diagOneP (p : ℕ) [NeZero p] : GL (Fin 2) ℚ where
  val := Matrix.of ![![1, 0], ![0, (p : ℚ)]]
  inv := Matrix.of ![![1, 0], ![0, (p : ℚ)⁻¹]]
  val_inv := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    refine matrix_fin2_ext _ _ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hp]
  inv_val := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    refine matrix_fin2_ext _ _ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hp]

private lemma gl2_mul3_apply (X Y Z : GL (Fin 2) ℚ) (i j : Fin 2) :
    ((X * Y * Z : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (X.val i 0 * Y.val 0 0 + X.val i 1 * Y.val 1 0) * Z.val 0 j +
        (X.val i 0 * Y.val 0 1 + X.val i 1 * Y.val 1 1) * Z.val 1 j := by
  change (X.val * Y.val * Z.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]

private lemma mapGL_rat_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (g i j : ℚ) := rfl

private lemma mapGLRat_degeneracyConj_aux (N p : ℕ) [NeZero p] (A : Gamma0Upper0 N p) :
    diagOneP p * Matrix.SpecialLinearGroup.mapGL ℚ A.1 * (diagOneP p)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℚ (degeneracyConj N p A).1 := by
  have hp_dvd : (p : ℤ) ∣ A.1 0 1 := (mem_gamma0Upper0_iff_dvd N p A.1).mp A.2 |>.2
  have hmul_int : (p : ℤ) * (A.1 0 1 / (p : ℤ)) = A.1 0 1 := Int.mul_ediv_cancel' hp_dvd
  have hmul_rat : (p : ℚ) * ((A.1 0 1 / (p : ℤ) : ℤ) : ℚ) = (A.1 0 1 : ℚ) := by
    have hc := congrArg (Int.cast : ℤ → ℚ) hmul_int
    push_cast at hc
    exact hc
  have hp_inv : (p : ℚ) * (p : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p))
  refine Units.ext (matrix_fin2_ext _ _ ?_ ?_ ?_ ?_)
  · rw [gl2_mul3_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply,
      mapGL_rat_apply]
    change (1 * (A.1 0 0 : ℚ) + 0 * (A.1 1 0 : ℚ)) * 1 +
      (1 * (A.1 0 1 : ℚ) + 0 * (A.1 1 1 : ℚ)) * 0 = (A.1 0 0 : ℚ)
    ring
  · rw [gl2_mul3_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply,
      mapGL_rat_apply]
    change (1 * (A.1 0 0 : ℚ) + 0 * (A.1 1 0 : ℚ)) * 0 +
      (1 * (A.1 0 1 : ℚ) + 0 * (A.1 1 1 : ℚ)) * (p : ℚ)⁻¹ = ((A.1 0 1 / (p : ℤ) : ℤ) : ℚ)
    linear_combination -(p : ℚ)⁻¹ * hmul_rat + ((A.1 0 1 / (p : ℤ) : ℤ) : ℚ) * hp_inv
  · rw [gl2_mul3_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply,
      mapGL_rat_apply]
    change (0 * (A.1 0 0 : ℚ) + (p : ℚ) * (A.1 1 0 : ℚ)) * 1 +
      (0 * (A.1 0 1 : ℚ) + (p : ℚ) * (A.1 1 1 : ℚ)) * 0 = (((p : ℤ) * A.1 1 0 : ℤ) : ℚ)
    push_cast
    ring
  · rw [gl2_mul3_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply, mapGL_rat_apply,
      mapGL_rat_apply]
    change (0 * (A.1 0 0 : ℚ) + (p : ℚ) * (A.1 1 0 : ℚ)) * 0 +
      (0 * (A.1 0 1 : ℚ) + (p : ℚ) * (A.1 1 1 : ℚ)) * (p : ℚ)⁻¹ = (A.1 1 1 : ℚ)
    linear_combination (A.1 1 1 : ℚ) * hp_inv

/-- Exact group isomorphism `Γ₀⁰(N, p) ≃* Γ₀(Np)` induced by conjugation with `diag(1, p)`. -/
def degeneracyConjEquiv (N p : ℕ) [NeZero p] :
    Gamma0Upper0 N p ≃* CongruenceSubgroup.Gamma0 (N * p) where
  toFun := degeneracyConj N p
  invFun := degeneracyConjInv N p
  left_inv A := by
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hp_dvd : (p : ℤ) ∣ A.1 0 1 := (mem_gamma0Upper0_iff_dvd N p A.1).mp A.2 |>.2
    exact Subtype.ext (sl2_ext _ _ rfl (Int.mul_ediv_cancel' hp_dvd)
      (Int.mul_ediv_cancel_left (A.1 1 0) hp0) rfl)
  right_inv B := by
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hNp : ((N * p : ℕ) : ℤ) ∣ B.1 1 0 := (mem_gamma0_iff_dvd (N * p) B.1).mp B.2
    have hp_dvd : (p : ℤ) ∣ B.1 1 0 := dvd_trans ⟨(N : ℤ), by rw [Nat.cast_mul, mul_comm]⟩ hNp
    exact Subtype.ext (sl2_ext _ _ rfl (Int.mul_ediv_cancel_left (B.1 0 1) hp0)
      (Int.mul_ediv_cancel' hp_dvd) rfl)
  map_mul' A₁ A₂ := by
    refine Subtype.ext ((Matrix.SpecialLinearGroup.mapGL_inj (S := ℚ) _ _).mp ?_)
    rw [← mapGLRat_degeneracyConj_aux N p (A₁ * A₂)]
    change diagOneP p * Matrix.SpecialLinearGroup.mapGL ℚ (A₁.1 * A₂.1) * (diagOneP p)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℚ ((degeneracyConj N p A₁).1 * (degeneracyConj N p A₂).1)
    rw [map_mul, map_mul, ← mapGLRat_degeneracyConj_aux N p A₁,
      ← mapGLRat_degeneracyConj_aux N p A₂]
    group

/-- Evaluation of `degeneracyConjEquiv` equals `degeneracyConj`. -/
@[simp]
theorem degeneracyConjEquiv_apply (N p : ℕ) [NeZero p] (A : Gamma0Upper0 N p) :
    degeneracyConjEquiv N p A = degeneracyConj N p A := rfl

/-- Evaluation of `(degeneracyConjEquiv N p).symm` equals `degeneracyConjInv`. -/
@[scoped simp]
theorem degeneracyConjEquiv_symm_apply (N p : ℕ) [NeZero p]
    (B : CongruenceSubgroup.Gamma0 (N * p)) :
    (degeneracyConjEquiv N p).symm B = degeneracyConjInv N p B := rfl

/-- Inside `GL(2, ℚ)`, `degeneracyConjEquiv N p A` is conjugation of `A` by `diagOneP p`. -/
theorem mapGLRat_degeneracyConjEquiv (N p : ℕ) [NeZero p] (A : Gamma0Upper0 N p) :
    diagOneP p * Matrix.SpecialLinearGroup.mapGL ℚ A.1 * (diagOneP p)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℚ (degeneracyConjEquiv N p A).1 :=
  mapGLRat_degeneracyConj_aux N p A

/-- First degeneracy group embedding `ι₁ : Γ₀(Np) →* Γ₀(N)` given by subgroup inclusion. -/
def degInl (N p : ℕ) : CongruenceSubgroup.Gamma0 (N * p) →* CongruenceSubgroup.Gamma0 N :=
  Subgroup.inclusion (gamma0_antitone (Nat.dvd_mul_right N p))

/-- Second degeneracy group embedding `ι₂ : Γ₀(Np) →* Γ₀(N)` via `degeneracyConjEquiv.symm`. -/
def degInr (N p : ℕ) [NeZero p] :
    CongruenceSubgroup.Gamma0 (N * p) →* CongruenceSubgroup.Gamma0 N :=
  (Subgroup.inclusion (inf_le_left : Gamma0Upper0 N p ≤ CongruenceSubgroup.Gamma0 N)).comp
    (degeneracyConjEquiv N p).symm.toMonoidHom

/-- The first degeneracy embedding `degInl N p` is injective. -/
theorem degInl_injective (N p : ℕ) : Function.Injective (degInl N p) :=
  Subgroup.inclusion_injective (gamma0_antitone (Nat.dvd_mul_right N p))

/-- The second degeneracy embedding `degInr N p` is injective. -/
theorem degInr_injective (N p : ℕ) [NeZero p] : Function.Injective (degInr N p) :=
  (Subgroup.inclusion_injective (inf_le_left : Gamma0Upper0 N p ≤ CongruenceSubgroup.Gamma0 N)).comp
    (degeneracyConjEquiv N p).symm.injective

/-- The range of `degInl N p` inside `Γ₀(N)` is `(Γ₀(Np)).subgroupOf (Γ₀(N))`. -/
theorem range_degInl (N p : ℕ) :
    (degInl N p).range =
      (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N) :=
  Subgroup.inclusion_range (gamma0_antitone (Nat.dvd_mul_right N p))

/-- The range of `degInr N p` inside `Γ₀(N)` is `(Γ₀⁰(N, p)).subgroupOf (Γ₀(N))`. -/
theorem range_degInr (N p : ℕ) [NeZero p] :
    (degInr N p).range = (Gamma0Upper0 N p).subgroupOf (CongruenceSubgroup.Gamma0 N) := by
  ext x
  rw [MonoidHom.mem_range, Subgroup.mem_subgroupOf]
  refine ⟨fun ⟨B, hB⟩ => hB ▸ ((degeneracyConjEquiv N p).symm B).2, fun hx =>
    ⟨degeneracyConjEquiv N p ⟨x.1, hx⟩, Subtype.ext ?_⟩⟩
  change ((degeneracyConjEquiv N p).symm (degeneracyConjEquiv N p ⟨x.1, hx⟩)).1 = x.1
  exact congrArg Subtype.val ((degeneracyConjEquiv N p).symm_apply_apply ⟨x.1, hx⟩)

private lemma not_le_range_degInl_degInr (N p : ℕ) [NeZero p] (hp : 1 < p) :
    ¬ (degInl N p).range ≤ (degInr N p).range := by
  intro hle
  let T : SL(2, ℤ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hT_Np : T ∈ CongruenceSubgroup.Gamma0 (N * p) :=
    (mem_gamma0_iff_dvd (N * p) T).mpr (dvd_zero _)
  have hmem_inl : (⟨T, gamma0_antitone (Nat.dvd_mul_right N p) hT_Np⟩ :
      CongruenceSubgroup.Gamma0 N) ∈ (degInl N p).range := by
    rw [range_degInl, Subgroup.mem_subgroupOf]
    exact hT_Np
  have hmem := hle hmem_inl
  rw [range_degInr, Subgroup.mem_subgroupOf, mem_gamma0Upper0_iff_dvd] at hmem
  have hp_le := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp (by simpa [T] using hmem.2))
  omega

/-- Whenever `1 < p`, `degInl N p` and `degInr N p` have distinct images in `Γ₀(N)`. -/
theorem range_degInl_ne_range_degInr (N p : ℕ) [NeZero p] (hp : 1 < p) :
    (degInl N p).range ≠ (degInr N p).range := fun heq =>
  not_le_range_degInl_degInr N p hp (le_of_eq heq)

/-- Whenever `0 < N` and `1 < p`, neither degeneracy image in `Γ₀(N)` contains the other. -/
theorem not_le_ranges_degInl_degInr {N p : ℕ} [NeZero p] (hN : 0 < N) (hp : 1 < p) :
    ¬ (degInl N p).range ≤ (degInr N p).range ∧
      ¬ (degInr N p).range ≤ (degInl N p).range := by
  refine ⟨not_le_range_degInl_degInr N p hp, fun hle => ?_⟩
  let L : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![(N : ℤ), 1]], by simp [Matrix.det_fin_two]⟩
  have hL_up : L ∈ Gamma0Upper0 N p := (mem_gamma0Upper0_iff_dvd N p L).mpr ⟨dvd_rfl, dvd_zero _⟩
  have hmem_inr : (⟨L, hL_up.1⟩ : CongruenceSubgroup.Gamma0 N) ∈ (degInr N p).range := by
    rw [range_degInr, Subgroup.mem_subgroupOf]
    exact hL_up
  have hmem := hle hmem_inr
  rw [range_degInl, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd] at hmem
  have hle_N := Nat.le_of_dvd hN (Int.ofNat_dvd.mp hmem)
  have hgt_N : N * 1 < N * p := Nat.mul_lt_mul_of_pos_left hp hN
  omega

/-- Specialization of distinctness of degeneracy images under `Nat.Coprime N p` and `1 < p`. -/
theorem range_degInl_ne_range_degInr_of_coprime {N p : ℕ} [NeZero p]
    (_hcop : Nat.Coprime N p) (hp : 1 < p) : (degInl N p).range ≠ (degInr N p).range :=
  range_degInl_ne_range_degInr N p hp

/-! ### 2. Projective Line `ℙ¹(𝔽ₚ)`, Exact Cardinality `p + 1`, and `SL(2, 𝔽ₚ)` Action -/

/-- Nonzero column vectors of length `2` over `ZMod p`. -/
abbrev NonzeroVecFp (p : ℕ) : Type := { v : Fin 2 → ZMod p // v ≠ 0 }

/-- Projective scaling equivalence relation on `NonzeroVecFp p` by `(ZMod p)ˣ`. -/
def projLineSetoid (p : ℕ) : Setoid (NonzeroVecFp p) where
  r v₁ v₂ := ∃ u : (ZMod p)ˣ, (u : ZMod p) • v₁.1 = v₂.1
  iseqv := by
    refine ⟨fun _ => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro _ _ ⟨u, hu⟩
      exact ⟨u⁻¹, by rw [← hu, smul_smul, Units.inv_mul, one_smul]⟩
    · rintro _ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      exact ⟨u₂ * u₁, by rw [Units.val_mul, mul_smul, hu₁, hu₂]⟩

/-- Local `Setoid` instance on `NonzeroVecFp p`. -/
local instance instSetoidNonzeroVecFp (p : ℕ) : Setoid (NonzeroVecFp p) := projLineSetoid p

/-- Projective line `ℙ¹(ℤ/pℤ)` (`ℙ¹(𝔽ₚ)` for prime `p`) as `NonzeroVecFp p` modulo `(ZMod p)ˣ`. -/
def ProjLineFp (p : ℕ) : Type := Quotient (projLineSetoid p)

/-- Homogeneous coordinate projection `NonzeroVecFp p → ProjLineFp p`. -/
def mkProjLine {p : ℕ} (v : NonzeroVecFp p) : ProjLineFp p := Quotient.mk (projLineSetoid p) v

/-- Left matrix-vector action of `SL(2, ZMod p)` on `NonzeroVecFp p`. -/
def sl2ActVec {p : ℕ} (A : SL(2, ZMod p)) (v : NonzeroVecFp p) : NonzeroVecFp p :=
  ⟨(A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v.1, fun hzero => v.2 (by
    have hinv : ((A⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ
        ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v.1) = v.1 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [hzero, Matrix.mulVec_zero] at hinv
    exact hinv.symm)⟩

/-- Scoped scalar multiplication of `SL(2, ZMod p)` on `ProjLineFp p`. -/
scoped instance instSMulSL2ProjLineFp (p : ℕ) : SMul (SL(2, ZMod p)) (ProjLineFp p) where
  smul A := Quotient.map (sa := projLineSetoid p) (sb := projLineSetoid p) (sl2ActVec A) (by
    rintro v₁ v₂ ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : ZMod p) • ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v₁.1) =
      (A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v₂.1
    rw [← hu, Matrix.mulVec_smul])

private lemma projLine_smul_mk {p : ℕ} (A : SL(2, ZMod p)) (v : NonzeroVecFp p) :
    A • mkProjLine v = mkProjLine (sl2ActVec A v) := rfl

/-- Scoped `MulAction` of `SL(2, ZMod p)` on `ProjLineFp p`. -/
scoped instance instMulActionSL2ProjLineFp (p : ℕ) :
    MulAction (SL(2, ZMod p)) (ProjLineFp p) where
  one_smul z := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    refine Quotient.sound ⟨1, ?_⟩
    change (1 : ZMod p) • (((1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v.1) = v.1
    rw [one_smul, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  mul_smul A B z := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    refine Quotient.sound ⟨1, ?_⟩
    change (1 : ZMod p) • (((A * B : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v.1) =
      (A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ((B : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v.1)
    rw [one_smul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Scoped `MulAction` of `SL(2, ℤ)` on `ProjLineFp p` via modulo-`p` reduction. -/
scoped instance instMulActionSL2ZProjLineFp (p : ℕ) : MulAction SL(2, ℤ) (ProjLineFp p) :=
  MulAction.compHom (ProjLineFp p) (SpecialLinearGroup.map (Int.castRingHom (ZMod p)))

/-- The standard basepoint at infinity `∞ = [1 : 0] ∈ ℙ¹(𝔽ₚ)`. -/
def inftyProjLine (p : ℕ) [Fact p.Prime] : ProjLineFp p :=
  mkProjLine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩

/-- The affine point `[x : 1] ∈ ℙ¹(𝔽ₚ)` associated to `x : ZMod p`. -/
def affineProjLine (p : ℕ) [Fact p.Prime] (x : ZMod p) : ProjLineFp p :=
  mkProjLine ⟨![x, 1], fun h => one_ne_zero (congrFun h 1)⟩

/-- Coordinate chart map `ℙ¹(𝔽ₚ) → Option (ZMod p)` (`[1 : 0] ↦ none`, `[x : 1] ↦ some x`). -/
def projLineToOption (p : ℕ) [Fact p.Prime] : ProjLineFp p → Option (ZMod p) :=
  Quotient.lift (fun v : NonzeroVecFp p => if v.1 1 = 0 then none else some (v.1 0 / v.1 1)) (by
    rintro v₁ v₂ ⟨u, hu⟩
    have hu0 : (u : ZMod p) ≠ 0 := Units.ne_zero u
    have hv0 : v₂.1 0 = (u : ZMod p) * v₁.1 0 := (congrFun hu 0).symm
    have hv1 : v₂.1 1 = (u : ZMod p) * v₁.1 1 := (congrFun hu 1).symm
    by_cases h1 : v₁.1 1 = 0
    · have h2 : v₂.1 1 = 0 := by rw [hv1, h1, mul_zero]
      simp [h1, h2]
    · simp [h1, hv0, hv1, hu0, mul_div_mul_left _ _ hu0])

/-- Inverse chart map `Option (ZMod p) → ℙ¹(𝔽ₚ)` (`none ↦ ∞`, `some x ↦ [x : 1]`). -/
def optionToProjLine (p : ℕ) [Fact p.Prime] : Option (ZMod p) → ProjLineFp p
  | none => inftyProjLine p
  | some x => affineProjLine p x

/-- Evaluating `projLineToOption` at `inftyProjLine` gives `none`. -/
@[simp]
theorem projLineToOption_infty (p : ℕ) [Fact p.Prime] :
    projLineToOption p (inftyProjLine p) = none := by
  change (if (![(1 : ZMod p), 0] : Fin 2 → ZMod p) 1 = 0 then none else _) = none
  simp

/-- Evaluating `projLineToOption` at `affineProjLine p x` gives `some x`. -/
@[simp]
theorem projLineToOption_affine (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    projLineToOption p (affineProjLine p x) = some x := by
  change (if (![x, (1 : ZMod p)] : Fin 2 → ZMod p) 1 = 0 then none else
    some ((![x, (1 : ZMod p)] : Fin 2 → ZMod p) 0 / (![x, (1 : ZMod p)] : Fin 2 → ZMod p) 1)) =
    some x
  simp

/-- Evaluating `optionToProjLine` at `none` gives `inftyProjLine p`. -/
@[simp]
theorem optionToProjLine_none (p : ℕ) [Fact p.Prime] :
    optionToProjLine p none = inftyProjLine p := rfl

/-- Evaluating `optionToProjLine` at `some x` gives `affineProjLine p x`. -/
@[simp]
theorem optionToProjLine_some (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    optionToProjLine p (some x) = affineProjLine p x := rfl

/-- Explicit affine-infinity equivalence `ℙ¹(𝔽ₚ) ≃ Option (ZMod p)` for prime `p`. -/
def projLineFpEquivOption (p : ℕ) [Fact p.Prime] : ProjLineFp p ≃ Option (ZMod p) where
  toFun := projLineToOption p
  invFun := optionToProjLine p
  left_inv z := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    by_cases h1 : v.1 1 = 0
    · have h0 : v.1 0 ≠ 0 := fun h0 => v.2 (vec_fin2_ext v.1 0 h0 h1)
      have hchart : projLineToOption p ⟦v⟧ = none := by
        change (if v.1 1 = 0 then none else _) = none
        simp [h1]
      rw [hchart, optionToProjLine_none]
      exact Quotient.sound ⟨Units.mk0 (v.1 0) h0, vec_fin2_ext _ _ (by simp) (by simp [h1])⟩
    · have hchart : projLineToOption p ⟦v⟧ = some (v.1 0 / v.1 1) := by
        change (if v.1 1 = 0 then none else some (v.1 0 / v.1 1)) = some (v.1 0 / v.1 1)
        simp [h1]
      rw [hchart, optionToProjLine_some]
      exact Quotient.sound ⟨Units.mk0 (v.1 1) h1,
        vec_fin2_ext _ _ (by simp [mul_div_cancel₀ _ h1]) (by simp)⟩
  right_inv
    | none => projLineToOption_infty p
    | some x => projLineToOption_affine p x

/-- Scoped `Fintype` instance on `ProjLineFp p` for prime `p`. -/
scoped instance instFintypeProjLineFp (p : ℕ) [Fact p.Prime] : Fintype (ProjLineFp p) :=
  Fintype.ofEquiv (Option (ZMod p)) (projLineFpEquivOption p).symm

/-- Scoped `DecidableEq` instance on `ProjLineFp p` for prime `p`. -/
scoped instance instDecidableEqProjLineFp (p : ℕ) [Fact p.Prime] : DecidableEq (ProjLineFp p) :=
  Equiv.decidableEq (projLineFpEquivOption p)

/-- Exact cardinality of the projective line `ℙ¹(𝔽ₚ)`: `|ℙ¹(𝔽ₚ)| = p + 1`. -/
theorem card_projLineFp (p : ℕ) [Fact p.Prime] : Fintype.card (ProjLineFp p) = p + 1 := by
  rw [Fintype.card_congr (projLineFpEquivOption p), Fintype.card_option, ZMod.card p]

/-- Concrete check of `|ℙ¹(𝔽₂)| = 3`. -/
theorem card_projLineFp_two : Nat.card (ProjLineFp 2) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_eq_fintype_card, card_projLineFp 2]

/-- Concrete check of `|ℙ¹(𝔽₃)| = 4`. -/
theorem card_projLineFp_three : Nat.card (ProjLineFp 3) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_eq_fintype_card, card_projLineFp 3]

/-- Concrete check of `|ℙ¹(𝔽₅)| = 6`. -/
theorem card_projLineFp_five : Nat.card (ProjLineFp 5) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.card_eq_fintype_card, card_projLineFp 5]

/-- The standard upper-triangular Borel subgroup `B(ℤ/pℤ) = { A ∈ SL(2, ZMod p) | A 1 0 = 0 }`. -/
def upperBorelModP (p : ℕ) : Subgroup (SL(2, ZMod p)) where
  carrier := { A : SL(2, ZMod p) | A 1 0 = 0 }
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    rw [sl2_mul_apply, hA, hB]
    ring
  inv_mem' {A} hA := by
    change A 1 0 = 0 at hA
    change (A⁻¹ : SL(2, ZMod p)) 1 0 = 0
    rw [sl2_inv_apply_one_zero, hA, neg_zero]

/-- Membership in `upperBorelModP p` is vanishing of the `(1, 0)` entry. -/
theorem mem_upperBorelModP_iff {p : ℕ} {A : SL(2, ZMod p)} :
    A ∈ upperBorelModP p ↔ A 1 0 = 0 := Iff.rfl

/-- Every point of `ProjLineFp p` lies in the `SL(2, ZMod p)`-orbit of `inftyProjLine p`. -/
theorem sl2_exists_smul_inftyProjLine (p : ℕ) [Fact p.Prime] (z : ProjLineFp p) :
    ∃ g : SL(2, ZMod p), g • inftyProjLine p = z := by
  obtain ⟨o, rfl⟩ := (projLineFpEquivOption p).symm.surjective z
  change ∃ g : SL(2, ZMod p), g • inftyProjLine p = optionToProjLine p o
  cases o with
  | none => exact ⟨1, one_smul (SL(2, ZMod p)) (inftyProjLine p)⟩
  | some x =>
    let gx : SL(2, ZMod p) := ⟨Matrix.of ![![x, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩
    refine ⟨gx, ?_⟩
    rw [optionToProjLine_some, inftyProjLine, projLine_smul_mk, affineProjLine]
    refine Quotient.sound ⟨1, vec_fin2_ext _ _ ?_ ?_⟩
    · change (1 : ZMod p) * ((gx : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0]) 0 = x
      simp [mulVec_fin2_zero, gx]
    · change (1 : ZMod p) * ((gx : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0]) 1 = 1
      simp [mulVec_fin2_one, gx]

/-- Transitivity of the `SL(2, ZMod p)` action on `ProjLineFp p` for prime `p`. -/
theorem sl2_projLineFp_transitive (p : ℕ) [Fact p.Prime] (z₁ z₂ : ProjLineFp p) :
    ∃ g : SL(2, ZMod p), g • z₁ = z₂ := by
  obtain ⟨g₁, rfl⟩ := sl2_exists_smul_inftyProjLine p z₁
  obtain ⟨g₂, rfl⟩ := sl2_exists_smul_inftyProjLine p z₂
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- Scoped `MulAction.IsPretransitive` instance for `SL(2, ZMod p)` on `ProjLineFp p`. -/
scoped instance instIsPretransitiveSL2ProjLineFp (p : ℕ) [Fact p.Prime] :
    MulAction.IsPretransitive (SL(2, ZMod p)) (ProjLineFp p) := ⟨sl2_projLineFp_transitive p⟩

/-- A matrix `A ∈ SL(2, ZMod p)` stabilizes `inftyProjLine p` iff `A 1 0 = 0`. -/
theorem mem_stabilizer_inftyProjLine_iff (p : ℕ) [Fact p.Prime] (A : SL(2, ZMod p)) :
    A ∈ MulAction.stabilizer (SL(2, ZMod p)) (inftyProjLine p) ↔ A 1 0 = 0 := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hstab => ?_, fun h10 => ?_⟩
  · rw [inftyProjLine, projLine_smul_mk] at hstab
    obtain ⟨u, hu⟩ := Quotient.exact hstab
    have h1 : (u : ZMod p) * (((A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0]) 1) = 0 :=
      congrFun hu 1
    have hv1 := (mul_eq_zero.mp h1).resolve_left (Units.ne_zero u)
    rw [mulVec_fin2_one] at hv1
    simpa using hv1
  · have hdet := sl2_det_expl A
    have hunit_mul : A 0 0 * A 1 1 = 1 := by rwa [h10, mul_zero, sub_zero] at hdet
    let u : (ZMod p)ˣ := ⟨A 0 0, A 1 1, hunit_mul, mul_comm (A 0 0) (A 1 1) ▸ hunit_mul⟩
    rw [inftyProjLine, projLine_smul_mk]
    refine Quotient.sound ⟨u⁻¹, vec_fin2_ext _ _ ?_ ?_⟩
    · change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) *
          (((A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0]) 0) = 1
      rw [mulVec_fin2_zero]
      change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (A 0 0 * 1 + A 0 1 * 0) = 1
      rw [mul_one, mul_zero, add_zero]
      exact u.inv_mul
    · change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) *
          (((A : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0]) 1) = 0
      rw [mulVec_fin2_one]
      change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (A 1 0 * 1 + A 1 1 * 0) = 0
      rw [h10, zero_mul, mul_zero, add_zero, mul_zero]

/-- The stabilizer of `inftyProjLine p` in `SL(2, ZMod p)` equals `upperBorelModP p`. -/
theorem stabilizer_inftyProjLine_eq_upperBorelModP (p : ℕ) [Fact p.Prime] :
    MulAction.stabilizer (SL(2, ZMod p)) (inftyProjLine p) = upperBorelModP p :=
  Subgroup.ext (mem_stabilizer_inftyProjLine_iff p)

/-- Canonical orbit-stabilizer bijection `(SL(2, ZMod p) ⧸ upperBorelModP p) ≃ ProjLineFp p`. -/
noncomputable def quotientUpperBorelEquivProjLineFp (p : ℕ) [Fact p.Prime] :
    (SL(2, ZMod p) ⧸ upperBorelModP p) ≃ ProjLineFp p :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : SL(2, ZMod p) => g • inftyProjLine p) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ upperBorelModP p := QuotientGroup.leftRel_apply.mp hab
        have hstab : (a⁻¹ * b) • inftyProjLine p = inftyProjLine p :=
          MulAction.mem_stabilizer_iff.mp
            ((mem_stabilizer_inftyProjLine_iff p (a⁻¹ * b)).mpr (mem_upperBorelModP_iff.mp hmem))
        calc
          a • inftyProjLine p = a • ((a⁻¹ * b) • inftyProjLine p) := by rw [hstab]
          _ = (a * (a⁻¹ * b)) • inftyProjLine p := (mul_smul a (a⁻¹ * b) _).symm
          _ = b • inftyProjLine p := by rw [mul_inv_cancel_left]))
    ⟨fun q₁ q₂ hq => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      change a • inftyProjLine p = b • inftyProjLine p at hq
      rw [QuotientGroup.eq, mem_upperBorelModP_iff, ← mem_stabilizer_inftyProjLine_iff,
        MulAction.mem_stabilizer_iff, mul_smul, ← hq, inv_smul_smul],
     fun z => by
      obtain ⟨g, hg⟩ := sl2_exists_smul_inftyProjLine p z
      exact ⟨QuotientGroup.mk g, hg⟩⟩

/-- Exact subgroup index of `upperBorelModP p` in `SL(2, ZMod p)`: `[SL(2, 𝔽ₚ) : B(𝔽ₚ)] = p + 1`. -/
theorem index_upperBorelModP (p : ℕ) [Fact p.Prime] : (upperBorelModP p).index = p + 1 := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientUpperBorelEquivProjLineFp p),
    Nat.card_eq_fintype_card, card_projLineFp p]

/-! ### 3. Elementary Generation, Coprime Mod-`p` Surjectivity, Index `p + 1`, and Sharpness -/

/-- Upper elementary transvection `E₁₂(t) = ![![1, t], ![0, 1]] ∈ SL(2, R)`. -/
def elemE12 {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Lower elementary transvection `E₂₁(t) = ![![1, 0], ![t, 1]] ∈ SL(2, R)`. -/
def elemE21 {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by simp [Matrix.det_fin_two]⟩

/-- The elementary subgroup `E₂(R) ≤ SL(2, R)` generated by all `elemE12 t` and `elemE21 t`. -/
def elemSubgroup (R : Type*) [CommRing R] : Subgroup SL(2, R) :=
  Subgroup.closure (Set.range (elemE12 (R := R)) ∪ Set.range (elemE21 (R := R)))

private lemma sl2_mul_ext {R : Type*} [CommRing R] (A B C : SL(2, R))
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0) (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) :
    A * B = C :=
  sl2_ext _ _ ((sl2_mul_apply A B 0 0).trans h00) ((sl2_mul_apply A B 0 1).trans h01)
    ((sl2_mul_apply A B 1 0).trans h10) ((sl2_mul_apply A B 1 1).trans h11)

private lemma sl2_mul3_ext {R : Type*} [CommRing R] (A B C D : SL(2, R))
    (h00 : (A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 0 +
      (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 0 = D 0 0)
    (h01 : (A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 1 +
      (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 1 = D 0 1)
    (h10 : (A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 0 +
      (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 0 = D 1 0)
    (h11 : (A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 1 +
      (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 1 = D 1 1) : A * B * C = D :=
  sl2_ext _ _ ((sl2_mul3_apply A B C 0 0).trans h00) ((sl2_mul3_apply A B C 0 1).trans h01)
    ((sl2_mul3_apply A B C 1 0).trans h10) ((sl2_mul3_apply A B C 1 1).trans h11)

/-- Additive law for upper elementary transvections: `E₁₂(s) * E₁₂(t) = E₁₂(s + t)`. -/
theorem elemE12_mul {R : Type*} [CommRing R] (s t : R) :
    elemE12 s * elemE12 t = elemE12 (s + t) :=
  sl2_mul_ext _ _ _ (by simp [elemE12]) (by simp [elemE12, add_comm])
    (by simp [elemE12]) (by simp [elemE12])

/-- Additive law for lower elementary transvections: `E₂₁(s) * E₂₁(t) = E₂₁(s + t)`. -/
theorem elemE21_mul {R : Type*} [CommRing R] (s t : R) :
    elemE21 s * elemE21 t = elemE21 (s + t) :=
  sl2_mul_ext _ _ _ (by simp [elemE21]) (by simp [elemE21]) (by simp [elemE21]) (by simp [elemE21])

private lemma elemE12_mem_elemSubgroup {R : Type*} [CommRing R] (t : R) :
    elemE12 t ∈ elemSubgroup R := Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

private lemma elemE21_mem_elemSubgroup {R : Type*} [CommRing R] (t : R) :
    elemE21 t ∈ elemSubgroup R := Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)

/-- Weyl element `w(u) = ![![0, u], ![-u⁻¹, 0]] ∈ SL(2, R)` associated to a unit `u : Rˣ`. -/
def weylElem {R : Type*} [CommRing R] (u : Rˣ) : SL(2, R) :=
  ⟨Matrix.of ![![0, (u : R)], ![-(u⁻¹ : Rˣ), 0]], by simp [Matrix.det_fin_two, Units.mul_inv]⟩

/-- Diagonal element `h(u) = ![![u, 0], ![0, u⁻¹]] ∈ SL(2, R)` associated to a unit `u : Rˣ`. -/
def diagElem {R : Type*} [CommRing R] (u : Rˣ) : SL(2, R) :=
  ⟨Matrix.of ![![(u : R), 0], ![0, (u⁻¹ : Rˣ)]], by simp [Matrix.det_fin_two, Units.mul_inv]⟩

/-- Every Weyl matrix `w(u)` factors as `E₁₂(u) * E₂₁(-u⁻¹) * E₁₂(u)` in `elemSubgroup R`. -/
theorem weylElem_mem_elemSubgroup {R : Type*} [CommRing R] (u : Rˣ) :
    weylElem u ∈ elemSubgroup R := by
  have hfac : elemE12 (u : R) * elemE21 (-(u⁻¹ : Rˣ) : R) * elemE12 (u : R) = weylElem u :=
    sl2_mul3_ext _ _ _ _ (by simp [elemE12, elemE21, weylElem, Units.mul_inv])
      (by simp [elemE12, elemE21, weylElem, Units.mul_inv]) (by simp [elemE12, elemE21, weylElem])
      (by simp [elemE12, elemE21, weylElem, Units.inv_mul])
  rw [← hfac]
  exact mul_mem (mul_mem (elemE12_mem_elemSubgroup _) (elemE21_mem_elemSubgroup _))
    (elemE12_mem_elemSubgroup _)

/-- Whitehead's identity: `diag(u, u⁻¹) = w(u) * w(-1) ∈ elemSubgroup R`. -/
theorem diagElem_mem_elemSubgroup {R : Type*} [CommRing R] (u : Rˣ) :
    diagElem u ∈ elemSubgroup R := by
  have hfac : weylElem u * weylElem (-1 : Rˣ) = diagElem u :=
    sl2_mul_ext _ _ _ (by simp [weylElem, diagElem]) (by simp [weylElem, diagElem])
      (by simp [weylElem, diagElem]) (by simp [weylElem, diagElem])
  rw [← hfac]
  exact mul_mem (weylElem_mem_elemSubgroup u) (weylElem_mem_elemSubgroup (-1))

/-- Over any field `F`, the elementary transvections `E₁₂(t)` and `E₂₁(t)` generate `SL(2, F)`. -/
theorem elemSubgroup_eq_top (F : Type*) [Field F] : elemSubgroup F = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hdet := sl2_det_expl A
  set a : F := A 0 0
  set b : F := A 0 1
  set c : F := A 1 0
  set d : F := A 1 1
  by_cases hc : c = 0
  · have had : a * d = 1 := by
      have hdet' : a * d - b * c = 1 := hdet
      rwa [hc, mul_zero, sub_zero] at hdet'
    let u : Fˣ := ⟨a, d, had, mul_comm a d ▸ had⟩
    have hu_inv : ((u⁻¹ : Fˣ) : F) = d := rfl
    have hfac : diagElem u * elemE12 (d * b) = A := by
      refine sl2_mul_ext _ _ _ (by simp [diagElem, elemE12, u, a]) ?_
        (by simp [diagElem, elemE12, u, hc, c]) (by simp [diagElem, elemE12, hu_inv, d])
      simp only [diagElem, elemE12, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
      change a * (d * b) = b
      rw [← mul_assoc, had, one_mul]
    rw [← hfac]
    exact mul_mem (diagElem_mem_elemSubgroup u) (elemE12_mem_elemSubgroup (d * b))
  · let t₁ : F := (a - 1) * c⁻¹
    let t₂ : F := b + (1 - a) * c⁻¹ * d
    have hct1 : 1 + t₁ * c = a := by
      dsimp [t₁]
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      ring
    have hct2 : c * t₂ + 1 = d := by
      dsimp [t₂]
      calc
        c * (b + (1 - a) * c⁻¹ * d) + 1 = b * c + (1 - a) * (c * c⁻¹) * d + 1 := by ring
        _ = b * c + (1 - a) * 1 * d + 1 := by rw [mul_inv_cancel₀ hc]
        _ = d - (a * d - b * c - 1) := by ring
        _ = d := by rw [sub_eq_zero.mpr hdet, sub_zero]
    have hfac : elemE12 t₁ * elemE21 c * elemE12 t₂ = A := by
      refine sl2_mul3_ext _ _ _ _ ?_ ?_ (by simp [elemE12, elemE21, c]) ?_
      · simp only [elemE12, elemE21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
        exact hct1
      · simp only [elemE12, elemE21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add]
        rw [hct1]
        dsimp [t₁, t₂]
        have h1ad : 1 - a * d = -(b * c) := by linear_combination -hdet
        calc
          a * (b + (1 - a) * c⁻¹ * d) + (a - 1) * c⁻¹
              = a * b + ((a - 1) * (1 - a * d) * c⁻¹) := by ring
          _ = a * b + ((a - 1) * (-(b * c)) * c⁻¹) := by rw [h1ad]
          _ = a * b - (a - 1) * b * (c * c⁻¹) := by ring
          _ = a * b - (a - 1) * b * 1 := by rw [mul_inv_cancel₀ hc]
          _ = b := by ring
      · simp only [elemE12, elemE21, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, mul_one, zero_add]
        linear_combination hct2
    rw [← hfac]
    exact mul_mem (mul_mem (elemE12_mem_elemSubgroup t₁) (elemE21_mem_elemSubgroup c))
      (elemE12_mem_elemSubgroup t₂)

/-- Restriction to `Γ₀(N)` of modulo-`p` reduction `SL(2, ℤ) →* SL(2, ZMod p)`. -/
def modPHomOnGamma0 (N p : ℕ) : CongruenceSubgroup.Gamma0 N →* SL(2, ZMod p) :=
  (SpecialLinearGroup.map (Int.castRingHom (ZMod p))).comp (CongruenceSubgroup.Gamma0 N).subtype

private lemma modPHomOnGamma0_apply (N p : ℕ) (g : CongruenceSubgroup.Gamma0 N) (i j : Fin 2) :
    modPHomOnGamma0 N p g i j = (g.1 i j : ZMod p) := rfl

/-- Every upper transvection `E₁₂(t) ∈ SL(2, ZMod p)` lifts unconditionally to `Γ₀(N)`. -/
theorem liftElemE12_mem_range (N p : ℕ) [NeZero p] (t : ZMod p) :
    elemE12 t ∈ (modPHomOnGamma0 N p).range := by
  let γ : SL(2, ℤ) := elemE12 (t.val : ℤ)
  refine ⟨⟨γ, (mem_gamma0_iff_dvd N γ).mpr (dvd_zero _)⟩, sl2_ext _ _ ?_ ?_ ?_ ?_⟩
  · simp [modPHomOnGamma0_apply, γ, elemE12]
  · simp [modPHomOnGamma0_apply, γ, elemE12]
  · simp [modPHomOnGamma0_apply, γ, elemE12]
  · simp [modPHomOnGamma0_apply, γ, elemE12]

/-- For prime `p` coprime to `N`, every `E₂₁(t) ∈ SL(2, ZMod p)` lifts to `Γ₀(N)`. -/
theorem liftElemE21_mem_range {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) (t : ZMod p) :
    elemE21 t ∈ (modPHomOnGamma0 N p).range := by
  have hp : p.Prime := Fact.out
  have hnot_dvd : ¬ p ∣ N := fun hdvd =>
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
  have hN_ne : (N : ZMod p) ≠ 0 := fun h0 => hnot_dvd ((ZMod.natCast_eq_zero_iff N p).mp h0)
  let m0 : ZMod p := (N : ZMod p)⁻¹ * t
  let γ : SL(2, ℤ) := elemE21 ((N : ℤ) * (m0.val : ℤ))
  refine ⟨⟨γ, (mem_gamma0_iff_dvd N γ).mpr (dvd_mul_right (N : ℤ) (m0.val : ℤ))⟩,
    sl2_ext _ _ ?_ ?_ ?_ ?_⟩
  · simp [modPHomOnGamma0_apply, γ, elemE21]
  · simp [modPHomOnGamma0_apply, γ, elemE21]
  · rw [modPHomOnGamma0_apply]
    change (((N : ℤ) * (m0.val : ℤ) : ℤ) : ZMod p) = t
    push_cast
    rw [ZMod.natCast_zmod_val m0]
    dsimp [m0]
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  · simp [modPHomOnGamma0_apply, γ, elemE21]

/-- Unconditional surjectivity of `Γ₀(N) →* SL(2, ZMod p)` for prime `p` with `Nat.Coprime N p`. -/
theorem surjective_mod_p_on_gamma0 {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Function.Surjective (modPHomOnGamma0 N p) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← elemSubgroup_eq_top (ZMod p),
    elemSubgroup, Subgroup.closure_le]
  rintro A (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · exact liftElemE12_mem_range N p t
  · exact liftElemE21_mem_range hcop t

/-- Preimage of `upperBorelModP p` under `modPHomOnGamma0 N p` when `Nat.Coprime N p`. -/
theorem comap_upperBorelModP_eq_subgroupOf {N p : ℕ} (hcop : Nat.Coprime N p) :
    (upperBorelModP p).comap (modPHomOnGamma0 N p) =
      (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N) := by
  ext g
  rw [Subgroup.mem_comap, mem_upperBorelModP_iff, modPHomOnGamma0_apply, Subgroup.mem_subgroupOf,
    gamma0_mul_of_coprime hcop, Subgroup.mem_inf, ← CongruenceSubgroup.Gamma0_mem]
  exact ⟨fun hp => ⟨g.2, hp⟩, fun h => h.2⟩

/-- Exact unramified subgroup index `[Γ₀(N) : Γ₀(Np)] = p + 1` for prime `p` coprime to `N`. -/
theorem relIndex_gamma0_mul_prime {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    (CongruenceSubgroup.Gamma0 (N * p)).relIndex (CongruenceSubgroup.Gamma0 N) = p + 1 := by
  rw [Subgroup.relIndex, ← comap_upperBorelModP_eq_subgroupOf hcop,
    Subgroup.index_comap_of_surjective (upperBorelModP p) (surjective_mod_p_on_gamma0 hcop)]
  exact index_upperBorelModP p

/-- Coset-to-projective-line bijection `Γ₀(N) ⧸ Γ₀(Np) ≃ ProjLineFp p` when `Nat.Coprime N p`. -/
noncomputable def gamma0QuotientEquivProjLineFp {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    (CongruenceSubgroup.Gamma0 N ⧸
        (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N)) ≃
      ProjLineFp p :=
  Equiv.ofBijective
    (Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => modPHomOnGamma0 N p g • inftyProjLine p)
      (by
        intro a b hab
        have hmem : a⁻¹ * b ∈
            (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N) :=
          QuotientGroup.leftRel_apply.mp hab
        rw [← comap_upperBorelModP_eq_subgroupOf hcop, Subgroup.mem_comap,
          map_mul, map_inv] at hmem
        have hstab : ((modPHomOnGamma0 N p a)⁻¹ * modPHomOnGamma0 N p b) • inftyProjLine p =
            inftyProjLine p :=
          MulAction.mem_stabilizer_iff.mp ((mem_stabilizer_inftyProjLine_iff p _).mpr hmem)
        calc
          modPHomOnGamma0 N p a • inftyProjLine p =
              modPHomOnGamma0 N p a •
                (((modPHomOnGamma0 N p a)⁻¹ * modPHomOnGamma0 N p b) • inftyProjLine p) := by
            rw [hstab]
          _ = (modPHomOnGamma0 N p a * ((modPHomOnGamma0 N p a)⁻¹ * modPHomOnGamma0 N p b)) •
                inftyProjLine p := (mul_smul _ _ _).symm
          _ = modPHomOnGamma0 N p b • inftyProjLine p := by rw [mul_inv_cancel_left]))
    ⟨fun q₁ q₂ hq => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      change modPHomOnGamma0 N p a • inftyProjLine p =
        modPHomOnGamma0 N p b • inftyProjLine p at hq
      rw [QuotientGroup.eq, ← comap_upperBorelModP_eq_subgroupOf hcop, Subgroup.mem_comap,
        map_mul, map_inv, mem_upperBorelModP_iff, ← mem_stabilizer_inftyProjLine_iff,
        MulAction.mem_stabilizer_iff, mul_smul, ← hq, inv_smul_smul],
     fun z => by
      obtain ⟨A, rfl⟩ := sl2_exists_smul_inftyProjLine p z
      obtain ⟨g, rfl⟩ := surjective_mod_p_on_gamma0 hcop A
      exact ⟨QuotientGroup.mk g, rfl⟩⟩

/-- Explicit lower-unipotent shift `Lⱼ = ![![1, 0], ![N * j, 1]] ∈ Γ₀(N)` for `j : ℕ`. -/
def lowerShiftRep (N j : ℕ) : CongruenceSubgroup.Gamma0 N :=
  ⟨elemE21 ((N : ℤ) * (j : ℤ)), (mem_gamma0_iff_dvd N _).mpr (dvd_mul_right (N : ℤ) (j : ℤ))⟩

/-- Explicit Bézout infinity representative `R_∞ = ![![p, -v], ![N, u]] ∈ Γ₀(N)`. -/
def bezoutInfRep {N p : ℕ} (hcop : Nat.Coprime N p) : CongruenceSubgroup.Gamma0 N :=
  let R : SL(2, ℤ) := ⟨Matrix.of ![![(p : ℤ), -Nat.gcdB p N], ![(N : ℤ), Nat.gcdA p N]], by
    have hbez := Nat.gcd_eq_gcd_ab p N
    rw [hcop.symm.gcd_eq_one, Nat.cast_one] at hbez
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩
  ⟨R, (mem_gamma0_iff_dvd N R).mpr dvd_rfl⟩

/-- Computable `(p + 1)`-element coset transversal `Fin (p + 1) → Γ₀(N)`. -/
def gamma0CosetRep {N p : ℕ} (hcop : Nat.Coprime N p) (k : Fin (p + 1)) :
    CongruenceSubgroup.Gamma0 N :=
  if k.val < p then lowerShiftRep N k.val else bezoutInfRep hcop

private lemma coprime_prime_ne_zero {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    N ≠ 0 := fun hN0 => by
  subst hN0
  exact (Fact.out : p.Prime).ne_one (by simpa using hcop.gcd_eq_one)

private lemma lowerShiftRep_inv_mul_any_entry (N j : ℕ) (γ : SL(2, ℤ)) :
    (((lowerShiftRep N j).1)⁻¹ * γ) 1 0 = γ 1 0 - (N : ℤ) * (j : ℤ) * γ 0 0 := by
  rw [sl2_mul_apply, sl2_inv_apply_one_zero, sl2_inv_apply_one_one]
  change -((N : ℤ) * (j : ℤ)) * γ 0 0 + 1 * γ 1 0 = γ 1 0 - (N : ℤ) * (j : ℤ) * γ 0 0
  ring

private lemma lowerShiftRep_inv_mul_entry (N i j : ℕ) :
    (((lowerShiftRep N i)⁻¹ * lowerShiftRep N j : CongruenceSubgroup.Gamma0 N).1 :
        SL(2, ℤ)) 1 0 = (N : ℤ) * ((j : ℤ) - (i : ℤ)) := by
  change (((lowerShiftRep N i).1)⁻¹ * (lowerShiftRep N j).1) 1 0 = _
  rw [lowerShiftRep_inv_mul_any_entry]
  change (N : ℤ) * (j : ℤ) - (N : ℤ) * (i : ℤ) * 1 = (N : ℤ) * ((j : ℤ) - (i : ℤ))
  ring

private lemma lowerShiftRep_inv_mul_bezout_entry {N p : ℕ} (hcop : Nat.Coprime N p) (i : ℕ) :
    (((lowerShiftRep N i)⁻¹ * bezoutInfRep hcop : CongruenceSubgroup.Gamma0 N).1 :
        SL(2, ℤ)) 1 0 = (N : ℤ) * (1 - (p : ℤ) * (i : ℤ)) := by
  change (((lowerShiftRep N i).1)⁻¹ * (bezoutInfRep hcop).1) 1 0 = _
  rw [lowerShiftRep_inv_mul_any_entry]
  change (N : ℤ) - (N : ℤ) * (i : ℤ) * (p : ℤ) = (N : ℤ) * (1 - (p : ℤ) * (i : ℤ))
  ring

private lemma bezout_inv_mul_lowerShiftRep_entry {N p : ℕ} (hcop : Nat.Coprime N p) (j : ℕ) :
    (((bezoutInfRep hcop)⁻¹ * lowerShiftRep N j : CongruenceSubgroup.Gamma0 N).1 :
        SL(2, ℤ)) 1 0 = (N : ℤ) * ((p : ℤ) * (j : ℤ) - 1) := by
  change (((bezoutInfRep hcop).1)⁻¹ * (lowerShiftRep N j).1) 1 0 = _
  rw [sl2_mul_apply, sl2_inv_apply_one_zero, sl2_inv_apply_one_one]
  change -(N : ℤ) * 1 + (p : ℤ) * ((N : ℤ) * (j : ℤ)) = (N : ℤ) * ((p : ℤ) * (j : ℤ) - 1)
  ring

private lemma dvd_lowerShift_inv_mul_of_ne_zero {N p : ℕ} [Fact p.Prime]
    (γ : CongruenceSubgroup.Gamma0 N) (c' : ℤ) (hc' : γ.1 1 0 = (N : ℤ) * c')
    (ha : ((γ.1 0 0 : ℤ) : ZMod p) ≠ 0) :
    let j0 : ZMod p := (c' : ZMod p) * ((γ.1 0 0 : ℤ) : ZMod p)⁻¹
    ((N * p : ℕ) : ℤ) ∣ (((lowerShiftRep N j0.val).1)⁻¹ * γ.1) 1 0 := by
  intro j0
  rw [lowerShiftRep_inv_mul_any_entry, hc', Nat.cast_mul]
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ c' - (j0.val : ℤ) * γ.1 0 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val j0, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_self]
  exact ⟨k, by linear_combination (N : ℤ) * hk⟩

/-- Pairwise coset inequivalence of `gamma0CosetRep hcop` modulo `Γ₀(Np)`. -/
theorem gamma0CosetRep_injective {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Function.Injective (fun k : Fin (p + 1) =>
      (QuotientGroup.mk (gamma0CosetRep hcop k) :
        CongruenceSubgroup.Gamma0 N ⧸
          (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N))) := by
  have hp : p.Prime := Fact.out
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (coprime_prime_ne_zero hcop)
  intro i j heq
  dsimp only at heq
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi_lt : i.val < p
  · have hrep_i : gamma0CosetRep hcop i = lowerShiftRep N i.val := by simp [gamma0CosetRep, hi_lt]
    by_cases hj_lt : j.val < p
    · have hrep_j : gamma0CosetRep hcop j = lowerShiftRep N j.val := by simp [gamma0CosetRep, hj_lt]
      rw [hrep_i, hrep_j, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd,
        lowerShiftRep_inv_mul_entry, Nat.cast_mul] at heq
      have hp_dvd : (p : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) := (mul_dvd_mul_iff_left hN0).mp heq
      have hzero : (j.val : ℤ) - (i.val : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hp_dvd (by omega)
      exact Fin.ext (by omega)
    · have hrep_j : gamma0CosetRep hcop j = bezoutInfRep hcop := by simp [gamma0CosetRep, hj_lt]
      rw [hrep_i, hrep_j, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd,
        lowerShiftRep_inv_mul_bezout_entry, Nat.cast_mul] at heq
      have hp_dvd : (p : ℤ) ∣ 1 - (p : ℤ) * (i.val : ℤ) := (mul_dvd_mul_iff_left hN0).mp heq
      have hp1 : p ∣ 1 := Int.ofNat_dvd.mp
        (by simpa using dvd_add hp_dvd (dvd_mul_right (p : ℤ) (i.val : ℤ)))
      exact False.elim (hp.not_dvd_one hp1)
  · have hrep_i : gamma0CosetRep hcop i = bezoutInfRep hcop := by simp [gamma0CosetRep, hi_lt]
    by_cases hj_lt : j.val < p
    · have hrep_j : gamma0CosetRep hcop j = lowerShiftRep N j.val := by simp [gamma0CosetRep, hj_lt]
      rw [hrep_i, hrep_j, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd,
        bezout_inv_mul_lowerShiftRep_entry, Nat.cast_mul] at heq
      have hp_dvd : (p : ℤ) ∣ (p : ℤ) * (j.val : ℤ) - 1 := (mul_dvd_mul_iff_left hN0).mp heq
      have hp1 : p ∣ 1 := Int.ofNat_dvd.mp
        (by simpa using dvd_sub (dvd_mul_right (p : ℤ) (j.val : ℤ)) hp_dvd)
      exact False.elim (hp.not_dvd_one hp1)
    · exact Fin.ext (by omega)

/-- Completeness of `gamma0CosetRep hcop` in `Γ₀(N) ⧸ Γ₀(Np)`. -/
theorem gamma0CosetRep_surjective {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Function.Surjective (fun k : Fin (p + 1) =>
      (QuotientGroup.mk (gamma0CosetRep hcop k) :
        CongruenceSubgroup.Gamma0 N ⧸
          (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N))) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c', hc'⟩ := (mem_gamma0_iff_dvd N γ.1).mp γ.2
  by_cases ha0 : ((γ.1 0 0 : ℤ) : ZMod p) = 0
  · refine ⟨⟨p, Nat.lt_succ_self p⟩, ?_⟩
    dsimp only
    have hrep : gamma0CosetRep hcop ⟨p, Nat.lt_succ_self p⟩ = bezoutInfRep hcop := by
      simp [gamma0CosetRep]
    rw [hrep, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd]
    obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.1 0 0) p).mp ha0
    change ((N * p : ℕ) : ℤ) ∣ (((bezoutInfRep hcop).1)⁻¹ * γ.1) 1 0
    have hentry : (((bezoutInfRep hcop).1)⁻¹ * γ.1) 1 0 =
        -(N : ℤ) * γ.1 0 0 + (p : ℤ) * γ.1 1 0 := by
      rw [sl2_mul_apply, sl2_inv_apply_one_zero, sl2_inv_apply_one_one]
      rfl
    rw [hentry, ha', hc', Nat.cast_mul]
    exact ⟨c' - a', by ring⟩
  · let j0 : ZMod p := (c' : ZMod p) * ((γ.1 0 0 : ℤ) : ZMod p)⁻¹
    refine ⟨⟨j0.val, Nat.lt_succ_of_lt (ZMod.val_lt j0)⟩, ?_⟩
    dsimp only
    have hrep : gamma0CosetRep hcop ⟨j0.val, Nat.lt_succ_of_lt (ZMod.val_lt j0)⟩ =
        lowerShiftRep N j0.val := by simp [gamma0CosetRep, ZMod.val_lt j0]
    rw [hrep, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd]
    exact dvd_lowerShift_inv_mul_of_ne_zero γ c' hc' ha0

/-- Explicit computable-representative bijection `Fin (p + 1) ≃ Γ₀(N) ⧸ Γ₀(Np)` when `p` is
prime and `Nat.Coprime N p`. -/
noncomputable def gamma0CosetEquivFin {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Fin (p + 1) ≃
      (CongruenceSubgroup.Gamma0 N ⧸
        (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N)) :=
  Equiv.ofBijective _ ⟨gamma0CosetRep_injective hcop, gamma0CosetRep_surjective hcop⟩

/-- Ramified injectivity of `lowerShiftRep N j` (`j : Fin p`) modulo `Γ₀(Np)` for `N ≠ 0`. -/
theorem ramifiedCosetRep_injective {N p : ℕ} (hN : N ≠ 0) :
    Function.Injective (fun j : Fin p =>
      (QuotientGroup.mk (lowerShiftRep N j.val) :
        CongruenceSubgroup.Gamma0 N ⧸
          (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N))) := by
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  intro i j heq
  dsimp only at heq
  have hi := i.isLt
  have hj := j.isLt
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd,
    lowerShiftRep_inv_mul_entry, Nat.cast_mul] at heq
  have hp_dvd : (p : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) := (mul_dvd_mul_iff_left hN0).mp heq
  have hzero : (j.val : ℤ) - (i.val : ℤ) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hp_dvd (by omega)
  exact Fin.ext (by omega)

/-- Ramified completeness of `lowerShiftRep N j` (`j : Fin p`) when `p` is prime and `p ∣ N`. -/
theorem ramifiedCosetRep_surjective {N p : ℕ} [Fact p.Prime] (hdvd : p ∣ N) :
    Function.Surjective (fun j : Fin p =>
      (QuotientGroup.mk (lowerShiftRep N j.val) :
        CongruenceSubgroup.Gamma0 N ⧸
          (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N))) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c', hc'⟩ := (mem_gamma0_iff_dvd N γ.1).mp γ.2
  have hc_mod : ((γ.1 1 0 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.1 1 0) p).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) ⟨c', hc'⟩)
  have ha_ne : ((γ.1 0 0 : ℤ) : ZMod p) ≠ 0 := fun ha0 => by
    have hdet := congrArg (Int.cast : ℤ → ZMod p) (sl2_det_expl γ.1)
    push_cast at hdet
    rw [ha0, hc_mod, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  let j0 : ZMod p := (c' : ZMod p) * ((γ.1 0 0 : ℤ) : ZMod p)⁻¹
  refine ⟨⟨j0.val, ZMod.val_lt j0⟩, ?_⟩
  dsimp only
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_gamma0_iff_dvd]
  exact dvd_lowerShift_inv_mul_of_ne_zero γ c' hc' ha_ne

/-- Explicit ramified coset equivalence `Fin p ≃ Γ₀(N) ⧸ Γ₀(Np)` for `N ≠ 0` and `p ∣ N`. -/
noncomputable def ramifiedCosetEquivFin {N p : ℕ} [Fact p.Prime] (hN : N ≠ 0) (hdvd : p ∣ N) :
    Fin p ≃
      (CongruenceSubgroup.Gamma0 N ⧸
        (CongruenceSubgroup.Gamma0 (N * p)).subgroupOf (CongruenceSubgroup.Gamma0 N)) :=
  Equiv.ofBijective _ ⟨ramifiedCosetRep_injective hN, ramifiedCosetRep_surjective hdvd⟩

/-- Ramified subgroup index: when `p` is prime, `N ≠ 0`, and `p ∣ N`, `[Γ₀(N) : Γ₀(Np)] = p`. -/
theorem relIndex_gamma0_mul_prime_of_dvd {N p : ℕ} [Fact p.Prime] (hN : N ≠ 0) (hdvd : p ∣ N) :
    (CongruenceSubgroup.Gamma0 (N * p)).relIndex (CongruenceSubgroup.Gamma0 N) = p := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Nat.card_congr (ramifiedCosetEquivFin hN hdvd)]
  exact Nat.card_fin p

/-- Prime-square relative index `[Γ₀(p) : Γ₀(p²)] = p` for prime `p`. -/
theorem relIndex_gamma0_sq_prime (p : ℕ) [Fact p.Prime] :
    (CongruenceSubgroup.Gamma0 (p ^ 2)).relIndex (CongruenceSubgroup.Gamma0 p) = p := by
  rw [sq]
  exact relIndex_gamma0_mul_prime_of_dvd (Fact.out : p.Prime).ne_zero dvd_rfl

/-- Sharpness of `Nat.Coprime N p`: at `N = p`, `[Γ₀(p) : Γ₀(p²)] = p ≠ p + 1`. -/
theorem relIndex_gamma0_sq_prime_ne_succ (p : ℕ) [Fact p.Prime] :
    (CongruenceSubgroup.Gamma0 (p ^ 2)).relIndex (CongruenceSubgroup.Gamma0 p) ≠ p + 1 := by
  rw [relIndex_gamma0_sq_prime p]
  omega

/-! ### 4. Diamond Quotient `Γ₀(p) / Γ₁(p) ≃ (ℤ/pℤ)ˣ` and Character-Switch Cover -/

/-- Unit-valued lower-right entry homomorphism `δ_N : Γ₀(N) →* (ZMod N)ˣ`. -/
def gamma0ToUnits (N : ℕ) : CongruenceSubgroup.Gamma0 N →* (ZMod N)ˣ :=
  (CongruenceSubgroup.Gamma0Map N).toHomUnits

/-- The kernel of `gamma0ToUnits N` inside `Γ₀(N)` is `CongruenceSubgroup.Gamma1' N`. -/
theorem ker_gamma0ToUnits (N : ℕ) :
    (gamma0ToUnits N).ker = CongruenceSubgroup.Gamma1' N := by
  ext g
  rw [MonoidHom.mem_ker, CongruenceSubgroup.Gamma1_mem', Units.ext_iff]
  rfl

/-- Local normality instance for `Γ₁'(N)` in `Γ₀(N)`. -/
local instance instNormalGamma1' (N : ℕ) : (CongruenceSubgroup.Gamma1' N).Normal :=
  (CongruenceSubgroup.Gamma0Map N).normal_ker

/-- Explicit Bézout section `(ZMod N)ˣ → Γ₀(N)` lifting any unit `u : (ZMod N)ˣ` to `Γ₀(N)`. -/
def diamondLift : (N : ℕ) → (ZMod N)ˣ → CongruenceSubgroup.Gamma0 N
  | 0, u =>
    let u_val : ℤ := u.val
    let u_inv : ℤ := u.inv
    let M0 : SL(2, ℤ) := ⟨Matrix.of ![![u_inv, 0], ![0, u_val]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hm : u_inv * u_val = 1 := u.inv_val
      linarith⟩
    ⟨M0, (mem_gamma0_iff_dvd 0 M0).mpr (dvd_zero _)⟩
  | n + 1, u =>
    let d : ℕ := (u : ZMod (n + 1)).val
    let MN : SL(2, ℤ) := ⟨Matrix.of ![![Nat.gcdA d (n + 1), -Nat.gcdB d (n + 1)],
        ![((n + 1 : ℕ) : ℤ), (d : ℤ)]], by
      have hcop : Nat.Coprime d (n + 1) := ZMod.val_coe_unit_coprime u
      have hbez := Nat.gcd_eq_gcd_ab d (n + 1)
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩
    ⟨MN, (mem_gamma0_iff_dvd (n + 1) MN).mpr dvd_rfl⟩

/-- `diamondLift N` is a right inverse to `gamma0ToUnits N`. -/
@[simp]
theorem gamma0ToUnits_diamondLift : (N : ℕ) → (u : (ZMod N)ˣ) →
    gamma0ToUnits N (diamondLift N u) = u
  | 0, u => Units.ext (by
    let u_val : ℤ := u.val
    change (u_val : ZMod 0) = u.val
    exact Int.cast_id)
  | n + 1, u => Units.ext (by
    change ((((u : ZMod (n + 1)).val : ℕ) : ℤ) : ZMod (n + 1)) = (u : ZMod (n + 1))
    rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- Surjectivity of `gamma0ToUnits N` at every level `N : ℕ`. -/
theorem gamma0ToUnits_surjective (N : ℕ) : Function.Surjective (gamma0ToUnits N) :=
  fun u => ⟨diamondLift N u, gamma0ToUnits_diamondLift N u⟩

/-- Canonical Diamond quotient group isomorphism `Γ₀(N) ⧸ Γ₁'(N) ≃* (ZMod N)ˣ`. -/
noncomputable def diamondQuotientEquiv (N : ℕ) :
    (CongruenceSubgroup.Gamma0 N ⧸ CongruenceSubgroup.Gamma1' N) ≃* (ZMod N)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_gamma0ToUnits N).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (gamma0ToUnits N) (gamma0ToUnits_surjective N))

/-- On coset classes, `diamondQuotientEquiv N` evaluates `gamma0ToUnits N`. -/
@[simp]
theorem diamondQuotientEquiv_mk (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    diamondQuotientEquiv N (QuotientGroup.mk g) = gamma0ToUnits N g := rfl

/-- For prime `p`, the Diamond quotient `Γ₀(p) ⧸ Γ₁'(p)` has exact cardinality `p - 1`. -/
theorem card_diamondQuotient_prime (p : ℕ) [Fact p.Prime] :
    Nat.card (CongruenceSubgroup.Gamma0 p ⧸ CongruenceSubgroup.Gamma1' p) = p - 1 := by
  have hp : p.Prime := Fact.out
  rw [Nat.card_congr (diamondQuotientEquiv p).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- For prime `p`, `[Γ₀(p) : Γ₁'(p)] = p - 1`. -/
theorem index_gamma1'_prime (p : ℕ) [Fact p.Prime] : (CongruenceSubgroup.Gamma1' p).index = p - 1 :=
  (Subgroup.index_eq_card _).trans (card_diamondQuotient_prime p)

/-- The auxiliary-prime Nebentypus cover subgroup `Γ₀(N, Γ₁(p)) = Γ₀(N) ⊓ Γ₁(p) ≤ SL(2, ℤ)`. -/
def Gamma0Gamma1Aux (N p : ℕ) : Subgroup SL(2, ℤ) :=
  CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma1 p

private lemma gamma0Gamma1Aux_le_gamma0Mul (N p : ℕ) (hcop : Nat.Coprime N p) :
    Gamma0Gamma1Aux N p ≤ CongruenceSubgroup.Gamma0 (N * p) := by
  rw [gamma0_mul_of_coprime hcop]
  exact inf_le_inf_left (CongruenceSubgroup.Gamma0 N) (CongruenceSubgroup.Gamma1_in_Gamma0 p)

/-- Auxiliary-prime Diamond homomorphism `δ_{N,p} : Γ₀(Np) →* (ZMod p)ˣ`. -/
def auxDiamondHom (N p : ℕ) : CongruenceSubgroup.Gamma0 (N * p) →* (ZMod p)ˣ :=
  (gamma0ToUnits p).comp (Subgroup.inclusion (gamma0_antitone (Nat.dvd_mul_left p N)))

/-- For prime `p` coprime to `N`, `auxDiamondHom N p : Γ₀(Np) →* (ZMod p)ˣ` is surjective. -/
theorem surjective_auxDiamondHom {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Function.Surjective (auxDiamondHom N p) := by
  intro u
  obtain ⟨g, hg⟩ := surjective_mod_p_on_gamma0 hcop (diagElem u⁻¹)
  have hg10 : ((g.1 1 0 : ℤ) : ZMod p) = 0 := by
    have h10 := congrArg (fun M : SL(2, ZMod p) => M 1 0) hg
    rwa [modPHomOnGamma0_apply] at h10
  have hg_Np : g.1 ∈ CongruenceSubgroup.Gamma0 (N * p) := by
    rw [gamma0_mul_of_coprime hcop, Subgroup.mem_inf]
    exact ⟨g.2, CongruenceSubgroup.Gamma0_mem.mpr hg10⟩
  refine ⟨⟨g.1, hg_Np⟩, Units.ext ?_⟩
  have h11 := congrArg (fun M : SL(2, ZMod p) => M 1 1) hg
  rw [modPHomOnGamma0_apply] at h11
  have hd11 : (diagElem u⁻¹ : SL(2, ZMod p)) 1 1 = (u : ZMod p) := by
    change ((u⁻¹⁻¹ : (ZMod p)ˣ) : ZMod p) = (u : ZMod p)
    rw [inv_inv]
  exact h11.trans hd11

/-- The kernel of `auxDiamondHom N p` is `(Gamma0Gamma1Aux N p).subgroupOf (Γ₀(Np))`. -/
theorem ker_auxDiamondHom (N p : ℕ) :
    (auxDiamondHom N p).ker =
      (Gamma0Gamma1Aux N p).subgroupOf (CongruenceSubgroup.Gamma0 (N * p)) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Gamma0Gamma1Aux, Subgroup.mem_inf]
  have hgN : g.1 ∈ CongruenceSubgroup.Gamma0 N := gamma0_antitone (Nat.dvd_mul_right N p) g.2
  have hgp : g.1 ∈ CongruenceSubgroup.Gamma0 p := gamma0_antitone (Nat.dvd_mul_left p N) g.2
  refine ⟨fun hker => ⟨hgN, ?_⟩, fun ⟨_, hg1⟩ => ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    have h11 : ((g.1 1 1 : ℤ) : ZMod p) = 1 := congrArg Units.val hker
    have h10 : ((g.1 1 0 : ℤ) : ZMod p) = 0 := CongruenceSubgroup.Gamma0_mem.mp hgp
    have hdet := congrArg (Int.cast : ℤ → ZMod p) (sl2_det_expl g.1)
    push_cast at hdet
    rw [h11, h10, mul_one, mul_zero, sub_zero] at hdet
    exact ⟨hdet, h11, h10⟩
  · rw [CongruenceSubgroup.Gamma1_mem] at hg1
    exact Units.ext hg1.2.1

/-- Scoped normality instance for `(Γ₀(N) ⊓ Γ₁(p)).subgroupOf (Γ₀(Np))`. -/
scoped instance instNormalGamma0Gamma1Aux (N p : ℕ) :
    ((Gamma0Gamma1Aux N p).subgroupOf (CongruenceSubgroup.Gamma0 (N * p))).Normal := by
  rw [← ker_auxDiamondHom N p]
  exact (auxDiamondHom N p).normal_ker

/-- Auxiliary-prime Nebentypus quotient isomorphism `Γ₀(Np) ⧸ (Γ₀(N) ⊓ Γ₁(p)) ≃* (ZMod p)ˣ`. -/
noncomputable def auxDiamondQuotientEquiv {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    (CongruenceSubgroup.Gamma0 (N * p) ⧸
        (Gamma0Gamma1Aux N p).subgroupOf (CongruenceSubgroup.Gamma0 (N * p))) ≃* (ZMod p)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (N := (auxDiamondHom N p).ker)
      (ker_auxDiamondHom N p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (auxDiamondHom N p)
      (surjective_auxDiamondHom hcop))

/-- Relative index of `Γ₀(N) ⊓ Γ₁(p)` in `Γ₀(Np)` is `p - 1` for prime `p` coprime to `N`. -/
theorem relIndex_gamma0Gamma1Aux_gamma0Mul {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    (Gamma0Gamma1Aux N p).relIndex (CongruenceSubgroup.Gamma0 (N * p)) = p - 1 := by
  have hp : p.Prime := Fact.out
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (auxDiamondQuotientEquiv hcop).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- Total relative index across `Γ₀(N) ⊓ Γ₁(p) ≤ Γ₀(Np) ≤ Γ₀(N)` equals `(p - 1) * (p + 1)`. -/
theorem relIndex_gamma0Gamma1Aux_gamma0 {N p : ℕ} [Fact p.Prime] (hcop : Nat.Coprime N p) :
    (Gamma0Gamma1Aux N p).relIndex (CongruenceSubgroup.Gamma0 N) = (p - 1) * (p + 1) := by
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (gamma0Gamma1Aux_le_gamma0Mul N p hcop)
    (gamma0_antitone (Nat.dvd_mul_right N p)), relIndex_gamma0Gamma1Aux_gamma0Mul hcop,
    relIndex_gamma0_mul_prime hcop]

/-- Concrete unramified witness at `(N, p) = (3, 5)`. -/
theorem witness_coprime_three_five :
    Nat.Coprime 3 5 ∧
      (CongruenceSubgroup.Gamma0 15).relIndex (CongruenceSubgroup.Gamma0 3) = 6 ∧
      (Gamma0Gamma1Aux 3 5).relIndex (CongruenceSubgroup.Gamma0 15) = 4 ∧
      (Gamma0Gamma1Aux 3 5).relIndex (CongruenceSubgroup.Gamma0 3) = 24 ∧
      (degInl 3 5).range ≠ (degInr 3 5).range := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcop : Nat.Coprime 3 5 := by decide
  refine ⟨hcop, ?_, ?_, ?_, range_degInl_ne_range_degInr_of_coprime hcop (by decide)⟩
  · simpa using relIndex_gamma0_mul_prime hcop
  · simpa using relIndex_gamma0Gamma1Aux_gamma0Mul hcop
  · simpa using relIndex_gamma0Gamma1Aux_gamma0 hcop

/-- Concrete ramified counterexample witness at `(N, p) = (2, 2)`: `[Γ₀(2) : Γ₀(4)] = 2 ≠ 3`. -/
theorem witness_ramified_two_two :
    (CongruenceSubgroup.Gamma0 4).relIndex (CongruenceSubgroup.Gamma0 2) = 2 ∧
      (CongruenceSubgroup.Gamma0 4).relIndex (CongruenceSubgroup.Gamma0 2) ≠ 2 + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq : (2 : ℕ) ^ 2 = 4 := by norm_num
  exact ⟨hsq ▸ relIndex_gamma0_sq_prime 2, hsq ▸ relIndex_gamma0_sq_prime_ne_succ 2⟩

end NumberTheory.GaloisRepresentations.CongruenceSubgroupIndex
