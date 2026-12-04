module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddTheta

/-!
# Block-0 Commutation and Rank-$1$ Intertwining for $\Theta_{M, S}$

We establish the Kronecker-commutator identities, the rank-$1$ base case
`thetaBlock_zero_intertwine_r1_dE` / `thetaBlock_zero_intertwine_r1_dF`, and the Block-$0$
commutation relations
$$[\Delta^{(0)}, \widetilde{\Delta}(E_k)]_1 = 0, \qquad
  [\Delta^{(0)}, \widetilde{\Delta}(F_k)]_1 = 0 \qquad (1 \le k < r)$$
for every $U_q(\mathfrak{so}_{2r+1})$-module $M$ over a commutative ring $R$ with `SoOddQReg s`.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 1. Kronecker Helpers, Algebraic Identities, and Rank-$1$ Base Case -/

section KroneckerAndBase

variable {R : Type*} [CommRing R] {s : Rˣ}

lemma sub_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*} (A₁ A₂ : Matrix ι₁ ι₂ R) (B : Matrix κ₁ κ₂ R) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

lemma kronecker_sub {ι₁ ι₂ κ₁ κ₂ : Type*} (A : Matrix ι₁ ι₂ R) (B₁ B₂ : Matrix κ₁ κ₂ R) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

lemma neg_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*} (A : Matrix ι₁ ι₂ R) (B : Matrix κ₁ κ₂ R) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply]
  ring

lemma kronecker_neg {ι₁ ι₂ κ₁ κ₂ : Type*} (A : Matrix ι₁ ι₂ R) (B : Matrix κ₁ κ₂ R) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply]
  ring

lemma thetaBlockDiff_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlockDiff M i =
      (∑ j ∈ Finset.Ioo i r, soOddCm s • (soOddEm M i j ⊗ₖ spinorFm r R s i j)) +
      soOddCs s • (soOddEs M i ⊗ₖ spinorFs r R s i) +
      (∑ j ∈ Finset.Ioo i r, soOddCp s • (soOddEp M i j ⊗ₖ spinorFpHat r R s i j)) := rfl

lemma thetaBlock_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlock M i = 1 + thetaBlockDiff M i := rfl

lemma thetaBlockInv_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlockInv M i = 1 - thetaBlockDiff M i := rfl

lemma thetaMS_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    thetaMS M = ((List.range r).map (thetaBlock M)).prod := rfl

lemma soOddDE_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    soOddDE M k = soOddE M k ⊗ₖ soOddK (SoOddQMod.spinor r R s) k +
      (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) k := rfl

lemma soOddTdE_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    soOddTdE M k = soOddE M k ⊗ₖ soOddKInv (SoOddQMod.spinor r R s) k +
      (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) k := rfl

lemma soOddDF_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    soOddDF M k = soOddF M k ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
      soOddKInv M k ⊗ₖ soOddF (SoOddQMod.spinor r R s) k := rfl

lemma soOddTdF_def {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    soOddTdF M k = soOddF M k ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
      soOddK M k ⊗ₖ soOddF (SoOddQMod.spinor r R s) k := rfl

lemma soOddCm_def (s : Rˣ) :
    soOddCm s = ((s ^ 4 : Rˣ) : R) - ((s⁻¹ ^ 4 : Rˣ) : R) := rfl

lemma soOddCs_def (s : Rˣ) :
    soOddCs s = ((s ^ 2 : Rˣ) : R) - ((s⁻¹ ^ 2 : Rˣ) : R) := rfl

lemma soOddCp_def (s : Rˣ) :
    soOddCp s = (1 : R) - ((s ^ 4 : Rˣ) : R) := rfl

private lemma s2_mul_inv_s2 (s : Rˣ) :
    ((s ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]

private lemma s4_mul_inv_s4 (s : Rˣ) :
    ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]

private lemma s2_sq_eq_s4 (s : Rˣ) :
    ((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
  rw [← Units.val_mul]; congr 1; rw [← pow_add]

private lemma inv_s2_sq_eq_inv_s4 (s : Rˣ) :
    ((s⁻¹ ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
  rw [← Units.val_mul]; congr 1; rw [← pow_add]

private lemma inv_s4_mul_s2 (s : Rˣ) :
    ((s⁻¹ ^ 4 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = ((s⁻¹ ^ 2 : Rˣ) : R) := by
  rw [← inv_s2_sq_eq_inv_s4, mul_assoc, mul_comm ((s⁻¹ ^ 2 : Rˣ) : R) ((s ^ 2 : Rˣ) : R),
    s2_mul_inv_s2, mul_one]

private lemma s4_mul_inv_s2 (s : Rˣ) :
    ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) = ((s ^ 2 : Rˣ) : R) := by
  rw [← s2_sq_eq_s4, mul_assoc, s2_mul_inv_s2, mul_one]

private lemma soOddCm_mul_s2_add_soOddCs (s : Rˣ) :
    soOddCm s * ((s ^ 2 : Rˣ) : R) + soOddCs s * (-((s ^ 4 : Rˣ) : R) - 1) = 0 := by
  rw [soOddCm_def, soOddCs_def]
  linear_combination -inv_s4_mul_s2 s + s4_mul_inv_s2 s

private lemma soOddCs_mul_s2_add_inv_s2 (s : Rˣ) :
    soOddCs s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) - soOddCm s = 0 := by
  rw [soOddCm_def, soOddCs_def]
  linear_combination s2_sq_eq_s4 s - inv_s2_sq_eq_inv_s4 s

private lemma soOddCs_mul_s4_add_one (s : Rˣ) :
    soOddCs s * (((s ^ 4 : Rˣ) : R) + 1) +
      soOddCp s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) = 0 := by
  rw [soOddCs_def, soOddCp_def]
  linear_combination -2 * s4_mul_inv_s2 s

lemma kronecker_qComm_e {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : R) (A E : Matrix ι ι R) (B K e : Matrix κ κ R)
    (hKB : K * B = u • (B * K)) :
    qComm (1 : R) (A ⊗ₖ B) (E ⊗ₖ K + (1 : Matrix ι ι R) ⊗ₖ e) =
      qComm u A E ⊗ₖ (B * K) + A ⊗ₖ qComm (1 : R) B e := by
  simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul, hKB,
    Matrix.kronecker_smul, Matrix.smul_kronecker, sub_kronecker, kronecker_sub,
    mul_one, one_mul]
  abel

lemma kronecker_qComm_f {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : R) (A F K : Matrix ι ι R) (B f : Matrix κ κ R)
    (hAK : A * K = v • (K * A)) :
    qComm (1 : R) (A ⊗ₖ B) (F ⊗ₖ (1 : Matrix κ κ R) + K ⊗ₖ f) =
      qComm (1 : R) A F ⊗ₖ B - (K * A) ⊗ₖ qComm v f B := by
  simp only [qComm_def, one_smul, mul_add, add_mul, ← Matrix.mul_kronecker_mul, hAK,
    Matrix.kronecker_smul, Matrix.smul_kronecker, sub_kronecker, kronecker_sub,
    mul_one, one_mul]
  abel

lemma qComm_sum_left {α A : Type*} [Ring A] [Algebra R A] (u : R) (S : Finset α)
    (f : α → A) (b : A) :
    qComm u (∑ x ∈ S, f x) b = ∑ x ∈ S, qComm u (f x) b := by
  simp only [qComm_def, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_sub_distrib]

lemma qComm_add_left {A : Type*} [Ring A] [Algebra R A] (u : R) (a₁ a₂ b : A) :
    qComm u (a₁ + a₂) b = qComm u a₁ b + qComm u a₂ b := by
  simp only [qComm_def, add_mul, mul_add, smul_add]; abel

lemma qComm_smul_left {A : Type*} [Ring A] [Algebra R A] (u c : R) (a b : A) :
    qComm u (c • a) b = c • qComm u a b := by
  simp only [qComm_def, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm u c]

lemma qComm_one_symm {A : Type*} [Ring A] [Algebra R A] {a b : A}
    (h : qComm (1 : R) a b = 0) : qComm (1 : R) b a = 0 := by
  have h1 := (qComm_one_eq_zero_iff (R := R) a b).mp h
  exact (qComm_one_eq_zero_iff (R := R) b a).mpr h1.symm

lemma soOddCm_smul_hOp_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk : k + 1 < r) :
    soOddCm s • hOp M ⟨k, by omega⟩ = soOddK M k - soOddKInv M k := by
  rw [soOddK_of_lt M (by omega), soOddKInv_of_lt M (by omega)]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, hOp_apply, Matrix.sub_apply, SoOddQMod.kOp_apply,
    SoOddQMod.kInvOp_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, soOddQi_apply, hk]
    have hinv : (((s ^ 4)⁻¹ : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by rw [inv_pow]
    have hq := qInt_mul_sub (s ^ 4) (soOddCoroot r ⟨k, by omega⟩ (M.wt y))
    have hcor := soOddQi_zpow_coroot r s ⟨k, by omega⟩ (M.wt y)
      (fun h ↦ M.wt_even y ⟨k, by omega⟩ h)
    simp only [soOddQi_apply, hk, ↓reduceIte] at hcor
    have hneg : ((s ^ 4 : Rˣ) ^ (-soOddCoroot r ⟨k, by omega⟩ (M.wt y)) : Rˣ) =
        (s ^ 2) ^ (-soOddKExp r ⟨k, by omega⟩ (M.wt y)) := by
      rw [zpow_neg, zpow_neg, hcor]
    rw [soOddCm_def, ← hinv, hq, hcor, hneg]
  · simp [hyx]

lemma soOddCs_smul_hOp_last {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 0 < r) :
    soOddCs s • hOp M ⟨r - 1, by omega⟩ = soOddK M (r - 1) - soOddKInv M (r - 1) := by
  rw [soOddK_of_lt M (by omega), soOddKInv_of_lt M (by omega)]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, hOp_apply, Matrix.sub_apply, SoOddQMod.kOp_apply,
    SoOddQMod.kInvOp_apply]
  by_cases hyx : y = x
  · subst hyx
    have hnl : ¬(r - 1 + 1 < r) := by omega
    simp only [↓reduceIte, soOddQi_apply, hnl]
    have hinv : (((s ^ 2)⁻¹ : Rˣ) : R) = ((s⁻¹ ^ 2 : Rˣ) : R) := by rw [inv_pow]
    have hq := qInt_mul_sub (s ^ 2) (soOddCoroot r ⟨r - 1, by omega⟩ (M.wt y))
    have hcor := soOddQi_zpow_coroot r s ⟨r - 1, by omega⟩ (M.wt y)
      (fun h ↦ absurd h hnl)
    simp only [soOddQi_apply, hnl, ↓reduceIte] at hcor
    have hneg : ((s ^ 2 : Rˣ) ^ (-soOddCoroot r ⟨r - 1, by omega⟩ (M.wt y)) : Rˣ) =
        (s ^ 2) ^ (-soOddKExp r ⟨r - 1, by omega⟩ (M.wt y)) := by
      rw [zpow_neg, zpow_neg, hcor]
    rw [soOddCs_def, ← hinv, hq, hcor, hneg]
  · simp [hyx]

private lemma zpow_s2_two (s : Rˣ) :
    (((s ^ 2 : Rˣ) ^ (2 : ℤ) : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
  congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]

private lemma zpow_s2_neg_two (s : Rˣ) :
    (((s ^ 2 : Rˣ) ^ (-2 : ℤ) : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
  congr 1; rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← pow_mul, inv_pow]

private lemma kInv_spinor_mul_of_shiftsWt {r k : ℕ} (hk : k < r) {w : Fin r → ℤ}
    {B : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hB : ShiftsWt (SoOddQMod.spinor r R s) (-w) B) :
    soOddKInv (SoOddQMod.spinor r R s) k * B =
      (((s ^ 2) ^ soOddKExp r ⟨k, hk⟩ w : Rˣ) : R) •
        (B * soOddKInv (SoOddQMod.spinor r R s) k) := by
  rw [soOddKInv_of_lt _ hk]
  simpa only [soOddKExp_neg, neg_neg] using kInvOp_mul_of_shiftsWt hB ⟨k, hk⟩

private lemma mul_soOddK_of_shiftsWt {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : SoOddQMod r R s ι} (hk : k < r) {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) :
    A * soOddK M k = (((s ^ 2) ^ (-soOddKExp r ⟨k, hk⟩ w) : Rˣ) : R) • (soOddK M k * A) := by
  rw [soOddK_of_lt M hk]
  have h := kOp_mul_of_shiftsWt hA ⟨k, hk⟩
  have hu : (((s ^ 2) ^ (-soOddKExp r ⟨k, hk⟩ w) : Rˣ) : R) *
      (((s ^ 2) ^ soOddKExp r ⟨k, hk⟩ w : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one, ← zpow_add, neg_add_cancel, zpow_zero]
  rw [h, smul_smul, hu, one_smul]

private lemma kExp_rootM0 {r j k : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddKExp r ⟨k, hkr⟩ (soOddRootM r 0 j) =
      if k = j then -2 else if k + 1 = j then 2 else 0 := by
  by_cases hlt : k + 1 < r
  · simp only [soOddKExp_apply, soOddRootM_apply, hlt, ↓reduceIte, show ¬(k = 0) by omega,
      show ¬(k + 1 = 0) by omega]
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k + 1 = j
      · subst h2; simp
      · simp [h1, h2]
  · simp only [soOddKExp_apply, soOddRootM_apply, hlt, ↓reduceIte, show ¬(k = 0) by omega]
    by_cases h1 : k = j
    · subst h1; simp
    · simp [h1, show ¬(k + 1 = j) by omega]

private lemma kExp_rootS0 {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddKExp r ⟨k, hkr⟩ (soOddRootS r 0) = 0 := by
  by_cases hlt : k + 1 < r
  · simp [soOddKExp_apply, soOddRootS_apply, hlt, show ¬(k = 0) by omega]
  · simp [soOddKExp_apply, soOddRootS_apply, hlt, show ¬(k = 0) by omega]

private lemma kExp_rootP0 {r j k : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddKExp r ⟨k, hkr⟩ (soOddRootP r 0 j) =
      if k = j then 2 else if k + 1 = j then -2 else 0 := by
  by_cases hlt : k + 1 < r
  · simp only [soOddKExp_apply, soOddRootP_apply, hlt, ↓reduceIte, show ¬(k = 0) by omega,
      show ¬(k + 1 = 0) by omega]
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k + 1 = j
      · subst h2; simp
      · simp [h1, h2]
  · simp only [soOddKExp_apply, soOddRootP_apply, hlt, ↓reduceIte, show ¬(k = 0) by omega]
    by_cases h1 : k = j
    · subst h1; simp
    · simp [h1, show ¬(k + 1 = j) by omega]

private lemma spinorFm0_last_mul_kInv_last {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    spinorFm r R s 0 (r - 1) * soOddKInv (SoOddQMod.spinor r R s) (r - 1) =
      ((s ^ 2 : Rˣ) : R) • spinorFm r R s 0 (r - 1) := by
  rw [spinorFm_of_lt s (by omega) (by omega), soOddKInv_spinor_last s (by omega),
    monomialMat_mul_diagonal, smul_monomialMat]
  refine monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  simp only [hx.2, reduceCtorEq, ↓reduceIte]; ring

lemma sl2_t0_intertwine_e {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : R) (E : Matrix ι ι R)
    (e f K KInv : Matrix κ κ R)
    (hfk : f * K = KInv * f) (hcomm : c • (f * e - e * f) = KInv - K) :
    (E ⊗ₖ KInv + (1 : Matrix ι ι R) ⊗ₖ e) * (1 + c • (E ⊗ₖ f)) =
      (1 + c • (E ⊗ₖ f)) * (E ⊗ₖ K + (1 : Matrix ι ι R) ⊗ₖ e) := by
  have h1 : E ⊗ₖ KInv - E ⊗ₖ K = c • (E ⊗ₖ (f * e)) - c • (E ⊗ₖ (e * f)) := by
    rw [← smul_sub, ← kronecker_sub, ← kronecker_sub, ← Matrix.kronecker_smul, hcomm]
  have h2 : E ⊗ₖ KInv + c • (E ⊗ₖ (e * f)) = E ⊗ₖ K + c • (E ⊗ₖ (f * e)) := by
    calc E ⊗ₖ KInv + c • (E ⊗ₖ (e * f))
        = (E ⊗ₖ KInv - E ⊗ₖ K) + E ⊗ₖ K + c • (E ⊗ₖ (e * f)) := by abel
      _ = (c • (E ⊗ₖ (f * e)) - c • (E ⊗ₖ (e * f))) + E ⊗ₖ K +
          c • (E ⊗ₖ (e * f)) := by rw [h1]
      _ = E ⊗ₖ K + c • (E ⊗ₖ (f * e)) := by abel
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    ← Matrix.mul_kronecker_mul, hfk]
  calc _ = (E ⊗ₖ KInv + c • (E ⊗ₖ (e * f))) +
        ((1 : Matrix ι ι R) ⊗ₖ e + c • ((E * E) ⊗ₖ (KInv * f))) := by abel
    _ = (E ⊗ₖ K + c • (E ⊗ₖ (f * e))) +
        ((1 : Matrix ι ι R) ⊗ₖ e + c • ((E * E) ⊗ₖ (KInv * f))) := by rw [h2]
    _ = _ := by abel

lemma sl2_t0_intertwine_f {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : R) (E F K KInv : Matrix ι ι R) (f : Matrix κ κ R)
    (hf2 : f * f = 0) (hcomm : c • (E * F - F * E) = K - KInv) :
    (F ⊗ₖ (1 : Matrix κ κ R) + K ⊗ₖ f) * (1 + c • (E ⊗ₖ f)) =
      (1 + c • (E ⊗ₖ f)) * (F ⊗ₖ (1 : Matrix κ κ R) + KInv ⊗ₖ f) := by
  have h1 : K ⊗ₖ f - KInv ⊗ₖ f = c • ((E * F) ⊗ₖ f) - c • ((F * E) ⊗ₖ f) := by
    rw [← smul_sub, ← sub_kronecker, ← sub_kronecker, ← Matrix.smul_kronecker, hcomm]
  have h2 : K ⊗ₖ f + c • ((F * E) ⊗ₖ f) = KInv ⊗ₖ f + c • ((E * F) ⊗ₖ f) := by
    calc K ⊗ₖ f + c • ((F * E) ⊗ₖ f)
        = (K ⊗ₖ f - KInv ⊗ₖ f) + KInv ⊗ₖ f + c • ((F * E) ⊗ₖ f) := by abel
      _ = (c • ((E * F) ⊗ₖ f) - c • ((F * E) ⊗ₖ f)) + KInv ⊗ₖ f +
          c • ((F * E) ⊗ₖ f) := by rw [h1]
      _ = KInv ⊗ₖ f + c • ((E * F) ⊗ₖ f) := by abel
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    ← Matrix.mul_kronecker_mul, hf2, Matrix.kronecker_zero, smul_zero, add_zero]
  calc _ = (K ⊗ₖ f + c • ((F * E) ⊗ₖ f)) + F ⊗ₖ (1 : Matrix κ κ R) := by abel
    _ = (KInv ⊗ₖ f + c • ((E * F) ⊗ₖ f)) + F ⊗ₖ (1 : Matrix κ κ R) := by rw [h2]
    _ = _ := by abel

/-- Rank-$1$ base case for $\Delta(E_0) \to \widetilde{\Delta}(E_0)$ intertwining. -/
lemma thetaBlock_zero_intertwine_r1_dE {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod 1 R s ι) :
    soOddTdE M 0 * thetaBlock M 0 = thetaBlock M 0 * soOddDE M 0 := by
  have hdiff : thetaBlockDiff M 0 =
      soOddCs s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor 1 R s) 0) := by
    rw [thetaBlockDiff_def]
    have hempty : Finset.Ioo 0 1 = ∅ := by decide
    simp only [hempty, Finset.sum_empty, zero_add, add_zero]
    rw [soOddEs_last M (by omega), spinorFs_last s (by omega)]
  rw [thetaBlock_def, hdiff, soOddTdE_def, soOddDE_def]
  refine sl2_t0_intertwine_e (soOddCs s) _ _ _ _ _ ?_ ?_
  · rw [soOddF_spinor_last s (by omega), soOddK_spinor_last s (by omega),
      soOddKInv_spinor_last s (by omega), monomialMat_mul_diagonal, diagonal_mul_monomialMat]
    refine monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
    have hx0 : x 0 = true := hx
    simp [hx0, spinorSet_apply]
  · have h := qComm_eOp_fOp_self (SoOddQMod.spinor 1 R s) (k := 0) (by omega)
    rw [qComm_def, one_smul] at h
    have hs := soOddCs_smul_hOp_last (SoOddQMod.spinor 1 R s) (by omega)
    rw [← h] at hs
    calc soOddCs s • (soOddF (SoOddQMod.spinor 1 R s) 0 * soOddE (SoOddQMod.spinor 1 R s) 0 -
            soOddE (SoOddQMod.spinor 1 R s) 0 * soOddF (SoOddQMod.spinor 1 R s) 0)
        = -(soOddCs s • (soOddE (SoOddQMod.spinor 1 R s) 0 * soOddF (SoOddQMod.spinor 1 R s) 0 -
            soOddF (SoOddQMod.spinor 1 R s) 0 * soOddE (SoOddQMod.spinor 1 R s) 0)) := by
            rw [← smul_neg, neg_sub]
      _ = soOddKInv (SoOddQMod.spinor 1 R s) 0 - soOddK (SoOddQMod.spinor 1 R s) 0 := by
            rw [hs, neg_sub]

/-- Rank-$1$ base case for $\Delta(F_0) \to \widetilde{\Delta}(F_0)$ intertwining. -/
lemma thetaBlock_zero_intertwine_r1_dF {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod 1 R s ι) :
    soOddTdF M 0 * thetaBlock M 0 = thetaBlock M 0 * soOddDF M 0 := by
  have hdiff : thetaBlockDiff M 0 =
      soOddCs s • (soOddE M 0 ⊗ₖ soOddF (SoOddQMod.spinor 1 R s) 0) := by
    rw [thetaBlockDiff_def]
    have hempty : Finset.Ioo 0 1 = ∅ := by decide
    simp only [hempty, Finset.sum_empty, zero_add, add_zero]
    rw [soOddEs_last M (by omega), spinorFs_last s (by omega)]
  rw [thetaBlock_def, hdiff, soOddTdF_def, soOddDF_def]
  refine sl2_t0_intertwine_f (soOddCs s) _ _ _ _ _ ?_ ?_
  · rw [← spinorFs_last s (by omega)]
    exact isBlockIOp_mul_eq_zero (isBlockIOp_spinorFs 1 0 s) (isBlockIOp_spinorFs 1 0 s)
  · have h := qComm_eOp_fOp_self M (k := 0) (by omega)
    rw [qComm_def, one_smul] at h
    have hs := soOddCs_smul_hOp_last M (by omega)
    rwa [← h] at hs

end KroneckerAndBase

/-! ### 2. Block-0 Commutation with $\widetilde{\Delta}(E_k)$ and $\widetilde{\Delta}(F_k)$
($1 \le k < r$) -/

section Block0Comm

variable {R : Type*} [CommRing R] {s : Rˣ}

private lemma sum_Ioo_eq_two_terms {α : Type*} [AddCommMonoid α] {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k + 1 < r) (f : ℕ → α)
    (hzero : ∀ j ∈ Finset.Ioo 0 r, j ≠ k → j ≠ k + 1 → f j = 0) :
    ∑ j ∈ Finset.Ioo 0 r, f j = f k + f (k + 1) := by
  have hk_mem : k ∈ Finset.Ioo 0 r := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hk1_mem : k + 1 ∈ (Finset.Ioo 0 r).erase k :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ioo.mpr ⟨by omega, hkr⟩⟩
  rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk1_mem]
  have hrest : ∑ x ∈ ((Finset.Ioo 0 r).erase k).erase (k + 1), f x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_erase] at hj
      exact hzero j hj.2.2 hj.2.1 hj.1
  rw [hrest, add_zero]

private lemma sum_Ioo_eq_last_term {α : Type*} [AddCommMonoid α] {r : ℕ}
    (hr : 2 ≤ r) (f : ℕ → α)
    (hzero : ∀ j ∈ Finset.Ioo 0 r, j ≠ r - 1 → f j = 0) :
    ∑ j ∈ Finset.Ioo 0 r, f j = f (r - 1) :=
  Finset.sum_eq_single (r - 1) (fun j hj hne ↦ hzero j hj hne)
    (fun h ↦ absurd (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) h)

/-- Block-0 commutation with $\widetilde{\Delta}(E_k)$ for $1 \le k < r$. -/
lemma thetaBlockDiff_zero_comm_tdE {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hk1 : 1 ≤ k) (hkr : k < r) :
    qComm (1 : R) (thetaBlockDiff M 0) (soOddTdE M k) = 0 := by
  have hb0 := soOddBlock0E M hreg
  rw [thetaBlockDiff_def, qComm_add_left, qComm_add_left, qComm_sum_left, qComm_sum_left]
  have hEm_term : ∀ j, 1 ≤ j → j < r →
      qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdE M k) =
        soOddCm s • (qComm (((s ^ 2) ^ soOddKExp r ⟨k, hkr⟩ (soOddRootM r 0 j) : Rˣ) : R)
            (soOddEm M 0 j) (soOddE M k) ⊗ₖ
              (spinorFm r R s 0 j * soOddKInv (SoOddQMod.spinor r R s) k) +
          soOddEm M 0 j ⊗ₖ qComm (1 : R) (spinorFm r R s 0 j)
            (soOddE (SoOddQMod.spinor r R s) k)) := fun j hj1 hjr ↦ by
    rw [qComm_smul_left, soOddTdE_def,
      kronecker_qComm_e _ _ _ _ _ _ (kInv_spinor_mul_of_shiftsWt hkr (shiftsWt_spinorFm s hj1 hjr))]
  have hEp_term : ∀ j, 1 ≤ j → j < r →
      qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j)) (soOddTdE M k) =
        soOddCp s • (qComm (((s ^ 2) ^ soOddKExp r ⟨k, hkr⟩ (soOddRootP r 0 j) : Rˣ) : R)
            (soOddEp M 0 j) (soOddE M k) ⊗ₖ
              (spinorFpHat r R s 0 j * soOddKInv (SoOddQMod.spinor r R s) k) +
          soOddEp M 0 j ⊗ₖ qComm (1 : R) (spinorFpHat r R s 0 j)
            (soOddE (SoOddQMod.spinor r R s) k)) := fun j hj1 hjr ↦ by
    rw [qComm_smul_left, soOddTdE_def,
      kronecker_qComm_e _ _ _ _ _ _
        (kInv_spinor_mul_of_shiftsWt hkr (shiftsWt_spinorFpHat s hj1 hjr))]
  have hEs_term : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0)) (soOddTdE M k) =
      soOddCs s • (qComm (1 : R) (soOddEs M 0) (soOddE M k) ⊗ₖ
          (spinorFs r R s 0 * soOddKInv (SoOddQMod.spinor r R s) k) +
        soOddEs M 0 ⊗ₖ qComm (1 : R) (spinorFs r R s 0)
          (soOddE (SoOddQMod.spinor r R s) k)) := by
    have hk0 := kInv_spinor_mul_of_shiftsWt hkr (shiftsWt_spinorFs s (by omega : 0 < r))
    rw [kExp_rootS0 hk1 hkr, zpow_zero, Units.val_one] at hk0
    rw [qComm_smul_left, soOddTdE_def, kronecker_qComm_e _ _ _ _ _ _ hk0]
  by_cases hklast : k + 1 < r
  · have hsum1 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdE M k) = 0 := by
      rw [sum_Ioo_eq_two_terms hk1 hklast]
      · rw [hEm_term k hk1 hkr, hEm_term (k + 1) (by omega) hklast,
          kExp_rootM0 hk1 hkr hk1 hkr, kExp_rootM0 (by omega) hklast hk1 hkr]
        simp only [↓reduceIte, show ¬(k = k + 1) by omega, zpow_s2_neg_two, zpow_s2_two,
          soOddEm_qComm_e M hk1 hklast,
          spinorFm0_comm_e_ne s hk1 hkr hk1 hkr (by omega),
          spinorFm0_comm_e_eq s hk1 hklast]
        have hprev := hb0.em_e_prev (k + 1) (by omega) hklast
        rw [Nat.add_sub_cancel] at hprev
        rw [hprev, Matrix.zero_kronecker, Matrix.kronecker_zero, kronecker_neg,
          add_zero, zero_add, smul_neg, add_neg_cancel]
      · intro j hj hne1 hne2
        simp only [Finset.mem_Ioo] at hj
        rw [hEm_term j (by omega) hj.2, kExp_rootM0 (by omega) hj.2 hk1 hkr]
        simp only [show k ≠ j by omega, show k + 1 ≠ j by omega, ↓reduceIte, zpow_zero,
          Units.val_one, hb0.em_e_far j k (by omega) hj.2 hk1 hkr (by omega) (by omega),
          spinorFm0_comm_e_ne s (by omega) hj.2 hk1 hkr (by omega),
          Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, smul_zero]
    have hsum2 : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0)) (soOddTdE M k) =
        0 := by
      rw [hEs_term, hb0.es_e_lt k hk1 hklast, spinorFs0_comm_e_lt s hk1 hklast,
        Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, smul_zero]
    have hsum3 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j)) (soOddTdE M k) =
        0 := by
      rw [sum_Ioo_eq_two_terms hk1 hklast]
      · rw [hEp_term k hk1 hkr, hEp_term (k + 1) (by omega) hklast,
          kExp_rootP0 hk1 hkr hk1 hkr, kExp_rootP0 (by omega) hklast hk1 hkr]
        simp only [↓reduceIte, show ¬(k = k + 1) by omega, zpow_s2_two, zpow_s2_neg_two,
          hb0.ep_e_self k hk1 hklast, spinorFpHat0_comm_e_eq s hk1 hklast,
          (soOddEp_step M (i := 0) (j := k) (by omega) hklast).symm,
          spinorFpHat0_comm_e_ne s (by omega) hklast hk1 hkr (by omega)]
        rw [Matrix.zero_kronecker, Matrix.kronecker_zero, kronecker_neg,
          add_zero, zero_add, smul_neg, neg_add_cancel]
      · intro j hj hne1 hne2
        simp only [Finset.mem_Ioo] at hj
        rw [hEp_term j (by omega) hj.2, kExp_rootP0 (by omega) hj.2 hk1 hkr]
        simp only [show k ≠ j by omega, show k + 1 ≠ j by omega, ↓reduceIte, zpow_zero,
          Units.val_one, hb0.ep_e_far j k (by omega) hj.2 hk1 hkr (by omega) (by omega),
          spinorFpHat0_comm_e_ne s (by omega) hj.2 hk1 hkr (by omega),
          Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, smul_zero]
    rw [hsum1, hsum2, hsum3, add_zero, add_zero]
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    have hr2 : 2 ≤ r := by omega
    have hsum1 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdE M (r - 1)) =
        (soOddCm s * ((s ^ 2 : Rˣ) : R)) • (soOddEs M 0 ⊗ₖ spinorFm r R s 0 (r - 1)) := by
      rw [sum_Ioo_eq_last_term hr2]
      · rw [hEm_term (r - 1) hk1 hkr, kExp_rootM0 hk1 hkr hk1 hkr]
        simp only [↓reduceIte, zpow_s2_neg_two, soOddEm_qComm_e_last M hr2,
          spinorFm0_comm_e_ne s hk1 hkr hk1 hkr (by omega),
          spinorFm0_last_mul_kInv_last s hr2, Matrix.kronecker_zero, add_zero,
          Matrix.kronecker_smul, smul_smul]
      · intro j hj hne
        simp only [Finset.mem_Ioo] at hj
        rw [hEm_term j (by omega) hj.2, kExp_rootM0 (by omega) hj.2 hk1 hkr]
        simp only [show r - 1 ≠ j by omega, show r - 1 + 1 ≠ j by omega, ↓reduceIte, zpow_zero,
          Units.val_one, hb0.em_e_far j (r - 1) (by omega) hj.2 hk1 hkr (by omega) (by omega),
          spinorFm0_comm_e_ne s (by omega) hj.2 hk1 hkr (by omega),
          Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, smul_zero]
    have hsum2 : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0))
          (soOddTdE M (r - 1)) =
        soOddCs s • (soOddEp M 0 (r - 1) ⊗ₖ
          (spinorFs r R s 0 * soOddKInv (SoOddQMod.spinor r R s) (r - 1))) +
        (soOddCs s * (-((s ^ 4 : Rˣ) : R) - 1)) •
          (soOddEs M 0 ⊗ₖ spinorFm r R s 0 (r - 1)) := by
      rw [hEs_term, ← soOddEp_last M (by omega), qComm_def, one_smul,
        spinorFs0_mul_e_last s hr2, e_last_mul_spinorFs0 s hr2]
      have hsub : -((s ^ 4 : Rˣ) : R) • spinorFm r R s 0 (r - 1) - spinorFm r R s 0 (r - 1) =
          (-((s ^ 4 : Rˣ) : R) - 1) • spinorFm r R s 0 (r - 1) := by
        rw [sub_smul, one_smul, neg_smul]
      rw [hsub, Matrix.kronecker_smul, smul_add, smul_smul]
    have hsum3 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j))
          (soOddTdE M (r - 1)) =
        (soOddCp s * ((s⁻¹ ^ 2 : Rˣ) : R)) • (soOddEp M 0 (r - 1) ⊗ₖ
          (spinorFs r R s 0 * soOddKInv (SoOddQMod.spinor r R s) (r - 1))) := by
      rw [sum_Ioo_eq_last_term hr2]
      · rw [hEp_term (r - 1) hk1 hkr, kExp_rootP0 hk1 hkr hk1 hkr]
        simp only [↓reduceIte, zpow_s2_two, hb0.ep_e_last hr2,
          spinorFpHat0_comm_e_last s hr2, Matrix.zero_kronecker, zero_add,
          Matrix.kronecker_smul, smul_smul]
      · intro j hj hne
        simp only [Finset.mem_Ioo] at hj
        rw [hEp_term j (by omega) hj.2, kExp_rootP0 (by omega) hj.2 hk1 hkr]
        simp only [show r - 1 ≠ j by omega, show r - 1 + 1 ≠ j by omega, ↓reduceIte, zpow_zero,
          Units.val_one, hb0.ep_e_far j (r - 1) (by omega) hj.2 hk1 hkr (by omega) (by omega),
          spinorFpHat0_comm_e_ne s (by omega) hj.2 hk1 hkr (by omega),
          Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, smul_zero]
    rw [hsum1, hsum2, hsum3]
    set X := soOddEs M 0 ⊗ₖ spinorFm r R s 0 (r - 1)
    set Y := soOddEp M 0 (r - 1) ⊗ₖ
      (spinorFs r R s 0 * soOddKInv (SoOddQMod.spinor r R s) (r - 1))
    calc (soOddCm s * ((s ^ 2 : Rˣ) : R)) • X +
            (soOddCs s • Y + (soOddCs s * (-((s ^ 4 : Rˣ) : R) - 1)) • X) +
            (soOddCp s * ((s⁻¹ ^ 2 : Rˣ) : R)) • Y
        = (soOddCm s * ((s ^ 2 : Rˣ) : R) + soOddCs s * (-((s ^ 4 : Rˣ) : R) - 1)) • X +
            (soOddCs s + soOddCp s * ((s⁻¹ ^ 2 : Rˣ) : R)) • Y := by
            rw [add_smul, add_smul]; abel
      _ = 0 := by
            rw [soOddCm_mul_s2_add_soOddCs, soOddCs_add_soOddCp_mul_inv_s2, zero_smul, zero_smul,
              add_zero]

/-- Block-0 commutation with $\widetilde{\Delta}(F_k)$ for $1 \le k < r$. -/
lemma thetaBlockDiff_zero_comm_tdF {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hk1 : 1 ≤ k) (hkr : k < r) :
    qComm (1 : R) (thetaBlockDiff M 0) (soOddTdF M k) = 0 := by
  rw [thetaBlockDiff_def, qComm_add_left, qComm_add_left, qComm_sum_left, qComm_sum_left]
  have hEm_term : ∀ j, 1 ≤ j → j < r →
      qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdF M k) =
        soOddCm s • (qComm (1 : R) (soOddEm M 0 j) (soOddF M k) ⊗ₖ spinorFm r R s 0 j -
          (soOddK M k * soOddEm M 0 j) ⊗ₖ
            qComm (((s ^ 2) ^ (-soOddKExp r ⟨k, hkr⟩ (soOddRootM r 0 j)) : Rˣ) : R)
              (soOddF (SoOddQMod.spinor r R s) k) (spinorFm r R s 0 j)) := fun j hj1 hjr ↦ by
    rw [qComm_smul_left, soOddTdF_def,
      kronecker_qComm_f _ _ _ _ _ _ (mul_soOddK_of_shiftsWt hkr (shiftsWt_soOddEm M hj1 hjr))]
  have hEp_term : ∀ j, 1 ≤ j → j < r →
      qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j)) (soOddTdF M k) =
        soOddCp s • (qComm (1 : R) (soOddEp M 0 j) (soOddF M k) ⊗ₖ spinorFpHat r R s 0 j -
          (soOddK M k * soOddEp M 0 j) ⊗ₖ
            qComm (((s ^ 2) ^ (-soOddKExp r ⟨k, hkr⟩ (soOddRootP r 0 j)) : Rˣ) : R)
              (soOddF (SoOddQMod.spinor r R s) k) (spinorFpHat r R s 0 j)) := fun j hj1 hjr ↦ by
    rw [qComm_smul_left, soOddTdF_def,
      kronecker_qComm_f _ _ _ _ _ _ (mul_soOddK_of_shiftsWt hkr (shiftsWt_soOddEp M hj1 hjr))]
  have hEs_term : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0)) (soOddTdF M k) =
      soOddCs s • (qComm (1 : R) (soOddEs M 0) (soOddF M k) ⊗ₖ spinorFs r R s 0 -
        (soOddK M k * soOddEs M 0) ⊗ₖ
          qComm (1 : R) (soOddF (SoOddQMod.spinor r R s) k) (spinorFs r R s 0)) := by
    have hk0 := mul_soOddK_of_shiftsWt hkr (shiftsWt_soOddEs M (by omega : 0 < r))
    rw [kExp_rootS0 hk1 hkr, neg_zero, zpow_zero, Units.val_one] at hk0
    rw [qComm_smul_left, soOddTdF_def, kronecker_qComm_f _ _ _ _ _ _ hk0]
  by_cases hklast : k + 1 < r
  · have hsum1 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdF M k) = 0 := by
      rw [sum_Ioo_eq_two_terms hk1 hklast]
      · rw [hEm_term k hk1 hkr, hEm_term (k + 1) (by omega) hklast,
          kExp_rootM0 hk1 hkr hk1 hkr, kExp_rootM0 (by omega) hklast hk1 hkr]
        simp only [↓reduceIte, show ¬(k = k + 1) by omega, neg_neg, zpow_s2_two, zpow_s2_neg_two,
          soOddEm_comm_f_lt M hk1 le_rfl hkr, f_qComm_spinorFm0_eq s hk1 hklast,
          soOddEm_comm_f_eq M hk1 hklast]
        have hq0 : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddF (SoOddQMod.spinor r R s) k)
            (spinorFm r R s 0 (k + 1)) = 0 := by
          rw [qComm_def, f_mul_spinorFm0_pred s hk1 hklast, spinorFm0_mul_f_pred s hk1 hklast,
            smul_zero, sub_self]
        rw [hq0, Matrix.zero_kronecker, Matrix.kronecker_zero, zero_sub, sub_zero, smul_neg,
          neg_add_cancel]
      · intro j hj hne1 hne2
        simp only [Finset.mem_Ioo] at hj
        rw [hEm_term j (by omega) hj.2, kExp_rootM0 (by omega) hj.2 hk1 hkr]
        simp only [show k ≠ j by omega, show k + 1 ≠ j by omega, ↓reduceIte, neg_zero, zpow_zero,
          Units.val_one, soOddEm_comm_f_ne M (by omega) hj.2 hk1 hkr (by omega),
          qComm_one_symm (spinorFm0_comm_f_ne s (by omega) hj.2 hk1 hkr (by omega) (by omega)),
          Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, smul_zero]
    have hsum2 : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0)) (soOddTdF M k) =
        0 := by
      rw [hEs_term, soOddEs_comm_f_lt M hk1 hklast,
        qComm_one_symm (spinorFs0_comm_f_lt s hk1 hklast),
        Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, smul_zero]
    have hsum3 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j)) (soOddTdF M k) =
        0 := by
      rw [sum_Ioo_eq_two_terms hk1 hklast]
      · rw [hEp_term k hk1 hkr, hEp_term (k + 1) (by omega) hklast,
          kExp_rootP0 hk1 hkr hk1 hkr, kExp_rootP0 (by omega) hklast hk1 hkr]
        simp only [↓reduceIte, show ¬(k = k + 1) by omega, neg_neg, zpow_s2_neg_two, zpow_s2_two,
          soOddEp_comm_f_eq M hk1 hklast, soOddEp_comm_f_lt M hk1 (Nat.lt_succ_self k) hklast,
          f_qComm_spinorFpHat0_eq s hk1 hklast]
        have hq0 : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddF (SoOddQMod.spinor r R s) k)
            (spinorFpHat r R s 0 k) = 0 := by
          rw [qComm_def, f_mul_spinorFpHat0_self s hk1 hkr, spinorFpHat0_mul_f_self s hk1 hkr,
            smul_zero, sub_self]
        rw [hq0, Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, zero_sub, smul_neg,
          add_neg_cancel]
      · intro j hj hne1 hne2
        simp only [Finset.mem_Ioo] at hj
        rw [hEp_term j (by omega) hj.2, kExp_rootP0 (by omega) hj.2 hk1 hkr]
        simp only [show k ≠ j by omega, show k + 1 ≠ j by omega, ↓reduceIte, neg_zero, zpow_zero,
          Units.val_one, soOddEp_comm_f_ne M hreg (by omega) hj.2 hk1 hkr (by omega),
          qComm_one_symm (spinorFpHat0_comm_f_ne s (by omega) hj.2 hk1 hkr (by omega) (by omega)),
          Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, smul_zero]
    rw [hsum1, hsum2, hsum3, add_zero, add_zero]
  · have hkeq : k = r - 1 := by omega
    subst hkeq
    have hr2 : 2 ≤ r := by omega
    have hsum1 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCm s • (soOddEm M 0 j ⊗ₖ spinorFm r R s 0 j)) (soOddTdF M (r - 1)) =
        (-soOddCm s) • ((soOddK M (r - 1) * soOddEm M 0 (r - 1)) ⊗ₖ spinorFs r R s 0) := by
      rw [sum_Ioo_eq_last_term hr2]
      · rw [hEm_term (r - 1) hk1 hkr, kExp_rootM0 hk1 hkr hk1 hkr]
        simp only [↓reduceIte, neg_neg, zpow_s2_two, soOddEm_comm_f_lt M hk1 le_rfl hkr,
          f_qComm_spinorFm0_last s hr2, Matrix.zero_kronecker, zero_sub, smul_neg, neg_smul]
      · intro j hj hne
        simp only [Finset.mem_Ioo] at hj
        rw [hEm_term j (by omega) hj.2, kExp_rootM0 (by omega) hj.2 hk1 hkr]
        simp only [show r - 1 ≠ j by omega, show r - 1 + 1 ≠ j by omega, ↓reduceIte, neg_zero,
          zpow_zero, Units.val_one]
        rw [soOddEm_comm_f_lt M (by omega) (by omega) hkr,
          qComm_one_symm (spinorFm0_comm_f_ne s (by omega) hj.2 hk1 hkr (by omega) (by omega)),
          Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, smul_zero]
    have hsum2 : qComm (1 : R) (soOddCs s • (soOddEs M 0 ⊗ₖ spinorFs r R s 0))
          (soOddTdF M (r - 1)) =
        (soOddCs s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) •
          ((soOddK M (r - 1) * soOddEm M 0 (r - 1)) ⊗ₖ spinorFs r R s 0) +
        (soOddCs s * (((s ^ 4 : Rˣ) : R) + 1)) •
          ((soOddK M (r - 1) * soOddEs M 0) ⊗ₖ spinorFpHat r R s 0 (r - 1)) := by
      rw [hEs_term, soOddEs_comm_f_last M hr2, qComm_def, one_smul, f_last_mul_spinorFs0 s hr2,
        spinorFs0_mul_f_last s hr2]
      have hsub : -((s ^ 4 : Rˣ) : R) • spinorFpHat r R s 0 (r - 1) -
          spinorFpHat r R s 0 (r - 1) =
          -((((s ^ 4 : Rˣ) : R) + 1) • spinorFpHat r R s 0 (r - 1)) := by
        rw [add_smul, one_smul, neg_add, neg_smul, sub_eq_add_neg]
      rw [hsub, kronecker_neg, sub_neg_eq_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
        smul_add, smul_smul, smul_smul]
    have hsum3 : ∑ j ∈ Finset.Ioo 0 r,
        qComm (1 : R) (soOddCp s • (soOddEp M 0 j ⊗ₖ spinorFpHat r R s 0 j))
          (soOddTdF M (r - 1)) =
        (soOddCp s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) •
          ((soOddK M (r - 1) * soOddEs M 0) ⊗ₖ spinorFpHat r R s 0 (r - 1)) := by
      rw [sum_Ioo_eq_last_term hr2]
      · rw [hEp_term (r - 1) hk1 hkr, kExp_rootP0 hk1 hkr hk1 hkr]
        simp only [↓reduceIte, zpow_s2_neg_two, soOddEp_comm_f_last M hr2]
        have hq0 : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddF (SoOddQMod.spinor r R s) (r - 1))
            (spinorFpHat r R s 0 (r - 1)) = 0 := by
          rw [qComm_def, f_mul_spinorFpHat0_self s hk1 hkr, spinorFpHat0_mul_f_self s hk1 hkr,
            smul_zero, sub_self]
        rw [hq0, Matrix.kronecker_zero, sub_zero, Matrix.smul_kronecker, smul_smul]
      · intro j hj hne
        simp only [Finset.mem_Ioo] at hj
        rw [hEp_term j (by omega) hj.2, kExp_rootP0 (by omega) hj.2 hk1 hkr]
        simp only [show r - 1 ≠ j by omega, show r - 1 + 1 ≠ j by omega, ↓reduceIte, neg_zero,
          zpow_zero, Units.val_one]
        rw [soOddEp_comm_f_ne M hreg (by omega) hj.2 hk1 hkr (by omega),
          qComm_one_symm (spinorFpHat0_comm_f_ne s (by omega) hj.2 hk1 hkr (by omega) (by omega)),
          Matrix.zero_kronecker, Matrix.kronecker_zero, sub_zero, smul_zero]
    rw [hsum1, hsum2, hsum3]
    set X := (soOddK M (r - 1) * soOddEm M 0 (r - 1)) ⊗ₖ spinorFs r R s 0
    set Y := (soOddK M (r - 1) * soOddEs M 0) ⊗ₖ spinorFpHat r R s 0 (r - 1)
    calc (-soOddCm s) • X +
            ((soOddCs s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) • X +
              (soOddCs s * (((s ^ 4 : Rˣ) : R) + 1)) • Y) +
            (soOddCp s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) • Y
        = (soOddCs s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) - soOddCm s) • X +
            (soOddCs s * (((s ^ 4 : Rˣ) : R) + 1) +
              soOddCp s * (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) • Y := by
            rw [sub_smul, add_smul, neg_smul]; abel
      _ = 0 := by
            rw [soOddCs_mul_s2_add_inv_s2, soOddCs_mul_s4_add_one, zero_smul, zero_smul, add_zero]

lemma thetaBlock_zero_comm_tdE {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddTdE M k * thetaBlock M 0 = thetaBlock M 0 * soOddTdE M k := by
  have hc := (qComm_one_eq_zero_iff (R := R) _ _).mp
    (thetaBlockDiff_zero_comm_tdE M hreg hk1 hkr)
  rw [thetaBlock_def, mul_add, add_mul, mul_one, one_mul, hc]

lemma thetaBlock_zero_comm_tdF {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hk1 : 1 ≤ k) (hkr : k < r) :
    soOddTdF M k * thetaBlock M 0 = thetaBlock M 0 * soOddTdF M k := by
  have hc := (qComm_one_eq_zero_iff (R := R) _ _).mp
    (thetaBlockDiff_zero_comm_tdF M hreg hk1 hkr)
  rw [thetaBlock_def, mul_add, add_mul, mul_one, one_mul, hc]

end Block0Comm

end CategoryTheory
