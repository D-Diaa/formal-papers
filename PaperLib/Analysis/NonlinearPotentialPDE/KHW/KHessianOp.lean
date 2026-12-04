/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingCone

/-!
# Concave $1$-Homogeneous $k$-Hessian Operator $F_k = S_k^{1/k}$ on the Gårding Cone

Establishes the analytic, concavity, uniform ellipticity, compactness, and higher Fréchet
derivative properties of the $1$-homogeneous concave $k$-Hessian operator $F_k(A) = S_k(A)^{1/k}$
and its matrix gradient $D F_k(A) = \frac{1}{k} S_k(A)^{1/k - 1} T_{k-1}(A)$ on the Gårding cone
$\Gamma_k$ and its compact convex slices `kHessianCompactSet k ε M`.

## Main declarations

* `TauCeti.PDE.kHessianRpow`, `TauCeti.PDE.kHessianRpowGrad`, `TauCeti.PDE.kHessianCompactSet`,
  `TauCeti.PDE.matrixOfCLM`, `TauCeti.PDE.kHessianRpowPi`, `TauCeti.PDE.kHessianRpowGradPi`.
* `TauCeti.PDE.isStrictKAdmissibleMatrix_of_isKAdmissibleMatrix_of_pos`,
  `TauCeti.PDE.trace_kHessianRpowGrad_ge`, `TauCeti.PDE.hasFDerivAt_kHessianRpow`.
* `TauCeti.PDE.exists_uniform_ellipticity_kHessianRpowGrad_on_compact`,
  `TauCeti.PDE.exists_pos_ball_subset_kHessianCompactSet`,
  `TauCeti.PDE.exists_deriv_bounds_kHessianRpowPi_on_compact`.

## Source correspondence

* D. A. Labutin (2002), Duke Math. J. 111, 1–49; N. C. Phuc & I. E. Verbitsky (2008),
  Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Matrix Metric Set Topology
open scoped Matrix Matrix.Norms.Operator NNReal

namespace TauCeti.PDE

/-! ### 1. Definitions and Elementary Identities -/

section KHessianOperator

variable {N : ℕ}

/-- Real scalar multiple of a real Hermitian matrix is Hermitian. -/
theorem isHermitian_smul_real {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial] at h ⊢
  rw [h]

/-- Concave $1$-homogeneous $k$-Hessian operator $F_k(A) = S_k(A)^{1/k}$. -/
def kHessianRpow (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  elemSymmMatrix k A ^ ((k : ℝ)⁻¹)

@[simp]
theorem kHessianRpow_def (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kHessianRpow k A = elemSymmMatrix k A ^ ((k : ℝ)⁻¹) := by rfl

/-- Matrix gradient $D F_k(A) = \frac{1}{k} S_k(A)^{1/k - 1} T_{k-1}(A)$ representing the
Fréchet derivative $H \mapsto \mathrm{tr}(D F_k(A)\,H)$. -/
def kHessianRpowGrad (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1)) • kwNewtonTensor (k - 1) A

@[simp]
theorem kHessianRpowGrad_def (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kHessianRpowGrad k A =
      ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1)) • kwNewtonTensor (k - 1) A := by rfl

/-- Compact convex subset of $\Gamma_k$: matrices $A \in \overline{\Gamma}_k$ satisfying
$F_k(A) \ge \binom{N}{k}^{1/k} \varepsilon$ and $|A_{ij}| \le M$ for all $i, j$. -/
def kHessianCompactSet (k : ℕ) (ε M : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {A | IsKAdmissibleMatrix k A ∧
    (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ kHessianRpow k A ∧
    ∀ i j, |A i j| ≤ M}

@[simp]
theorem mem_kHessianCompactSet {k : ℕ} {ε M : ℝ} {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ kHessianCompactSet k ε M ↔
      IsKAdmissibleMatrix k A ∧
        (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ kHessianRpow k A ∧
        ∀ i j, |A i j| ≤ M := Iff.rfl

/-- Elementary symmetric polynomial of the identity matrix: $S_k(I) = \binom{N}{k}$. -/
theorem elemSymmMatrix_one_eq_choose {k : ℕ} (hkN : k ≤ N) :
    elemSymmMatrix (N := N) k 1 = (Nat.choose N k : ℝ) := by
  have h := kw_elemSymm_add_smul_one hkN (0 : Matrix (Fin N) (Fin N) ℝ) 1
  simp only [zero_add, one_smul, one_pow, mul_one] at h
  rw [h, Finset.sum_eq_single 0]
  · simp [elemSymmMatrix_zero]
  · intro j hj hne
    have h0 : elemSymmMatrix (N := N) j 0 = 0 := by
      have hs := kw_elemSymm_smul j (0 : ℝ) (0 : Matrix (Fin N) (Fin N) ℝ)
      simp only [zero_smul, zero_pow hne, zero_mul] at hs
      exact hs
    simp [h0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

/-- Elementary symmetric polynomial of a scalar matrix: $S_k(c I) = \binom{N}{k} c^k$. -/
theorem elemSymmMatrix_smul_one {k : ℕ} (hkN : k ≤ N) (c : ℝ) :
    elemSymmMatrix (N := N) k (c • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (Nat.choose N k : ℝ) * c ^ k := by
  rw [kw_elemSymm_smul, elemSymmMatrix_one_eq_choose hkN, mul_comm]

/-- Value of $F_k$ on a nonnegative scalar matrix: $F_k(c I) = \binom{N}{k}^{1/k} c$. -/
theorem kHessianRpow_smul_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    kHessianRpow k (c • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * c := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kHessianRpow_def, elemSymmMatrix_smul_one hkN,
    Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hc k), ← Real.rpow_natCast c k,
    ← Real.rpow_mul hc, mul_inv_cancel₀ hk_ne, Real.rpow_one]

/-- Positive scalar matrices belong to $\Gamma_k$. -/
theorem isStrictKAdmissibleMatrix_smul_one {k : ℕ} (hkN : k ≤ N) {c : ℝ} (hc : 0 < c) :
    IsStrictKAdmKW k (c • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  rw [isStrictKAdmKW_iff]
  refine ⟨isHermitian_smul_real Matrix.isHermitian_one c, fun j hj1 hjk ↦ ?_⟩
  rw [elemSymmMatrix_smul_one (hjk.trans hkN)]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hjk.trans hkN))) (pow_pos hc j)

/-- Newton tensor of a scalar matrix: $T_m(c I) = \binom{N - 1}{m} c^m I$ for $m < N$. -/
theorem newtonTensor_smul_one {m : ℕ} (hmN : m < N) (c : ℝ) :
    kwNewtonTensor m (c • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      ((Nat.choose (N - 1) m : ℝ) * c ^ m) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  induction m with
  | zero => simp [kwNewtonTensor_zero]
  | succ m ih =>
    rw [kwNewtonTensor_succ, ih (by omega), elemSymmMatrix_smul_one (by omega),
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sub_smul]
    congr 1
    have hN : N = (N - 1) + 1 := by omega
    have hch : (Nat.choose N (m + 1) : ℝ) =
        (Nat.choose (N - 1) m : ℝ) + (Nat.choose (N - 1) (m + 1) : ℝ) := by
      conv_lhs => rw [hN, Nat.choose_succ_succ]
      push_cast; rfl
    rw [hch, pow_succ]
    ring

/-- Matrix gradient of $F_k$ at a positive scalar matrix:
$D F_k(c I) = \frac{1}{N} \binom{N}{k}^{1/k} I$, independent of $c > 0$. -/
theorem kHessianRpowGrad_smul_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {c : ℝ} (hc : 0 < c) :
    kHessianRpowGrad k (c • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      ((N : ℝ)⁻¹ * (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSk_pos : 0 < elemSymmMatrix (N := N) k (c • 1) := by
    rw [elemSymmMatrix_smul_one hkN]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) (pow_pos hc k)
  rw [kHessianRpowGrad_def, newtonTensor_smul_one (by omega : k - 1 < N), smul_smul]
  congr 1
  have hch_id : (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose N k : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
    rw [Nat.sub_add_cancel hN_pos, Nat.sub_add_cancel hk1, mul_comm (Nat.choose N k) k] at hnat
    exact_mod_cast hnat
  have hpow_c : c * c ^ (k - 1) = c ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hrpow : elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹ - 1) *
      elemSymmMatrix (N := N) k (c • 1) =
      (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * c := by
    have h1 : elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹ - 1) *
        elemSymmMatrix (N := N) k (c • 1) =
        elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹) := by
      conv_lhs => rhs; rw [← Real.rpow_one (elemSymmMatrix (N := N) k (c • 1))]
      rw [← Real.rpow_add hSk_pos, sub_add_cancel]
    rw [h1]
    exact kHessianRpow_smul_one hk1 hkN hc.le
  have hSk_eq : elemSymmMatrix (N := N) k (c • 1) = (Nat.choose N k : ℝ) * c ^ k :=
    elemSymmMatrix_smul_one hkN c
  have hne_c : c ≠ 0 := hc.ne'
  calc (k : ℝ)⁻¹ * elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹ - 1) *
        ((Nat.choose (N - 1) (k - 1) : ℝ) * c ^ (k - 1))
      = (N : ℝ)⁻¹ * c⁻¹ * (elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹ - 1) *
          ((k : ℝ)⁻¹ * ((N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)) * (c * c ^ (k - 1)))) := by
        field_simp
    _ = (N : ℝ)⁻¹ * c⁻¹ * (elemSymmMatrix (N := N) k (c • 1) ^ ((k : ℝ)⁻¹ - 1) *
          elemSymmMatrix (N := N) k (c • 1)) := by
        rw [hch_id, hpow_c, hSk_eq]; field_simp
    _ = (N : ℝ)⁻¹ * (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) := by
        rw [hrpow]; field_simp

/-! ### 2. Positivity, Concavity, Ellipticity, and Smoothness on $\Gamma_k$ -/

/-- Any matrix in the closed Gårding cone $\overline{\Gamma}_k$ with strictly positive $S_k(A)$
belongs to the open cone $\Gamma_k$. -/
theorem isStrictKAdmissibleMatrix_of_isKAdmissibleMatrix_of_pos {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hpos : 0 < elemSymmMatrix k A) :
    IsStrictKAdmKW k A := by
  rcases (isKAdmissibleMatrix_iff k A).mp hA with ⟨hHerm, hS⟩
  rw [isStrictKAdmKW_iff]
  refine ⟨hHerm, ?_⟩
  let v : Fin N → ℝ := hHerm.eigenvalues
  have hv_nn : ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 ≤ esymmVec m v := fun m hm1 hmk ↦ by
    rw [← elemSymmMatrix_eq_esymmVec_eigenvalues hHerm m]; exact hS m hm1 hmk
  have hstep : ∀ d : ℕ, d < k → 0 < esymmVec (k - d) v := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← elemSymmMatrix_eq_esymmVec_eigenvalues hHerm k]
      exact hpos
    | succ d ih =>
      intro hd
      have hpos_next : 0 < esymmVec (k - d) v := ih (by omega)
      set m : ℕ := k - (d + 1)
      have hm1 : 1 ≤ m := by omega
      have hmk : m < k := by omega
      have hm_succ : m + 1 = k - d := by omega
      have hmac := esymmVec_maclaurin hkN hv_nn hmk
      rw [hm_succ] at hmac
      have hlhs_pos : 0 < (esymmVec (k - d) v / (Nat.choose N (k - d) : ℝ)) ^ m :=
        pow_pos (div_pos hpos_next (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) m
      have hrhs_pos : 0 < (esymmVec m v / (Nat.choose N m : ℝ)) ^ (k - d) :=
        lt_of_lt_of_le hlhs_pos hmac
      have hdiv_nn : 0 ≤ esymmVec m v / (Nat.choose N m : ℝ) :=
        div_nonneg (hv_nn m hm1 hmk.le) (Nat.cast_nonneg _)
      have hdiv_pos : 0 < esymmVec m v / (Nat.choose N m : ℝ) := by
        by_contra hle
        have h0 : esymmVec m v / (Nat.choose N m : ℝ) = 0 := le_antisymm (not_lt.mp hle) hdiv_nn
        rw [h0, zero_pow (by omega : k - d ≠ 0)] at hrhs_pos
        exact lt_irrefl 0 hrhs_pos
      exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp hdiv_pos
  intro j hj1 hjk
  rw [elemSymmMatrix_eq_esymmVec_eigenvalues hHerm j]
  have hsub : k - (k - j) = j := by omega
  rw [← hsub]
  exact hstep (k - j) (by omega)

/-- Trace lower bound on the gradient matrix: $\mathrm{tr}(D F_k(A)) \ge \binom{N}{k}^{1/k}$
for all $A \in \Gamma_k$. -/
theorem trace_kHessianRpowGrad_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) :
    (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) ≤ (kHessianRpowGrad k A).trace := by
  have hI : IsKAdmissibleMatrix k (1 : Matrix (Fin N) (Fin N) ℝ) :=
    kw_isKAdm_of_posSemidef k Matrix.isHermitian_one fun ξ ↦ by
      rw [Matrix.one_mulVec]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
  have hlin := rpow_elemSymmMatrix_le_linear hk1 hkN hA hI
  rw [elemSymmMatrix_one_eq_choose hkN, Matrix.mul_one] at hlin
  simpa only [kHessianRpowGrad_def, Matrix.trace_smul, smul_eq_mul] using hlin

/-- In particular, $\mathrm{tr}(D F_k(A)) \ge 1$ for every $A \in \Gamma_k$. -/
theorem one_le_trace_kHessianRpowGrad {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) :
    1 ≤ (kHessianRpowGrad k A).trace := by
  have h1 : (1 : ℝ) ≤ (Nat.choose N k : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hkN)
  exact (Real.one_le_rpow h1 (by positivity)).trans (trace_kHessianRpowGrad_ge hk1 hkN hA)

/-- Symmetry of $D F_k(A)$ for Hermitian $A$. -/
theorem kHessianRpowGrad_isHermitian (k : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (kHessianRpowGrad k A).IsHermitian :=
  isHermitian_smul_real (kwNewtonTensor_isHermitian (k - 1) hA) _

/-- Positive definiteness of $D F_k(A)$ on $\Gamma_k$. -/
theorem kHessianRpowGrad_posDef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    {ξ : Fin N → ℝ} (hξ : ξ ≠ 0) :
    0 < ξ ⬝ᵥ (kHessianRpowGrad k A *ᵥ ξ) := by
  have hSA_pos : 0 < elemSymmMatrix k A :=
    ((isStrictKAdmKW_iff k A).mp hA).2 k hk1 le_rfl
  have hT_pos : 0 < ξ ⬝ᵥ (kwNewtonTensor (k - 1) A *ᵥ ξ) :=
    newtonTensor_posDef_of_isStrictKAdmissible hkN hA (by omega : k - 1 < k) ξ hξ
  rw [kHessianRpowGrad_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Real.rpow_pos_of_pos hSA_pos _)) hT_pos

/-- Positive semidefiniteness of $D F_k(A)$ on $\Gamma_k$. -/
theorem kHessianRpowGrad_posSemidef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) (ξ : Fin N → ℝ) :
    0 ≤ ξ ⬝ᵥ (kHessianRpowGrad k A *ᵥ ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · exact (kHessianRpowGrad_posDef hk1 hkN hA hξ).le

/-- Linearized concavity of $F_k$ on $\Gamma_k \times \overline{\Gamma}_k$. -/
theorem kHessianRpow_sub_le_trace_kHessianRpowGrad {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsKAdmissibleMatrix k B) :
    kHessianRpow k B - kHessianRpow k A ≤ (kHessianRpowGrad k A * (B - A)).trace := by
  simpa only [kHessianRpow_def, kHessianRpowGrad_def, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul] using rpow_elemSymmMatrix_sub_le_linear hk1 hkN hA hB

/-- Fréchet derivative of $F_k$ at any matrix with $S_k(A) > 0$. -/
theorem hasFDerivAt_kHessianRpow {k : ℕ} (hk1 : 1 ≤ k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hpos : 0 < elemSymmMatrix k A) :
    HasFDerivAt (kHessianRpow k) (traceMulLeftCLM (kHessianRpowGrad k A)) A := by
  have hS : HasFDerivAt (elemSymmMatrix k) (traceMulLeftCLM (kwNewtonTensor (k - 1) A)) A := by
    have h := hasFDerivAt_elemSymmMatrix (k - 1) A
    rwa [Nat.sub_add_cancel hk1] at h
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ ((k : ℝ)⁻¹))
      ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1)) (elemSymmMatrix k A) := by
    simpa using Real.hasDerivAt_rpow_const (p := (k : ℝ)⁻¹) (Or.inl hpos.ne')
  have h1 : ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1)) •
      traceMulLeftCLM (kwNewtonTensor (k - 1) A) = traceMulLeftCLM (kHessianRpowGrad k A) := by
    ext H
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, traceMulLeftCLM_apply,
      kHessianRpowGrad_def, Matrix.smul_mul, Matrix.trace_smul]
  exact (hrpow.comp_hasFDerivAt A hS).congr_fderiv h1

/-- $C^\infty$ smoothness of $F_k$ at every matrix with $S_k(A) > 0$. -/
theorem contDiffAt_kHessianRpow {k : ℕ} {r : WithTop ℕ∞} {A : Matrix (Fin N) (Fin N) ℝ}
    (hpos : 0 < elemSymmMatrix k A) :
    ContDiffAt ℝ r (kHessianRpow k) A :=
  (Real.contDiffAt_rpow_const_of_ne (p := (k : ℝ)⁻¹) hpos.ne').comp A
    (contDiff_elemSymmMatrix k).contDiffAt

/-- $C^\infty$ smoothness of $D F_k$ at every matrix with $S_k(A) > 0$. -/
theorem contDiffAt_kHessianRpowGrad {k : ℕ} {r : WithTop ℕ∞} {A : Matrix (Fin N) (Fin N) ℝ}
    (hpos : 0 < elemSymmMatrix k A) :
    ContDiffAt ℝ r (kHessianRpowGrad k) A := by
  have hsc : ContDiffAt ℝ r
      (fun M : Matrix (Fin N) (Fin N) ℝ ↦
        (k : ℝ)⁻¹ * elemSymmMatrix k M ^ ((k : ℝ)⁻¹ - 1)) A :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (p := (k : ℝ)⁻¹ - 1) hpos.ne').comp A
      (contDiff_elemSymmMatrix k).contDiffAt)
  exact hsc.smul (contDiff_newtonTensor (k - 1)).contDiffAt

/-! ### 3. Compact Convex Slices, Uniform Ellipticity, and Pi-Space Derivatives -/

/-- Every matrix in `kHessianCompactSet k ε M` ($\varepsilon > 0$, $1 \le k \le N$) lies in
$\Gamma_k$. -/
theorem isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε M : ℝ} (hε : 0 < ε) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ kHessianCompactSet k ε M) :
    IsStrictKAdmKW k A := by
  have hSk_nn : 0 ≤ elemSymmMatrix k A := ((isKAdmissibleMatrix_iff k A).mp hA.1).2 k hk1 le_rfl
  have hFk_pos : 0 < kHessianRpow k A :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) _) hε)
      hA.2.1
  have hSk_pos : 0 < elemSymmMatrix k A := by
    by_contra hle
    have h0 : elemSymmMatrix k A = 0 := le_antisymm (not_lt.mp hle) hSk_nn
    have hinv_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [kHessianRpow_def, h0, Real.zero_rpow hinv_ne] at hFk_pos
    exact lt_irrefl 0 hFk_pos
  exact isStrictKAdmissibleMatrix_of_isKAdmissibleMatrix_of_pos hkN hA.1 hSk_pos

/-- Convexity of `kHessianCompactSet k ε M`. -/
theorem convex_kHessianCompactSet {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (ε M : ℝ) :
    Convex ℝ (kHessianCompactSet (N := N) k ε M) := by
  intro A hA B hB a b ha hb hab
  have hconc := concaveOn_rpow_elemSymmMatrix (N := N) hk1 hkN
  refine ⟨hconc.1 hA.1 hB.1 ha hb hab, ?_, fun i j ↦ ?_⟩
  · have hF := hconc.2 hA.1 hB.1 ha hb hab
    have h1 : (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤
        a * kHessianRpow k A + b * kHessianRpow k B := by
      have ha' := mul_le_mul_of_nonneg_left hA.2.1 ha
      have hb' := mul_le_mul_of_nonneg_left hB.2.1 hb
      have heq : a * ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε) +
          b * ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε) =
          (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact h1.trans (by simpa only [kHessianRpow_def, smul_eq_mul] using hF)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc |a * A i j + b * B i j| ≤ |a * A i j| + |b * B i j| := abs_add_le _ _
      _ = a * |A i j| + b * |B i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (hA.2.2 i j) ha)
            (mul_le_mul_of_nonneg_left (hB.2.2 i j) hb)
      _ = M := by rw [← add_mul, hab, one_mul]

/-- Compactness of `kHessianCompactSet k ε M`. -/
theorem isCompact_kHessianCompactSet {k : ℕ} (ε M : ℝ) :
    IsCompact (kHessianCompactSet (N := N) k ε M) := by
  have hbox_comp : IsCompact {A : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |A i j| ≤ M} := by
    let Bnn : ℝ≥0 := ⟨(N : ℝ) * max M 0, by positivity⟩
    have hsub : {A : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |A i j| ≤ M} ⊆
        Metric.closedBall (0 : Matrix (Fin N) (Fin N) ℝ) (Bnn : ℝ) := by
      intro A hA
      rw [mem_closedBall_zero_iff, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.sup_le (a := Bnn) fun i _ ↦ by
        rw [← NNReal.coe_le_coe]
        push_cast
        calc ∑ j : Fin N, ‖A i j‖ ≤ ∑ _j : Fin N, max M 0 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]; exact (hA i j).trans (le_max_left _ _)
          _ = (N : ℝ) * max M 0 := by simp)
    have hclosed : IsClosed {A : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |A i j| ≤ M} := by
      have heq : {A : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |A i j| ≤ M} =
          ⋂ i : Fin N, ⋂ j : Fin N, {A | |A i j| ≤ M} := by ext A; simp
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
      exact ((continuous_apply j).comp (continuous_apply i)).abs
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hadm_closed : IsClosed {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A} := by
    have heq : {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A} =
        {A | A.IsHermitian} ∩ ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ k),
          {A | 0 ≤ elemSymmMatrix j A} := by
      ext A; simp [isKAdmissibleMatrix_iff]
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦
        isClosed_le continuous_const (contDiff_elemSymmMatrix (r := 0) j).continuous)
    have hH : {A : Matrix (Fin N) (Fin N) ℝ | A.IsHermitian} =
        ⋂ i : Fin N, ⋂ j : Fin N, {A : Matrix (Fin N) (Fin N) ℝ | A j i = A i j} := by
      ext A
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h i j
        have hij := congr_fun (congr_fun h i) j
        simpa [Matrix.conjTranspose_apply] using hij
      · intro h
        ext i j
        simpa [Matrix.conjTranspose_apply] using h i j
    rw [hH]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  have hF_closed : IsClosed {A : Matrix (Fin N) (Fin N) ℝ |
      (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ kHessianRpow k A} := by
    refine isClosed_le continuous_const ?_
    exact (contDiff_elemSymmMatrix (r := 0) k).continuous.rpow_const fun _ ↦ Or.inr (by positivity)
  have heq : kHessianCompactSet (N := N) k ε M =
      ({A | IsKAdmissibleMatrix k A} ∩
        {A | (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ kHessianRpow k A}) ∩
      {A | ∀ i j, |A i j| ≤ M} := by
    ext A; simp [and_assoc]
  rw [heq]
  exact hbox_comp.of_isClosed_subset
    ((hadm_closed.inter hF_closed).inter (hbox_comp.isClosed)) Set.inter_subset_right

/-- **Uniform ellipticity of $D F_k(A)$ on compact subsets of $\Gamma_k$**. -/
theorem exists_uniform_ellipticity_kHessianRpowGrad_on_compact {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {K : Set (Matrix (Fin N) (Fin N) ℝ)} (hK : IsCompact K)
    (hK_sub : ∀ A ∈ K, IsStrictKAdmKW k A) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ A ∈ K, ∀ ξ : Fin N → ℝ,
        lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (kHessianRpowGrad k A *ᵥ ξ) ∧
        ξ ⬝ᵥ (kHessianRpowGrad k A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, one_pos, le_rfl, fun _ hA ↦ absurd hA (Set.notMem_empty _)⟩
  obtain ⟨lamT, LamT, hlamT, hleT, hT⟩ :=
    exists_uniform_ellipticity_newtonTensor_on_compact hkN (by omega : k - 1 < k) hK hK_sub
  let sc : Matrix (Fin N) (Fin N) ℝ → ℝ :=
    fun A ↦ (k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1)
  have hsc_pos : ∀ A ∈ K, 0 < sc A := fun A hA ↦ by
    have hSk := ((isStrictKAdmKW_iff k A).mp (hK_sub A hA)).2 k hk1 le_rfl
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.rpow_pos_of_pos hSk _)
  have hsc_cont : ContinuousOn sc K := fun A hA ↦ by
    have hpos := ((isStrictKAdmKW_iff k A).mp (hK_sub A hA)).2 k hk1 le_rfl
    exact (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).comp
      (contDiff_elemSymmMatrix (r := 0) k).continuous.continuousAt)).continuousWithinAt
  obtain ⟨Amin, hAmin_mem, hAmin⟩ := hK.exists_isMinOn hKne hsc_cont
  obtain ⟨Amax, hAmax_mem, hAmax⟩ := hK.exists_isMaxOn hKne hsc_cont
  have hmin_pos : 0 < sc Amin := hsc_pos Amin hAmin_mem
  have hmin_le_max : sc Amin ≤ sc Amax := isMinOn_iff.mp hAmin Amax hAmax_mem
  refine ⟨sc Amin * lamT, sc Amax * LamT, mul_pos hmin_pos hlamT,
    mul_le_mul hmin_le_max hleT hlamT.le (hmin_pos.le.trans hmin_le_max), fun A hA ξ ↦ ?_⟩
  have hscA_lo : sc Amin ≤ sc A := isMinOn_iff.mp hAmin A hA
  have hscA_hi : sc A ≤ sc Amax := isMaxOn_iff.mp hAmax A hA
  have hq := hT A hA ξ
  have hξ_nn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
  rw [kHessianRpowGrad_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · calc sc Amin * lamT * (ξ ⬝ᵥ ξ) = sc Amin * (lamT * (ξ ⬝ᵥ ξ)) := by ring
      _ ≤ sc A * (ξ ⬝ᵥ (kwNewtonTensor (k - 1) A *ᵥ ξ)) :=
          mul_le_mul hscA_lo hq.1 (mul_nonneg hlamT.le hξ_nn) (hmin_pos.le.trans hscA_lo)
  · calc sc A * (ξ ⬝ᵥ (kwNewtonTensor (k - 1) A *ᵥ ξ))
        ≤ sc Amax * (LamT * (ξ ⬝ᵥ ξ)) :=
          mul_le_mul hscA_hi hq.2 ((mul_nonneg hlamT.le hξ_nn).trans hq.1)
            (hmin_pos.le.trans hmin_le_max)
      _ = sc Amax * LamT * (ξ ⬝ᵥ ξ) := by ring

/-- Small symmetric perturbations of `kHessianCompactSet k ε M` remain inside the enlarged compact
convex set `kHessianCompactSet k (ε / 2) (M + 1)`. -/
theorem exists_pos_ball_subset_kHessianCompactSet {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε M : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ A ∈ kHessianCompactSet (N := N) k ε M,
        ∀ H : Matrix (Fin N) (Fin N) ℝ, H.IsHermitian → ‖H‖ < δ →
          A + H ∈ kHessianCompactSet (N := N) k (ε / 2) (M + 1) := by
  let U : Set (Matrix (Fin N) (Fin N) ℝ) :=
    (⋂ j ∈ Finset.Icc 1 k, {A | 0 < elemSymmMatrix j A}) ∩
    {A | (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * (ε / 2) < kHessianRpow k A} ∩
    (⋂ i : Fin N, ⋂ j : Fin N, {A | |A i j| < M + 1})
  have hU_open : IsOpen U := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · refine isOpen_biInter_finset fun j _ ↦
        isOpen_lt continuous_const (contDiff_elemSymmMatrix (r := 0) j).continuous
    · refine isOpen_lt continuous_const ?_
      exact (contDiff_elemSymmMatrix (r := 0) k).continuous.rpow_const fun _ ↦
        Or.inr (by positivity)
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_lt ((continuous_apply j).comp (continuous_apply i)).abs continuous_const
  have hsub : kHessianCompactSet (N := N) k ε M ⊆ U := by
    intro A hA
    have hstrict := isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hA
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_iInter, Finset.mem_Icc, mem_ofPred_eq]
      exact fun j hj ↦ ((isStrictKAdmKW_iff k A).mp hstrict).2 j hj.1 hj.2
    · have hch_pos : 0 < (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) _
      exact lt_of_lt_of_le (by nlinarith) hA.2.1
    · simp only [mem_iInter, mem_ofPred_eq]
      exact fun i j ↦ lt_of_le_of_lt (hA.2.2 i j) (by linarith)
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_kHessianCompactSet (N := N) (k := k) ε M).exists_thickening_subset_open hU_open hsub
  refine ⟨δ, hδ_pos, fun A hA H hH_herm hH_norm ↦ ?_⟩
  have hAH_mem : A + H ∈ U := hthick (Metric.mem_thickening_iff.mpr ⟨A, hA, by
    simpa [dist_eq_norm] using hH_norm⟩)
  refine ⟨(isKAdmissibleMatrix_iff k (A + H)).mpr ⟨((isKAdmissibleMatrix_iff k A).mp hA.1).1.add
      hH_herm, fun j hj1 hjk ↦ ?_⟩, hAH_mem.1.2.le, fun i j ↦ ?_⟩
  · have := hAH_mem.1.1
    simp only [mem_iInter, Finset.mem_Icc, mem_ofPred_eq] at this
    exact (this j ⟨hj1, hjk⟩).le
  · have := hAH_mem.2
    simp only [mem_iInter, mem_ofPred_eq] at this
    exact (this i j).le

/-- Continuous linear map identifying `Fin N → Fin N → ℝ` (with the standard sup norm) with
`Matrix (Fin N) (Fin N) ℝ`. -/
def matrixOfCLM (N : ℕ) : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  ⟨{ toFun := fun A ↦ Matrix.of A
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl },
   continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)⟩

@[simp]
theorem matrixOfCLM_apply (A : Fin N → Fin N → ℝ) :
    matrixOfCLM N A = Matrix.of A := by rfl

/-- The operator $F_k$ viewed on the Pi space `Fin N → Fin N → ℝ`. -/
def kHessianRpowPi (k : ℕ) (A : Fin N → Fin N → ℝ) : ℝ :=
  kHessianRpow k (Matrix.of A)

@[simp]
theorem kHessianRpowPi_apply (k : ℕ) (A : Fin N → Fin N → ℝ) :
    kHessianRpowPi k A = kHessianRpow k (Matrix.of A) := by rfl

/-- The Fréchet derivative $D F_k(A)$ viewed as a continuous linear functional on the Pi space
`Fin N → Fin N → ℝ` (which carries canonical `ContinuousLinearMap` operator norms). -/
def kHessianRpowGradPi (k : ℕ) (A : Fin N → Fin N → ℝ) : (Fin N → Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ (kHessianRpowGrad k (Matrix.of A) * Matrix.of H).trace
      map_add' := fun H₁ H₂ ↦ by
        change (kHessianRpowGrad k (Matrix.of A) * (Matrix.of H₁ + Matrix.of H₂)).trace = _
        rw [mul_add, Matrix.trace_add]
      map_smul' := fun c H ↦ by
        change (kHessianRpowGrad k (Matrix.of A) * (c • Matrix.of H)).trace = _
        rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ((N : ℝ) * ‖kHessianRpowGrad k (Matrix.of A)‖) fun H ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Matrix.trace]
      calc |∑ i : Fin N, (kHessianRpowGrad k (Matrix.of A) * Matrix.of H) i i|
          ≤ ∑ i : Fin N, ∑ j : Fin N, |kHessianRpowGrad k (Matrix.of A) i j * H j i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [Matrix.mul_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) i j‖ * ‖H‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (H j) i).trans (norm_le_pi_norm H j)) (norm_nonneg _)
        _ = (∑ i : Fin N, ∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) i j‖) * ‖H‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ((N : ℝ) * ‖kHessianRpowGrad k (Matrix.of A)‖) * ‖H‖ := by
            gcongr
            calc ∑ i : Fin N, ∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) i j‖
                ≤ ∑ _i : Fin N, ‖kHessianRpowGrad k (Matrix.of A)‖ := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [Matrix.linfty_opNorm_def]
                  have hle : ((∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) i j‖₊ : ℝ≥0) : ℝ) ≤
                      ((Finset.univ.sup fun r : Fin N ↦
                        ∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) r j‖₊ : ℝ≥0) : ℝ) :=
                    Finset.le_sup (f := fun r : Fin N ↦
                      ∑ j : Fin N, ‖kHessianRpowGrad k (Matrix.of A) r j‖₊) (Finset.mem_univ i)
                  simpa only [NNReal.coe_sum, coe_nnNorm] using hle
              _ = (N : ℝ) * ‖kHessianRpowGrad k (Matrix.of A)‖ := by simp

@[simp]
theorem kHessianRpowGradPi_apply (k : ℕ) (A H : Fin N → Fin N → ℝ) :
    kHessianRpowGradPi k A H = (kHessianRpowGrad k (Matrix.of A) * Matrix.of H).trace := by rfl

/-- Fréchet derivative of `kHessianRpowPi` at any `A` with `S_k(Matrix.of A) > 0`. -/
theorem hasFDerivAt_kHessianRpowPi {k : ℕ} (hk1 : 1 ≤ k) {A : Fin N → Fin N → ℝ}
    (hpos : 0 < elemSymmMatrix k (Matrix.of A)) :
    HasFDerivAt (kHessianRpowPi k) (kHessianRpowGradPi k A) A := by
  have hcomp := (hasFDerivAt_kHessianRpow hk1 hpos).comp A (matrixOfCLM N).hasFDerivAt
  have h1 : (traceMulLeftCLM (kHessianRpowGrad k (Matrix.of A))).comp (matrixOfCLM N) =
      kHessianRpowGradPi k A := by
    ext H
    simp only [ContinuousLinearMap.comp_apply, matrixOfCLM_apply, traceMulLeftCLM_apply,
      kHessianRpowGradPi_apply]
  exact hcomp.congr_fderiv h1

/-- Uniform $C^2$ and $C^3$ Fréchet derivative bounds for `kHessianRpowPi` on any compact convex
subset of `{A : Fin N → Fin N → ℝ | S_k(Matrix.of A) > 0}`, directly matching the hypotheses of
`norm_and_holderWith_comp_sub_le` and `norm_and_holderWith_taylor_remainder_le`. -/
theorem exists_deriv_bounds_kHessianRpowPi_on_compact {k : ℕ}
    {K : Set (Fin N → Fin N → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_pos : ∀ A ∈ K, 0 < elemSymmMatrix k (Matrix.of A)) :
    ∃ (D2F : (Fin N → Fin N → ℝ) →
        (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) →L[ℝ] ℝ)
      (L₂ L₃ : ℝ≥0),
      (∀ A ∈ K, HasFDerivAt (kHessianRpowGradPi k) (D2F A) A) ∧
      ContinuousOn D2F K ∧
      (∀ A ∈ K, ‖D2F A‖ ≤ L₂) ∧
      (∀ A ∈ K, ∀ B ∈ K, ‖D2F A - D2F B‖ ≤ (L₃ : ℝ) * ‖A - B‖) := by
  let tracePi : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ((Fin N → Fin N → ℝ) →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦
          LinearMap.mkContinuous
            { toFun := fun H ↦ (M * Matrix.of H).trace
              map_add' := fun H₁ H₂ ↦ by
                have hadd : Matrix.of (H₁ + H₂) = Matrix.of H₁ + Matrix.of H₂ := rfl
                rw [hadd, mul_add, Matrix.trace_add]
              map_smul' := fun c H ↦ by
                have hsmul : Matrix.of (c • H) = c • Matrix.of H := rfl
                rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
            ((N : ℝ) * ‖M‖) fun H ↦ by
              rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Matrix.trace]
              calc |∑ i : Fin N, (M * Matrix.of H) i i|
                  ≤ ∑ i : Fin N, ∑ j : Fin N, |M i j * H j i| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                    rw [Matrix.mul_apply]; exact Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ * ‖H‖ := by
                    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_left
                      ((norm_le_pi_norm (H j) i).trans (norm_le_pi_norm H j)) (norm_nonneg _)
                _ = (∑ i : Fin N, ∑ j : Fin N, ‖M i j‖) * ‖H‖ := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
                _ ≤ ((N : ℝ) * ‖M‖) * ‖H‖ := by
                    gcongr
                    calc ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖
                        ≤ ∑ _i : Fin N, ‖M‖ := Finset.sum_le_sum fun i _ ↦ by
                          rw [Matrix.linfty_opNorm_def]
                          have hle : ((∑ j : Fin N, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
                              ((Finset.univ.sup fun r : Fin N ↦
                                ∑ j : Fin N, ‖M r j‖₊ : ℝ≥0) : ℝ) :=
                            Finset.le_sup (f := fun r : Fin N ↦
                              ∑ j : Fin N, ‖M r j‖₊) (Finset.mem_univ i)
                          simpa only [NNReal.coe_sum, coe_nnNorm] using hle
                      _ = (N : ℝ) * ‖M‖ := by simp
        map_add' := fun M₁ M₂ ↦ by
          ext H
          simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            add_apply, add_mul, Matrix.trace_add]
        map_smul' := fun c M ↦ by
          ext H
          simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            RingHom.id_apply, smul_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] }
      (N : ℝ) fun M ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hDF_eq : kHessianRpowGradPi (N := N) k =
      tracePi ∘ (kHessianRpowGrad k) ∘ (matrixOfCLM N) := by
    ext A H
    rfl
  have hDF_cd : ∀ A ∈ K, ContDiffAt ℝ 2 (kHessianRpowGradPi k) A := fun A hA ↦ by
    rw [hDF_eq]
    exact tracePi.contDiff.contDiffAt.comp A
      ((contDiffAt_kHessianRpowGrad (hK_pos A hA)).comp A (matrixOfCLM N).contDiff.contDiffAt)
  let D2F := fderiv ℝ (kHessianRpowGradPi (N := N) k)
  let D3F := fderiv ℝ D2F
  have hD2F_has : ∀ A ∈ K, HasFDerivAt (kHessianRpowGradPi k) (D2F A) A := fun A hA ↦
    ((hDF_cd A hA).differentiableAt two_ne_zero).hasFDerivAt
  have hD2F_cd1 : ∀ A ∈ K, ContDiffAt ℝ 1 D2F A := fun A hA ↦
    (hDF_cd A hA).fderiv_right (m := 1) (by norm_num)
  have hD2F_cont : ContinuousOn D2F K := fun A hA ↦
    (hD2F_cd1 A hA).continuousAt.continuousWithinAt
  have hD3F_cont : ContinuousOn D3F K := fun A hA ↦
    ((hD2F_cd1 A hA).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := hK_comp.exists_bound_of_continuousOn hD2F_cont
  obtain ⟨C₃, hC₃⟩ := hK_comp.exists_bound_of_continuousOn hD3F_cont
  let L₂ : ℝ≥0 := ⟨max C₂ 0, le_max_right _ _⟩
  let L₃ : ℝ≥0 := ⟨max C₃ 0, le_max_right _ _⟩
  refine ⟨D2F, L₂, L₃, hD2F_has, hD2F_cont,
    fun A hA ↦ (hC₂ A hA).trans (le_max_left _ _), fun A hA B hB ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := D2F) (f' := D3F) (C := (L₃ : ℝ))
    (fun M hM ↦ ((hD2F_cd1 M hM).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun M hM ↦ (hC₃ M hM).trans (le_max_left _ _)) hK_conv hB hA

/-- Entrywise Lipschitz and bound properties of `kHessianRpowGrad k` on `K` read directly from
`kHessianRpowGradPi`: evaluating at the elementary matrix `E_{ji}` extracts entry `(i, j)`. -/
theorem abs_kHessianRpowGrad_sub_le_opNorm {k : ℕ} (A B : Fin N → Fin N → ℝ) (i j : Fin N) :
    |kHessianRpowGrad k (Matrix.of A) i j - kHessianRpowGrad k (Matrix.of B) i j| ≤
      ‖kHessianRpowGradPi k A - kHessianRpowGradPi k B‖ := by
  let E : Fin N → Fin N → ℝ := fun r s ↦ if r = j ∧ s = i then 1 else 0
  have hE_norm : ‖E‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    dsimp only [E]
    split_ifs <;> norm_num
  have heval : ∀ M : Matrix (Fin N) (Fin N) ℝ, (M * Matrix.of E).trace = M i j := fun M ↦ by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [E]
      · intro b _ hbj; simp [E, hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [E, hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiff : (kHessianRpowGradPi k A - kHessianRpowGradPi k B) E =
      kHessianRpowGrad k (Matrix.of A) i j - kHessianRpowGrad k (Matrix.of B) i j := by
    rw [sub_apply, kHessianRpowGradPi_apply, kHessianRpowGradPi_apply, heval, heval]
  calc |kHessianRpowGrad k (Matrix.of A) i j - kHessianRpowGrad k (Matrix.of B) i j|
      = ‖(kHessianRpowGradPi k A - kHessianRpowGradPi k B) E‖ := by rw [hdiff, Real.norm_eq_abs]
    _ ≤ ‖kHessianRpowGradPi k A - kHessianRpowGradPi k B‖ * ‖E‖ :=
        (kHessianRpowGradPi k A - kHessianRpowGradPi k B).le_opNorm E
    _ ≤ ‖kHessianRpowGradPi k A - kHessianRpowGradPi k B‖ * 1 :=
        mul_le_mul_of_nonneg_left hE_norm (norm_nonneg _)
    _ = ‖kHessianRpowGradPi k A - kHessianRpowGradPi k B‖ := mul_one _

/-- Entrywise bound on `kHessianRpowGrad k (Matrix.of A)` from the operator norm of
`kHessianRpowGradPi k A`. -/
theorem abs_kHessianRpowGrad_le_opNorm {k : ℕ} (A : Fin N → Fin N → ℝ) (i j : Fin N) :
    |kHessianRpowGrad k (Matrix.of A) i j| ≤ ‖kHessianRpowGradPi k A‖ := by
  let E : Fin N → Fin N → ℝ := fun r s ↦ if r = j ∧ s = i then 1 else 0
  have hE_norm : ‖E‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    dsimp only [E]
    split_ifs <;> norm_num
  have heval : (kHessianRpowGrad k (Matrix.of A) * Matrix.of E).trace =
      kHessianRpowGrad k (Matrix.of A) i j := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [E]
      · intro b _ hbj; simp [E, hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [E, hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc |kHessianRpowGrad k (Matrix.of A) i j|
      = ‖kHessianRpowGradPi k A E‖ := by rw [kHessianRpowGradPi_apply, heval, Real.norm_eq_abs]
    _ ≤ ‖kHessianRpowGradPi k A‖ * ‖E‖ := (kHessianRpowGradPi k A).le_opNorm E
    _ ≤ ‖kHessianRpowGradPi k A‖ * 1 := mul_le_mul_of_nonneg_left hE_norm (norm_nonneg _)
    _ = ‖kHessianRpowGradPi k A‖ := mul_one _

/-- Compactness and convexity of the Pi-space preimage of `kHessianCompactSet k ε M`. -/
theorem isCompact_preimage_kHessianCompactSet {k : ℕ} (ε M : ℝ) :
    IsCompact ((matrixOfCLM N) ⁻¹' kHessianCompactSet (N := N) k ε M) := by
  let e : (Fin N → Fin N → ℝ) ≃ₜ Matrix (Fin N) (Fin N) ℝ :=
    { toFun := Matrix.of
      invFun := fun A i j ↦ A i j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (matrixOfCLM N).continuous
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i) }
  exact e.isCompact_preimage.mpr (isCompact_kHessianCompactSet ε M)

/-- Convexity of the Pi-space preimage of `kHessianCompactSet k ε M`. -/
theorem convex_preimage_kHessianCompactSet {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (ε M : ℝ) :
    Convex ℝ ((matrixOfCLM N) ⁻¹' kHessianCompactSet (N := N) k ε M) :=
  (convex_kHessianCompactSet hk1 hkN ε M).linear_preimage (matrixOfCLM N).toLinearMap

/-- Small symmetric Pi-space perturbations of `kHessianCompactSet k ε M` remain in
`kHessianCompactSet k (ε / 2) (M + 1)`. -/
theorem exists_pos_ball_pi_subset_kHessianCompactSet {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε M : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ A : Fin N → Fin N → ℝ, Matrix.of A ∈ kHessianCompactSet (N := N) k ε M →
        ∀ H : Fin N → Fin N → ℝ, (Matrix.of H).IsHermitian → ‖H‖ < δ →
          Matrix.of (A + H) ∈ kHessianCompactSet (N := N) k (ε / 2) (M + 1) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := exists_pos_ball_subset_kHessianCompactSet (N := N) hk1 hkN (M := M) hε
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨δ₀ / (N : ℝ), div_pos hδ₀ hN_pos, fun A hA H hH_herm hH_norm ↦ ?_⟩
  have hMH_lt : ‖Matrix.of H‖ < δ₀ := by
    have hMH : ‖Matrix.of H‖ ≤ (N : ℝ) * ‖H‖ := by
      let Bnn : ℝ≥0 := ((N : ℕ) : ℝ≥0) * ‖H‖₊
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.sup_le (a := Bnn) fun i _ ↦ by
        rw [← NNReal.coe_le_coe]
        push_cast
        calc ∑ j : Fin N, ‖H i j‖ ≤ ∑ _j : Fin N, ‖H‖ :=
              Finset.sum_le_sum fun j _ ↦ (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)
          _ = (N : ℝ) * ‖H‖ := by simp)
    exact lt_of_le_of_lt hMH ((lt_div_iff₀' hN_pos).mp hH_norm)
  exact hball (Matrix.of A) hA (Matrix.of H) hH_herm hMH_lt

end KHessianOperator

end TauCeti.PDE
