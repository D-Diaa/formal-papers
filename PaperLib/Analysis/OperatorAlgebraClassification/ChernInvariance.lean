module

public import PaperLib.Analysis.OperatorAlgebraClassification.ChernMoyal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algebraic Murray-von Neumann Invariance of the Chern Character

Proves that `SmoothTraceAlg.chernDeg` and `SmoothTraceAlg.chernChar` are invariant under
Murray-von Neumann equivalence of idempotents (`chernDeg_eq_of_mvn`, `chernChar_eq_of_mvn`,
`chernChar_matrix_eq_of_mvn`) and invertible conjugation (`chernChar_conj`) in any differential
trace algebra `SmoothTraceAlg n E`, by integrating the `θ = 0` case of `moyal_chernDeg_identity`
along the smooth rotation path in `M₂(E)`.

## Main declarations

* `CStarAlgebra.SmoothTraceAlg.chernDeg_eq_of_mvn`: Murray-von Neumann invariance of
  `SmoothTraceAlg.chernDeg`.
* `CStarAlgebra.SmoothTraceAlg.chernChar_eq_of_mvn`: Murray-von Neumann invariance of
  `SmoothTraceAlg.chernChar`.
* `CStarAlgebra.SmoothTraceAlg.chernChar_matrix_eq_of_mvn`: matrix-level Murray-von Neumann
  invariance of `SmoothTraceAlg.chernChar` across possibly different matrix sizes `m₁` and `m₂`.
* `CStarAlgebra.SmoothTraceAlg.chernChar_conj`: conjugation invariance of
  `SmoothTraceAlg.chernChar` under any left-invertible pair `v * u = 1`.
-/

@[expose] public section

namespace CStarAlgebra

section ChernInvariance

private lemma hasDerivAt_ringListProdFrom_linCurve {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {ι : Type*} (I : Finset ι)
    (c c' : ι → ℝ → ℂ) (t₀ : ℝ) (hc : ∀ i ∈ I, HasDerivAt (c i) (c' i t₀) t₀) :
    ∀ {k : ℕ} (e₀ : ι → E) (e : Fin k → ι → E) (φ : E →ₗ[ℂ] ℂ),
    HasDerivAt
      (fun t ↦ φ (ringListProdFrom (∑ i ∈ I, c i t • e₀ i)
        (fun j ↦ ∑ i ∈ I, c i t • e j i)))
      (φ (ringListProdDeriv S 0
        (∑ i ∈ I, c i t₀ • e₀ i) (∑ i ∈ I, c' i t₀ • e₀ i)
        (fun j ↦ ∑ i ∈ I, c i t₀ • e j i) (fun j ↦ ∑ i ∈ I, c' i t₀ • e j i))) t₀
  | 0, e₀, _, φ => by
    simp only [ringListProdFrom_zero, ringListProdDeriv_zero, map_sum, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun i hi ↦ (hc i hi).mul_const (φ (e₀ i))
  | k + 1, e₀, e, φ => by
    let L : ℝ → E := fun t ↦
      ringListProdFrom (∑ i ∈ I, c i t • e₀ i) (fun j : Fin k ↦ ∑ i ∈ I, c i t • e j.castSucc i)
    let L' : E :=
      ringListProdDeriv S 0 (∑ i ∈ I, c i t₀ • e₀ i) (∑ i ∈ I, c' i t₀ • e₀ i)
        (fun j : Fin k ↦ ∑ i ∈ I, c i t₀ • e j.castSucc i)
        (fun j : Fin k ↦ ∑ i ∈ I, c' i t₀ • e j.castSucc i)
    have hfn : (fun t ↦ φ (ringListProdFrom (∑ i ∈ I, c i t • e₀ i)
          (fun j : Fin (k + 1) ↦ ∑ i ∈ I, c i t • e j i))) =
        fun t ↦ ∑ i ∈ I, c i t * φ (L t * e (Fin.last k) i) := by
      funext t
      rw [ringListProdFrom_succ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]; rfl
    have hterm : ∀ i ∈ I, HasDerivAt (fun t ↦ c i t * φ (L t * e (Fin.last k) i))
        (c' i t₀ * φ (L t₀ * e (Fin.last k) i) + c i t₀ * φ (L' * e (Fin.last k) i)) t₀ := by
      intro i hi
      let φi : E →ₗ[ℂ] ℂ :=
        { toFun := fun x ↦ φ (x * e (Fin.last k) i)
          map_add' := fun x y ↦ by rw [add_mul, map_add]
          map_smul' := fun z x ↦ by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
      have hL := hasDerivAt_ringListProdFrom_linCurve S I c c' t₀ hc e₀
        (fun j ↦ e j.castSucc) φi
      exact (hc i hi).mul hL
    rw [hfn]
    convert HasDerivAt.fun_sum hterm using 1
    rw [ringListProdDeriv_succ, S.moyalB_zero_matrix, add_zero, map_add,
      Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, Finset.sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]; rfl

private lemma chernDeg_matrix_one {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) (p : E) :
    (S.matrix 1).chernDeg r (Matrix.of fun _ _ ↦ p) = S.chernDeg r p := by
  let φ : E →ₐ[ℂ] Matrix (Fin 1) (Fin 1) E :=
    { toFun := fun x ↦ Matrix.of fun _ _ ↦ x
      map_one' := by ext i j; fin_cases i; fin_cases j; simp
      map_mul' := fun x y ↦ by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun x y ↦ by ext i j; simp
      commutes' := fun c ↦ by
        ext i j; fin_cases i; fin_cases j
        simp [Algebra.algebraMap_eq_smul_one] }
  exact S.chernDeg_map (S.matrix 1) φ
    (fun _ _ ↦ by ext i j; rfl)
    (fun _ ↦ by simp [φ]) r p

/-- **Algebraic Murray-von Neumann Invariance of `chernDeg`**: if `p = v * w` and `q = w * v` are
idempotents in any differential trace algebra `S : SmoothTraceAlg n E`, then
`S.chernDeg r p = S.chernDeg r q`. -/
theorem SmoothTraceAlg.chernDeg_eq_of_mvn {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (r : ℕ) {p q v w : E}
    (hp : p * p = p) (hq : q * q = q) (hvw : v * w = p) (hwv : w * v = q) :
    S.chernDeg r p = S.chernDeg r q := by
  let v' : E := p * v * q
  let w' : E := q * w * p
  have hv'w' : v' * w' = p := by
    calc v' * w' = p * (v * (q * q) * w) * p := by simp only [v', w', mul_assoc]
      _ = p * (v * (w * v) * w) * p := by rw [hq, hwv]
      _ = p * ((v * w) * (v * w)) * p := by simp only [mul_assoc]
      _ = p := by rw [hvw, hp, hp, hp]
  have hw'v' : w' * v' = q := by
    calc w' * v' = q * (w * (p * p) * v) * q := by simp only [v', w', mul_assoc]
      _ = q * (w * (v * w) * v) * q := by rw [hp, hvw]
      _ = q * ((w * v) * (w * v)) * q := by simp only [mul_assoc]
      _ = q := by rw [hwv, hq, hq, hq]
  have hpv' : p * v' = v' := by simp only [v', ← mul_assoc, hp]
  have hv'q : v' * q = v' := by simp only [v', mul_assoc, hq]
  have hqw' : q * w' = w' := by simp only [w', ← mul_assoc, hq]
  have hw'p : w' * p = w' := by simp only [w', mul_assoc, hp]
  let A : Matrix (Fin 2) (Fin 2) E := !![p, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) E := !![0, v'; w', 0]
  let C : Matrix (Fin 2) (Fin 2) E := !![0, 0; 0, q]
  let eMat : Fin 3 → Matrix (Fin 2) (Fin 2) E := ![A, B, C]
  let c : Fin 3 → ℝ → ℂ :=
    ![fun t ↦ (Real.cos t : ℂ) ^ 2,
      fun t ↦ (Real.cos t : ℂ) * (Real.sin t : ℂ),
      fun t ↦ (Real.sin t : ℂ) ^ 2]
  let c' : Fin 3 → ℝ → ℂ :=
    ![fun t ↦ -2 * (Real.cos t : ℂ) * (Real.sin t : ℂ),
      fun t ↦ (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2,
      fun t ↦ 2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)]
  let P : ℝ → Matrix (Fin 2) (Fin 2) E := fun t ↦ ∑ i : Fin 3, c i t • eMat i
  let P' : ℝ → Matrix (Fin 2) (Fin 2) E := fun t ↦ ∑ i : Fin 3, c' i t • eMat i
  have hP_eq : ∀ t, P t = ((Real.cos t : ℂ) ^ 2) • A +
      ((Real.cos t : ℂ) * (Real.sin t : ℂ)) • B + ((Real.sin t : ℂ) ^ 2) • C := fun t ↦ by
    simp [P, Fin.sum_univ_three, c, eMat]
  have hP'_eq : ∀ t, P' t = (-2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) • A +
      ((Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2) • B +
      (2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) • C := fun t ↦ by
    simp [P', Fin.sum_univ_three, c', eMat]
  have hcs : ∀ t : ℝ, (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := fun t ↦ by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hP_idem : ∀ t : ℝ, P t * P t = P t := fun t ↦ by
    rw [hP_eq t]
    have hxy := hcs t
    set x : ℂ := (Real.cos t : ℂ)
    set y : ℂ := (Real.sin t : ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, A, B, C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, hp, hq, hv'w', hw'v', hpv', hv'q, hqw', hw'p]
    · rw [← add_smul]; congr 1; linear_combination x ^ 2 * hxy
    · rw [← add_smul]; congr 1; linear_combination (x * y) * hxy
    · rw [← add_smul]; congr 1; linear_combination (x * y) * hxy
    · rw [← add_smul]; congr 1; linear_combination y ^ 2 * hxy
  have hP'_tan : ∀ t : ℝ, P' t * P t + P t * P' t + (S.matrix 2).moyalB 0 (P t) (P t) = P' t := by
    intro t
    rw [(S.matrix 2).moyalB_zero_matrix, add_zero, hP_eq t, hP'_eq t]
    have hxy := hcs t
    set x : ℂ := (Real.cos t : ℂ)
    set y : ℂ := (Real.sin t : ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, A, B, C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, hp, hq, hv'w', hw'v', hpv', hv'q, hqw', hw'p]
    · simp only [← add_smul]; congr 1; linear_combination (-2 * x * y) * hxy
    · simp only [← add_smul]; congr 1; linear_combination (x ^ 2 - y ^ 2) * hxy
    · simp only [← add_smul]; congr 1; linear_combination (x ^ 2 - y ^ 2) * hxy
    · simp only [← add_smul]; congr 1; linear_combination (2 * x * y) * hxy
  have hc_deriv : ∀ (t₀ : ℝ) (i : Fin 3), HasDerivAt (c i) (c' i t₀) t₀ := fun t₀ i ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin t₀ : ℂ)) t₀ := by
      simpa using (Real.hasDerivAt_cos t₀).ofReal_comp
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos t₀ : ℂ) t₀ := by
      simpa using (Real.hasDerivAt_sin t₀).ofReal_comp
    fin_cases i
    · change HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) ^ 2)
        (-2 * (Real.cos t₀ : ℂ) * (Real.sin t₀ : ℂ)) t₀
      have h := hcos.mul hcos
      convert h using 1
      · funext t; simp only [Pi.mul_apply]; ring
      · ring
    · change HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) * (Real.sin t : ℂ))
        ((Real.cos t₀ : ℂ) ^ 2 - (Real.sin t₀ : ℂ) ^ 2) t₀
      have h := hcos.mul hsin
      convert h using 1; ring
    · change HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ) ^ 2)
        (2 * (Real.cos t₀ : ℂ) * (Real.sin t₀ : ℂ)) t₀
      have h := hsin.mul hsin
      convert h using 1
      · funext t; simp only [Pi.mul_apply]; ring
      · ring
  have hconst : (S.matrix 2).chernDeg r (P (Real.pi / 2)) = (S.matrix 2).chernDeg r (P 0) := by
    ext u
    let g : ℝ → ℂ := fun t ↦ (S.matrix 2).chernDeg r (P t) u
    have hg_deriv : ∀ t₀ : ℝ, HasDerivAt g 0 t₀ := fun t₀ ↦ by
      let S2 := S.matrix 2
      have hzero : S2.chernDerivExpr 0 r (P t₀) (P' t₀) u = 0 := by
        have hode := S2.moyal_chernDeg_identity (θ := 0)
          Matrix.isAlternating_zero r (hP_idem t₀) (hP'_tan t₀)
        rw [hode, extContrOp_zero_matrix, neg_zero]; rfl
      have hform_eq : ∀ t : ℝ, S2.chernDeg r (P t) u =
          ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
            ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
              S2.tr (ringListProdFrom (P t) (fun j ↦ S2.deriv (a j) (P t))) := fun t ↦ by
        rw [SmoothTraceAlg.chernDeg_def]
        simp only [Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr_apply]
        congr 1
        rw [← formProdFrom_const, formProdFrom_diff_of0_apply, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      have hderiv_eq : S2.chernDerivExpr 0 r (P t₀) (P' t₀) u =
          ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ)) *
            ∑ a : Fin (2 * r) → Fin n, extTupleSign a u *
              S2.tr (ringListProdDeriv S2 0 (P t₀) (P' t₀)
                (fun j ↦ S2.deriv (a j) (P t₀)) (fun j ↦ S2.deriv (a j) (P' t₀))) := by
        rw [SmoothTraceAlg.chernDerivExpr_def]
        simp only [Pi.smul_apply, smul_eq_mul, SmoothTraceAlg.formTr_apply]
        congr 1
        rw [formProdDeriv_diff_of0_apply, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      have hterm : ∀ a : Fin (2 * r) → Fin n,
          HasDerivAt (fun t ↦ S2.tr (ringListProdFrom (P t) (fun j ↦ S2.deriv (a j) (P t))))
            (S2.tr (ringListProdDeriv S2 0 (P t₀) (P' t₀)
              (fun j ↦ S2.deriv (a j) (P t₀)) (fun j ↦ S2.deriv (a j) (P' t₀)))) t₀ := fun a ↦ by
        have hlin : ∀ (t : ℝ) (j : Fin (2 * r)),
            S2.deriv (a j) (P t) = ∑ i : Fin 3, c i t • S2.deriv (a j) (eMat i) := fun t j ↦ by
          simp [P, map_sum, map_smul]
        have hlin' : ∀ j : Fin (2 * r),
            S2.deriv (a j) (P' t₀) = ∑ i : Fin 3, c' i t₀ • S2.deriv (a j) (eMat i) := fun j ↦ by
          simp [P', map_sum, map_smul]
        have hhd := hasDerivAt_ringListProdFrom_linCurve S2 Finset.univ c c' t₀
          (fun i _ ↦ hc_deriv t₀ i) eMat (fun j i ↦ S2.deriv (a j) (eMat i)) S2.tr
        convert hhd using 1
        · funext t; congr 2; funext j; exact hlin t j
        · congr 2; · funext j; exact hlin t₀ j
          · funext j; exact hlin' j
      have hsum := (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
        (hterm a).const_mul (extTupleSign a u)).const_mul
          ((2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ))
      rw [← hderiv_eq, hzero] at hsum
      convert hsum using 1
      funext t; exact hform_eq t
    have hcont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := fun t _ ↦
      (hg_deriv t).continuousAt.continuousWithinAt
    have hright : ∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt g 0 (Set.Ici t) t := fun t _ ↦ (hg_deriv t).hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hcont hright (Real.pi / 2)
      (Set.right_mem_Icc.mpr (by positivity))
  let e := finSumFinEquiv (m := 1) (n := 1)
  have he0 : e.symm (0 : Fin 2) = Sum.inl 0 := e.symm_apply_apply (Sum.inl 0)
  have he1 : e.symm (1 : Fin 2) = Sum.inr 0 := e.symm_apply_apply (Sum.inr 0)
  have hP0 : P 0 = Matrix.reindex e e (Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) 0 0 0) := by
    rw [hP_eq 0]; simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
      one_pow, one_smul, mul_zero, zero_smul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, he0, he1, Matrix.fromBlocks]
  have hPpi : P (Real.pi / 2) =
      Matrix.reindex e e (Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ q)) := by
    rw [hP_eq (Real.pi / 2)]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_pow (by norm_num : 2 ≠ 0), zero_smul, zero_mul, one_pow, one_smul, zero_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, he0, he1, Matrix.fromBlocks]
  rw [hP0, hPpi] at hconst
  dsimp only [e] at hconst
  change (S.matrix (1 + 1)).chernDeg r
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) E) 0 0 (Matrix.of fun _ _ ↦ q))) =
    (S.matrix (1 + 1)).chernDeg r
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) 0 0 (0 : Matrix (Fin 1) (Fin 1) E))) at hconst
  rw [S.chernDeg_blockDiag, S.chernDeg_blockDiag,
    (S.matrix 1).chernDeg_zero_elem,
    zero_add, add_zero, chernDeg_matrix_one, chernDeg_matrix_one] at hconst
  exact hconst.symm

/-- **Algebraic Murray-von Neumann Invariance of `chernChar`**: if `p = v * w` and `q = w * v` are
idempotents in any differential trace algebra `S : SmoothTraceAlg n E`, then
`S.chernChar p = S.chernChar q`. -/
theorem SmoothTraceAlg.chernChar_eq_of_mvn {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p q v w : E}
    (hp : p * p = p) (hq : q * q = q) (hvw : v * w = p) (hwv : w * v = q) :
    S.chernChar p = S.chernChar q := by
  simp only [SmoothTraceAlg.chernChar_def]
  exact Finset.sum_congr rfl fun r _ ↦ S.chernDeg_eq_of_mvn r hp hq hvw hwv

/-- **Matrix-Level Murray-von Neumann Invariance of `chernChar`** across possibly different matrix
sizes `m₁` and `m₂`. -/
theorem SmoothTraceAlg.chernChar_matrix_eq_of_mvn {n m₁ m₂ : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p : Matrix (Fin m₁) (Fin m₁) E} {q : Matrix (Fin m₂) (Fin m₂) E}
    {v : Matrix (Fin m₁) (Fin m₂) E} {w : Matrix (Fin m₂) (Fin m₁) E}
    (hp : p * p = p) (hq : q * q = q) (hvw : v * w = p) (hwv : w * v = q) :
    (S.matrix m₁).chernChar p = (S.matrix m₂).chernChar q := by
  let e := finSumFinEquiv (m := m₁) (n := m₂)
  let P : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
    Matrix.reindex e e (Matrix.fromBlocks p 0 0 0)
  let Q : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
    Matrix.reindex e e (Matrix.fromBlocks 0 0 0 q)
  let V : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
    Matrix.reindex e e (Matrix.fromBlocks 0 v 0 0)
  let W : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
    Matrix.reindex e e (Matrix.fromBlocks 0 0 w 0)
  have hrm : ∀ X Y : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) E,
      Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := fun X Y ↦
    (map_mul (Matrix.reindexAlgEquiv ℂ E e) X Y).symm
  have hP : P * P = P := by
    simp only [P, hrm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, hp]
  have hQ : Q * Q = Q := by
    simp only [Q, hrm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, hq]
  have hVW : V * W = P := by
    simp only [V, W, P, hrm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, hvw]
  have hWV : W * V = Q := by
    simp only [V, W, Q, hrm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, hwv]
  have heq := (S.matrix (m₁ + m₂)).chernChar_eq_of_mvn hP hQ hVW hWV
  change (S.matrix (m₁ + m₂)).chernChar (Matrix.reindex e e (Matrix.fromBlocks p 0 0 0)) =
    (S.matrix (m₁ + m₂)).chernChar (Matrix.reindex e e (Matrix.fromBlocks 0 0 0 q)) at heq
  rw [S.chernChar_blockDiag, S.chernChar_blockDiag, (S.matrix m₁).chernChar_zero_elem,
    (S.matrix m₂).chernChar_zero_elem, add_zero, zero_add] at heq
  exact heq

/-- **Conjugation Invariance of `chernChar`** for any left-invertible pair `v * u = 1`. -/
theorem SmoothTraceAlg.chernChar_conj {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p u v : E}
    (hp : p * p = p) (hvu : v * u = 1) :
    S.chernChar (u * p * v) = S.chernChar p := by
  have hq : (u * p * v) * (u * p * v) = u * p * v := by
    calc (u * p * v) * (u * p * v) = u * p * (v * u) * p * v := by simp only [mul_assoc]
      _ = u * (p * p) * v := by rw [hvu, mul_one]; simp only [mul_assoc]
      _ = u * p * v := by rw [hp]
  refine S.chernChar_eq_of_mvn hq hp (v := u * p) (w := p * v) ?_ ?_
  · calc (u * p) * (p * v) = u * (p * p) * v := by simp only [mul_assoc]
      _ = u * p * v := by rw [hp]
  · calc (p * v) * (u * p) = p * (v * u) * p := by simp only [mul_assoc]
      _ = p := by rw [hvu, mul_one, hp]

end ChernInvariance

end CStarAlgebra
