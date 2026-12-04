module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sekiguchi Differential Operators and Matrix Bessel Eigenvalue Action

Sekiguchi differential operators $D_{d r}^{(\tilde{\beta})}$ across the three classical Dyson
symmetry classes $\beta \in \{1, 2, 4\}$ acting on $f : \mathbb{R}^d \to \mathbb{C}$, in Lean
with standard Lean axioms:

* `ProbabilityTheory.vandermondeDiff` and `ProbabilityTheory.sekiguchiRegularLocus`: signed
  Vandermonde discriminant $\Delta_d(r) = \prod_{0 \le n < m < d} (r_n - r_m)$ and the regular
  locus of pairwise distinct nonzero coordinates.
* `ProbabilityTheory.sekiguchiRowOp`, `ProbabilityTheory.sekiguchiSmoothRowOp`,
  `ProbabilityTheory.sekiguchiRawDet`, `ProbabilityTheory.sekiguchiSmoothDet`, and
  `ProbabilityTheory.sekiguchiDiffOp`: coordinate Sekiguchi building-block operators, Leibniz
  determinant operators, and the boundary-extended Sekiguchi differential operator.
* `ProbabilityTheory.sekiguchiDiffOp_one` and `ProbabilityTheory.sekiguchiDiffOp_matrixBessel_one`:
  unconditional $d = 1$ reduction and matrix Bessel eigenvalue identity.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace ProbabilityTheory

/-- Signed Vandermonde product $\Delta_d(r) = \prod_{0 \le n < m < d} (r_n - r_m)$. -/
def vandermondeDiff (d : ℕ) (r : Fin d → ℝ) : ℂ :=
  ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((r n : ℂ) - (r m : ℂ))

theorem vandermondeDiff_def (d : ℕ) (r : Fin d → ℝ) :
    vandermondeDiff d r = ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((r n : ℂ) - (r m : ℂ)) := by rfl

@[simp] theorem vandermondeDiff_zero (r : Fin 0 → ℝ) : vandermondeDiff 0 r = 1 := by
  simp [vandermondeDiff_def]

@[simp] theorem vandermondeDiff_one (r : Fin 1 → ℝ) : vandermondeDiff 1 r = 1 := by
  simp [vandermondeDiff_def]

/-- Regular locus $\{r \in \mathbb{R}^d \mid (\forall n,\, r_n \neq 0) \wedge
(\forall n \neq m,\, r_n \neq r_m)\}$. -/
def sekiguchiRegularLocus (d : ℕ) : Set (Fin d → ℝ) :=
  {r | (∀ n, r n ≠ 0) ∧ (∀ n m, n ≠ m → r n ≠ r m)}

theorem mem_sekiguchiRegularLocus_iff {d : ℕ} {r : Fin d → ℝ} :
    r ∈ sekiguchiRegularLocus d ↔ (∀ n, r n ≠ 0) ∧ (∀ n m, n ≠ m → r n ≠ r m) := by rfl

theorem vandermondeDiff_ne_zero_of_pairwise_ne {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ n m : Fin d, n ≠ m → r n ≠ r m) : vandermondeDiff d r ≠ 0 := by
  rw [vandermondeDiff_def, Finset.prod_ne_zero_iff]
  intro n _; rw [Finset.prod_ne_zero_iff]
  intro m hm; rw [sub_ne_zero]; exact_mod_cast hr n m (ne_of_lt (Finset.mem_Ioi.mp hm))

/-- Single-coordinate Sekiguchi building-block operator
$r_n^k \bigl(\partial_n + k \frac{2}{\beta} r_n^{-1}\bigr)$. -/
def sekiguchiRowOp (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) : ℂ :=
  (r n : ℂ) ^ k *
    (fderiv ℝ g r (Pi.single n 1) + (k : ℂ) * (2 / (β : ℂ)) * (r n : ℂ)⁻¹ * g r)

theorem sekiguchiRowOp_def (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiRowOp β n k g r =
      (r n : ℂ) ^ k *
        (fderiv ℝ g r (Pi.single n 1) + (k : ℂ) * (2 / (β : ℂ)) * (r n : ℂ)⁻¹ * g r) := by rfl

/-- Polynomial-coefficient version of `sekiguchiRowOp`. -/
def sekiguchiSmoothRowOp (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) : ℂ :=
  match k with
  | 0 => fderiv ℝ g r (Pi.single n 1)
  | k + 1 =>
    (r n : ℂ) ^ (k + 1) * fderiv ℝ g r (Pi.single n 1) +
      ((k + 1 : ℕ) : ℂ) * (2 / (β : ℂ)) * (r n : ℂ) ^ k * g r

theorem sekiguchiSmoothRowOp_def (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n k g r =
      match k with
      | 0 => fderiv ℝ g r (Pi.single n 1)
      | k + 1 =>
        (r n : ℂ) ^ (k + 1) * fderiv ℝ g r (Pi.single n 1) +
          ((k + 1 : ℕ) : ℂ) * (2 / (β : ℂ)) * (r n : ℂ) ^ k * g r := by rfl

private lemma sekiguchiSmoothRowOp_eq_rowOp {β : DysonIndex} {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) {r : Fin d → ℝ} (hrn : r n ≠ 0) :
    sekiguchiSmoothRowOp β n k g r = sekiguchiRowOp β n k g r := by
  cases k with
  | zero => simp [sekiguchiSmoothRowOp_def, sekiguchiRowOp_def]
  | succ k =>
    have hrnC : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn
    simp only [sekiguchiSmoothRowOp_def, sekiguchiRowOp_def]; field_simp [hrnC]; ring

/-- Unnormalized Leibniz determinant of the coordinate Sekiguchi differential operators. -/
def sekiguchiRawDet (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((List.finRange d).foldr (fun n g ↦ sekiguchiRowOp β n (d - 1 - (σ n).1) g) f) r

theorem sekiguchiRawDet_def (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiRawDet β d f r =
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((List.finRange d).foldr (fun n g ↦ sekiguchiRowOp β n (d - 1 - (σ n).1) g) f) r := by
  rfl

/-- Unnormalized Leibniz determinant using `sekiguchiSmoothRowOp`. -/
def sekiguchiSmoothDet (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((List.finRange d).foldr (fun n g ↦ sekiguchiSmoothRowOp β n (d - 1 - (σ n).1) g) f) r

theorem sekiguchiSmoothDet_def (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothDet β d f r =
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((List.finRange d).foldr
            (fun n g ↦ sekiguchiSmoothRowOp β n (d - 1 - (σ n).1) g) f) r := by
  rfl

private lemma foldr_smoothRowOp_eq_rowOp {β : DysonIndex} {d : ℕ} (k : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℂ) (l : List (Fin d)) (hl : l.Nodup) :
    ∀ x : Fin d → ℝ, (∀ n ∈ l, x n ≠ 0) →
      ((l.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g) f) x =
        (l.foldr (fun n g ↦ sekiguchiRowOp β n (k n) g) f) x) := by
  induction l with
  | nil => intro x _; rfl
  | cons n l ih =>
    rw [List.nodup_cons] at hl; intro x hx
    have hxn : x n ≠ 0 := hx n List.mem_cons_self
    have hxl : ∀ m ∈ l, x m ≠ 0 := fun m hm ↦ hx m (List.mem_cons_of_mem n hm)
    set g₁ : (Fin d → ℝ) → ℂ := l.foldr (fun m g ↦ sekiguchiSmoothRowOp β m (k m) g) f
    set g₂ : (Fin d → ℝ) → ℂ := l.foldr (fun m g ↦ sekiguchiRowOp β m (k m) g) f
    have hU_open : IsOpen {y : Fin d → ℝ | ∀ m ∈ l, y m ≠ 0} := by
      have hset : {y : Fin d → ℝ | ∀ m ∈ l, y m ≠ 0} =
          ⋂ m ∈ l.toFinset, {y : Fin d → ℝ | y m ≠ 0} := by ext y; simp
      rw [hset]
      exact isOpen_biInter_finset fun m _ ↦ isOpen_ne.preimage (continuous_apply m)
    have hev : g₁ =ᶠ[𝓝 x] g₂ := by
      filter_upwards [hU_open.mem_nhds hxl] with y hy; exact ih hl.2 y hy
    change sekiguchiSmoothRowOp β n (k n) g₁ x = sekiguchiRowOp β n (k n) g₂ x
    rw [sekiguchiSmoothRowOp_eq_rowOp n (k n) g₁ hxn, sekiguchiRowOp_def, sekiguchiRowOp_def,
      hev.eq_of_nhds, hev.fderiv_eq]

private lemma sekiguchiSmoothDet_eq_rawDet {β : DysonIndex} {d : ℕ}
    (f : (Fin d → ℝ) → ℂ) {r : Fin d → ℝ} (hr : ∀ n : Fin d, r n ≠ 0) :
    sekiguchiSmoothDet β d f r = sekiguchiRawDet β d f r := by
  rw [sekiguchiSmoothDet_def, sekiguchiRawDet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  exact foldr_smoothRowOp_eq_rowOp (fun n ↦ d - 1 - (σ n).1) f (List.finRange d)
    (List.nodup_finRange d) r fun n _ ↦ hr n

/-- The Sekiguchi-type differential operator $D_{d r}^{(\tilde{\beta})}$ acting on
$f : \mathbb{R}^d \to \mathbb{C}$. -/
def sekiguchiDiffOp (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) : ℂ :=
  if ∀ n m : Fin d, n ≠ m → r n ≠ r m then
    sekiguchiSmoothDet β d f r / vandermondeDiff d r
  else
    Filter.limUnder (𝓝[sekiguchiRegularLocus d] r)
      (fun x ↦ sekiguchiRawDet β d f x / vandermondeDiff d x)

theorem sekiguchiDiffOp_def (β : DysonIndex) (d : ℕ) (f : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiDiffOp β d f r =
      if ∀ n m : Fin d, n ≠ m → r n ≠ r m then
        sekiguchiSmoothDet β d f r / vandermondeDiff d r
      else
        Filter.limUnder (𝓝[sekiguchiRegularLocus d] r)
          (fun x ↦ sekiguchiRawDet β d f x / vandermondeDiff d x) := by
  rfl

theorem sekiguchiDiffOp_eq_of_mem_regularLocus (β : DysonIndex) (d : ℕ)
    (f : (Fin d → ℝ) → ℂ) {r : Fin d → ℝ} (hr : r ∈ sekiguchiRegularLocus d) :
    sekiguchiDiffOp β d f r = sekiguchiRawDet β d f r / vandermondeDiff d r := by
  rw [mem_sekiguchiRegularLocus_iff] at hr
  rw [sekiguchiDiffOp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr.2 h),
    sekiguchiSmoothDet_eq_rawDet f hr.1]

/-- In dimension $d = 1$, `sekiguchiDiffOp β 1 f r` reduces unconditionally to
$\partial_0 f(r)$. -/
theorem sekiguchiDiffOp_one (β : DysonIndex) (f : (Fin 1 → ℝ) → ℂ) (r : Fin 1 → ℝ) :
    sekiguchiDiffOp β 1 f r = fderiv ℝ f r (Pi.single 0 1) := by
  have huniq : ∀ n m : Fin 1, n ≠ m → r n ≠ r m :=
    fun n m hne ↦ absurd (Subsingleton.elim n m) hne
  rw [sekiguchiDiffOp_def, ite_eq_left_iff.mpr (fun h ↦ absurd huniq h), vandermondeDiff_one,
    div_one, sekiguchiSmoothDet_def, Fintype.sum_unique]
  have hfr : List.finRange 1 = [0] := rfl
  simp [hfr, sekiguchiSmoothRowOp_def]

/-- Unconditional $d = 1$ matrix Bessel eigenvalue identity for the Sekiguchi differential
operator. -/
theorem sekiguchiDiffOp_matrixBessel_one (β : DysonIndex) (r : Fin 1 → ℝ) (s : Fin 1 → ℂ) :
    sekiguchiDiffOp β 1
      (fun x : Fin 1 → ℝ ↦ matrixBessel β.dual 1 (fun i ↦ (x i : ℂ)) s) r =
      Complex.I * (β.gamma1 : ℂ) * s 0 *
        matrixBessel β.dual 1 (fun i ↦ (r i : ℂ)) s := by
  rw [sekiguchiDiffOp_one]
  have hfun : (fun x : Fin 1 → ℝ ↦ matrixBessel β.dual 1 (fun i ↦ (x i : ℂ)) s) =
      fun x : Fin 1 → ℝ ↦
        Complex.exp (Complex.I * (β.gamma1 : ℂ) * (x 0 : ℂ) * s 0) := by
    ext x; rw [matrixBessel_dim_one, β.gamma2_dual]
  rw [hfun]
  have hproj : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) r :=
    Complex.ofRealCLM.hasFDerivAt.comp r
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hlin : HasFDerivAt
      (fun x : Fin 1 → ℝ ↦ Complex.I * (β.gamma1 : ℂ) * (x 0 : ℂ) * s 0)
      ((Complex.I * (β.gamma1 : ℂ) * s 0) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)))
      r := by
    convert hproj.const_mul (Complex.I * (β.gamma1 : ℂ) * s 0) using 1; ext x; ring
  rw [hlin.cexp.fderiv, congrFun hfun r]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Complex.ofRealCLM_apply,
    Complex.ofReal_one, smul_eq_mul]
  ring

end ProbabilityTheory

end
