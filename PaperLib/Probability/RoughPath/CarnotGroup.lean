module

public import PaperLib.Probability.SingularSPDE.RoughTensorAlgebra

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Free Step-$N$ Nilpotent Lie Group, Lie Algebra, and Carnot–Carathéodory Metric

Foundational infrastructure for $\mathfrak{g}^N(\mathbb{R}^d)$ and $G^N(\mathbb{R}^d)$ in
`ProbabilityTheory.TruncatedTensor d N`: `tensorInv`, commutator `tensorBracket`, Carnot dilation
`tensorDilation`, `tensorLevelOne`, `tensorPow`, `tensorExp`/`tensorLog` with polynomial inversion
and `tensorExp_injOn`, right-normed `iterBracket` spanning `freeNilpotentLie d N`,
`segExp`/`polygonalSig`/`polygonalLength`, factorial bounds, `FreeNilpotentGroup d N` with CC norm
`ccNorm` and left-invariant metric `ccDist`, and witnesses.

## Main declarations

- `ProbabilityTheory.tensorInv_tensorMul`, `ProbabilityTheory.tensorBracket`,
  `ProbabilityTheory.tensorBracket_jacobi`, `ProbabilityTheory.tensorDilation`,
  `ProbabilityTheory.continuous_tensorDilation`, `ProbabilityTheory.tensorLevelOne`,
  `ProbabilityTheory.tensorPow`, `ProbabilityTheory.tensorExp`, `ProbabilityTheory.tensorLog`,
  `ProbabilityTheory.tensorExp_tensorLog`, `ProbabilityTheory.tensorLog_tensorExp`,
  `ProbabilityTheory.iterBracket`, `ProbabilityTheory.freeNilpotentLie`,
  `ProbabilityTheory.freeNilpotentLie_eq_span_iterBracket`, `ProbabilityTheory.segExp`,
  `ProbabilityTheory.polygonalSig`, `ProbabilityTheory.polygonalLength`,
  `ProbabilityTheory.norm_polygonalSig_le`, `ProbabilityTheory.FreeNilpotentGroup`,
  `ProbabilityTheory.ccNorm`, `ProbabilityTheory.ccDist`,
  `ProbabilityTheory.instMetricSpaceFreeNilpotentGroup`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace ProbabilityTheory

/-! ### Left-inverse and algebra laws on `TruncatedTensor d N` -/
section AlgebraLaws
variable {d N : ℕ}
/-- Left-inverse identity $u^{-1} \otimes u = \mathbf{1}$ for unital tensors in $T^{(N)}$. -/
theorem tensorInv_tensorMul {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1) :
    tensorMul (tensorInv u) u = tensorOne d N := tensorMul_left_cancel hu
  (by rw [← tensorMul_assoc, tensorMul_tensorInv hu, tensorOne_mul, mul_tensorOne])

/-- **Right cancellation**: $w^{(0)} \equiv 1$ and $u \otimes w = v \otimes w$ imply $u = v$. -/
theorem tensorMul_right_cancel {u v w : TruncatedTensor d N} (hw : ∀ ξ, w 0 ξ = 1)
    (h : tensorMul u w = tensorMul v w) : u = v := by
  simpa only [tensorMul_assoc, tensorMul_tensorInv hw, mul_tensorOne] using
    congrArg (fun x ↦ tensorMul x (tensorInv w)) h

theorem tensorInv_tensorInv {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1) :
    tensorInv (tensorInv u) = u := tensorMul_left_cancel (tensorInv_zero u)
  (by rw [tensorMul_tensorInv (tensorInv_zero u), tensorInv_tensorMul hu])

/-- Anti-homomorphism $(u \otimes v)^{-1} = v^{-1} \otimes u^{-1}$ for unital tensors. -/
theorem tensorInv_tensorMul_eq {u v : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1)
    (hv : ∀ w, v 0 w = 1) : tensorInv (tensorMul u v) = tensorMul (tensorInv v) (tensorInv u) := by
  have huv : ∀ w, tensorMul u v 0 w = 1 := fun w ↦ by rw [tensorMul_zero_apply, hu, hv, one_mul]
  refine tensorMul_left_cancel huv ?_; rw [tensorMul_tensorInv huv, tensorMul_assoc,
    ← tensorMul_assoc v (tensorInv v) (tensorInv u), tensorMul_tensorInv hv, tensorOne_mul,
    tensorMul_tensorInv hu]

theorem tensorInv_tensorOne (d N : ℕ) : tensorInv (tensorOne d N) = tensorOne d N :=
  tensorMul_left_cancel (tensorOne_zero d N)
    (by rw [tensorMul_tensorInv (tensorOne_zero d N), mul_tensorOne])
attribute [simp] tensorInv_tensorOne
theorem tensorMul_smul_left (c : ℝ) (u v : TruncatedTensor d N) :
    tensorMul (c • u) v = c • tensorMul u v := by
  funext k w; simp only [Pi.smul_apply, smul_eq_mul, tensorMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorMul_smul_right (c : ℝ) (u v : TruncatedTensor d N) :
    tensorMul u (c • v) = c • tensorMul u v := by
  funext k w; simp only [Pi.smul_apply, smul_eq_mul, tensorMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → TruncatedTensor d N)
    (v : TruncatedTensor d N) : tensorMul (∑ i ∈ s, f i) v = ∑ i ∈ s, tensorMul (f i) v := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s h ih =>
    rw [sum_insert h, tensorMul_add_left, ih, sum_insert h]

private lemma tensorMul_sum_right {ι : Type*} (u : TruncatedTensor d N) (s : Finset ι)
    (f : ι → TruncatedTensor d N) : tensorMul u (∑ i ∈ s, f i) = ∑ i ∈ s, tensorMul u (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s h ih =>
    rw [sum_insert h, tensorMul_add_right, ih, sum_insert h]
end AlgebraLaws

/-! ### Lie bracket, Carnot dilation, and level-1 inclusion on $T^{(N)}(\mathbb{R}^d)$ -/
section BracketDilationLevelOne
variable {d N : ℕ}
/-- Commutator Lie bracket $[u, v] = u \otimes v - v \otimes u$ on $T^{(N)}(\mathbb{R}^d)$. -/
def tensorBracket (u v : TruncatedTensor d N) : TruncatedTensor d N := tensorMul u v - tensorMul v u

lemma tensorBracket_def (u v : TruncatedTensor d N) :
    tensorBracket u v = tensorMul u v - tensorMul v u := rfl

theorem tensorBracket_apply (u v : TruncatedTensor d N) (k : Fin (N + 1)) (w : Fin k.1 → Fin d) :
    tensorBracket u v k w = tensorMul u v k w - tensorMul v u k w := rfl

@[simp] theorem zero_tensorBracket (v : TruncatedTensor d N) :
    tensorBracket (0 : TruncatedTensor d N) v = 0 := by simp [tensorBracket_def]

@[simp] theorem tensorBracket_zero (u : TruncatedTensor d N) :
    tensorBracket u (0 : TruncatedTensor d N) = 0 := by simp [tensorBracket_def]

@[simp] theorem tensorBracket_zero_level (u v : TruncatedTensor d N)
    (w : Fin (0 : Fin (N + 1)).1 → Fin d) : tensorBracket u v 0 w = 0 := by
  rw [tensorBracket_apply, tensorMul_zero_apply, tensorMul_zero_apply, mul_comm, sub_self]

theorem tensorBracket_add_left (u₁ u₂ v : TruncatedTensor d N) :
    tensorBracket (u₁ + u₂) v = tensorBracket u₁ v + tensorBracket u₂ v := by
  simp only [tensorBracket_def, tensorMul_add_left, tensorMul_add_right]; abel

theorem tensorBracket_add_right (u v₁ v₂ : TruncatedTensor d N) :
    tensorBracket u (v₁ + v₂) = tensorBracket u v₁ + tensorBracket u v₂ := by
  simp only [tensorBracket_def, tensorMul_add_left, tensorMul_add_right]; abel

theorem tensorBracket_smul_left (c : ℝ) (u v : TruncatedTensor d N) :
    tensorBracket (c • u) v = c • tensorBracket u v := by
  simp only [tensorBracket_def, tensorMul_smul_left, tensorMul_smul_right, smul_sub]

theorem tensorBracket_smul_right (c : ℝ) (u v : TruncatedTensor d N) :
    tensorBracket u (c • v) = c • tensorBracket u v := by
  simp only [tensorBracket_def, tensorMul_smul_left, tensorMul_smul_right, smul_sub]

@[simp, grind =] theorem tensorBracket_self (u : TruncatedTensor d N) :
    tensorBracket u u = 0 := sub_self _

/-- Skew-symmetry $[u, v] = -[v, u]$ of `tensorBracket`. -/
theorem tensorBracket_swap (u v : TruncatedTensor d N) :
    tensorBracket u v = -tensorBracket v u := (neg_sub _ _).symm

/-- **Jacobi identity** for `tensorBracket` on $T^{(N)}(\mathbb{R}^d)$. -/
theorem tensorBracket_jacobi (u v w : TruncatedTensor d N) : tensorBracket u (tensorBracket v w) +
    tensorBracket v (tensorBracket w u) + tensorBracket w (tensorBracket u v) = 0 := by
  simp only [tensorBracket_def, tensorMul_sub_left, tensorMul_sub_right, tensorMul_assoc]; abel

/-- Inhomogeneous Carnot dilation $(\delta_\lambda u)^{(k)} = \lambda^k u^{(k)}$. -/
def tensorDilation (lam : ℝ) (u : TruncatedTensor d N) : TruncatedTensor d N :=
  fun k w ↦ lam ^ k.1 * u k w

@[simp, grind =] theorem tensorDilation_apply (lam : ℝ) (u : TruncatedTensor d N)
    (k : Fin (N + 1)) (w : Fin k.1 → Fin d) : tensorDilation lam u k w = lam ^ k.1 * u k w := rfl

@[simp, grind =] theorem tensorDilation_one (u : TruncatedTensor d N) :
    tensorDilation 1 u = u := by funext k w; simp

theorem tensorDilation_mul (lam mu : ℝ) (u : TruncatedTensor d N) :
    tensorDilation (lam * mu) u = tensorDilation lam (tensorDilation mu u) := by
  funext k w; simp [mul_pow, mul_assoc]

@[simp] theorem tensorDilation_tensorOne (lam : ℝ) :
    tensorDilation lam (tensorOne d N) = tensorOne d N := by
  funext k w; by_cases hk : k.1 = 0 <;> simp [hk, tensorOne_apply]

/-- Carnot dilation by $0$ collapses any unital tensor to $\mathbf{1}$. -/
theorem tensorDilation_zero_of_unital {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1) :
    tensorDilation 0 u = tensorOne d N := by
  funext k w; by_cases hk : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk; simp [hu w, tensorOne_apply]
  · simp [zero_pow hk, tensorOne_apply, hk]

/-- Multiplicativity $\delta_\lambda(u \otimes v) = \delta_\lambda u \otimes \delta_\lambda v$. -/
theorem tensorDilation_tensorMul (lam : ℝ) (u v : TruncatedTensor d N) :
    tensorDilation lam (tensorMul u v) =
      tensorMul (tensorDilation lam u) (tensorDilation lam v) := by
  funext k w; simp only [tensorDilation_apply, tensorMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [show lam ^ k.1 = lam ^ j.1 * lam ^ (k.1 - j.1) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.2)]]; ring

/-- Inversion compatibility $\delta_\lambda(u^{-1}) = (\delta_\lambda u)^{-1}$. -/
theorem tensorDilation_tensorInv (lam : ℝ) {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1) :
    tensorDilation lam (tensorInv u) = tensorInv (tensorDilation lam u) := by
  have hd0 : ∀ w, tensorDilation lam u 0 w = 1 := fun w ↦ by simp [tensorDilation_apply, hu w]
  refine tensorMul_left_cancel hd0 ?_; rw [← tensorDilation_tensorMul, tensorMul_tensorInv hu,
    tensorDilation_tensorOne, tensorMul_tensorInv hd0]

@[simp] theorem tensorDilation_add (lam : ℝ) (u v : TruncatedTensor d N) :
    tensorDilation lam (u + v) = tensorDilation lam u + tensorDilation lam v := by
  funext k w; simp [mul_add]

@[simp] theorem tensorDilation_sub (lam : ℝ) (u v : TruncatedTensor d N) :
    tensorDilation lam (u - v) = tensorDilation lam u - tensorDilation lam v := by
  funext k w; simp [mul_sub]

theorem tensorDilation_smul (lam c : ℝ) (u : TruncatedTensor d N) :
    tensorDilation lam (c • u) = c • tensorDilation lam u := by funext k w; simp [mul_left_comm]

theorem tensorDilation_tensorBracket (lam : ℝ) (u v : TruncatedTensor d N) : tensorDilation lam
    (tensorBracket u v) = tensorBracket (tensorDilation lam u) (tensorDilation lam v) := by
  rw [tensorBracket_def, tensorDilation_sub, tensorDilation_tensorMul, tensorDilation_tensorMul,
    ← tensorBracket_def]

/-- Joint continuity of Carnot dilation on $\mathbb{R} \times T^{(N)}(\mathbb{R}^d)$. -/
theorem continuous_tensorDilation : Continuous (fun p : ℝ × TruncatedTensor d N ↦
    tensorDilation p.1 p.2) := continuous_pi fun k ↦ continuous_pi fun w ↦ (continuous_fst.pow
  k.1).mul ((continuous_apply w).comp ((continuous_apply k).comp continuous_snd))

/-- Canonical inclusion of $v \in \mathbb{R}^d$ into level $1$ of $T^{(N)}(\mathbb{R}^d)$. -/
def tensorLevelOne (v : Fin d → ℝ) : TruncatedTensor d N :=
  fun k w ↦ if h : k.1 = 1 then v (w ⟨0, by omega⟩) else 0

@[simp, grind =] theorem tensorLevelOne_apply (v : Fin d → ℝ) (k : Fin (N + 1))
    (w : Fin k.1 → Fin d) :
    tensorLevelOne (N := N) v k w = if h : k.1 = 1 then v (w ⟨0, by omega⟩) else 0 := rfl

theorem tensorLevelOne_zero_level (v : Fin d → ℝ)
    (w : Fin (0 : Fin (N + 1)).1 → Fin d) : tensorLevelOne (N := N) v 0 w = 0 := by simp

@[simp] theorem tensorLevelOne_add (u v : Fin d → ℝ) :
    tensorLevelOne (N := N) (u + v) = tensorLevelOne u + tensorLevelOne v := by
  funext k w; by_cases hk : k.1 = 1 <;> simp [hk]

@[simp] theorem tensorLevelOne_smul (c : ℝ) (v : Fin d → ℝ) :
    tensorLevelOne (N := N) (c • v) = c • tensorLevelOne v := by
  funext k w; by_cases hk : k.1 = 1 <;> simp [hk]

@[simp] theorem tensorLevelOne_neg (v : Fin d → ℝ) :
    tensorLevelOne (N := N) (-v) = -tensorLevelOne v := by
  funext k w; by_cases hk : k.1 = 1 <;> simp [hk]

@[simp] theorem tensorLevelOne_zero : tensorLevelOne (d := d) (N := N) 0 = 0 := by funext k w; simp

@[simp] theorem tensorDilation_tensorLevelOne (lam : ℝ) (v : Fin d → ℝ) :
    tensorDilation lam (tensorLevelOne (N := N) v) = tensorLevelOne (lam • v) := by
  funext k w; by_cases hk : k.1 = 1 <;> simp [hk]
end BracketDilationLevelOne

/-! ### Nilpotent powers, truncated exponential/logarithm, and $\mathfrak{g}^N(\mathbb{R}^d)$ -/
section ExpLogLie
variable {d N : ℕ}
/-- Non-commutative tensor power $u^{\otimes m}$ in $T^{(N)}(\mathbb{R}^d)$. -/
def tensorPow (u : TruncatedTensor d N) : ℕ → TruncatedTensor d N
  | 0 => tensorOne d N
  | m + 1 => tensorMul (tensorPow u m) u

@[simp] theorem tensorPow_zero (u : TruncatedTensor d N) : tensorPow u 0 = tensorOne d N := rfl

theorem tensorPow_succ (u : TruncatedTensor d N) (m : ℕ) :
    tensorPow u (m + 1) = tensorMul (tensorPow u m) u := rfl

@[simp] theorem tensorPow_one (u : TruncatedTensor d N) : tensorPow u 1 = u := by
  simp [tensorPow_succ]

@[simp] theorem zero_tensorPow_succ (m : ℕ) :
    tensorPow (0 : TruncatedTensor d N) (m + 1) = 0 := by simp [tensorPow_succ]

theorem tensorPow_add (u : TruncatedTensor d N) (m n : ℕ) : tensorPow u (m + n) =
    tensorMul (tensorPow u m) (tensorPow u n) := by
  induction n with | zero => simp | succ n ih =>
    rw [← Nat.add_assoc, tensorPow_succ, tensorPow_succ, ih, tensorMul_assoc]

theorem tensorDilation_tensorPow (lam : ℝ) (u : TruncatedTensor d N) (m : ℕ) :
    tensorDilation lam (tensorPow u m) = tensorPow (tensorDilation lam u) m := by
  induction m with | zero => simp | succ m ih =>
    rw [tensorPow_succ, tensorPow_succ, tensorDilation_tensorMul, ih]

/-- **Nilpotency of `tensorPow`**: if $u^{(0)} \equiv 0$, $(u^{\otimes m})^{(k)} = 0$ for
$k < m$. -/
theorem tensorPow_eq_zero_of_lt {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0) :
    ∀ {m : ℕ} {k : Fin (N + 1)}, k.1 < m → tensorPow u m k = 0
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | m + 1, k, hk => by
    funext w; rw [tensorPow_succ, tensorMul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < m
    · rw [tensorPow_eq_zero_of_lt hu (m := m) (k := ⟨j.1, by omega⟩) hj]; simp
    · have h0 : ∀ {a : ℕ} (ha : a < N + 1) (_ : a = 0) (f : Fin a → Fin d),
          u ⟨a, ha⟩ f = 0 := by rintro a ha rfl f; exact hu f
      rw [h0 (by omega) (by omega), mul_zero]

/-- Every tensor power $u^{\otimes m}$ with $m > N$ vanishes when $u^{(0)} \equiv 0$. -/
theorem tensorPow_eq_zero_of_gt {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0)
    {m : ℕ} (hm : N < m) : tensorPow u m = 0 := by
  funext k; exact tensorPow_eq_zero_of_lt hu (lt_of_lt_of_le k.2 hm)

/-- Truncated exponential $\exp_N(x) = \sum_{m=0}^N \frac{1}{m!} x^{\otimes m}$. -/
noncomputable def tensorExp (x : TruncatedTensor d N) : TruncatedTensor d N :=
  ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • tensorPow x m

lemma tensorExp_def (x : TruncatedTensor d N) :
    tensorExp x = ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • tensorPow x m := rfl

/-- Truncated logarithm
$\log_N(g) = \sum_{m=1}^N \frac{(-1)^{m-1}}{m} (g - \mathbf{1})^{\otimes m}$. -/
noncomputable def tensorLog (g : TruncatedTensor d N) : TruncatedTensor d N :=
  ∑ m ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) • tensorPow (g - tensorOne d N) m

lemma tensorLog_def (g : TruncatedTensor d N) : tensorLog g =
    ∑ m ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) • tensorPow (g - tensorOne d N) m := rfl

@[simp] theorem tensorExp_zero : tensorExp (0 : TruncatedTensor d N) = tensorOne d N := by
  rw [tensorExp_def, Finset.sum_range_succ']; simp

@[simp] theorem tensorLog_tensorOne : tensorLog (tensorOne d N) = 0 := by
  rw [tensorLog_def, sub_self]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1)
  simp

theorem tensorExp_zero_level {x : TruncatedTensor d N} (hx : ∀ w, x 0 w = 0) :
    ∀ w, tensorExp x 0 w = 1 := fun w ↦ by
  rw [tensorExp_def, Finset.sum_range_succ', Pi.add_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply, Finset.sum_eq_zero (fun i _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, tensorPow_eq_zero_of_lt hx (m := i + 1) (k := 0) (by simp),
        Pi.zero_apply, smul_zero]), zero_add, Pi.smul_apply, Pi.smul_apply]; simp

theorem tensorLog_zero_level {g : TruncatedTensor d N} (hg : ∀ w, g 0 w = 1) :
    ∀ w, tensorLog g 0 w = 0 := fun w ↦ by
  have hu : ∀ ξ, (g - tensorOne d N) 0 ξ = 0 := fun ξ ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, hg ξ]; simp
  rw [tensorLog_def, Finset.sum_apply, Finset.sum_apply]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, tensorPow_eq_zero_of_lt hu (m := m) (k := 0)
    (by have := (Finset.mem_Icc.mp hm).1; dsimp; omega), Pi.zero_apply, smul_zero]

theorem tensorDilation_tensorExp (lam : ℝ) (x : TruncatedTensor d N) :
    tensorDilation lam (tensorExp x) = tensorExp (tensorDilation lam x) := by
  rw [tensorExp_def, tensorExp_def]; funext k w
  simp only [tensorDilation_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← congrFun (congrFun (tensorDilation_tensorPow lam
    x m) k) w]; simp [mul_left_comm]

theorem tensorDilation_tensorLog (lam : ℝ) (g : TruncatedTensor d N) :
    tensorDilation lam (tensorLog g) = tensorLog (tensorDilation lam g) := by
  rw [tensorLog_def, tensorLog_def]; funext k w; simp only [tensorDilation_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdp := congrFun (congrFun (tensorDilation_tensorPow lam (g - tensorOne d N) m) k) w
  simp only [tensorDilation_apply, tensorDilation_sub, tensorDilation_tensorOne] at hdp
  rw [← hdp]; ring

private lemma choose_mul_factorial_inv_eq {n i : ℕ} (hi : i ≤ n) :
    (n.factorial : ℝ)⁻¹ * (Nat.choose n i : ℝ) =
      (i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹ := by
  have hch : (Nat.choose n i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp [show (n.factorial : ℝ) ≠ 0 by positivity, show (i.factorial : ℝ) ≠ 0 by positivity,
    show ((n - i).factorial : ℝ) ≠ 0 by positivity]; linarith

private lemma sum_tri_eq_antidiag {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∀ N : ℕ, (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) =
      ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), f i (n - i)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ (fun i ↦ ∑ j ∈ Finset.range (N + 1 + 1 - i), f i j) (N + 1),
      show (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 + 1 - i), f i j) =
        (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) +
          ∑ i ∈ Finset.range (N + 1), f i (N + 1 - i) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [show N + 1 + 1 - i = (N + 1 - i) + 1 by have := Finset.mem_range.mp hi; omega,
            Finset.sum_range_succ], show N + 1 + 1 - (N + 1) = 1 by omega, Finset.sum_range_one,
      add_assoc, show f (N + 1) 0 = f (N + 1) (N + 1 - (N + 1)) by simp, ← Finset.sum_range_succ
      (fun i ↦ f i (N + 1 - i)) (N + 1), sum_tri_eq_antidiag f N, ← Finset.sum_range_succ _ (N + 1)]

private lemma tensorSum_mul_tensorSum {x y : TruncatedTensor d N}
    (hx : ∀ w, x 0 w = 0) (hy : ∀ w, y 0 w = 0) (a b : ℕ → ℝ) :
    tensorMul (∑ i ∈ Finset.range (N + 1), a i • tensorPow x i)
        (∑ j ∈ Finset.range (N + 1), b j • tensorPow y j) =
      ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
        (a i * b (n - i)) • tensorMul (tensorPow x i) (tensorPow y (n - i)) := by
  rw [tensorMul_sum_left]; simp_rw [tensorMul_sum_right, tensorMul_smul_left, tensorMul_smul_right,
    smul_smul]; refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (sum_tri_eq_antidiag
    (fun i j ↦ (a i * b j) • tensorMul (tensorPow x i) (tensorPow y j)) N)
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj ↦ ?_
  have hj : N + 1 - i ≤ j := by simp only [Finset.mem_range, not_lt] at hnj; exact hnj
  rw [show tensorMul (tensorPow x i) (tensorPow y j) = 0 by
    funext k w; rw [tensorMul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht_le : t.1 ≤ k.1 := Nat.lt_succ_iff.mp t.2; by_cases ht : t.1 < i
    · rw [tensorPow_eq_zero_of_lt hx (m := i) (k := ⟨t.1, by omega⟩) ht]; simp
    · have hlt : k.1 - t.1 < j := by have := hi'; have := hj; have := ht_le; have := k.2; omega
      rw [tensorPow_eq_zero_of_lt hy (m := j) (k := ⟨k.1 - t.1, by omega⟩) hlt]; simp, smul_zero]

private lemma tensorPow_mul_comm {x y : TruncatedTensor d N} (hc : tensorMul x y = tensorMul y x)
    (m : ℕ) : tensorMul (tensorPow y m) x = tensorMul x (tensorPow y m) := by
  induction m with | zero => simp | succ m ih =>
    rw [tensorPow_succ, tensorMul_assoc, ← hc, ← tensorMul_assoc, ih, tensorMul_assoc]

private lemma tensorPow_add_comm {x y : TruncatedTensor d N} (hc : tensorMul x y = tensorMul y x) :
    ∀ n : ℕ, tensorPow (x + y) n = ∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) • tensorMul (tensorPow x i) (tensorPow y (n - i))
  | 0 => by simp
  | n + 1 => by
    let T (a b : ℕ) : TruncatedTensor d N := tensorMul (tensorPow x a) (tensorPow y b)
    have hs := fun (g : ℕ → TruncatedTensor d N) k ↦
      (Finset.sum_range_succ' g k).trans (add_comm _ _)
    rw [tensorPow_succ, tensorPow_add_comm hc n, tensorMul_sum_left]
    simp_rw [tensorMul_add_right, Finset.sum_add_distrib, tensorMul_smul_left]
    rw [show (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) • tensorMul (T i (n - i)) x) =
        ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) • T (i + 1) (n - i) from
        Finset.sum_congr rfl fun i _ ↦ by dsimp [T]; rw [tensorMul_assoc, tensorPow_mul_comm hc,
          ← tensorMul_assoc, ← tensorPow_succ],
      show (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) • tensorMul (T i (n - i)) y) =
        ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) • T i (n + 1 - i) from
        Finset.sum_congr rfl fun i hi ↦ by dsimp [T]; rw [tensorMul_assoc, ← tensorPow_succ,
          show n - i + 1 = n + 1 - i by have := Finset.mem_range.mp hi; omega],
      Finset.sum_range_succ _ n, hs _ n, add_comm ((Nat.choose n 0 : ℝ) • T 0 (n + 1 - 0)),
      add_add_add_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ ↦ by
        change (Nat.choose n i : ℝ) • T (i + 1) (n - i) + (Nat.choose n (i + 1) : ℝ) • T (i + 1)
          (n + 1 - (i + 1)) = (Nat.choose (n + 1) (i + 1) : ℝ) • T (i + 1) (n + 1 - (i + 1))
        rw [show n + 1 - (i + 1) = n - i by omega, ← add_smul, ← Nat.cast_add,
          Nat.choose_succ_succ]),
      hs (fun j ↦ (Nat.choose (n + 1) j : ℝ) • T j (n + 1 - j)) (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.cast_one,
      one_smul]; abel

/-- Exponential addition law $\exp_N(x + y) = \exp_N(x) \otimes \exp_N(y)$ when $[x, y] = 0$
and $x^{(0)} = y^{(0)} = 0$. -/
theorem tensorExp_add_comm {x y : TruncatedTensor d N} (hx : ∀ w, x 0 w = 0)
    (hy : ∀ w, y 0 w = 0) (hcomm : tensorMul x y = tensorMul y x) :
    tensorExp (x + y) = tensorMul (tensorExp x) (tensorExp y) := by
  rw [tensorExp_def, tensorExp_def, tensorExp_def, tensorSum_mul_tensorSum hx hy]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [tensorPow_add_comm hcomm n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [smul_smul,
    choose_mul_factorial_inv_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Inverse law $\exp_N(-x) = (\exp_N(x))^{-1}$ when $x^{(0)} \equiv 0$. -/
theorem tensorExp_neg {x : TruncatedTensor d N} (hx : ∀ w, x 0 w = 0) :
    tensorExp (-x) = tensorInv (tensorExp x) := by
  refine tensorMul_left_cancel (tensorExp_zero_level hx) ?_
  rw [← tensorExp_add_comm hx (fun w ↦ by rw [Pi.neg_apply, Pi.neg_apply, hx w, neg_zero])
    (by rw [tensorMul_neg_right, tensorMul_neg_left]), add_neg_cancel, tensorExp_zero,
    tensorMul_tensorInv (tensorExp_zero_level hx)]

/-! #### Polynomial inversion identities -/
open Polynomial
private noncomputable def evalTrunc (u : TruncatedTensor d N) (p : Polynomial ℝ) :
    TruncatedTensor d N := ∑ m ∈ Finset.range (N + 1), p.coeff m • tensorPow u m

private lemma evalTrunc_add (u : TruncatedTensor d N) (p q : Polynomial ℝ) :
    evalTrunc u (p + q) = evalTrunc u p + evalTrunc u q := by
  simp only [evalTrunc, coeff_add, add_smul, Finset.sum_add_distrib]

private lemma evalTrunc_smul (u : TruncatedTensor d N) (a : ℝ) (p : Polynomial ℝ) : evalTrunc u
    (a • p) = a • evalTrunc u p := by
  simp only [evalTrunc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← smul_smul,
    ← Finset.smul_sum]

private lemma evalTrunc_one (u : TruncatedTensor d N) : evalTrunc u 1 = tensorOne d N := by
  rw [evalTrunc, Finset.sum_range_succ', Finset.sum_eq_zero (fun _ _ ↦ by simp [coeff_one]),
    zero_add]; simp

private lemma evalTrunc_X {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0) :
    evalTrunc u Polynomial.X = u := by cases N with
  | zero => rw [evalTrunc, Finset.sum_range_one, coeff_X_zero, zero_smul]; symm; funext k w
            obtain rfl : k = 0 := Fin.ext (by omega); exact hu w
  | succ N => rw [evalTrunc, Finset.sum_eq_single 1] <;> simp_all [coeff_X, eq_comm]

private lemma evalTrunc_mul {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0) (p q : Polynomial ℝ) :
    evalTrunc u (p * q) = tensorMul (evalTrunc u p) (evalTrunc u q) := by
  rw [evalTrunc, evalTrunc, evalTrunc, tensorSum_mul_tensorSum hu hu]; refine Finset.sum_congr rfl
    fun n _ ↦ ?_
  rw [show (∑ i ∈ Finset.range (n + 1), (p.coeff i * q.coeff (n - i)) • tensorMul (tensorPow u i)
        (tensorPow u (n - i))) = (∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)) •
        tensorPow u n by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← tensorPow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))],
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b) n,
    ← coeff_mul]

private lemma evalTrunc_pow {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0) (p : Polynomial ℝ) :
    ∀ m, evalTrunc u (p ^ m) = tensorPow (evalTrunc u p) m
  | 0 => by rw [pow_zero, evalTrunc_one, tensorPow_zero]
  | m + 1 => by rw [pow_succ, evalTrunc_mul hu, evalTrunc_pow hu p m, tensorPow_succ]

private lemma evalTrunc_comp {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0)
    (p q : Polynomial ℝ) (hq : q.coeff 0 = 0) :
    evalTrunc u (p.comp q) = evalTrunc (evalTrunc u q) p := by
  have huq : ∀ w, evalTrunc u q 0 w = 0 := fun w ↦ by
    rw [evalTrunc, Finset.sum_apply, Finset.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    cases m with | zero => rw [Pi.smul_apply, Pi.smul_apply, hq, zero_smul] | succ m =>
      rw [Pi.smul_apply, Pi.smul_apply, tensorPow_eq_zero_of_lt hu (m := m + 1) (k := 0) (by simp),
        Pi.zero_apply, smul_zero]
  induction p using Polynomial.induction_on' with
  | add _ _ i₁ i₂ => rw [Polynomial.add_comp, evalTrunc_add, i₁, i₂, evalTrunc_add]
  | monomial n a => rw [monomial_comp, C_mul', evalTrunc_smul, evalTrunc_pow hu,
      ← C_mul_X_pow_eq_monomial, C_mul', evalTrunc_smul, evalTrunc_pow huq, evalTrunc_X huq]

private noncomputable def expPoly (N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • Polynomial.X ^ m

private noncomputable def logPoly (N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (N + 1), (if m = 0 then 0 else (-1 : ℝ) ^ (m - 1) / m) • Polynomial.X ^ m

private lemma expPoly_coeff_zero (N : ℕ) : (expPoly N).coeff 0 = 1 := by
  rw [expPoly, finsetSum_coeff, Finset.sum_range_succ']; simp

private lemma logPoly_coeff_zero (N : ℕ) : (logPoly N).coeff 0 = 0 := by
  rw [logPoly, finsetSum_coeff, Finset.sum_range_succ']; simp

private lemma derivative_expPoly :
    ∀ N : ℕ, derivative (expPoly N) = expPoly N - (N.factorial : ℝ)⁻¹ • Polynomial.X ^ N
  | 0 => by simp [expPoly]
  | N + 1 => by
    rw [show expPoly (N + 1) = expPoly N + ((N + 1).factorial : ℝ)⁻¹ • X ^ (N + 1) from
        Finset.sum_range_succ _ (N + 1), derivative_add, derivative_expPoly N, derivative_smul,
      derivative_X_pow_succ, ← smul_eq_C_mul, smul_smul, Nat.factorial_succ, Nat.cast_mul,
      show ((↑(N + 1) * ↑(N.factorial) : ℝ)⁻¹ * (↑N + 1)) = (N.factorial : ℝ)⁻¹ by
        push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity,
          show (N.factorial : ℝ) ≠ 0 by positivity]]; abel

private lemma one_add_X_mul_derivative_logPoly :
    ∀ N : ℕ, (1 + Polynomial.X) * derivative (logPoly N) = 1 - (-Polynomial.X) ^ N
  | 0 => by simp [logPoly]
  | N + 1 => by
    rw [show logPoly (N + 1) = logPoly N + ((-1 : ℝ) ^ N / (N + 1 : ℝ)) • X ^ (N + 1) by
        rw [logPoly, Finset.sum_range_succ]; simp [logPoly], derivative_add, mul_add,
      one_add_X_mul_derivative_logPoly N, derivative_smul, derivative_X_pow_succ, ← smul_eq_C_mul,
      smul_smul, show ((-1 : ℝ) ^ N / (↑N + 1)) * (↑N + 1) = (-1 : ℝ) ^ N by
        field_simp [show (N + 1 : ℝ) ≠ 0 by positivity], ← C_mul', map_pow, map_neg, map_one,
      ← mul_pow, neg_one_mul, pow_succ]; ring

private lemma expPoly_comp_logPoly_coeff {N k : ℕ} (hk : k ≤ N) :
    ((expPoly N).comp (logPoly N)).coeff k = (1 + Polynomial.X).coeff k := by
  cases N with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [expPoly, logPoly]
  | succ N =>
    set P := (expPoly (N + 1)).comp (logPoly (N + 1))
    have hP0 : P.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, eval_comp,
      ← coeff_zero_eq_eval_zero, logPoly_coeff_zero, ← coeff_zero_eq_eval_zero, expPoly_coeff_zero]
    have hderiv : Polynomial.X ^ (N + 1) ∣ (1 + Polynomial.X) * derivative P - P := by
      rw [show (1 + X) * derivative P - P = -((-X) ^ (N + 1) * P) - (1 - (-X) ^ (N + 1)) *
            (((N + 1).factorial : ℝ)⁻¹ • (logPoly (N + 1)) ^ (N + 1)) by
          rw [show P = (expPoly (N + 1)).comp (logPoly (N + 1)) from rfl, derivative_comp,
            show (1 + X) * (derivative (logPoly (N + 1)) * (derivative (expPoly (N + 1))).comp
              (logPoly (N + 1))) = ((1 + X) * derivative (logPoly (N + 1))) *
                (derivative (expPoly (N + 1))).comp (logPoly (N + 1)) by ring,
            one_add_X_mul_derivative_logPoly, derivative_expPoly, sub_comp,
            ← C_mul' ((N + 1).factorial : ℝ)⁻¹, mul_comp, C_comp, X_pow_comp, C_mul']; ring]
      refine (dvd_neg.mpr ((by rw [neg_pow]; exact dvd_mul_of_dvd_right dvd_rfl _ :
        (X : Polynomial ℝ) ^ (N + 1) ∣ (-X) ^ (N + 1)).mul_right P)).sub ?_
      rw [← C_mul']; exact (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (logPoly_coeff_zero (N + 1))) (N + 1)) _).mul_left _
    have hrel j (hj : j < N + 1) : (j + 1 : ℝ) * P.coeff (j + 1) + j * P.coeff j = P.coeff j := by
      have hz := X_pow_dvd_iff.mp hderiv j hj; rw [coeff_sub, sub_eq_zero] at hz
      have hmul : ((1 + X) * derivative P).coeff j = (j + 1 : ℝ) * P.coeff (j + 1) +
          j * P.coeff j := by rw [one_add_mul, coeff_add, coeff_derivative,
        mul_comm (P.coeff (j + 1))]; cases j with | zero => simp | succ j =>
          rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      linarith [hz, hmul]
    have hP1 : P.coeff 1 = 1 := by have h0 := hrel 0 (Nat.zero_lt_succ N); simp_all
    have hP2 j : j + 2 ≤ N + 1 → P.coeff (j + 2) = 0 := by
      induction j with
      | zero =>
        intro _; have h1 := hrel 1 (by omega); simp only [Nat.cast_one, one_mul] at h1; linarith
      | succ j ih =>
        intro hj; have hr := hrel (j + 2) (by omega); rw [ih (by omega), mul_zero] at hr
        rw [show j + 1 + 2 = j + 2 + 1 by omega]
        exact (mul_eq_zero.mp (show ((j + 2 + 1 : ℕ) : ℝ) *
          P.coeff (j + 2 + 1) = 0 by push_cast at hr ⊢; linarith)).resolve_left (by positivity)
    cases k with | zero => simp [hP0] | succ k => cases k with
      | zero => simp [hP1, coeff_one, coeff_X] | succ k => simp [hP2 k hk, coeff_one, coeff_X]

private lemma tensorPow_eq_of_lt_eq {u v : TruncatedTensor d N} (hu : ∀ w, u 0 w = 0)
    (hv : ∀ w, v 0 w = 0) {k : ℕ} (hk : k ≤ N) (huv : ∀ j : Fin (N + 1), j.1 < k → u j = v j) :
    ∀ m : ℕ, ∀ j : Fin (N + 1), (m = 1 → j.1 < k) → j.1 ≤ k → tensorPow u m j = tensorPow v m j
  | 0, _, _, _ => rfl
  | 1, j, h1, _ => by simpa using huv j (h1 rfl)
  | m + 2, j, _, hj => by
    funext w; rw [tensorPow_succ u (m + 1), tensorPow_succ v (m + 1), tensorMul_apply,
      tensorMul_apply]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htj : t.1 ≤ j.1 := Nat.lt_succ_iff.mp t.2; by_cases ht0 : t.1 = 0
    · rw [tensorPow_eq_zero_of_lt hu (m := m + 1) (k := ⟨t.1, by omega⟩) (by dsimp; omega),
        tensorPow_eq_zero_of_lt hv (m := m + 1) (k := ⟨t.1, by omega⟩) (by dsimp; omega)]; simp
    · by_cases htj0 : t.1 = j.1
      · have h0 : ∀ z : TruncatedTensor d N, (∀ w, z 0 w = 0) → ∀ a (ha : a < N + 1), a = 0 →
            ∀ f, z ⟨a, ha⟩ f = 0 := by rintro z hz a ha rfl f; exact hz f
        rw [h0 u hu _ _ (by omega), h0 v hv _ _ (by omega)]; simp
      · rw [tensorPow_eq_of_lt_eq hu hv hk huv (m + 1) ⟨t.1, by omega⟩ (fun _ ↦ by dsimp; omega)
          (by dsimp; omega), huv ⟨j.1 - t.1, by omega⟩ (by dsimp; omega)]

/-- Injectivity of `tensorExp` on level-0-vanishing tensors in $T^{(N)}(\mathbb{R}^d)$. -/
theorem tensorExp_injOn {x y : TruncatedTensor d N} (hx : ∀ w, x 0 w = 0)
    (hy : ∀ w, y 0 w = 0) (hxy : tensorExp x = tensorExp y) : x = y := by
  have hle n (hn : n ≤ N) j (hj : j.1 ≤ n) : x j = y j := by
    induction n generalizing j with
    | zero => funext w; obtain rfl : j = 0 := Fin.ext (Nat.le_zero.mp hj); rw [hx, hy]
    | succ n ih =>
      by_cases hjn : j.1 ≤ n
      · exact ih (by omega) j hjn
      · obtain rfl : j = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := Fin.ext (show j.1 = n + 1 by omega)
        have hpow := tensorPow_eq_of_lt_eq hx hy hn fun t ht ↦
          ih (by omega) t (Nat.lt_succ_iff.mp ht)
        funext w; have hw := congrFun (congrArg (fun z : TruncatedTensor d N ↦
          z ⟨n + 1, Nat.lt_succ_of_le hn⟩) hxy) w
        rw [tensorExp_def, tensorExp_def, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
          Finset.sum_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < N + 1)),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < N + 1))] at hw
        simp only [Pi.smul_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
          tensorPow_one] at hw
        have htail : (∑ m ∈ (Finset.range (N + 1)).erase 1, (m.factorial : ℝ)⁻¹ •
              tensorPow x m ⟨n + 1, Nat.lt_succ_of_le hn⟩ w) = ∑ m ∈ (Finset.range (N + 1)).erase 1,
              (m.factorial : ℝ)⁻¹ • tensorPow y m ⟨n + 1, Nat.lt_succ_of_le hn⟩ w := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm1 : m ≠ 1 := (mem_erase.mp hm).1
          by_cases hm0 : m = 0
          · subst hm0; simp [tensorPow_zero]
          · rw [hpow m ⟨n + 1, Nat.lt_succ_of_le hn⟩ (fun h ↦ absurd h hm1) (by dsimp; omega)]
        rw [htail] at hw; linarith
  exact funext fun k ↦ hle N le_rfl k (Nat.lt_succ_iff.mp k.2)

private lemma evalTrunc_sum_range (u : TruncatedTensor d N) (c : ℕ → ℝ) :
    evalTrunc u (∑ m ∈ Finset.range (N + 1), c m • Polynomial.X ^ m) =
      ∑ m ∈ Finset.range (N + 1), c m • tensorPow u m := by
  rw [evalTrunc]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [finsetSum_coeff, Finset.sum_eq_single m] <;> simp_all [coeff_X_pow, eq_comm]

private lemma evalTrunc_logPoly (u : TruncatedTensor d N) :
    evalTrunc u (logPoly N) = tensorLog (tensorOne d N + u) := by
  rw [logPoly, evalTrunc_sum_range, tensorLog_def, add_sub_cancel_left, Finset.sum_range_succ']
  simp only [↓reduceIte, zero_smul, add_zero]
  rw [show Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩,
    Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **Exponential–logarithm right inverse**: $\exp_N(\log_N(g)) = g$ whenever $g^{(0)} \equiv 1$. -/
theorem tensorExp_tensorLog {g : TruncatedTensor d N} (hg : ∀ w, g 0 w = 1) :
    tensorExp (tensorLog g) = g := by
  let u := g - tensorOne d N
  have hu : ∀ w, u 0 w = 0 := fun w ↦ by dsimp only [u]; rw [Pi.sub_apply, Pi.sub_apply, hg w]; simp
  rw [← show tensorOne d N + u = g by simp [u], ← evalTrunc_logPoly u,
    ← show evalTrunc (evalTrunc u (logPoly N)) (expPoly N) = tensorExp _ from
      (evalTrunc_sum_range _ _).trans (tensorExp_def _).symm,
    ← evalTrunc_comp hu _ _ (logPoly_coeff_zero N), evalTrunc, Finset.sum_congr rfl (fun k hk ↦ by
      rw [expPoly_comp_logPoly_coeff (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])]
  change evalTrunc u (1 + Polynomial.X) = tensorOne d N + u; rw [evalTrunc_add, evalTrunc_one,
    evalTrunc_X hu]

/-- **Logarithm–exponential left inverse**: $\log_N(\exp_N(x)) = x$ whenever $x^{(0)} \equiv 0$. -/
theorem tensorLog_tensorExp {x : TruncatedTensor d N} (hx : ∀ w, x 0 w = 0) :
    tensorLog (tensorExp x) = x :=
  tensorExp_injOn (tensorLog_zero_level (tensorExp_zero_level hx)) hx
    (tensorExp_tensorLog (tensorExp_zero_level hx))

/-- Right-normed iterated Lie bracket on nonempty words over $\mathrm{Fin}\,d$. -/
def iterBracket (d N : ℕ) : Fin d × List (Fin d) → TruncatedTensor d N
  | (a, []) => tensorLevelOne (Pi.single a 1)
  | (a, b :: tl) => tensorBracket (tensorLevelOne (Pi.single a 1)) (iterBracket d N (b, tl))
termination_by p => p.2.length

@[simp] theorem iterBracket_nil (d N : ℕ) (a : Fin d) :
    iterBracket d N (a, []) = tensorLevelOne (Pi.single a 1) := by rw [iterBracket]

@[simp] theorem iterBracket_cons (d N : ℕ) (a b : Fin d) (tl : List (Fin d)) :
    iterBracket d N (a, b :: tl) = tensorBracket (tensorLevelOne (Pi.single a 1))
      (iterBracket d N (b, tl)) := by rw [iterBracket]

/-- The **free step-$N$ nilpotent Lie algebra** $\mathfrak{g}^N(\mathbb{R}^d)$, the smallest
$\mathbb{R}$-submodule of $T^{(N)}(\mathbb{R}^d)$ containing $\iota_1(\mathbb{R}^d)$ and closed
under `tensorBracket`. -/
def freeNilpotentLie (d N : ℕ) : Submodule ℝ (TruncatedTensor d N) :=
  ⨅ (S : Submodule ℝ (TruncatedTensor d N)) (_ : ∀ v, tensorLevelOne v ∈ S)
    (_ : ∀ x ∈ S, ∀ y ∈ S, tensorBracket x y ∈ S), S

theorem tensorLevelOne_mem_freeNilpotentLie (v : Fin d → ℝ) :
    tensorLevelOne (N := N) v ∈ freeNilpotentLie d N := by
  simp only [freeNilpotentLie, Submodule.mem_iInf]; exact fun S hv _ ↦ hv v

theorem tensorBracket_mem_freeNilpotentLie {x y : TruncatedTensor d N}
    (hx : x ∈ freeNilpotentLie d N) (hy : y ∈ freeNilpotentLie d N) :
    tensorBracket x y ∈ freeNilpotentLie d N := by
  simp only [freeNilpotentLie, Submodule.mem_iInf] at hx hy ⊢
  exact fun S hv hbr ↦ hbr x (hx S hv hbr) y (hy S hv hbr)

theorem mem_freeNilpotentLie_zero_level {x : TruncatedTensor d N}
    (hx : x ∈ freeNilpotentLie d N) (w : Fin (0 : Fin (N + 1)).1 → Fin d) : x 0 w = 0 := by
  let K : Submodule ℝ (TruncatedTensor d N) := LinearMap.ker (⟨⟨fun u ↦ u 0, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ : TruncatedTensor d N →ₗ[ℝ] (Fin (0 : Fin (N + 1)).1 → Fin d) → ℝ)
  exact congrFun ((iInf₂_le K (fun v ↦ _root_.funext (tensorLevelOne_zero_level v)) |>.trans
    (iInf_le _ fun u _ v _ ↦ _root_.funext (tensorBracket_zero_level u v)) :
    freeNilpotentLie d N ≤ K) hx) w

theorem tensorDilation_mem_freeNilpotentLie (lam : ℝ) {x : TruncatedTensor d N}
    (hx : x ∈ freeNilpotentLie d N) : tensorDilation lam x ∈ freeNilpotentLie d N := by
  let f : TruncatedTensor d N →ₗ[ℝ] TruncatedTensor d N :=
    ⟨⟨tensorDilation lam, tensorDilation_add lam⟩, fun c u ↦ tensorDilation_smul lam c u⟩
  exact (iInf₂_le (((freeNilpotentLie d N).comap f) : Submodule ℝ (TruncatedTensor d N)) (fun v ↦ by
      change tensorDilation lam (tensorLevelOne v) ∈ freeNilpotentLie d N
      rw [tensorDilation_tensorLevelOne]; exact tensorLevelOne_mem_freeNilpotentLie _) |>.trans
    (iInf_le _ fun u hu v hv ↦ by
      change tensorDilation lam (tensorBracket u v) ∈ freeNilpotentLie d N
      rw [tensorDilation_tensorBracket]; exact tensorBracket_mem_freeNilpotentLie hu hv) :
    freeNilpotentLie d N ≤ (freeNilpotentLie d N).comap f) hx

theorem iterBracket_mem_freeNilpotentLie (p : Fin d × List (Fin d)) :
    iterBracket d N p ∈ freeNilpotentLie d N := by
  rcases p with ⟨a, tl⟩; induction tl generalizing a with
  | nil => rw [iterBracket_nil]; exact tensorLevelOne_mem_freeNilpotentLie _
  | cons b tl ih =>
    rw [iterBracket_cons]
    exact tensorBracket_mem_freeNilpotentLie (tensorLevelOne_mem_freeNilpotentLie _) (ih b)

private lemma tensorBracket_mem_span_of_mem_left (a : Fin d) {w : TruncatedTensor d N}
    (hw : w ∈ Submodule.span ℝ (Set.range (iterBracket d N))) :
    tensorBracket (tensorLevelOne (Pi.single a 1)) w ∈
      Submodule.span ℝ (Set.range (iterBracket d N)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx => obtain ⟨⟨b, tl⟩, rfl⟩ := hx
                exact Submodule.subset_span ⟨(a, b :: tl), iterBracket_cons d N a b tl⟩
  | zero => simp
  | add _ _ _ _ ix iy => rw [tensorBracket_add_right]; exact Submodule.add_mem _ ix iy
  | smul _ _ _ ix => rw [tensorBracket_smul_right]; exact Submodule.smul_mem _ _ ix

private lemma tensorBracket_iterBracket_mem_span : ∀ (tl : List (Fin d)) (a : Fin d)
    (q : Fin d × List (Fin d)), tensorBracket (iterBracket d N (a, tl)) (iterBracket d N q) ∈
      Submodule.span ℝ (Set.range (iterBracket d N))
  | [], a, (b, tl) => by
    rw [iterBracket_nil, ← iterBracket_cons]; exact Submodule.subset_span ⟨(a, b :: tl), rfl⟩
  | b :: tl, a, q => by
    let X := tensorLevelOne (N := N) (Pi.single a 1); let Y := iterBracket d N (b, tl)
    let Z := iterBracket d N q; rw [show tensorBracket (iterBracket d N (a, b :: tl)) Z =
      tensorBracket X (tensorBracket Y Z) - tensorBracket Y (tensorBracket X Z) by
        rw [iterBracket_cons, tensorBracket_swap (tensorBracket X Y) Z, show -tensorBracket Z
            (tensorBracket X Y) = tensorBracket X (tensorBracket Y Z) + tensorBracket Y
            (tensorBracket Z X) by rw [eq_neg_of_add_eq_zero_right (tensorBracket_jacobi X Y Z),
              neg_neg], tensorBracket_swap Z X, ← neg_one_smul ℝ (tensorBracket X Z),
          tensorBracket_smul_right, neg_one_smul, sub_eq_add_neg]]
    refine Submodule.sub_mem _ (tensorBracket_mem_span_of_mem_left a
      (tensorBracket_iterBracket_mem_span tl b q)) ?_
    rcases q with ⟨q₁, q₂⟩; rw [show tensorBracket X (iterBracket d N (q₁, q₂)) =
      iterBracket d N (a, q₁ :: q₂) from (iterBracket_cons d N a q₁ q₂).symm]
    exact tensorBracket_iterBracket_mem_span tl b (a, q₁ :: q₂)

/-- **Right-normed basis generation**: `freeNilpotentLie d N` equals the $\mathbb{R}$-linear span
of right-normed iterated brackets `iterBracket d N`. -/
theorem freeNilpotentLie_eq_span_iterBracket (d N : ℕ) :
    freeNilpotentLie d N = Submodule.span ℝ (Set.range (iterBracket d N)) := by
  let S₀ : Submodule ℝ (TruncatedTensor d N) := Submodule.span ℝ (Set.range (iterBracket d N))
  refine le_antisymm ?_
    (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ iterBracket_mem_freeNilpotentLie p)
  refine iInf₂_le S₀ (fun v ↦ ?_) |>.trans (iInf_le _ fun x hx y hy ↦ ?_)
  · have hsum s : tensorLevelOne (N := N) (∑ i ∈ s, v i • Pi.single i 1) =
        ∑ i ∈ s, v i • iterBracket d N (i, []) := by
      classical
      induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
        rw [sum_insert hi, tensorLevelOne_add, tensorLevelOne_smul, ih, sum_insert hi,
          iterBracket_nil]
    rw [show v = ∑ i : Fin d, v i • Pi.single i 1 from by funext j; simp [Pi.single_apply],
      hsum Finset.univ]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, []), rfl⟩)
  · induction hx using Submodule.span_induction generalizing y with
    | mem x hx => obtain ⟨⟨a, tl⟩, rfl⟩ := hx; induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨q, rfl⟩ := hy; exact tensorBracket_iterBracket_mem_span tl a q
      | zero => simp
      | add _ _ _ _ i₁ i₂ => rw [tensorBracket_add_right]; exact Submodule.add_mem _ i₁ i₂
      | smul _ _ _ iy => rw [tensorBracket_smul_right]; exact Submodule.smul_mem _ _ iy
    | zero => simp
    | add _ _ _ _ i₁ i₂ =>
      rw [tensorBracket_add_left]; exact Submodule.add_mem _ (i₁ y hy) (i₂ y hy)
    | smul _ _ _ ix => rw [tensorBracket_smul_left]; exact Submodule.smul_mem _ _ (ix y hy)

/-- Homogeneity of `iterBracket d N p`: all levels other than `1 + p.2.length` vanish. -/
theorem iterBracket_eq_zero_of_ne (p : Fin d × List (Fin d)) {k : Fin (N + 1)}
    (hk : k.1 ≠ 1 + p.2.length) : iterBracket d N p k = 0 := by
  have hz a b {u v : TruncatedTensor d N} {k : Fin (N + 1)} (w : Fin k.1 → Fin d)
      (hu : ∀ t : Fin (N + 1), t.1 ≠ a → u t = 0) (hv : ∀ t : Fin (N + 1), t.1 ≠ b → v t = 0)
      (_ : k.1 ≠ a + b) : ∑ j : Fin (k.1 + 1),
        u ⟨j.1, by omega⟩ (fun (i : Fin j.1) ↦ w ⟨i.1, by omega⟩) *
        v ⟨k.1 - j.1, by omega⟩ (fun (i : Fin (k.1 - j.1)) ↦ w ⟨j.1 + i.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j.1 = a
      · have hkj : k.1 - j.1 ≠ b := by omega
        rw [congrFun (hv ⟨k.1 - j.1, by omega⟩ hkj) _]; simp
      · rw [congrFun (hu ⟨j.1, by omega⟩ hj) _]; simp
  rcases p with ⟨a, tl⟩; induction tl generalizing a k with
  | nil => rw [iterBracket_nil]; funext w; simp [show k.1 ≠ 1 by simpa using hk]
  | cons b tl ih =>
    rw [iterBracket_cons]; funext w; rw [tensorBracket_apply, tensorMul_apply, tensorMul_apply]
    have h1 : ∀ t : Fin (N + 1), t.1 ≠ 1 → tensorLevelOne (N := N) (Pi.single a 1) t = 0 :=
      fun _ ht ↦ funext fun _ ↦ by simp [ht]
    rw [hz 1 (1 + tl.length) w h1 (fun _ ht ↦ ih b ht)
      (by simpa [List.length_cons, Nat.add_comm 1] using hk),
      hz (1 + tl.length) 1 w (fun _ ht ↦ ih b ht) h1 (by omega), sub_zero]; rfl
end ExpLogLie

/-! ### Polygonal signatures, free nilpotent group $G^N(\mathbb{R}^d)$, and CC metric -/
section PolygonalAndCarnotGroup
variable {d N : ℕ}
/-- Segment exponential $\exp_N(\iota_1(v)) \in T^{(N)}(\mathbb{R}^d)$ for $v \in \mathbb{R}^d$. -/
noncomputable def segExp (N : ℕ) (v : Fin d → ℝ) : TruncatedTensor d N :=
  tensorExp (tensorLevelOne v)

lemma segExp_def (N : ℕ) (v : Fin d → ℝ) : segExp N v = tensorExp (tensorLevelOne v) := rfl

private lemma tensorPow_tensorLevelOne (v : Fin d → ℝ) : ∀ (m k : ℕ) (hk : k < N + 1)
    (w : Fin k → Fin d), tensorPow (tensorLevelOne (N := N) v) m ⟨k, hk⟩ w =
      if k = m then ∏ i : Fin k, v (w i) else 0
  | 0, k, hk, w => by rw [tensorPow_zero, tensorOne_apply]; split_ifs with hk0
                      · subst hk0; exact (Fin.prod_univ_zero _).symm
                      · rfl
  | m + 1, k, hk, w => by
    rw [tensorPow_succ, tensorMul_apply]; by_cases hkm : k = m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim)]; subst hkm
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1 + 1))]
      · rw [tensorPow_tensorLevelOne v m m (by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        simp only [show m + 1 - m = 1 from by omega, tensorLevelOne_apply, ↓reduceDIte,
          Fin.prod_univ_castSucc]; rfl
      · intro j _ hj; rw [tensorPow_tensorLevelOne v m j.1 (by omega),
          ite_eq_right_iff.mpr (fun h ↦ (hj (Fin.ext h)).elim), zero_mul]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkm h).elim)]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp j.2; by_cases hjm : j.1 = m
      · simp [tensorLevelOne_apply, show k - j.1 ≠ 1 by omega]
      · rw [tensorPow_tensorLevelOne v m j.1 (by omega),
          ite_eq_right_iff.mpr (fun h ↦ (hjm h).elim), zero_mul]

/-- Closed-form coordinate formula
$\mathrm{segExp}_N(v)^{(k)}(w) = \frac{1}{k!} \prod_{i=0}^{k-1} v(w_i)$. -/
@[simp, grind =] theorem segExp_apply (N : ℕ) (v : Fin d → ℝ) (k : Fin (N + 1))
    (w : Fin k.1 → Fin d) : segExp N v k w = (k.1.factorial : ℝ)⁻¹ * ∏ i : Fin k.1, v (w i) := by
  rw [segExp_def, tensorExp_def, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k.1]
  · simp [tensorPow_tensorLevelOne v k.1 k.1 k.2 w]
  · intro m _ hm; simp [tensorPow_tensorLevelOne v m k.1 k.2 w, Ne.symm hm]
  · exact fun hk ↦ absurd (Finset.mem_range.mpr k.2) hk

@[simp] theorem segExp_zero : segExp (d := d) N 0 = tensorOne d N := by
  rw [segExp_def, tensorLevelOne_zero, tensorExp_zero]

theorem segExp_zero_level (v : Fin d → ℝ) (w : Fin (0 : Fin (N + 1)).1 → Fin d) :
    segExp N v 0 w = 1 := tensorExp_zero_level (tensorLevelOne_zero_level v) w

theorem segExp_neg (v : Fin d → ℝ) : segExp N (-v) = tensorInv (segExp N v) := by
  rw [segExp_def, segExp_def, tensorLevelOne_neg]; exact tensorExp_neg (tensorLevelOne_zero_level v)

theorem tensorDilation_segExp (lam : ℝ) (v : Fin d → ℝ) :
    tensorDilation lam (segExp N v) = segExp N (lam • v) := by
  rw [segExp_def, segExp_def, tensorDilation_tensorExp, tensorDilation_tensorLevelOne]

private lemma smoothSignatureLevel_linear (v : Fin d → ℝ) : ∀ (k : ℕ) (t : ℝ) (w : Fin k → Fin d),
    smoothSignatureLevel (fun r ↦ r • v) k 0 t w = (t ^ k / k.factorial) * ∏ i : Fin k, v (w i)
  | 0, _, _ => by simp
  | k + 1, t, w => by
    rw [smoothSignatureLevel_succ, show (∫ u in (0 : ℝ)..t, smoothSignatureLevel (fun r ↦ r • v)
            k 0 u (fun i ↦ w i.castSucc) * deriv (fun r ↦ r • v) u (w (Fin.last k))) =
          ∫ u in (0 : ℝ)..t, u ^ k * ((k.factorial : ℝ)⁻¹ * ∏ i : Fin (k + 1), v (w i)) from
          intervalIntegral.integral_congr fun u _ ↦ by
            have hd : deriv (fun r : ℝ ↦ r • v) u (w (Fin.last k)) = v (w (Fin.last k)) :=
              (hasDerivAt_coord_of_contDiff (contDiff_id.smul contDiff_const) _ u).unique
                (by simpa [Pi.smul_apply, smul_eq_mul] using (hasDerivAt_id u).mul_const _)
            rw [smoothSignatureLevel_linear v k u _, hd, Fin.prod_univ_castSucc]; ring,
      intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]

/-- Identification of `segExp N v` with the smooth signature of $t \mapsto t v$ on $[0, 1]$. -/
theorem segExp_eq_smoothSignature (N : ℕ) (v : Fin d → ℝ) :
    segExp N v = smoothSignature N (fun t ↦ t • v) 0 1 := by
  funext k w; rw [segExp_apply, smoothSignature_apply, smoothSignatureLevel_linear, one_pow,
    one_div]

/-- Levelwise supremum-norm bound
$\lVert \mathrm{segExp}_N(v)^{(k)} \rVert \le \frac{\lVert v \rVert^k}{k!}$. -/
theorem norm_segExp_le (v : Fin d → ℝ) (k : Fin (N + 1)) :
    ‖segExp N v k‖ ≤ ‖v‖ ^ k.1 / (k.1.factorial : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
  rw [segExp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Finset.abs_prod, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun i _ ↦ norm_le_pi_norm v (w i)) (by simp)) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Signature of a polygonal path given as a list of segment increments in $\mathbb{R}^d$. -/
noncomputable def polygonalSig (N : ℕ) : List (Fin d → ℝ) → TruncatedTensor d N
  | [] => tensorOne d N
  | v :: vs => tensorMul (segExp N v) (polygonalSig N vs)

@[simp] theorem polygonalSig_nil : polygonalSig (d := d) N [] = tensorOne d N := rfl

@[simp] theorem polygonalSig_cons (v : Fin d → ℝ) (vs : List (Fin d → ℝ)) :
    polygonalSig N (v :: vs) = tensorMul (segExp N v) (polygonalSig N vs) := rfl

theorem polygonalSig_singleton (v : Fin d → ℝ) : polygonalSig N [v] = segExp N v := by simp

theorem polygonalSig_append (xs ys : List (Fin d → ℝ)) :
    polygonalSig N (xs ++ ys) = tensorMul (polygonalSig N xs) (polygonalSig N ys) := by
  induction xs with | nil => simp | cons x xs ih => simp [ih, tensorMul_assoc]

@[simp] theorem polygonalSig_zero_level (segs : List (Fin d → ℝ))
    (w : Fin (0 : Fin (N + 1)).1 → Fin d) : polygonalSig N segs 0 w = 1 := by
  induction segs with | nil => exact tensorOne_zero d N w | cons v vs ih =>
    rw [polygonalSig_cons, tensorMul_zero_apply, segExp_zero_level, ih, one_mul]

theorem polygonalSig_reverse_neg (segs : List (Fin d → ℝ)) :
    polygonalSig N (segs.reverse.map (-·)) = tensorInv (polygonalSig N segs) := by
  induction segs with | nil => simp | cons v vs ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, polygonalSig_append,
      polygonalSig_singleton, ih, segExp_neg, polygonalSig_cons,
      tensorInv_tensorMul_eq (segExp_zero_level v) (polygonalSig_zero_level vs)]

theorem polygonalSig_smul (lam : ℝ) (segs : List (Fin d → ℝ)) :
    polygonalSig N (segs.map (lam • ·)) = tensorDilation lam (polygonalSig N segs) := by
  induction segs with | nil => simp | cons v vs ih =>
    rw [List.map_cons, polygonalSig_cons, polygonalSig_cons, ih, tensorDilation_tensorMul,
      tensorDilation_segExp]

/-- Supremum-norm length of a polygonal path given by segment increments. -/
def polygonalLength (segs : List (Fin d → ℝ)) : ℝ := (segs.map fun v ↦ ‖v‖).sum

lemma polygonalLength_def (segs : List (Fin d → ℝ)) :
    polygonalLength segs = (segs.map fun v ↦ ‖v‖).sum := rfl

@[simp] theorem polygonalLength_nil : polygonalLength ([] : List (Fin d → ℝ)) = 0 := rfl

@[simp] theorem polygonalLength_cons (v : Fin d → ℝ) (vs : List (Fin d → ℝ)) :
    polygonalLength (v :: vs) = ‖v‖ + polygonalLength vs := rfl

theorem polygonalLength_nonneg (segs : List (Fin d → ℝ)) : 0 ≤ polygonalLength segs := by
  induction segs with | nil => simp | cons v vs ih => exact add_nonneg (norm_nonneg v) ih

@[simp] theorem polygonalLength_append (xs ys : List (Fin d → ℝ)) :
    polygonalLength (xs ++ ys) = polygonalLength xs + polygonalLength ys := by
  simp [polygonalLength_def]

theorem polygonalLength_reverse_neg (segs : List (Fin d → ℝ)) :
    polygonalLength (segs.reverse.map (-·)) = polygonalLength segs := by
  induction segs with | nil => simp | cons v vs ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, polygonalLength_append,
      ih, polygonalLength_cons, polygonalLength_cons, polygonalLength_nil, add_zero, norm_neg,
      add_comm]

@[simp] theorem polygonalLength_smul (lam : ℝ) (segs : List (Fin d → ℝ)) :
    polygonalLength (segs.map (lam • ·)) = |lam| * polygonalLength segs := by
  induction segs with | nil => simp | cons v vs ih =>
    simp [ih, norm_smul, Real.norm_eq_abs, mul_add]

/-- **Factorial level bound** for polygonal signatures:
$\lVert \mathrm{polygonalSig}_N(\gamma)^{(k)} \rVert \le \frac{\ell(\gamma)^k}{k!}$. -/
theorem norm_polygonalSig_le (segs : List (Fin d → ℝ)) (k : Fin (N + 1)) :
    ‖polygonalSig N segs k‖ ≤ (polygonalLength segs) ^ k.1 / (k.1.factorial : ℝ) := by
  induction segs generalizing k with
  | nil =>
    rw [polygonalSig_nil, polygonalLength_nil]; by_cases hk : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk
      have h0 : ‖tensorOne d N 0‖ = 1 := le_antisymm
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
        (by simpa [tensorOne_zero] using
          norm_le_pi_norm (tensorOne d N 0) (fun i ↦ Fin.elim0 ⟨i.1, i.2⟩))
      rw [h0]; simp
    · rw [show tensorOne d N k = 0 from funext fun w ↦ tensorOne_of_ne_zero hk w, norm_zero]
      positivity
  | cons v vs ih =>
    let L := polygonalLength vs; rw [polygonalSig_cons, polygonalLength_cons]
    refine (norm_tensorMul_apply_le (segExp N v) (polygonalSig N vs) k).trans ?_
    calc ∑ j : Fin (k.1 + 1), ‖segExp N v ⟨j.1, by omega⟩‖ *
            ‖polygonalSig N vs ⟨k.1 - j.1, by omega⟩‖
        ≤ ∑ j ∈ Finset.range (k.1 + 1), (‖v‖ ^ j / j.factorial) *
            (L ^ (k.1 - j) / (k.1 - j).factorial) := by
          rw [← Fin.sum_univ_eq_sum_range _ (k.1 + 1)]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_segExp_le v ⟨j.1, by omega⟩)
            (ih ⟨k.1 - j.1, by omega⟩) (norm_nonneg _) (by positivity)
      _ = (∑ j ∈ Finset.range (k.1 + 1), ‖v‖ ^ j * L ^ (k.1 - j) * Nat.choose k.1 j) /
            k.1.factorial := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hinv := choose_mul_factorial_inv_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          simp only [div_eq_mul_inv]; rw [show ‖v‖ ^ j * (j.factorial : ℝ)⁻¹ * (L ^ (k.1 - j) *
            ((k.1 - j).factorial : ℝ)⁻¹) = ‖v‖ ^ j * L ^ (k.1 - j) * ((j.factorial : ℝ)⁻¹ *
              ((k.1 - j).factorial : ℝ)⁻¹) by ring, ← hinv]; ring
      _ = (‖v‖ + L) ^ k.1 / (k.1.factorial : ℝ) := by rw [← add_pow]

/-- The **free step-$N$ nilpotent Lie group** (Carnot group) $G^N(\mathbb{R}^d)$, realized as
polygonal signatures in $T^{(N)}(\mathbb{R}^d)$. -/
def FreeNilpotentGroup (d N : ℕ) : Type :=
  { g : TruncatedTensor d N // ∃ segs : List (Fin d → ℝ), polygonalSig N segs = g }

@[ext] theorem FreeNilpotentGroup.ext {g h : FreeNilpotentGroup d N} (hgh : g.1 = h.1) : g = h :=
  Subtype.ext hgh

@[simp] theorem FreeNilpotentGroup.zero_level (g : FreeNilpotentGroup d N)
    (w : Fin (0 : Fin (N + 1)).1 → Fin d) : g.1 0 w = 1 := by
  rcases g.2 with ⟨s, hs⟩; rw [← hs, polygonalSig_zero_level]

/-- Embed a polygonal path into `FreeNilpotentGroup d N`. -/
noncomputable def FreeNilpotentGroup.ofPolygonal (N : ℕ) (segs : List (Fin d → ℝ)) :
    FreeNilpotentGroup d N := ⟨polygonalSig N segs, segs, rfl⟩

@[simp] theorem FreeNilpotentGroup.coe_ofPolygonal (segs : List (Fin d → ℝ)) :
    (FreeNilpotentGroup.ofPolygonal N segs).1 = polygonalSig N segs := rfl

/-- Group structure on `FreeNilpotentGroup d N`. -/
noncomputable instance instGroupFreeNilpotentGroup (d N : ℕ) : Group (FreeNilpotentGroup d N) where
  one := ⟨tensorOne d N, [], rfl⟩
  mul g h := ⟨tensorMul g.1 h.1, let ⟨s₁, hs₁⟩ := g.2; let ⟨s₂, hs₂⟩ := h.2
    ⟨s₁ ++ s₂, by rw [polygonalSig_append, hs₁, hs₂]⟩⟩
  inv g := ⟨tensorInv g.1, let ⟨s, hs⟩ := g.2
    ⟨s.reverse.map (-·), by rw [polygonalSig_reverse_neg, hs]⟩⟩
  mul_assoc a b c := FreeNilpotentGroup.ext (tensorMul_assoc a.1 b.1 c.1)
  one_mul a := FreeNilpotentGroup.ext (tensorOne_mul a.1)
  mul_one a := FreeNilpotentGroup.ext (mul_tensorOne a.1)
  inv_mul_cancel a := FreeNilpotentGroup.ext (tensorInv_tensorMul (FreeNilpotentGroup.zero_level a))

@[simp] theorem FreeNilpotentGroup.coe_one : (1 : FreeNilpotentGroup d N).1 = tensorOne d N := rfl

@[simp] theorem FreeNilpotentGroup.coe_mul (g h : FreeNilpotentGroup d N) :
    (g * h).1 = tensorMul g.1 h.1 := rfl

@[simp] theorem FreeNilpotentGroup.coe_inv (g : FreeNilpotentGroup d N) :
    (g⁻¹).1 = tensorInv g.1 := rfl

/-- Inhomogeneous Carnot dilation $\delta_\lambda : G^N(\mathbb{R}^d) \to G^N(\mathbb{R}^d)$. -/
noncomputable def FreeNilpotentGroup.dilation (lam : ℝ) (g : FreeNilpotentGroup d N) :
    FreeNilpotentGroup d N := ⟨tensorDilation lam g.1, let ⟨s, hs⟩ := g.2
  ⟨s.map (lam • ·), by rw [polygonalSig_smul, hs]⟩⟩

@[simp] theorem FreeNilpotentGroup.coe_dilation (lam : ℝ) (g : FreeNilpotentGroup d N) :
    (FreeNilpotentGroup.dilation lam g).1 = tensorDilation lam g.1 := rfl

@[simp] theorem FreeNilpotentGroup.dilation_one (lam : ℝ) :
    FreeNilpotentGroup.dilation lam (1 : FreeNilpotentGroup d N) = 1 :=
  FreeNilpotentGroup.ext (by simp)

@[simp] theorem FreeNilpotentGroup.one_dilation (g : FreeNilpotentGroup d N) :
    FreeNilpotentGroup.dilation 1 g = g := FreeNilpotentGroup.ext (by simp)

@[simp] theorem FreeNilpotentGroup.zero_dilation (g : FreeNilpotentGroup d N) :
    FreeNilpotentGroup.dilation 0 g = 1 :=
  FreeNilpotentGroup.ext (tensorDilation_zero_of_unital (FreeNilpotentGroup.zero_level g))

theorem FreeNilpotentGroup.dilation_dilation (lam mu : ℝ) (g : FreeNilpotentGroup d N) :
    FreeNilpotentGroup.dilation (lam * mu) g = FreeNilpotentGroup.dilation lam
      (FreeNilpotentGroup.dilation mu g) := FreeNilpotentGroup.ext (tensorDilation_mul lam mu g.1)

theorem FreeNilpotentGroup.dilation_mul (lam : ℝ) (g h : FreeNilpotentGroup d N) :
    FreeNilpotentGroup.dilation lam (g * h) =
      FreeNilpotentGroup.dilation lam g * FreeNilpotentGroup.dilation lam h :=
  FreeNilpotentGroup.ext (tensorDilation_tensorMul lam g.1 h.1)

theorem FreeNilpotentGroup.dilation_inv (lam : ℝ) (g : FreeNilpotentGroup d N) :
    FreeNilpotentGroup.dilation lam (g⁻¹) = (FreeNilpotentGroup.dilation lam g)⁻¹ :=
  FreeNilpotentGroup.ext (tensorDilation_tensorInv lam (FreeNilpotentGroup.zero_level g))

/-- Carnot–Carathéodory homogeneous norm $\lVert g \rVert_{\mathrm{CC}}$ on $G^N(\mathbb{R}^d)$. -/
noncomputable def ccNorm (g : FreeNilpotentGroup d N) : ℝ :=
  sInf { L : ℝ | ∃ segs : List (Fin d → ℝ), polygonalSig N segs = g.1 ∧ L = polygonalLength segs }

private lemma ccNormSet_ne (g : FreeNilpotentGroup d N) : { L : ℝ |
    ∃ segs : List (Fin d → ℝ), polygonalSig N segs = g.1 ∧ L = polygonalLength segs }.Nonempty :=
  let ⟨s, hs⟩ := g.2; ⟨polygonalLength s, s, hs, rfl⟩

private lemma ccNormSet_bb (g : FreeNilpotentGroup d N) : BddBelow { L : ℝ |
    ∃ segs : List (Fin d → ℝ), polygonalSig N segs = g.1 ∧ L = polygonalLength segs } :=
  ⟨0, fun _ ⟨s, _, hL⟩ ↦ hL ▸ polygonalLength_nonneg s⟩

theorem ccNorm_nonneg (g : FreeNilpotentGroup d N) : 0 ≤ ccNorm g :=
  le_csInf (ccNormSet_ne g) fun _ ⟨s, _, hL⟩ ↦ hL ▸ polygonalLength_nonneg s

@[simp] theorem ccNorm_one : ccNorm (1 : FreeNilpotentGroup d N) = 0 :=
  le_antisymm (csInf_le (ccNormSet_bb _) ⟨[], rfl, rfl⟩) (ccNorm_nonneg _)

theorem ccNorm_ofPolygonal_le (segs : List (Fin d → ℝ)) :
    ccNorm (FreeNilpotentGroup.ofPolygonal N segs) ≤ polygonalLength segs :=
  csInf_le (ccNormSet_bb _) ⟨segs, rfl, rfl⟩

@[simp] theorem ccNorm_inv (g : FreeNilpotentGroup d N) : ccNorm (g⁻¹) = ccNorm g := by
  have hle (x : FreeNilpotentGroup d N) : ccNorm (x⁻¹) ≤ ccNorm x := le_csInf (ccNormSet_ne x)
    fun _ ⟨s, hs, hL⟩ ↦ csInf_le (ccNormSet_bb _) ⟨s.reverse.map (-·),
      by rw [polygonalSig_reverse_neg, hs, FreeNilpotentGroup.coe_inv],
      by rw [polygonalLength_reverse_neg, hL]⟩
  exact le_antisymm (hle g) (by simpa only [inv_inv] using hle (g⁻¹))

/-- Subadditivity $\lVert g h \rVert_{\mathrm{CC}} \le \lVert g \rVert_{\mathrm{CC}} +
\lVert h \rVert_{\mathrm{CC}}$. -/
theorem ccNorm_mul_le (g h : FreeNilpotentGroup d N) : ccNorm (g * h) ≤ ccNorm g + ccNorm h := by
  have h2 : ccNorm (g * h) - ccNorm g ≤ ccNorm h := le_csInf (ccNormSet_ne h) fun _
      ⟨s₂, hs₂, hL₂⟩ ↦ sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (le_csInf (ccNormSet_ne g)
        fun _ ⟨s₁, hs₁, hL₁⟩ ↦ sub_le_iff_le_add'.mpr (csInf_le (ccNormSet_bb _) ⟨s₁ ++ s₂,
          by rw [polygonalSig_append, hs₁, hs₂, ← FreeNilpotentGroup.coe_mul],
          by rw [polygonalLength_append, hL₁, hL₂, add_comm]⟩)))
  linarith

@[simp] theorem ccNorm_dilation (lam : ℝ) (g : FreeNilpotentGroup d N) :
    ccNorm (FreeNilpotentGroup.dilation lam g) = |lam| * ccNorm g := by
  have hle c (x : FreeNilpotentGroup d N) : ccNorm (FreeNilpotentGroup.dilation c x) ≤
      |c| * ccNorm x := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hcp : 0 < |c| := abs_pos.mpr hc; rw [mul_comm |c|]
      exact (div_le_iff₀ hcp).mp (le_csInf (ccNormSet_ne x) fun _ ⟨s, hs, hL⟩ ↦
        (div_le_iff₀ hcp).mpr (by rw [mul_comm]; exact csInf_le (ccNormSet_bb _) ⟨s.map (c • ·),
          by rw [polygonalSig_smul, hs, ← FreeNilpotentGroup.coe_dilation],
          by rw [polygonalLength_smul, hL]⟩))
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hpos : 0 < |lam| := abs_pos.mpr hlam
    refine le_antisymm (hle lam g) ((mul_le_mul_of_nonneg_left (by
      simpa only [← FreeNilpotentGroup.dilation_dilation, inv_mul_cancel₀ hlam,
        FreeNilpotentGroup.one_dilation, abs_inv] using
        hle lam⁻¹ (FreeNilpotentGroup.dilation lam g)) hpos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]))

/-- **CC-norm factorial level bound**:
$(k! \cdot \lVert g^{(k)} \rVert)^{1/k} \le \lVert g \rVert_{\mathrm{CC}}$ for $1 \le k \le N$. -/
theorem rpow_factorial_mul_norm_le_ccNorm (g : FreeNilpotentGroup d N) {k : Fin (N + 1)}
    (hk : 1 ≤ k.1) : ((k.1.factorial : ℝ) * ‖g.1 k‖) ^ (1 / (k.1 : ℝ)) ≤ ccNorm g := by
  refine le_csInf (ccNormSet_ne g) fun L ⟨s, hs, hL⟩ ↦ ?_
  have hfp : (0 : ℝ) < k.1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k.1)
  have hb : (k.1.factorial : ℝ) * ‖g.1 k‖ ≤ L ^ k.1 := by
    have h1 := norm_polygonalSig_le s k; rw [hs, ← hL] at h1
    exact (mul_le_mul_of_nonneg_left h1 hfp.le).trans_eq (mul_div_cancel₀ _ hfp.ne')
  exact (Real.rpow_le_rpow (by positivity) hb (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hL ▸ polygonalLength_nonneg s),
      mul_one_div_cancel (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k.1).ne', Real.rpow_one])

@[simp] theorem ccNorm_eq_zero_iff (g : FreeNilpotentGroup d N) : ccNorm g = 0 ↔ g = 1 := by
  refine ⟨fun hg ↦ FreeNilpotentGroup.ext (funext fun k ↦ ?_), fun h ↦ h ▸ ccNorm_one⟩
  by_cases hk : 1 ≤ k.1
  · have hn : ‖g.1 k‖ = 0 := (mul_eq_zero.mp ((Real.rpow_eq_zero (by positivity) (by positivity)).mp
      (le_antisymm ((rpow_factorial_mul_norm_le_ccNorm g hk).trans_eq hg) (Real.rpow_nonneg
        (by positivity) _)))).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos k.1).ne')
    rw [norm_eq_zero.mp hn, FreeNilpotentGroup.coe_one]
    exact funext fun w ↦ (tensorOne_of_ne_zero (by omega) w).symm
  · obtain rfl : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact funext fun w ↦ by rw [FreeNilpotentGroup.zero_level, FreeNilpotentGroup.coe_one]; simp

/-- Left-invariant Carnot–Carathéodory distance $d_{\mathrm{CC}}(g, h) =
\lVert g^{-1} h \rVert_{\mathrm{CC}}$ on $G^N(\mathbb{R}^d)$. -/
noncomputable def ccDist (g h : FreeNilpotentGroup d N) : ℝ := ccNorm (g⁻¹ * h)

lemma ccDist_def (g h : FreeNilpotentGroup d N) : ccDist g h = ccNorm (g⁻¹ * h) := rfl

theorem ccDist_mul_left (a g h : FreeNilpotentGroup d N) : ccDist (a * g) (a * h) = ccDist g h := by
  simp only [ccDist_def, mul_inv_rev, mul_assoc, ← mul_assoc a⁻¹ a h, inv_mul_cancel, one_mul]

theorem ccDist_dilation (lam : ℝ) (g h : FreeNilpotentGroup d N) :
    ccDist (FreeNilpotentGroup.dilation lam g) (FreeNilpotentGroup.dilation lam h) =
      |lam| * ccDist g h := by rw [ccDist_def, ← FreeNilpotentGroup.dilation_inv,
  ← FreeNilpotentGroup.dilation_mul, ccNorm_dilation, ccDist_def]

/-- Metric space structure on `FreeNilpotentGroup d N` induced by `ccDist`. -/
noncomputable instance instMetricSpaceFreeNilpotentGroup (d N : ℕ) :
    MetricSpace (FreeNilpotentGroup d N) where
  dist := ccDist; dist_self g := by simp [ccDist_def]
  dist_comm g h := by rw [ccDist_def, ccDist_def, ← ccNorm_inv (g⁻¹ * h), mul_inv_rev, inv_inv]
  dist_triangle g h k := by rw [ccDist_def, ccDist_def, ccDist_def,
      show g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) by simp [mul_assoc]]; exact ccNorm_mul_le _ _
  eq_of_dist_eq_zero {g h} hgh := by
    rw [ccDist_def, ccNorm_eq_zero_iff, inv_mul_eq_one] at hgh; exact hgh

theorem dist_freeNilpotentGroup_eq (g h : FreeNilpotentGroup d N) : dist g h = ccDist g h := rfl

/-- Left multiplication by any element of `FreeNilpotentGroup d N` is an isometry. -/
theorem isometry_mul_left_freeNilpotentGroup (a : FreeNilpotentGroup d N) :
    Isometry (fun g : FreeNilpotentGroup d N ↦ a * g) :=
  Isometry.of_dist_eq fun g h ↦ by simp only [dist_freeNilpotentGroup_eq, ccDist_mul_left]

/-! ### Domain-authentic non-abelian and membership witnesses -/
/-- Non-abelianness of `freeNilpotentLie 2 2` and `FreeNilpotentGroup 2 2`. -/
theorem exists_freeNilpotentGroup_nonabelian :
    ∃ g h : FreeNilpotentGroup 2 2, g * h ≠ h * g ∧ iterBracket 2 2 (0, [1]) ≠ 0 := by
  refine ⟨@FreeNilpotentGroup.ofPolygonal 2 2 [Pi.single 0 (1 : ℝ)],
    @FreeNilpotentGroup.ofPolygonal 2 2 [Pi.single 1 (1 : ℝ)], fun hc ↦ ?_, fun hb ↦ ?_⟩
  · have h2 := congrFun (congrFun (congrArg (fun z : FreeNilpotentGroup 2 2 ↦ z.1) hc)
      ⟨2, by decide⟩) ![0, 1]
    rw [FreeNilpotentGroup.coe_mul, FreeNilpotentGroup.coe_mul, FreeNilpotentGroup.coe_ofPolygonal,
      FreeNilpotentGroup.coe_ofPolygonal, polygonalSig_singleton, polygonalSig_singleton,
      tensorMul_apply, tensorMul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h2
    simp [segExp_apply, Fin.prod_univ_two, Pi.single_apply] at h2
  · have h2 := congrFun (congrFun hb ⟨2, by decide⟩) ![0, 1]
    rw [iterBracket_cons, iterBracket_nil, tensorBracket_apply, tensorMul_apply, tensorMul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three] at h2; simp [tensorLevelOne_apply] at h2

/-- A unital tensor in $T^{(2)}(\mathbb{R}^2)$ not in `FreeNilpotentGroup 2 2`, and a
level-0-vanishing tensor not in `freeNilpotentLie 2 2`. -/
theorem exists_not_mem_freeNilpotentGroup_and_lie :
    ∃ (g x : TruncatedTensor 2 2), (∀ w, g 0 w = 1) ∧
      (∀ segs : List (Fin 2 → ℝ), polygonalSig 2 segs ≠ g) ∧
      (∀ w, x 0 w = 0) ∧ x ∉ freeNilpotentLie 2 2 := by
  let g : TruncatedTensor 2 2 := fun k _ ↦ if k.1 = 0 then 1 else if k.1 = 2 then 1 else 0
  let x : TruncatedTensor 2 2 := fun k _ ↦ if k.1 = 2 then 1 else 0
  have s3 : ∀ f : Fin ((2 : Fin 3).1 + 1) → ℝ, ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three
  have s2 : ∀ f : Fin ((1 : Fin 3).1 + 1) → ℝ, ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two
  refine ⟨g, x, fun _ ↦ rfl, fun segs hs ↦ ?_, fun _ ↦ rfl, fun hx ↦ ?_⟩
  · have hq (s : List (Fin 2 → ℝ)) : 2 * polygonalSig (d := 2) 2 s 2 (fun _ ↦ 0) =
        (polygonalSig (d := 2) 2 s 1 (fun _ ↦ 0)) ^ 2 := by
      induction s with | nil => simp [tensorOne_apply] | cons v vs ih =>
        rw [polygonalSig_cons, tensorMul_apply, tensorMul_apply, s3 _, s2 _]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, segExp_apply,
          Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Nat.factorial_zero,
          Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul]
        have h0v : polygonalSig (d := 2) 2 vs 0 (fun _ ↦ 0) = 1 := polygonalSig_zero_level vs _
        dsimp [Fin.cast] at h0v ih ⊢; rw [h0v] at *; linarith
    have := hq segs; rw [hs] at this; norm_num [g] at this
  · let S₀ : Submodule ℝ (TruncatedTensor 2 2) :=
      { carrier := { u | (∀ w, u 0 w = 0) ∧ u 2 (fun _ ↦ 0) = 0 }, zero_mem' := ⟨fun _ ↦ rfl, rfl⟩
        add_mem' := fun ⟨a0, a2⟩ ⟨b0, b2⟩ ↦ ⟨fun w ↦ by simp [a0 w, b0 w],
          by simp only [Pi.add_apply]; rw [a2, b2, add_zero]⟩
        smul_mem' := fun c _ ⟨a0, a2⟩ ↦ ⟨fun w ↦ by simp [a0 w],
          by simp only [Pi.smul_apply, smul_eq_mul]; rw [a2, mul_zero]⟩ }
    have hle : freeNilpotentLie 2 2 ≤ S₀ := iInf₂_le S₀ (fun v ↦ ⟨tensorLevelOne_zero_level v,
      by simp⟩) |>.trans (iInf_le _ fun u ⟨hu0, _⟩ v ⟨hv0, _⟩ ↦ ⟨tensorBracket_zero_level u v, by
      rw [tensorBracket_apply, tensorMul_apply, tensorMul_apply, s3 _, s3 _]
      have h0u : u 0 (fun _ ↦ 0) = 0 := hu0 _; have h0v : v 0 (fun _ ↦ 0) = 0 := hv0 _
      dsimp at h0u h0v ⊢; rw [h0u, h0v]; ring⟩)
    have hx2 := (hle hx).2; norm_num [x] at hx2

end PolygonalAndCarnotGroup

end ProbabilityTheory
