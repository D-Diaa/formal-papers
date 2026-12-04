module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.Infinite

/-!
# Linear Independence of Real Exponential Polynomials

An exponential polynomial on $\mathbb{R}$ is a finite sum
$$
f(t) = \sum_{r \in S} P_r(t)\, e^{r t}
$$
with distinct real exponents $r \in S \subset \mathbb{R}$ and real polynomial coefficients
$P_r \in \mathbb{R}[X]$. This module proves that if $f$ vanishes identically on any nonempty
open interval $(a, b) \subset \mathbb{R}$ (in particular on all of $\mathbb{R}$), then every
coefficient polynomial $P_r$ is identically zero.

The proof uses the shifted-derivative operator $D_c(Q) = Q' + c Q$ satisfying
$\frac{d}{dt}(Q(t) e^{c t}) = (D_c Q)(t) e^{c t}$: multiplying by $e^{-r_0 t}$ and iterating
differentiation $\deg(P_{r_0}) + 1$ times annihilates the $r_0$-term while preserving the degree
and leading non-vanishing of every term with $r \neq r_0$.

## Main declarations

- `Polynomial.expShiftDeriv`, `Polynomial.expShiftDeriv_def`, `Polynomial.expShiftDeriv_apply`:
  the shifted derivative operator $Q \mapsto Q' + C(c) Q$ on `Polynomial ℝ`.
- `Polynomial.expPoly_eq_zero_of_eqOn_Ioo`, `Polynomial.expPoly_eq_zero_iff`:
  linear independence of real exponential polynomials on any nonempty open interval $(a, b)$ and
  on all of $\mathbb{R}$.
- `Polynomial.eval_eq_zero_of_eqOn_Ioo`, `Polynomial.sum_pow_mul_eq_zero_of_eqOn_Ioo`,
  `Polynomial.sum_pow_mul_eq_zero_iff`: coefficient extraction for real polynomials in
  monomial-sum form.
- `Polynomial.exp_sum_grouped_eq_zero_of_eqOn_Ioo`, `Polynomial.exp_sum_grouped_eq_zero_iff`:
  vanishing of arbitrary finite exponential sums $\sum_{i \in s} c_i e^{r_i t}$ grouped by
  exponent value.
- `Polynomial.exp_mul_add_poly_eq_zero_iff`, `Polynomial.exp_two_add_const_eq_zero_iff`,
  `Polynomial.exp_add_sum_pow_eq_zero_iff`, `Polynomial.exp_two_add_sum_pow_eq_zero_iff`:
  explicit low-arity coefficient-extraction corollaries.
-/

public section

namespace Polynomial

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Shifted Derivative Operator on Real Polynomials -/

section ShiftedDerivative

/-- Shifted derivative operator `Q ↦ Q' + C c * Q` on `Polynomial ℝ`, corresponding to
`d/dt (Q(t) * exp(c * t)) = (expShiftDeriv c Q)(t) * exp(c * t)`. -/
noncomputable def expShiftDeriv (c : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  Q.derivative + C c * Q

/-- Definitional unfolding of `expShiftDeriv`. -/
theorem expShiftDeriv_def (c : ℝ) (Q : Polynomial ℝ) :
    expShiftDeriv c Q = Q.derivative + C c * Q := by rfl

/-- Evaluation formula for `expShiftDeriv`. -/
@[simp, grind =]
theorem expShiftDeriv_apply (c : ℝ) (Q : Polynomial ℝ) (t : ℝ) :
    (expShiftDeriv c Q).eval t = Q.derivative.eval t + c * Q.eval t := by
  simp [expShiftDeriv]

/-- At shift `c = 0`, `expShiftDeriv 0` is the ordinary polynomial derivative. -/
@[simp]
theorem expShiftDeriv_zero (Q : Polynomial ℝ) :
    expShiftDeriv 0 Q = Q.derivative := by
  simp [expShiftDeriv]

/-- For `c ≠ 0` and `Q ≠ 0`, `expShiftDeriv c Q` has the same `natDegree` as `Q` and is
nonzero. -/
theorem natDegree_expShiftDeriv {c : ℝ} (hc : c ≠ 0) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    (expShiftDeriv c Q).natDegree = Q.natDegree := by
  have hlead : (expShiftDeriv c Q).coeff Q.natDegree = c * Q.leadingCoeff := by
    rw [expShiftDeriv_def, coeff_add, coeff_C_mul, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self Q.natDegree), zero_mul, zero_add]
    rfl
  have hne : (expShiftDeriv c Q).coeff Q.natDegree ≠ 0 := by
    rw [hlead]
    exact mul_ne_zero hc (leadingCoeff_ne_zero.mpr hQ)
  have hle : (expShiftDeriv c Q).natDegree ≤ Q.natDegree := by
    rw [expShiftDeriv_def]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_derivative_le Q) (Nat.sub_le _ _)
    · exact natDegree_C_mul_le c Q
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- For `c ≠ 0` and `Q ≠ 0`, `expShiftDeriv c Q ≠ 0`. -/
theorem expShiftDeriv_ne_zero {c : ℝ} (hc : c ≠ 0) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    expShiftDeriv c Q ≠ 0 := by
  intro h0
  have hlead : (expShiftDeriv c Q).coeff Q.natDegree = c * Q.leadingCoeff := by
    rw [expShiftDeriv_def, coeff_add, coeff_C_mul, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self Q.natDegree), zero_mul, zero_add]
    rfl
  rw [h0, coeff_zero] at hlead
  exact mul_ne_zero hc (leadingCoeff_ne_zero.mpr hQ) hlead.symm

/-- Iterating `expShiftDeriv c` for `c ≠ 0` preserves non-vanishing of `Q ≠ 0`. -/
theorem iterate_expShiftDeriv_ne_zero {c : ℝ} (hc : c ≠ 0) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∀ k : ℕ, (expShiftDeriv c)^[k] Q ≠ 0
  | 0 => hQ
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact expShiftDeriv_ne_zero hc (iterate_expShiftDeriv_ne_zero hc hQ k)

/-- Iterating `expShiftDeriv 0` more than `Q.natDegree` times annihilates `Q`. -/
theorem iterate_expShiftDeriv_zero_eq_zero (Q : Polynomial ℝ) :
    (expShiftDeriv 0)^[Q.natDegree + 1] Q = 0 := by
  have hiter : ∀ k (P : Polynomial ℝ), (expShiftDeriv 0)^[k] P = derivative^[k] P := by
    intro k
    induction k with
    | zero => intro P; rfl
    | succ k ih =>
        intro P
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, expShiftDeriv_zero]
  rw [hiter]
  exact iterate_derivative_eq_zero (Nat.lt_succ_self Q.natDegree)

private theorem hasDerivAt_eval_mul_exp (c : ℝ) (Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Q.eval x * Real.exp (c * x))
      ((expShiftDeriv c Q).eval t * Real.exp (c * t)) t := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (Real.exp (c * t) * c) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul c).exp
  refine ((Q.hasDerivAt t).mul hexp).congr_deriv ?_
  rw [expShiftDeriv_apply]
  ring

private theorem eq_zero_of_hasDerivAt_eqOn_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (h0 : ∀ t ∈ Ioo a b, f t = 0) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ∀ t ∈ Ioo a b, f' t = 0 := by
  intro t ht
  have hev : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, h0⟩
  have hderiv : deriv f t = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [← (hd t ht).deriv, hderiv]

private theorem iterate_expShiftDeriv_sum_eqOn_Ioo {s : Finset ℝ} {P : ℝ → Polynomial ℝ}
    {a b : ℝ} (k : ℕ)
    (h : ∀ t ∈ Ioo a b, ∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0) :
    ∀ t ∈ Ioo a b,
      ∑ r ∈ s, ((expShiftDeriv r)^[k] (P r)).eval t * Real.exp (r * t) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
      have hd : ∀ t ∈ Ioo a b,
          HasDerivAt
            (fun x ↦ ∑ r ∈ s, ((expShiftDeriv r)^[k] (P r)).eval x * Real.exp (r * x))
            (∑ r ∈ s, ((expShiftDeriv r)^[k + 1] (P r)).eval t * Real.exp (r * t)) t := by
        intro t _
        have hsum := HasDerivAt.fun_sum (u := s) fun r _ ↦
          hasDerivAt_eval_mul_exp r ((expShiftDeriv r)^[k] (P r)) t
        refine hsum.congr_deriv ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Function.iterate_succ_apply']
      exact eq_zero_of_hasDerivAt_eqOn_Ioo ih hd

end ShiftedDerivative

/-! ### 2. Linear Independence of Real Exponential Polynomials -/

section MainTheorems

/-- A real polynomial vanishing on a nonempty open interval `(a, b)` is identically zero. -/
theorem eval_eq_zero_of_eqOn_Ioo {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, P.eval t = 0) : P = 0 := by
  by_contra hP
  have hsub : Ioo a b ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact h t ht
  exact Set.not_infinite.mpr ((P.roots.toFinset.finite_toSet).subset hsub)
    (Set.Ioo_infinite hab)

/-- **Linear independence of real exponential polynomials on an open interval**: if
`∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0` for all `t ∈ Ioo a b` with `a < b`, then every
coefficient polynomial `P r` (`r ∈ s`) is zero. -/
theorem expPoly_eq_zero_of_eqOn_Ioo {s : Finset ℝ} {P : ℝ → Polynomial ℝ}
    {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0) :
    ∀ r ∈ s, P r = 0 := by
  classical
  induction s using Finset.induction generalizing P with
  | empty => intro r hr; exact absurd hr (Finset.notMem_empty r)
  | @insert r₀ s hr₀ ih =>
      have hshift : ∀ t ∈ Ioo a b,
          ∑ u ∈ (insert r₀ s).image (· - r₀),
            (P (u + r₀)).eval t * Real.exp (u * t) = 0 := by
        intro t ht
        rw [Finset.sum_image (fun x _ y _ hxy ↦ sub_left_injective hxy)]
        have hmul : Real.exp (-(r₀ * t)) *
            ∑ r ∈ insert r₀ s, (P r).eval t * Real.exp (r * t) = 0 := by
          rw [h t ht, mul_zero]
        rw [Finset.mul_sum] at hmul
        refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hmul
        rw [sub_add_cancel, ← mul_left_comm, ← Real.exp_add]
        congr 2; ring
      set k := (P r₀).natDegree + 1
      have hdiff := iterate_expShiftDeriv_sum_eqOn_Ioo k hshift
      have h0mem : (0 : ℝ) ∈ (insert r₀ s).image (· - r₀) :=
        Finset.mem_image.mpr ⟨r₀, Finset.mem_insert_self r₀ s, sub_self r₀⟩
      have hs_eq : ∀ t ∈ Ioo a b,
          ∑ r ∈ s, ((expShiftDeriv (r - r₀))^[k] (P r)).eval t * Real.exp (r * t) = 0 := by
        intro t ht
        have hdt := hdiff t ht
        rw [Finset.sum_image (fun x _ y _ hxy ↦ sub_left_injective hxy),
          Finset.sum_insert hr₀] at hdt
        dsimp only at hdt
        rw [sub_self, zero_add, iterate_expShiftDeriv_zero_eq_zero (P r₀),
          eval_zero, zero_mul, zero_add] at hdt
        have hmul : Real.exp (r₀ * t) *
            ∑ r ∈ s, ((expShiftDeriv (r - r₀))^[k] (P (r - r₀ + r₀))).eval t *
              Real.exp ((r - r₀) * t) = 0 := by
          rw [hdt, mul_zero]
        rw [Finset.mul_sum] at hmul
        refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hmul
        rw [sub_add_cancel, ← mul_left_comm, ← Real.exp_add]
        congr 2; ring
      have hPs : ∀ r ∈ s, P r = 0 := by
        intro r hr
        have hiter0 : (expShiftDeriv (r - r₀))^[k] (P r) = 0 :=
          ih (P := fun x ↦ (expShiftDeriv (x - r₀))^[k] (P x)) hs_eq r hr
        by_contra hPr
        have hne : r - r₀ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hr₀ (heq ▸ hr))
        exact iterate_expShiftDeriv_ne_zero hne hPr k hiter0
      have hPr0 : P r₀ = 0 := by
        refine eval_eq_zero_of_eqOn_Ioo hab fun t ht ↦ ?_
        have h0 := h t ht
        rw [Finset.sum_insert hr₀] at h0
        have hsum0 : ∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by rw [hPs r hr, eval_zero, zero_mul]
        rw [hsum0, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right (Real.exp_ne_zero _)
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact hPr0
      · exact hPs r hrs

/-- **Global linear independence of real exponential polynomials**:
`∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0` for all `t : ℝ` iff every `P r = 0`. -/
theorem expPoly_eq_zero_iff {s : Finset ℝ} {P : ℝ → Polynomial ℝ} :
    (∀ t : ℝ, ∑ r ∈ s, (P r).eval t * Real.exp (r * t) = 0) ↔ ∀ r ∈ s, P r = 0 := by
  refine ⟨fun h ↦ expPoly_eq_zero_of_eqOn_Ioo (a := 0) (b := 1) zero_lt_one (fun t _ ↦ h t),
    fun h t ↦ Finset.sum_eq_zero fun r hr ↦ by rw [h r hr, eval_zero, zero_mul]⟩

end MainTheorems

/-! ### 3. Monomial-Sum and Low-Arity Extraction Corollaries -/

section Corollaries

private noncomputable def monomialSumPoly (n : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k

private theorem eval_monomialSumPoly (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (monomialSumPoly n c).eval t = ∑ k ∈ Finset.range (n + 1), c k * t ^ k := by
  change (evalRingHom t) (monomialSumPoly n c) = _
  rw [monomialSumPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [coe_evalRingHom]

private theorem coeff_monomialSumPoly (n : ℕ) (c : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    (monomialSumPoly n c).coeff k = c k := by
  change (lcoeff ℝ k) (monomialSumPoly n c) = c k
  rw [monomialSumPoly, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k c]
  simp [Nat.lt_succ_of_le hk]

/-- Coefficient extraction for a real monomial sum vanishing on a nonempty open interval
`(a, b)`. -/
theorem sum_pow_mul_eq_zero_of_eqOn_Ioo {n : ℕ} {c : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∑ k ∈ Finset.range (n + 1), c k * t ^ k = 0) :
    ∀ k ≤ n, c k = 0 := by
  have hP : monomialSumPoly n c = 0 :=
    eval_eq_zero_of_eqOn_Ioo hab fun t ht ↦ by rw [eval_monomialSumPoly]; exact h t ht
  intro k hk
  rw [← coeff_monomialSumPoly n c hk, hP, coeff_zero]

/-- Global coefficient extraction for a real monomial sum. -/
theorem sum_pow_mul_eq_zero_iff {n : ℕ} {c : ℕ → ℝ} :
    (∀ t : ℝ, ∑ k ∈ Finset.range (n + 1), c k * t ^ k = 0) ↔ ∀ k ≤ n, c k = 0 := by
  refine ⟨fun h ↦ sum_pow_mul_eq_zero_of_eqOn_Ioo (a := 0) (b := 1) zero_lt_one (fun t _ ↦ h t),
    fun h t ↦ Finset.sum_eq_zero fun k hk ↦ by
      rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_mul]⟩

/-- Grouped exponential-sum vanishing on a nonempty open interval `(a, b)`: for an arbitrary
index type `ι`, `∑ i ∈ s, c i * Real.exp (r i * t) = 0` on `(a, b)` implies the sum of
coefficients `c i` over each exponent fiber `{i ∈ s | r i = μ}` vanishes. -/
theorem exp_sum_grouped_eq_zero_of_eqOn_Ioo {ι : Type*} {s : Finset ι} {c r : ι → ℝ}
    {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∑ i ∈ s, c i * Real.exp (r i * t) = 0) :
    ∀ μ : ℝ, ∑ i ∈ s with r i = μ, c i = 0 := by
  classical
  let P : ℝ → Polynomial ℝ := fun μ ↦ C (∑ i ∈ s with r i = μ, c i)
  have hfiber : ∀ t ∈ Ioo a b, ∑ μ ∈ s.image r, (P μ).eval t * Real.exp (μ * t) = 0 := by
    intro t ht
    rw [← h t ht]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := s.image r)
      (fun i hi ↦ Finset.mem_image_of_mem r hi)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [P, eval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hP0 := expPoly_eq_zero_of_eqOn_Ioo hab hfiber
  intro μ
  by_cases hμ : μ ∈ s.image r
  · exact C_eq_zero.mp (hP0 μ hμ)
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    exfalso
    exact hμ (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)

/-- Global grouped exponential-sum vanishing criterion. -/
theorem exp_sum_grouped_eq_zero_iff {ι : Type*} {s : Finset ι} {c r : ι → ℝ} :
    (∀ t : ℝ, ∑ i ∈ s, c i * Real.exp (r i * t) = 0) ↔
      ∀ μ : ℝ, ∑ i ∈ s with r i = μ, c i = 0 := by
  classical
  refine ⟨fun h ↦ exp_sum_grouped_eq_zero_of_eqOn_Ioo (a := 0) (b := 1) zero_lt_one
    (fun t _ ↦ h t), fun h t ↦ ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := s.image r)
    (fun i hi ↦ Finset.mem_image_of_mem r hi)]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hterm : ∑ x ∈ s with r x = μ, c x * Real.exp (r x * t) =
      (∑ x ∈ s with r x = μ, c x) * Real.exp (μ * t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hterm, h μ, zero_mul]

/-- For `r ≠ 0`, `P.eval t * Real.exp (r * t) + Q.eval t = 0` for all `t : ℝ` iff `P = 0` and
`Q = 0`. -/
theorem exp_mul_add_poly_eq_zero_iff {r : ℝ} (hr : r ≠ 0) {P Q : Polynomial ℝ} :
    (∀ t : ℝ, P.eval t * Real.exp (r * t) + Q.eval t = 0) ↔ P = 0 ∧ Q = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hP, hQ⟩ t ↦ by simp [hP, hQ]⟩
  let F : ℝ → Polynomial ℝ := fun u ↦ if u = r then P else Q
  have hsum : ∀ t : ℝ, ∑ u ∈ ({r, 0} : Finset ℝ), (F u).eval t * Real.exp (u * t) = 0 := by
    intro t
    rw [Finset.sum_pair hr]
    simpa [F, hr.symm] using h t
  have h0 := expPoly_eq_zero_iff.mp hsum
  refine ⟨?_, ?_⟩
  · simpa [F] using h0 r (Finset.mem_insert_self r {0})
  · simpa [F, hr.symm] using h0 0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 0))

/-- For nonzero distinct exponents `r ≠ s`, `a * exp (r * t) + b * exp (s * t) + c = 0` for all
`t : ℝ` iff `a = 0 ∧ b = 0 ∧ c = 0`. -/
theorem exp_two_add_const_eq_zero_iff {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s)
    {a b c : ℝ} :
    (∀ t : ℝ, a * Real.exp (r * t) + b * Real.exp (s * t) + c = 0) ↔
      a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ t ↦ by simp [ha, hb, hc]⟩
  let F : ℝ → Polynomial ℝ := fun u ↦ if u = r then C a else if u = s then C b else C c
  have hsum : ∀ t : ℝ, ∑ u ∈ ({r, s, 0} : Finset ℝ), (F u).eval t * Real.exp (u * t) = 0 := by
    intro t
    have hr_not : r ∉ ({s, 0} : Finset ℝ) := by simp [hrs, hr]
    rw [Finset.sum_insert hr_not, Finset.sum_pair hs]
    have hEq := h t
    simp only [F, ↓reduceIte, hrs.symm, hr.symm, hs.symm, eval_C, zero_mul, Real.exp_zero, mul_one]
    linarith
  have h0 := expPoly_eq_zero_iff.mp hsum
  have ha0 : C a = 0 := by simpa [F] using h0 r (by simp)
  have hb0 : C b = 0 := by simpa [F, hrs.symm] using h0 s (by simp)
  have hc0 : C c = 0 := by simpa [F, hr.symm, hs.symm] using h0 0 (by simp)
  exact ⟨C_eq_zero.mp ha0, C_eq_zero.mp hb0, C_eq_zero.mp hc0⟩

/-- For `r ≠ 0`, `a * exp (r * t) + ∑ k ≤ n, c k * t ^ k = 0` for all `t : ℝ` iff `a = 0` and
`∀ k ≤ n, c k = 0`. -/
theorem exp_add_sum_pow_eq_zero_iff {r : ℝ} (hr : r ≠ 0) {n : ℕ} {a : ℝ} {c : ℕ → ℝ} :
    (∀ t : ℝ, a * Real.exp (r * t) + ∑ k ∈ Finset.range (n + 1), c k * t ^ k = 0) ↔
      a = 0 ∧ ∀ k ≤ n, c k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hc⟩ t ↦ by
    rw [ha, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_mul]⟩
  have hpair : (C a : Polynomial ℝ) = 0 ∧ monomialSumPoly n c = 0 := by
    refine (exp_mul_add_poly_eq_zero_iff hr).mp fun t ↦ ?_
    rw [eval_C, eval_monomialSumPoly]
    exact h t
  refine ⟨C_eq_zero.mp hpair.1, fun k hk ↦ ?_⟩
  rw [← coeff_monomialSumPoly n c hk, hpair.2, coeff_zero]

/-- For nonzero distinct exponents `r ≠ s`,
`a * exp (r * t) + b * exp (s * t) + ∑ k ≤ n, c k * t ^ k = 0` for all `t : ℝ` iff `a = 0`,
`b = 0`, and `∀ k ≤ n, c k = 0`. -/
theorem exp_two_add_sum_pow_eq_zero_iff {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s)
    {n : ℕ} {a b : ℝ} {c : ℕ → ℝ} :
    (∀ t : ℝ, a * Real.exp (r * t) + b * Real.exp (s * t) +
        ∑ k ∈ Finset.range (n + 1), c k * t ^ k = 0) ↔
      a = 0 ∧ b = 0 ∧ ∀ k ≤ n, c k = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ t ↦ by
    rw [ha, hb]
    simp only [zero_mul, add_zero, zero_add]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_mul]⟩
  let F : ℝ → Polynomial ℝ := fun u ↦
    if u = r then C a else if u = s then C b else monomialSumPoly n c
  have hsum : ∀ t : ℝ, ∑ u ∈ ({r, s, 0} : Finset ℝ), (F u).eval t * Real.exp (u * t) = 0 := by
    intro t
    have hr_not : r ∉ ({s, 0} : Finset ℝ) := by simp [hrs, hr]
    rw [Finset.sum_insert hr_not, Finset.sum_pair hs]
    have hEq := h t
    simp only [F, ↓reduceIte, hrs.symm, hr.symm, hs.symm, eval_C, eval_monomialSumPoly,
      zero_mul, Real.exp_zero, mul_one]
    linarith
  have h0 := expPoly_eq_zero_iff.mp hsum
  have ha0 : C a = 0 := by simpa [F] using h0 r (by simp)
  have hb0 : C b = 0 := by simpa [F, hrs.symm] using h0 s (by simp)
  have hc0 : monomialSumPoly n c = 0 := by simpa [F, hr.symm, hs.symm] using h0 0 (by simp)
  refine ⟨C_eq_zero.mp ha0, C_eq_zero.mp hb0, fun k hk ↦ ?_⟩
  rw [← coeff_monomialSumPoly n c hk, hc0, coeff_zero]

end Corollaries

end Polynomial

end
