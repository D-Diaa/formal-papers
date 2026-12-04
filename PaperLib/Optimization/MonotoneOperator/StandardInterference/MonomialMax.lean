module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum-of-Monomials Interference Operators, Hinge Penalties, and Autodiff Graphs

Reusable optimization infrastructure for maximum-of-monomials standard interference
operators, smooth squared-hinge penalties, and computational-graph automatic differentiation:

1. **Maximum-of-monomials families (`PaperLib.Optimization.MonomialMaxFamily`)**: finite families
   of nonnegative monomials
   $p \mapsto \max_{k \in \kappa} c_{kl} \prod_{j \in \iota} p_j^{\theta_{klj}}$
   with nonnegativity and coordinatewise monotonicity on the nonnegative orthant.
2. **Feasibility under sub-unit exponent sums**: explicit construction of a strictly positive
   sub-solution $I(p) \le p$ whenever $\sum_{j \in \iota} \theta_{klj} < 1$ (or with explicit
   slack $\sum_{j \in \iota} \theta_{klj} + \varepsilon \le 1$ for $\varepsilon > 0$).
3. **Global log-log convexity, positivity, and strict scalability**: global convexity of
   $y \mapsto \log I_l(\exp(y))$ on $\mathbb{R}^\iota$ whenever coordinate $l$ has at least one
   positive leading coefficient $c_{kl} > 0$ (allowing zero-coefficient branches alongside a
   positive branch), strict positivity on the positive orthant, and strict scalability
   $I_l(\alpha p) < \alpha I_l(p)$ for all $\alpha > 1$ when row exponent sums are below $1$.
4. **Smooth squared-hinge penalty**: global differentiability (`HasDerivAt`) and $C^1$ regularity
   (`ContDiff ℝ 1`) of $x \mapsto (\max\{0, x\})^2$.
5. **Computational-graph automatic differentiation identities**: partial derivatives of monomial
   nodes with respect to coefficients, exponents, and positive inputs, chain-rule backward
   identities, and active-branch neighborhood selection giving exact local derivatives $1$ on
   the unique maximizing branch and $0$ on inactive branches.

## Main definitions

- `PaperLib.Optimization.MonomialMaxFamily`: finite family of nonnegative monomials with
  nonnegative coefficients and exponents.
- `PaperLib.Optimization.MonomialMaxFamily.eval`: pointwise maximum evaluation of a
  `MonomialMaxFamily`.
- `PaperLib.Optimization.hingeSq`: smooth squared-hinge penalty `x ↦ (max 0 x) ^ 2`.
- `PaperLib.Optimization.monomialTerm`: single monomial node `c * ∏ j, p j ^ θ j`.

## Main results

- `PaperLib.Optimization.MonomialMaxFamily.eval_nonneg`,
  `PaperLib.Optimization.MonomialMaxFamily.eval_mono`,
  `PaperLib.Optimization.MonomialMaxFamily.monotoneOn_eval`.
- `PaperLib.Optimization.MonomialMaxFamily.exists_feasible_of_sum_exponent_add_le`,
  `PaperLib.Optimization.MonomialMaxFamily.exists_feasible_of_sum_exponent_lt_one`,
  `PaperLib.Optimization.MonomialMaxFamily.convexOn_univ_log_eval_exp`,
  `PaperLib.Optimization.MonomialMaxFamily.convex_sublevel_log_eval_exp`,
  `PaperLib.Optimization.MonomialMaxFamily.pos_of_exists_coeff_pos`,
  `PaperLib.Optimization.MonomialMaxFamily.scalable_of_pos_of_sum_exponent_lt_one`.
- `PaperLib.Optimization.hasDerivAt_hingeSq`, `PaperLib.Optimization.deriv_hingeSq`,
  `PaperLib.Optimization.contDiff_hingeSq`.
- `PaperLib.Optimization.hasDerivAt_monomialTerm_coeff`,
  `PaperLib.Optimization.hasDerivAt_monomialTerm_exponent`,
  `PaperLib.Optimization.hasDerivAt_monomialTerm_input`,
  `PaperLib.Optimization.sup'_eventuallyEq_of_strictMax`,
  `PaperLib.Optimization.hasDerivAt_maxBranch`,
  `PaperLib.Optimization.sup'_eventuallyEq_monomialTerm_exponent_of_strictMax`,
  `PaperLib.Optimization.MonomialMaxFamily.eval_eventuallyEq_monomialTerm_of_strictMax`,
  `PaperLib.Optimization.MonomialMaxFamily.hasDerivAt_eval_input_of_strictMax`,
  `PaperLib.Optimization.MonomialMaxFamily.hasDerivAt_eval_exponent_of_strictMax`,
  `PaperLib.Optimization.MonomialMaxFamily.hasDerivAt_eval_coeff_of_strictMax`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`, ISBN: `978-0-521-83378-3`.
- B. Lemmens and R. D. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in
  Mathematics 189, Cambridge University Press, 2012. DOI: `10.1017/cbo9781139026079`.
- U. Krause, *Concave Perron–Frobenius Theory and applications*, Nonlinear Analysis (2001).
  DOI: `10.1016/s0362-546x(01)00281-4`.
- R. D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Memoirs of the
  American Mathematical Society (1988). DOI: `10.1090/memo/0391`.
- J. Zhang, Y. Jiang, P. Li, F.-C. Zheng, and X. You, *Energy Efficient Power Allocation in
  Massive MIMO Systems Based on Standard Interference Function*, IEEE Vehicular Technology
  Conference (2016). DOI: `10.1109/vtcspring.2016.7504223`.
-/

public section

open Set BigOperators Filter Topology

namespace PaperLib.Optimization

/-! ### 1. Maximum-of-Monomials Interference Families -/

/-- A family of maximum-of-monomials interference operators indexed by `l : ι`, where each
coordinate evaluates $\max_{k \in \kappa} c_{kl} \prod_{j \in \iota} p_j^{\theta_{klj}}$ with
nonnegative coefficients $c_{kl} \ge 0$ and nonnegative exponents $\theta_{klj} \ge 0$. -/
@[ext]
structure MonomialMaxFamily (κ ι : Type*) [Fintype κ] [Nonempty κ] [Fintype ι] where
  /-- Nonnegative leading coefficients $c_{kl} \ge 0$. -/
  coeff : κ → ι → ℝ
  /-- Nonnegative exponent weights $\theta_{klj} \ge 0$. -/
  exponent : κ → ι → ι → ℝ
  /-- Proof that every leading coefficient is nonnegative. -/
  coeff_nonneg : ∀ k l, 0 ≤ coeff k l
  /-- Proof that every exponent weight is nonnegative. -/
  exponent_nonneg : ∀ k l j, 0 ≤ exponent k l j

namespace MonomialMaxFamily

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- Evaluation of a maximum-of-monomials family `M` at vector `p : ι → ℝ` and coordinate `l`:
`Finset.univ.sup' Finset.univ_nonempty (fun k ↦ M.coeff k l * ∏ j, p j ^ M.exponent k l j)`. -/
noncomputable def eval (M : MonomialMaxFamily κ ι) (p : ι → ℝ) (l : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k ↦ M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j)

/-- Definitional unfolding of `MonomialMaxFamily.eval`. -/
lemma eval_def (M : MonomialMaxFamily κ ι) (p : ι → ℝ) :
    M.eval p = fun l ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j) := by
  rfl

/-- Coordinatewise unfolding of `MonomialMaxFamily.eval`. -/
@[grind =]
lemma eval_apply (M : MonomialMaxFamily κ ι) (p : ι → ℝ) (l : ι) :
    M.eval p l = Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j) := by
  rfl

/-- On the nonnegative orthant `{p | ∀ j, 0 ≤ p j}`, `M.eval p l` is nonnegative. -/
theorem eval_nonneg (M : MonomialMaxFamily κ ι) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (l : ι) :
    0 ≤ M.eval p l := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine le_trans ?_ (Finset.le_sup'
    (fun k ↦ M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j) (Finset.mem_univ k₀))
  exact mul_nonneg (M.coeff_nonneg k₀ l)
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hp j) (M.exponent k₀ l j))

/-- On the nonnegative orthant `{p | ∀ j, 0 ≤ p j}`, `M.eval · l` is coordinatewise monotone. -/
theorem eval_mono (M : MonomialMaxFamily κ ι) {p₁ p₂ : ι → ℝ}
    (hp₁ : ∀ j, 0 ≤ p₁ j) (h : p₁ ≤ p₂) (l : ι) :
    M.eval p₁ l ≤ M.eval p₂ l := by
  classical
  refine Finset.sup'_le Finset.univ_nonempty _ fun k hk ↦ ?_
  refine le_trans ?_ (Finset.le_sup'
    (fun k' ↦ M.coeff k' l * ∏ j : ι, p₂ j ^ M.exponent k' l j) hk)
  refine mul_le_mul_of_nonneg_left ?_ (M.coeff_nonneg k l)
  have hprod : ∀ s : Finset ι,
      ∏ j ∈ s, p₁ j ^ M.exponent k l j ≤ ∏ j ∈ s, p₂ j ^ M.exponent k l j := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact mul_le_mul (Real.rpow_le_rpow (hp₁ j) (h j) (M.exponent_nonneg k l j)) ih
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hp₁ i) (M.exponent k l i))
        (Real.rpow_nonneg (le_trans (hp₁ j) (h j)) (M.exponent k l j))
  exact hprod Finset.univ

/-- Set-level monotonicity of `fun p ↦ M.eval p l` on the nonnegative orthant. -/
theorem monotoneOn_eval (M : MonomialMaxFamily κ ι) (l : ι) :
    MonotoneOn (fun p ↦ M.eval p l) {p : ι → ℝ | ∀ j, 0 ≤ p j} :=
  fun _ hp₁ _ _ h ↦ M.eval_mono hp₁ h l

end MonomialMaxFamily

/-! ### 2. Feasibility Under Sub-Unit Exponent Sums -/

section Feasibility

private lemma rpow_sum_of_pos_univ {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t) (a : ι → ℝ) :
    t ^ (∑ j : ι, a j) = ∏ j : ι, t ^ a j := by
  classical
  have h : ∀ s : Finset ι, t ^ (∑ j ∈ s, a j) = ∏ j ∈ s, t ^ a j := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, Real.rpow_add ht, ih]
  exact h Finset.univ

namespace MonomialMaxFamily

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- **Feasibility under sub-unit exponent sums**: if `0 < ε` and every monomial's exponent sum
satisfies `∑ j, M.exponent k l j + ε ≤ 1`, then there exists a strictly positive vector `p`
satisfying `M.eval p l ≤ p l` for all `l`. -/
theorem exists_feasible_of_sum_exponent_add_le (M : MonomialMaxFamily κ ι) {ε : ℝ}
    (hε : 0 < ε) (hsum : ∀ k l, ∑ j : ι, M.exponent k l j + ε ≤ 1) :
    ∃ p : ι → ℝ, (∀ j, 0 < p j) ∧ ∀ l, M.eval p l ≤ p l := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ 1, fun j ↦ (hι.false j).elim, fun l ↦ (hι.false l).elim⟩
  · have hne : (Finset.univ : Finset (κ × ι)).Nonempty := Finset.univ_nonempty
    let C : ℝ := (Finset.univ : Finset (κ × ι)).sup' hne (fun x ↦ M.coeff x.1 x.2)
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    obtain ⟨l₀⟩ := hι
    have hC_nonneg : 0 ≤ C := le_trans (M.coeff_nonneg k₀ l₀)
      (Finset.le_sup' (fun x : κ × ι ↦ M.coeff x.1 x.2) (Finset.mem_univ (k₀, l₀)))
    let t : ℝ := max 1 (C ^ ε⁻¹)
    have ht_ge_one : 1 ≤ t := le_max_left 1 (C ^ ε⁻¹)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
    refine ⟨fun _ ↦ t, fun _ ↦ ht_pos, fun l ↦ Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_⟩
    have hcoeff_le_C : M.coeff k l ≤ C :=
      Finset.le_sup' (fun x : κ × ι ↦ M.coeff x.1 x.2) (Finset.mem_univ (k, l))
    have hC_le_pow : C ≤ t ^ ε := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_nonneg ε⁻¹)
        (le_max_right 1 (C ^ ε⁻¹)) (le_of_lt hε)
      rwa [Real.rpow_inv_rpow hC_nonneg (ne_of_gt hε)] at hpow
    let s : ℝ := ∑ j : ι, M.exponent k l j
    rw [← rpow_sum_of_pos_univ ht_pos (M.exponent k l)]
    calc
      M.coeff k l * t ^ s ≤ t ^ ε * t ^ s :=
        mul_le_mul_of_nonneg_right (le_trans hcoeff_le_C hC_le_pow)
          (Real.rpow_nonneg (le_of_lt ht_pos) s)
      _ = t ^ (ε + s) := (Real.rpow_add ht_pos ε s).symm
      _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith [hsum k l])
      _ = t := Real.rpow_one t

/-- **Feasibility under strict sub-unit exponent sums**: if every monomial's exponent sum
satisfies `∑ j, M.exponent k l j < 1`, then there exists a strictly positive vector `p`
satisfying `M.eval p l ≤ p l` for all `l`. -/
theorem exists_feasible_of_sum_exponent_lt_one (M : MonomialMaxFamily κ ι)
    (hsum : ∀ k l, ∑ j : ι, M.exponent k l j < 1) :
    ∃ p : ι → ℝ, (∀ j, 0 < p j) ∧ ∀ l, M.eval p l ≤ p l := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ 1, fun j ↦ (hι.false j).elim, fun l ↦ (hι.false l).elim⟩
  · have hne : (Finset.univ : Finset (κ × ι)).Nonempty := Finset.univ_nonempty
    let sMax : ℝ :=
      (Finset.univ : Finset (κ × ι)).sup' hne (fun x ↦ ∑ j : ι, M.exponent x.1 x.2 j)
    have hsMax_lt : sMax < 1 :=
      (Finset.sup'_lt_iff hne).2 fun x _ ↦ hsum x.1 x.2
    refine M.exists_feasible_of_sum_exponent_add_le (ε := 1 - sMax) (sub_pos.mpr hsMax_lt)
      fun k l ↦ ?_
    have hle : ∑ j : ι, M.exponent k l j ≤ sMax :=
      Finset.le_sup' (fun x : κ × ι ↦ ∑ j : ι, M.exponent x.1 x.2 j)
        (Finset.mem_univ (k, l))
    linarith

end MonomialMaxFamily

end Feasibility

/-! ### 3. Global Log-Log Convexity, Positivity, and Strict Scalability -/

section LogConvexityAndScalability

private lemma convexOn_finset_sup' {κ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset κ) (hs : s.Nonempty) (g : κ → E → ℝ)
    (hg : ∀ k ∈ s, ConvexOn ℝ Set.univ (g k)) :
    ConvexOn ℝ Set.univ (fun y ↦ s.sup' hs (fun k ↦ g k y)) := by
  refine ⟨convex_univ, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ Finset.sup'_le hs _ fun k hk ↦ ?_⟩
  calc
    g k (a • y₁ + b • y₂) ≤ a • g k y₁ + b • g k y₂ := (hg k hk).2 hy₁ hy₂ ha hb hab
    _ ≤ a • s.sup' hs (fun k' ↦ g k' y₁) + b • s.sup' hs (fun k' ↦ g k' y₂) := by
      simp only [smul_eq_mul]
      gcongr
      · exact Finset.le_sup' (fun k' ↦ g k' y₁) hk
      · exact Finset.le_sup' (fun k' ↦ g k' y₂) hk

private lemma convexOn_const_add_sum_mul {ι : Type*} [Fintype ι] (c : ℝ) (a : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ c + ∑ j : ι, a j * y j) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ u v _ _ huv ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : ι, a j * (u * y₁ j + v * y₂ j) =
      u * (∑ j : ι, a j * y₁ j) + v * (∑ j : ι, a j * y₂ j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ u, mul_comm _ v, mul_assoc,
      ← Finset.mul_sum]
  have hc : c = u * c + v * c := by rw [← add_mul, huv, one_mul]
  linarith

namespace MonomialMaxFamily

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

private lemma exp_affine_eq_monomial {c : ℝ} (hc : 0 < c) (a y : ι → ℝ) :
    Real.exp (Real.log c + ∑ j : ι, a j * y j) = c * ∏ j : ι, (Real.exp (y j)) ^ a j := by
  rw [Real.exp_add, Real.exp_log hc, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦
    by rw [Real.rpow_def_of_pos (Real.exp_pos (y j)), Real.log_exp, mul_comm]

/-- Exponential representation of `M.eval (fun j ↦ Real.exp (y j)) l` when at least one
branch coefficient is strictly positive. -/
theorem eval_exp_eq_of_exists_coeff_pos (M : MonomialMaxFamily κ ι) (l : ι)
    (hpos : ∃ k₀ : κ, 0 < M.coeff k₀ l) (y : ι → ℝ) :
    M.eval (fun j ↦ Real.exp (y j)) l =
      Real.exp ((Finset.univ.filter (fun k ↦ 0 < M.coeff k l)).sup'
        ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
        (fun k ↦ Real.log (M.coeff k l) + ∑ j : ι, M.exponent k l j * y j)) := by
  classical
  let s : Finset κ := Finset.univ.filter (fun k ↦ 0 < M.coeff k l)
  have hs : s.Nonempty :=
    ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
  let g : κ → ℝ := fun k ↦ Real.log (M.coeff k l) + ∑ j : ι, M.exponent k l j * y j
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    by_cases hk : 0 < M.coeff k l
    · rw [← exp_affine_eq_monomial hk (M.exponent k l) y]
      exact Real.exp_le_exp.mpr
        (Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    · have hk0 : M.coeff k l = 0 := le_antisymm (not_lt.mp hk) (M.coeff_nonneg k l)
      simp only [hk0, zero_mul]
      exact Real.exp_nonneg _
  · obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hsup, exp_affine_eq_monomial (Finset.mem_filter.mp hk).2 (M.exponent k l) y]
    exact Finset.le_sup'
      (fun k' ↦ M.coeff k' l * ∏ j : ι, (Real.exp (y j)) ^ M.exponent k' l j)
      (Finset.mem_univ k)

/-- Log-space supremum-of-affine representation of `Real.log (M.eval (fun j ↦ Real.exp (y j)) l)`
when at least one branch coefficient is strictly positive. -/
theorem log_eval_exp_eq_of_exists_coeff_pos (M : MonomialMaxFamily κ ι) (l : ι)
    (hpos : ∃ k₀ : κ, 0 < M.coeff k₀ l) (y : ι → ℝ) :
    Real.log (M.eval (fun j ↦ Real.exp (y j)) l) =
      (Finset.univ.filter (fun k ↦ 0 < M.coeff k l)).sup'
        ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
        (fun k ↦ Real.log (M.coeff k l) + ∑ j : ι, M.exponent k l j * y j) := by
  rw [M.eval_exp_eq_of_exists_coeff_pos l hpos y, Real.log_exp]

/-- **Global log-log convexity**: whenever coordinate `l : ι` has at least one strictly positive
branch coefficient `∃ k, 0 < M.coeff k l` (allowing other branches to have zero coefficient),
`0 < M.eval (fun j ↦ Real.exp (y j)) l` holds everywhere and the log-transformed operator
`y ↦ Real.log (M.eval (fun j ↦ Real.exp (y j)) l)` is globally convex on `Set.univ`. -/
theorem convexOn_univ_log_eval_exp (M : MonomialMaxFamily κ ι) (l : ι)
    (hpos : ∃ k : κ, 0 < M.coeff k l) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ Real.log (M.eval (fun j ↦ Real.exp (y j)) l)) := by
  classical
  let s : Finset κ := Finset.univ.filter (fun k ↦ 0 < M.coeff k l)
  have hs : s.Nonempty :=
    ⟨hpos.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
  rw [show (fun y : ι → ℝ ↦ Real.log (M.eval (fun j ↦ Real.exp (y j)) l)) =
      fun y : ι → ℝ ↦ s.sup' hs
        (fun k ↦ Real.log (M.coeff k l) + ∑ j : ι, M.exponent k l j * y j) from
    funext (M.log_eval_exp_eq_of_exists_coeff_pos l hpos)]
  exact convexOn_finset_sup' s hs _ fun k _ ↦
    convexOn_const_add_sum_mul (Real.log (M.coeff k l)) (M.exponent k l)

/-- Every sublevel set `{y | Real.log (M.eval (fun j ↦ Real.exp (y j)) l) ≤ t}` is convex
whenever coordinate `l` has at least one positive coefficient `∃ k, 0 < M.coeff k l`. -/
theorem convex_sublevel_log_eval_exp (M : MonomialMaxFamily κ ι) (l : ι)
    (hpos : ∃ k : κ, 0 < M.coeff k l) (t : ℝ) :
    Convex ℝ {y : ι → ℝ | Real.log (M.eval (fun j ↦ Real.exp (y j)) l) ≤ t} := by
  simpa using (M.convexOn_univ_log_eval_exp l hpos).convex_le t

/-- **Positivity on the positive orthant**: if every coordinate `l` has at least one strictly
positive coefficient `M.coeff k l > 0`, then `0 < M.eval p l` for every positive vector `p`. -/
theorem pos_of_exists_coeff_pos (M : MonomialMaxFamily κ ι)
    (hcoeff : ∀ l, ∃ k, 0 < M.coeff k l) {p : ι → ℝ} (hp : ∀ j, 0 < p j) (l : ι) :
    0 < M.eval p l := by
  obtain ⟨k, hk⟩ := hcoeff l
  refine lt_of_lt_of_le ?_ (Finset.le_sup'
    (fun k' ↦ M.coeff k' l * ∏ j : ι, p j ^ M.exponent k' l j) (Finset.mem_univ k))
  exact mul_pos hk (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hp j) (M.exponent k l j))

/-- **Strict scalability on the positive orthant**: when every coordinate has a positive
coefficient and every monomial has exponent sum strictly less than `1`, `M.eval (α • p) l <
α * M.eval p l` for every positive vector `p` and every scalar `α > 1`. -/
theorem scalable_of_pos_of_sum_exponent_lt_one (M : MonomialMaxFamily κ ι)
    (hcoeff : ∀ l, ∃ k, 0 < M.coeff k l)
    (hsum : ∀ k l, ∑ j : ι, M.exponent k l j < 1)
    {p : ι → ℝ} (hp : ∀ j, 0 < p j) {α : ℝ} (hα : 1 < α) (l : ι) :
    M.eval (α • p) l < α * M.eval p l := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have heval_pos : 0 < M.eval p l := M.pos_of_exists_coeff_pos hcoeff hp l
  refine (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun k _ ↦ ?_
  have hprod_mul : ∏ j : ι, (α * p j) ^ M.exponent k l j =
      α ^ (∑ j : ι, M.exponent k l j) * ∏ j : ι, p j ^ M.exponent k l j := by
    rw [rpow_sum_of_pos_univ hα_pos (M.exponent k l), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Real.mul_rpow (le_of_lt hα_pos) (le_of_lt (hp j))
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod_mul]
  rcases eq_or_lt_of_le (M.coeff_nonneg k l) with hk0 | hkpos
  · rw [← hk0, zero_mul]
    exact mul_pos hα_pos heval_pos
  · have hterm_pos : 0 < M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j :=
      mul_pos hkpos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hp j) (M.exponent k l j))
    have hpow_lt : α ^ (∑ j : ι, M.exponent k l j) < α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hα (hsum k l)
    have hterm_le : M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j ≤ M.eval p l :=
      Finset.le_sup'
        (fun k' ↦ M.coeff k' l * ∏ j : ι, p j ^ M.exponent k' l j) (Finset.mem_univ k)
    calc
      M.coeff k l * (α ^ (∑ j : ι, M.exponent k l j) * ∏ j : ι, p j ^ M.exponent k l j)
        = α ^ (∑ j : ι, M.exponent k l j) *
            (M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j) := by ring
      _ < α * (M.coeff k l * ∏ j : ι, p j ^ M.exponent k l j) :=
        mul_lt_mul_of_pos_right hpow_lt hterm_pos
      _ ≤ α * M.eval p l := mul_le_mul_of_nonneg_left hterm_le (le_of_lt hα_pos)

end MonomialMaxFamily

end LogConvexityAndScalability

/-! ### 4. Smooth Squared-Hinge Feasibility Penalty -/

section SquaredHinge

/-- Squared-hinge penalty function `hingeSq x = (max 0 x) ^ 2`. -/
def hingeSq (x : ℝ) : ℝ := (max 0 x) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.hingeSq`. -/
lemma hingeSq_def (x : ℝ) : hingeSq x = (max 0 x) ^ 2 := by rfl

/-- Evaluation of `PaperLib.Optimization.hingeSq`. -/
@[grind =]
lemma hingeSq_apply (x : ℝ) : hingeSq x = (max 0 x) ^ 2 := by rfl

/-- `hingeSq x` is everywhere nonnegative. -/
lemma hingeSq_nonneg (x : ℝ) : 0 ≤ hingeSq x := sq_nonneg (max 0 x)

/-- For `x ≤ 0`, `hingeSq x = 0`. -/
lemma hingeSq_of_nonpos {x : ℝ} (hx : x ≤ 0) : hingeSq x = 0 := by
  simp [hingeSq_apply, max_eq_left hx]

/-- For `0 ≤ x`, `hingeSq x = x ^ 2`. -/
lemma hingeSq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : hingeSq x = x ^ 2 := by
  simp [hingeSq_apply, max_eq_right hx]

/-- **Global differentiability of the squared-hinge penalty**: `hingeSq` has derivative
`2 * max 0 x` at every real number `x : ℝ` (including the hinge point `x = 0`). -/
theorem hasDerivAt_hingeSq (x : ℝ) : HasDerivAt hingeSq (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left (le_of_lt hx), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ hingeSq_of_nonpos (le_of_lt hy))
  · simp only [le_refl, max_eq_left, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε ↦ ⟨ε, hε, fun {y} _ hyε ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hyε ⊢
    rw [slope_def_field, hingeSq_of_nonpos (le_refl 0), sub_zero, sub_zero]
    rcases le_total y 0 with hy0 | hy0
    · rwa [hingeSq_of_nonpos hy0, zero_div, abs_zero]
    · rw [hingeSq_of_nonneg hy0]
      rcases eq_or_lt_of_le hy0 with rfl | _
      · simpa using hε
      · rwa [show y ^ 2 / y = y by field_simp]
  · rw [max_eq_right (le_of_lt hx)]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hpow.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hingeSq_of_nonneg (le_of_lt hy))

/-- `hingeSq` is everywhere differentiable on `ℝ`. -/
theorem differentiable_hingeSq : Differentiable ℝ hingeSq :=
  fun x ↦ (hasDerivAt_hingeSq x).differentiableAt

/-- Explicit formula for `deriv hingeSq`. -/
@[simp, grind =]
theorem deriv_hingeSq (x : ℝ) : deriv hingeSq x = 2 * max 0 x :=
  (hasDerivAt_hingeSq x).deriv

/-- **Continuous differentiability of the squared-hinge penalty**: `hingeSq` is of class $C^1$
on `ℝ` (`ContDiff ℝ 1 hingeSq`). -/
theorem contDiff_hingeSq : ContDiff ℝ 1 hingeSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_hingeSq, ?_⟩
  rw [show deriv hingeSq = fun x : ℝ ↦ 2 * max 0 x from funext deriv_hingeSq]
  exact continuous_const.mul (continuous_const.max continuous_id)

end SquaredHinge

/-! ### 5. Computational Graph Forward/Backward Autodiff Identities -/

section AutodiffGraph

/-- Single monomial node `monomialTerm c θ p = c * ∏ j : ι, p j ^ θ j` in a computational
graph. -/
noncomputable def monomialTerm {ι : Type*} [Fintype ι] (c : ℝ) (θ p : ι → ℝ) : ℝ :=
  c * ∏ j : ι, p j ^ θ j

/-- Definitional unfolding of `PaperLib.Optimization.monomialTerm`. -/
lemma monomialTerm_def {ι : Type*} [Fintype ι] (c : ℝ) (θ p : ι → ℝ) :
    monomialTerm c θ p = c * ∏ j : ι, p j ^ θ j := by
  rfl

/-- Evaluation of `PaperLib.Optimization.monomialTerm`. -/
@[grind =]
lemma monomialTerm_apply {ι : Type*} [Fintype ι] (c : ℝ) (θ p : ι → ℝ) :
    monomialTerm c θ p = c * ∏ j : ι, p j ^ θ j := by
  rfl

private lemma monomialTerm_eq_mul_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (θ p : ι → ℝ) (j₀ : ι) :
    monomialTerm c θ p = (c * ∏ j ∈ Finset.univ.erase j₀, p j ^ θ j) * p j₀ ^ θ j₀ := by
  rw [monomialTerm_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ θ j)
    (Finset.mem_univ j₀)]
  ring

/-- **Coefficient node derivative**: the derivative of `monomialTerm · θ p` with respect to its
leading coefficient `c` is the product `∏ j : ι, p j ^ θ j`. -/
theorem hasDerivAt_monomialTerm_coeff {ι : Type*} [Fintype ι] (c : ℝ) (θ p : ι → ℝ) :
    HasDerivAt (fun x : ℝ ↦ monomialTerm x θ p) (∏ j : ι, p j ^ θ j) c := by
  simpa [monomialTerm_apply] using (hasDerivAt_id c).mul_const (∏ j : ι, p j ^ θ j)

/-- **Exponent node derivative**: for `0 < p j₀`, the partial derivative of `monomialTerm c θ p`
with respect to the exponent `θ j₀` is `monomialTerm c θ p * Real.log (p j₀)`. -/
theorem hasDerivAt_monomialTerm_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (θ p : ι → ℝ) {j₀ : ι} (hp₀ : 0 < p j₀) :
    HasDerivAt (fun t : ℝ ↦ monomialTerm c (Function.update θ j₀ t) p)
      (monomialTerm c θ p * Real.log (p j₀)) (θ j₀) := by
  let rest : ℝ := ∏ j ∈ Finset.univ.erase j₀, p j ^ θ j
  have hfn : (fun t : ℝ ↦ monomialTerm c (Function.update θ j₀ t) p) =
      fun t : ℝ ↦ (c * rest) * p j₀ ^ t := funext fun t ↦ by
    rw [monomialTerm_eq_mul_erase c (Function.update θ j₀ t) p j₀, Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hrpow : HasDerivAt (fun t : ℝ ↦ p j₀ ^ t) (p j₀ ^ θ j₀ * Real.log (p j₀)) (θ j₀) := by
    simpa using (hasDerivAt_const (θ j₀) (p j₀)).rpow (hasDerivAt_id (θ j₀)) hp₀
  have hmul := hrpow.const_mul (c * rest)
  rwa [show (c * rest) * (p j₀ ^ θ j₀ * Real.log (p j₀)) =
    monomialTerm c θ p * Real.log (p j₀) by rw [monomialTerm_eq_mul_erase c θ p j₀]; ring] at hmul

/-- **Input power node derivative**: for `0 < p j₀`, the partial derivative of
`monomialTerm c θ p` with respect to the input `p j₀` is
`monomialTerm c θ p * θ j₀ * (p j₀)⁻¹`. -/
theorem hasDerivAt_monomialTerm_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (θ p : ι → ℝ) {j₀ : ι} (hp₀ : 0 < p j₀) :
    HasDerivAt (fun x : ℝ ↦ monomialTerm c θ (Function.update p j₀ x))
      (monomialTerm c θ p * θ j₀ * (p j₀)⁻¹) (p j₀) := by
  let rest : ℝ := ∏ j ∈ Finset.univ.erase j₀, p j ^ θ j
  have hfn : (fun x : ℝ ↦ monomialTerm c θ (Function.update p j₀ x)) =
      fun x : ℝ ↦ (c * rest) * x ^ θ j₀ := funext fun x ↦ by
    rw [monomialTerm_eq_mul_erase c θ (Function.update p j₀ x) j₀, Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ θ j₀) (θ j₀ * p j₀ ^ (θ j₀ - 1)) (p j₀) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hp₀))
  have hmul := hrpow.const_mul (c * rest)
  have hrpow_sub : p j₀ ^ (θ j₀ - 1) = p j₀ ^ θ j₀ * (p j₀)⁻¹ := by
    rw [Real.rpow_sub hp₀ (θ j₀) 1, Real.rpow_one, div_eq_mul_inv]
  rwa [show (c * rest) * (θ j₀ * p j₀ ^ (θ j₀ - 1)) =
    monomialTerm c θ p * θ j₀ * (p j₀)⁻¹ by
      rw [hrpow_sub, monomialTerm_eq_mul_erase c θ p j₀]; ring] at hmul

/-- **Backward-mode chain rule for coefficient nodes**: if `g : ℝ → ℝ` has derivative `g'` at
`monomialTerm c θ p`, then `x ↦ g (monomialTerm x θ p)` has derivative
`g' * ∏ j : ι, p j ^ θ j` at `c`. -/
theorem hasDerivAt_comp_monomialTerm_coeff {ι : Type*} [Fintype ι]
    {g : ℝ → ℝ} {g' : ℝ} (c : ℝ) (θ p : ι → ℝ)
    (hg : HasDerivAt g g' (monomialTerm c θ p)) :
    HasDerivAt (fun x : ℝ ↦ g (monomialTerm x θ p)) (g' * ∏ j : ι, p j ^ θ j) c :=
  hg.comp c (hasDerivAt_monomialTerm_coeff c θ p)

/-- **Backward-mode chain rule for exponent nodes**: for `0 < p j₀`, if `g : ℝ → ℝ` has
derivative `g'` at `monomialTerm c θ p`, then `t ↦ g (monomialTerm c (Function.update θ j₀ t) p)`
has derivative `g' * (monomialTerm c θ p * Real.log (p j₀))` at `θ j₀`. -/
theorem hasDerivAt_comp_monomialTerm_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} {g' : ℝ} (c : ℝ) (θ p : ι → ℝ) {j₀ : ι} (hp₀ : 0 < p j₀)
    (hg : HasDerivAt g g' (monomialTerm c θ p)) :
    HasDerivAt (fun t : ℝ ↦ g (monomialTerm c (Function.update θ j₀ t) p))
      (g' * (monomialTerm c θ p * Real.log (p j₀))) (θ j₀) :=
  (by simpa [Function.update_eq_self] using hg :
    HasDerivAt g g' (monomialTerm c (Function.update θ j₀ (θ j₀)) p)).comp
    (θ j₀) (hasDerivAt_monomialTerm_exponent c θ p hp₀)

/-- **Backward-mode chain rule for input power nodes**: for `0 < p j₀`, if `g : ℝ → ℝ` has
derivative `g'` at `monomialTerm c θ p`, then `x ↦ g (monomialTerm c θ (Function.update p j₀ x))`
has derivative `g' * (monomialTerm c θ p * θ j₀ * (p j₀)⁻¹)` at `p j₀`. -/
theorem hasDerivAt_comp_monomialTerm_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} {g' : ℝ} (c : ℝ) (θ p : ι → ℝ) {j₀ : ι} (hp₀ : 0 < p j₀)
    (hg : HasDerivAt g g' (monomialTerm c θ p)) :
    HasDerivAt (fun x : ℝ ↦ g (monomialTerm c θ (Function.update p j₀ x)))
      (g' * (monomialTerm c θ p * θ j₀ * (p j₀)⁻¹)) (p j₀) :=
  (by simpa [Function.update_eq_self] using hg :
    HasDerivAt g g' (monomialTerm c θ (Function.update p j₀ (p j₀)))).comp
    (p j₀) (hasDerivAt_monomialTerm_input c θ p hp₀)

/-- If `kStar` strictly dominates all other elements of a nonempty finite type `κ`, then
`Finset.univ.sup' Finset.univ_nonempty z = z kStar`. -/
theorem sup'_eq_of_strictMax {κ : Type*} [Fintype κ] [Nonempty κ]
    (z : κ → ℝ) {kStar : κ} (hz : ∀ k ≠ kStar, z k < z kStar) :
    Finset.univ.sup' Finset.univ_nonempty z = z kStar := by
  refine le_antisymm ?_ (Finset.le_sup' z (Finset.mem_univ kStar))
  refine Finset.sup'_le Finset.univ_nonempty z fun k _ ↦ ?_
  rcases eq_or_ne k kStar with rfl | hk
  · exact le_rfl
  · exact (hz k hk).le

/-- **Active-branch neighborhood selection**: if a finite family of functions `f : κ → α → ℝ`
is continuous at `x₀` in each branch and `kStar` uniquely attains the strict maximum at `x₀`,
then `fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k x)` agrees with `f kStar` on a
neighborhood of `x₀`. -/
theorem sup'_eventuallyEq_of_strictMax {κ α : Type*} [Fintype κ] [Nonempty κ]
    [TopologicalSpace α] (f : κ → α → ℝ) {x₀ : α} {kStar : κ}
    (hcont : ∀ k : κ, ContinuousAt (f k) x₀)
    (hz : ∀ k ≠ kStar, f k x₀ < f kStar x₀) :
    (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k x)) =ᶠ[nhds x₀] f kStar := by
  classical
  have hall : ∀ᶠ x in nhds x₀, ∀ k ∈ Finset.univ.erase kStar, f k x < f kStar x :=
    (Finset.eventually_all (Finset.univ.erase kStar)).2
      fun k hk ↦ (hcont k).eventually_lt (hcont kStar) (hz k (Finset.ne_of_mem_erase hk))
  filter_upwards [hall] with x hx
  exact sup'_eq_of_strictMax (fun k ↦ f k x)
    fun k hk ↦ hx k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- **Max-node branch derivative**: when `kStar` uniquely attains the strict maximum of `z : κ → ℝ`,
varying coordinate `k` of `z` gives exact local derivative `1` if `k = kStar` and `0` if
`k ≠ kStar`. -/
theorem hasDerivAt_maxBranch {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (z : κ → ℝ) {kStar : κ} (hz : ∀ k ≠ kStar, z k < z kStar) (k : κ) :
    HasDerivAt (fun t : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (Function.update z k t))
      (if k = kStar then (1 : ℝ) else 0) (z k) := by
  have hcont : ∀ k' : κ, ContinuousAt (fun t : ℝ ↦ Function.update z k t k') (z k) := fun k' ↦ by
    rcases eq_or_ne k' k with rfl | hk'
    · rw [show (fun t : ℝ ↦ Function.update z k' t k') = id from funext fun t ↦ by simp]
      exact continuousAt_id
    · simp only [Function.update_of_ne hk']
      exact continuousAt_const
  have hz' : ∀ k' ≠ kStar, Function.update z k (z k) k' < Function.update z k (z k) kStar := by
    simpa [Function.update_eq_self] using hz
  have hev := sup'_eventuallyEq_of_strictMax (fun k' t ↦ Function.update z k t k') hcont hz'
  split_ifs with hk
  · subst hk
    have hid : HasDerivAt (fun t : ℝ ↦ Function.update z k t k) 1 (z k) := by
      rw [show (fun t : ℝ ↦ Function.update z k t k) = id from funext fun t ↦ by simp]
      exact hasDerivAt_id (z k)
    exact hid.congr_of_eventuallyEq hev
  · exact (by simpa [Function.update_of_ne (Ne.symm hk)] using
      hasDerivAt_const (z k) (z kStar) :
      HasDerivAt (fun t : ℝ ↦ Function.update z k t kStar) 0 (z k)).congr_of_eventuallyEq hev

namespace MonomialMaxFamily

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- Evaluation of `M.eval · l` as a `Finset.sup'` of `monomialTerm` nodes. -/
lemma eval_eq_sup'_monomialTerm (M : MonomialMaxFamily κ ι) (p : ι → ℝ) (l : ι) :
    M.eval p l = Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ monomialTerm (M.coeff k l) (M.exponent k l) p) := by
  rfl

/-- If `kStar` uniquely attains the strict maximum among all monomial branches at `p`, then
`M.eval p l` equals the `kStar`-th monomial term. -/
theorem eval_eq_monomialTerm_of_strictMax (M : MonomialMaxFamily κ ι) (p : ι → ℝ) (l : ι)
    {kStar : κ}
    (hmax : ∀ k ≠ kStar,
      monomialTerm (M.coeff k l) (M.exponent k l) p <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) p) :
    M.eval p l = monomialTerm (M.coeff kStar l) (M.exponent kStar l) p :=
  sup'_eq_of_strictMax (fun k ↦ monomialTerm (M.coeff k l) (M.exponent k l) p) hmax

private lemma continuousAt_monomialTerm_input {ι' : Type*} [Fintype ι']
    (c : ℝ) (θ p : ι' → ℝ) (hp : ∀ j, 0 < p j) :
    ContinuousAt (fun q : ι' → ℝ ↦ monomialTerm c θ q) p := by
  classical
  have hprod : ∀ s : Finset ι', ContinuousAt (fun q : ι' → ℝ ↦ ∏ j ∈ s, q j ^ θ j) p := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuousAt_const]
    | insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ θ j) (p j) :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hp j)))).continuousAt
      exact (ContinuousAt.comp (g := fun x : ℝ ↦ x ^ θ j) (f := fun q : ι' → ℝ ↦ q j)
        hrpow (continuousAt_apply j p)).mul ih
  exact continuousAt_const.mul (hprod Finset.univ)

/-- **Active-branch neighborhood selection in input space**: when `p` is strictly positive and
`kStar` uniquely attains the strict maximum at `(p, l)`, `M.eval · l` agrees with the single
monomial `monomialTerm (M.coeff kStar l) (M.exponent kStar l)` on a neighborhood of `p`. -/
theorem eval_eventuallyEq_monomialTerm_of_strictMax (M : MonomialMaxFamily κ ι)
    {p : ι → ℝ} (hp : ∀ j, 0 < p j) (l : ι) {kStar : κ}
    (hmax : ∀ k ≠ kStar,
      monomialTerm (M.coeff k l) (M.exponent k l) p <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) p) :
    (fun q : ι → ℝ ↦ M.eval q l) =ᶠ[nhds p]
      (fun q : ι → ℝ ↦ monomialTerm (M.coeff kStar l) (M.exponent kStar l) q) :=
  sup'_eventuallyEq_of_strictMax
    (fun k q ↦ monomialTerm (M.coeff k l) (M.exponent k l) q)
    (fun k ↦ continuousAt_monomialTerm_input (M.coeff k l) (M.exponent k l) p hp) hmax

end MonomialMaxFamily

private lemma continuousAt_monomialTerm_exponent {κ ι : Type*} [Fintype ι]
    (c : ℝ) (k : κ) (p : ι → ℝ) (hp : ∀ j, 0 < p j) (θ : κ → ι → ℝ) :
    ContinuousAt (fun θ' : κ → ι → ℝ ↦ monomialTerm c (θ' k) p) θ := by
  classical
  have hfn : (fun θ' : κ → ι → ℝ ↦ monomialTerm c (θ' k) p) =
      fun θ' : κ → ι → ℝ ↦ c * Real.exp (∑ j : ι, Real.log (p j) * θ' k j) := by
    ext θ'
    simp only [monomialTerm_apply]
    congr 1
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.rpow_def_of_pos (hp j)]
  rw [hfn]
  have hsum : ∀ s : Finset ι,
      Continuous (fun θ' : κ → ι → ℝ ↦ ∑ j ∈ s, Real.log (p j) * θ' k j) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (Continuous.comp (g := fun f : ι → ℝ ↦ f j)
        (f := fun θ' : κ → ι → ℝ ↦ θ' k) (continuous_apply j) (continuous_apply k))).add ih
  exact (continuous_const.mul (Real.continuous_exp.comp (hsum Finset.univ))).continuousAt

/-- **Active-branch neighborhood selection in exponent space**: when `p` is strictly positive and
`kStar` uniquely attains the strict maximum among `fun k ↦ monomialTerm (c k) (θ k) p`, the
supremum agrees with the `kStar`-th monomial branch on a neighborhood of `θ`. -/
theorem sup'_eventuallyEq_monomialTerm_exponent_of_strictMax {κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι]
    (c : κ → ℝ) (θ : κ → ι → ℝ) {p : ι → ℝ} (hp : ∀ j, 0 < p j) {kStar : κ}
    (hmax : ∀ k ≠ kStar, monomialTerm (c k) (θ k) p < monomialTerm (c kStar) (θ kStar) p) :
    (fun θ' : κ → ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ monomialTerm (c k) (θ' k) p)) =ᶠ[nhds θ]
      (fun θ' : κ → ι → ℝ ↦ monomialTerm (c kStar) (θ' kStar) p) :=
  sup'_eventuallyEq_of_strictMax (α := κ → ι → ℝ)
    (fun k θ' ↦ monomialTerm (c k) (θ' k) p)
    (fun k ↦ continuousAt_monomialTerm_exponent (c k) k p hp θ) hmax

namespace MonomialMaxFamily

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- **Active-branch input derivative**: when `p` is strictly positive and `kStar` uniquely attains
the strict maximum at `(p, l)`, the partial derivative of `M.eval · l` with respect to `p j₀` is
`M.eval p l * M.exponent kStar l j₀ * (p j₀)⁻¹`. -/
theorem hasDerivAt_eval_input_of_strictMax [DecidableEq ι] (M : MonomialMaxFamily κ ι)
    {p : ι → ℝ} (hp : ∀ j, 0 < p j) (l : ι) {kStar : κ}
    (hmax : ∀ k ≠ kStar,
      monomialTerm (M.coeff k l) (M.exponent k l) p <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) p) (j₀ : ι) :
    HasDerivAt (fun x : ℝ ↦ M.eval (Function.update p j₀ x) l)
      (M.eval p l * M.exponent kStar l j₀ * (p j₀)⁻¹) (p j₀) := by
  have hcont : ∀ k : κ, ContinuousAt (fun x : ℝ ↦
      monomialTerm (M.coeff k l) (M.exponent k l) (Function.update p j₀ x)) (p j₀) :=
    fun k ↦ (hasDerivAt_monomialTerm_input (M.coeff k l) (M.exponent k l) p (hp j₀)).continuousAt
  have hmax' : ∀ k ≠ kStar,
      monomialTerm (M.coeff k l) (M.exponent k l) (Function.update p j₀ (p j₀)) <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) (Function.update p j₀ (p j₀)) := by
    simpa [Function.update_eq_self] using hmax
  have hev := sup'_eventuallyEq_of_strictMax
    (fun k x ↦ monomialTerm (M.coeff k l) (M.exponent k l) (Function.update p j₀ x)) hcont hmax'
  have hderiv := hasDerivAt_monomialTerm_input (M.coeff kStar l) (M.exponent kStar l) p (hp j₀)
  rw [← M.eval_eq_monomialTerm_of_strictMax p l hmax] at hderiv
  exact hderiv.congr_of_eventuallyEq hev

/-- **Active-branch exponent derivative**: when `p` is strictly positive and `kStar` uniquely
attains the strict maximum at `(p, l)`, perturbing the exponent `M.exponent k l j₀` gives local
derivative `M.eval p l * Real.log (p j₀)` if `k = kStar` and `0` if `k ≠ kStar`. -/
theorem hasDerivAt_eval_exponent_of_strictMax [DecidableEq κ] [DecidableEq ι]
    (M : MonomialMaxFamily κ ι) {p : ι → ℝ} (hp : ∀ j, 0 < p j) (l : ι) {kStar : κ}
    (hmax : ∀ k' ≠ kStar,
      monomialTerm (M.coeff k' l) (M.exponent k' l) p <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) p)
    (k : κ) (j₀ : ι) :
    HasDerivAt
      (fun t : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k' ↦ monomialTerm (M.coeff k' l)
          (if k' = k then Function.update (M.exponent k l) j₀ t else M.exponent k' l) p))
      (if k = kStar then M.eval p l * Real.log (p j₀) else 0) (M.exponent k l j₀) := by
  let f : κ → ℝ → ℝ := fun k' t ↦ monomialTerm (M.coeff k' l)
    (if k' = k then Function.update (M.exponent k l) j₀ t else M.exponent k' l) p
  have hcont : ∀ k' : κ, ContinuousAt (f k') (M.exponent k l j₀) := fun k' ↦ by
    rcases eq_or_ne k' k with rfl | hk'
    · rw [show f k' = fun t ↦
          monomialTerm (M.coeff k' l) (Function.update (M.exponent k' l) j₀ t) p from
        funext fun t ↦ by simp [f]]
      exact (hasDerivAt_monomialTerm_exponent (M.coeff k' l) (M.exponent k' l) p
        (hp j₀)).continuousAt
    · rw [show f k' = fun _ ↦ monomialTerm (M.coeff k' l) (M.exponent k' l) p from
        funext fun t ↦ by simp [f, hk']]
      exact continuousAt_const
  have hspec : ∀ m : κ, f m (M.exponent k l j₀) =
      monomialTerm (M.coeff m l) (M.exponent m l) p := fun m ↦ by
    rcases eq_or_ne m k with rfl | hm <;> simp [f, Function.update_eq_self, *]
  have hev := sup'_eventuallyEq_of_strictMax f hcont
    (fun k' hk' ↦ by simpa only [hspec] using hmax k' hk')
  split_ifs with hk
  · subst hk
    rw [M.eval_eq_monomialTerm_of_strictMax p l hmax]
    have hderiv : HasDerivAt (f k)
        (monomialTerm (M.coeff k l) (M.exponent k l) p * Real.log (p j₀))
        (M.exponent k l j₀) := by
      simpa [f] using hasDerivAt_monomialTerm_exponent (M.coeff k l) (M.exponent k l) p (hp j₀)
    exact hderiv.congr_of_eventuallyEq hev
  · have hconst : HasDerivAt (f kStar) 0 (M.exponent k l j₀) := by
      simpa [f, Ne.symm hk] using hasDerivAt_const (M.exponent k l j₀)
        (monomialTerm (M.coeff kStar l) (M.exponent kStar l) p)
    exact hconst.congr_of_eventuallyEq hev

/-- **Active-branch coefficient derivative**: when `kStar` uniquely attains the strict maximum
at `(p, l)`, perturbing the coefficient `M.coeff k l` gives local derivative
`∏ j : ι, p j ^ M.exponent kStar l j` if `k = kStar` and `0` if `k ≠ kStar`. -/
theorem hasDerivAt_eval_coeff_of_strictMax [DecidableEq κ]
    (M : MonomialMaxFamily κ ι) (p : ι → ℝ) (l : ι) {kStar : κ}
    (hmax : ∀ k' ≠ kStar,
      monomialTerm (M.coeff k' l) (M.exponent k' l) p <
        monomialTerm (M.coeff kStar l) (M.exponent kStar l) p)
    (k : κ) :
    HasDerivAt
      (fun x : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k' ↦ monomialTerm (if k' = k then x else M.coeff k' l) (M.exponent k' l) p))
      (if k = kStar then ∏ j : ι, p j ^ M.exponent kStar l j else 0) (M.coeff k l) := by
  let f : κ → ℝ → ℝ := fun k' x ↦
    monomialTerm (if k' = k then x else M.coeff k' l) (M.exponent k' l) p
  have hcont : ∀ k' : κ, ContinuousAt (f k') (M.coeff k l) := fun k' ↦ by
    rcases eq_or_ne k' k with rfl | hk'
    · rw [show f k' = fun x ↦ monomialTerm x (M.exponent k' l) p from funext fun x ↦ by simp [f]]
      exact (hasDerivAt_monomialTerm_coeff (M.coeff k' l) (M.exponent k' l) p).continuousAt
    · rw [show f k' = fun _ ↦ monomialTerm (M.coeff k' l) (M.exponent k' l) p from
        funext fun x ↦ by simp [f, hk']]
      exact continuousAt_const
  have hspec : ∀ m : κ, f m (M.coeff k l) =
      monomialTerm (M.coeff m l) (M.exponent m l) p := fun m ↦ by
    rcases eq_or_ne m k with rfl | hm <;> simp [f, *]
  have hev := sup'_eventuallyEq_of_strictMax f hcont
    (fun k' hk' ↦ by simpa only [hspec] using hmax k' hk')
  split_ifs with hk
  · subst hk
    have hderiv : HasDerivAt (f k) (∏ j : ι, p j ^ M.exponent k l j) (M.coeff k l) := by
      simpa [f] using hasDerivAt_monomialTerm_coeff (M.coeff k l) (M.exponent k l) p
    exact hderiv.congr_of_eventuallyEq hev
  · have hconst : HasDerivAt (f kStar) 0 (M.coeff k l) := by
      simpa [f, Ne.symm hk] using hasDerivAt_const (M.coeff k l)
        (monomialTerm (M.coeff kStar l) (M.exponent kStar l) p)
    exact hconst.congr_of_eventuallyEq hev

end MonomialMaxFamily

end AutodiffGraph

end PaperLib.Optimization
