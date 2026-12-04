module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomial-Exact Quadrature Remainder Bounds in Banach Spaces

Banach-space quadrature error bounds for finite weighted quadrature rules on `[a, b]` that integrate
all real polynomials of degree strictly less than `p` (`p ≥ 1`) exactly, proved under standard Lean
axioms via Hahn–Banach duality and Taylor's theorem with Lagrange remainder:

1. **Weighted quadrature sums and polynomial exactness**: `Quadrature.weightedQuadSum` for
   `∑ c, w c • f (t c)` in a real normed space `E`, and `Quadrature.IsExactOnPolyDegree` for
   degree-`< p` polynomial exactness on `a..b` (with monomial equivalence
   `Quadrature.isExactOnPolyDegree_iff_pow`).
2. **Banach-space Taylor remainder bound**:
   `Quadrature.norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree`, bounding
   `‖weightedQuadSum w t f - ∫ x in a..b, f x‖` by
   `((b - a) ^ p / p!) * ((b - a) + ∑ c, |w c|) * M` whenever `f` is `C^p` on `[a, b]` with
   `‖iteratedDeriv p f ξ‖ ≤ M` on `[a, b]` and all nodes lie in `[a, b]`.
3. **Specialization to `[0, Δt]`**: `Quadrature.norm_sub_weightedQuadSum_zero_le`, yielding the
   `((1 + (∑ c, |w c|) / Δt) / p!) * Δt ^ (p + 1) * M` error bound for `0 < Δt`.
4. **Non-vacuity and order-sharpness witnesses**: midpoint rule on `[0, Δt]` (`p = 2`), trapezoidal
   rule on `[a, b]` (`p = 2`), and monomial test functions `x ↦ x ^ p` exhibiting sharp
   `O(Δt ^ (p + 1))` scaling.

## Main declarations

* `Quadrature.weightedQuadSum`, `Quadrature.weightedQuadSum_def`,
  `Quadrature.weightedQuadSum_apply`, `Quadrature.weightedQuadSum_zero`,
  `Quadrature.weightedQuadSum_sub`, `Quadrature.norm_weightedQuadSum_le`.
* `Quadrature.IsExactOnPolyDegree`, `Quadrature.isExactOnPolyDegree_def`,
  `Quadrature.isExactOnPolyDegree_iff`, `Quadrature.isExactOnPolyDegree_iff_pow`,
  `Quadrature.isExactOnPolyDegree_mono`.
* `Quadrature.norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree`,
  `Quadrature.norm_sub_weightedQuadSum_zero_le`.
* `Quadrature.isExactOnPolyDegree_midpoint_zero`,
  `Quadrature.not_isExactOnPolyDegree_three_midpoint_zero`, `Quadrature.norm_sub_midpoint_zero_le`,
  `Quadrature.isExactOnPolyDegree_trapezoid`, `Quadrature.norm_sub_trapezoid_le`,
  `Quadrature.iteratedDeriv_pow_self`, `Quadrature.norm_sub_weightedQuadSum_pow_zero_le`,
  `Quadrature.abs_sub_leftEndpoint_pow_one_zero`.
-/

public section

noncomputable section

namespace Quadrature

open scoped Polynomial

/-! ### Weighted quadrature sums and polynomial exactness -/

/-- Weighted quadrature sum `∑ c, w c • f (t c)` in a real normed space `E`. -/
@[expose] def weightedQuadSum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (t : ι → ℝ) (f : ℝ → E) : E :=
  ∑ c : ι, w c • f (t c)

/-- Unapplied definitional unfolding of `Quadrature.weightedQuadSum`. -/
theorem weightedQuadSum_def {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (t : ι → ℝ) :
    weightedQuadSum (E := E) w t = fun f ↦ ∑ c : ι, w c • f (t c) := rfl

/-- Pointwise evaluation of `Quadrature.weightedQuadSum`. -/
theorem weightedQuadSum_apply {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (t : ι → ℝ) (f : ℝ → E) :
    weightedQuadSum w t f = ∑ c : ι, w c • f (t c) := rfl

/-- Evaluation of `Quadrature.weightedQuadSum` on the zero function. -/
@[simp, grind =]
theorem weightedQuadSum_zero {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (t : ι → ℝ) :
    weightedQuadSum (E := E) w t 0 = 0 := by
  simp [weightedQuadSum_apply]

/-- Linearity of `Quadrature.weightedQuadSum` under subtraction of integrands. -/
theorem weightedQuadSum_sub {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (t : ι → ℝ) (f g : ℝ → E) :
    weightedQuadSum w t (fun x ↦ f x - g x) = weightedQuadSum w t f - weightedQuadSum w t g := by
  simp only [weightedQuadSum_apply, smul_sub, Finset.sum_sub_distrib]

/-- Norm bound for `Quadrature.weightedQuadSum` from a uniform bound at the quadrature nodes. -/
theorem norm_weightedQuadSum_le {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w t : ι → ℝ} {f : ℝ → E} {B : ℝ}
    (hf : ∀ c : ι, ‖f (t c)‖ ≤ B) :
    ‖weightedQuadSum w t f‖ ≤ (∑ c : ι, |w c|) * B := by
  rw [weightedQuadSum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf c) (abs_nonneg _)

/-- Polynomial exactness of order `p` on `a..b`: the rule `(w, t)` integrates every real
polynomial `P` with `P.degree < p` exactly over `a..b`. -/
@[expose] def IsExactOnPolyDegree {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ) (t : ι → ℝ)
    (p : ℕ) : Prop :=
  ∀ P : ℝ[X], P.degree < p → ∑ c : ι, w c * P.eval (t c) = ∫ x in a..b, P.eval x

/-- Definitional unfolding of `Quadrature.IsExactOnPolyDegree`. -/
theorem isExactOnPolyDegree_def {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ) (t : ι → ℝ)
    (p : ℕ) :
    IsExactOnPolyDegree a b w t p =
      (∀ P : ℝ[X], P.degree < p → ∑ c : ι, w c * P.eval (t c) = ∫ x in a..b, P.eval x) := rfl

/-- Characterization of `Quadrature.IsExactOnPolyDegree`. -/
theorem isExactOnPolyDegree_iff {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ) (t : ι → ℝ)
    (p : ℕ) :
    IsExactOnPolyDegree a b w t p ↔
      ∀ P : ℝ[X], P.degree < p → ∑ c : ι, w c * P.eval (t c) = ∫ x in a..b, P.eval x :=
  Iff.rfl

private theorem poly_eval_contDiff (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ P.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using P.contDiff_aeval (𝕜 := ℝ) n

/-- Monomial characterization of `Quadrature.IsExactOnPolyDegree`: exactness on polynomials of
degree `< p` is equivalent to exactness on `x ^ k` for all `k < p`. -/
theorem isExactOnPolyDegree_iff_pow {ι : Type*} [Fintype ι] {a b : ℝ} {w t : ι → ℝ} {p : ℕ} :
    IsExactOnPolyDegree a b w t p ↔
      ∀ k : ℕ, k < p → ∑ c : ι, w c * (t c) ^ k = ∫ x in a..b, x ^ k := by
  constructor
  · intro h k hk
    have hdeg : ((Polynomial.X : ℝ[X]) ^ k).degree < p := by
      rw [Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hk
    have h1 := h ((Polynomial.X : ℝ[X]) ^ k) hdeg
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h1
  · intro hpow P hdeg
    have hmem : ∀ k ∈ P.support, k < p := by
      intro k hk
      have hle : (k : WithBot ℕ) ≤ P.degree := Polynomial.le_degree_of_mem_supp k hk
      exact Nat.cast_lt.mp (lt_of_le_of_lt hle hdeg)
    have hP_eval : ∀ x : ℝ, P.eval x = ∑ k ∈ P.support, P.coeff k * x ^ k :=
      fun x ↦ Polynomial.eval_eq_sum
    have hlhs : ∑ c : ι, w c * P.eval (t c) =
        ∑ k ∈ P.support, P.coeff k * ∑ c : ι, w c * (t c) ^ k := by
      simp_rw [hP_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_left_comm (w _)]
    have hrhs : ∫ x in a..b, P.eval x = ∑ k ∈ P.support, P.coeff k * ∫ x in a..b, x ^ k := by
      simp_rw [hP_eval]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous fun x : ℝ ↦ P.coeff k * x ^ k).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hpow k (hmem k hk)]

/-- Monotonicity of `Quadrature.IsExactOnPolyDegree` with respect to the degree bound. -/
theorem isExactOnPolyDegree_mono {ι : Type*} [Fintype ι] {a b : ℝ} {w t : ι → ℝ} {p q : ℕ}
    (hqp : q ≤ p) (hp : IsExactOnPolyDegree a b w t p) :
    IsExactOnPolyDegree a b w t q := fun P hdeg ↦
  hp P (lt_of_lt_of_le hdeg (Nat.cast_le.mpr hqp))

/-! ### Taylor remainder error bounds for polynomial-exact quadrature -/

private theorem scalar_taylor_lagrange_bound {g : ℝ → ℝ} {a b M : ℝ} {p : ℕ}
    (hab : a < b) (hp : 1 ≤ p) (hg : ContDiffOn ℝ p g (Set.Icc a b))
    (hM : ∀ ξ ∈ Set.Ioo a b, |iteratedDeriv p g ξ| ≤ M) (hM₀ : 0 ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - taylorWithinEval g (p - 1) (Set.Icc a b) a x| ≤
      ((b - a) ^ p / (p.factorial : ℝ)) * M := by
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [taylorWithinEval_self, sub_self, abs_zero]
    positivity
  · set m : ℕ := p - 1
    have hmp : m + 1 = p := Nat.sub_add_cancel hp
    have hu_ax : Set.uIcc a x = Set.Icc a x := Set.uIcc_of_le hax.le
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hderiv_sub : ∀ k ≤ m,
        iteratedDerivWithin k g (Set.Icc a b) a = iteratedDerivWithin k g (Set.uIcc a x) a := by
      intro k hk
      have hkp : (k : WithTop ℕ∞) ≤ p := by exact_mod_cast (hk.trans (Nat.sub_le p 1))
      rw [hu_ax]
      exact (congrArg (fun L ↦ L (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hax) (uniqueDiffOn_Icc hab)
          (hg.of_le hkp) (Set.left_mem_Icc.mpr hax.le))).symm
    have htaylor_eq : taylorWithinEval g m (Set.Icc a b) a x =
        taylorWithinEval g m (Set.uIcc a x) a x := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hderiv_sub k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hg_u : ContDiffOn ℝ p g (Set.uIcc a x) := by
      rw [hu_ax]; exact hg.mono hsub
    have hg_m : ContDiffOn ℝ (m : WithTop ℕ∞) g (Set.uIcc a x) :=
      hg_u.of_le (by exact_mod_cast Nat.sub_le p 1)
    have hg_m_diff :
        DifferentiableOn ℝ (iteratedDerivWithin m g (Set.uIcc a x)) (Set.uIoo a x) := by
      have hm_lt : (m : WithTop ℕ∞) < p := by exact_mod_cast Nat.sub_lt hp Nat.zero_lt_one
      exact (hg_u.differentiableOn_iteratedDerivWithin hm_lt (uniqueDiffOn_uIcc hax.ne)).mono
        Set.Ioo_subset_Icc_self
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange hax.ne hg_m hg_m_diff
    rw [Set.uIoo_of_le hax.le] at hξ_mem
    have hξ_Ioo : ξ ∈ Set.Ioo a b := ⟨hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hx.2⟩
    have hnhds : Set.Icc a x ∈ nhds ξ := Icc_mem_nhds hξ_mem.1 hξ_mem.2
    have hderiv_eq : iteratedDerivWithin p g (Set.uIcc a x) ξ = iteratedDeriv p g ξ := by
      rw [hu_ax]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hax)
        (hg_u.contDiffAt (by rwa [hu_ax])) (Set.Ioo_subset_Icc_self hξ_mem)
    have hxa_nonneg : 0 ≤ x - a := sub_nonneg.mpr hax.le
    have hxa_le : x - a ≤ b - a := sub_le_sub_right hx.2 a
    calc |g x - taylorWithinEval g m (Set.Icc a b) a x|
        = |g x - taylorWithinEval g m (Set.uIcc a x) a x| := by rw [htaylor_eq]
      _ = |iteratedDerivWithin (m + 1) g (Set.uIcc a x) ξ * (x - a) ^ (m + 1) /
            ((m + 1).factorial : ℝ)| := by rw [hξ_eq]
      _ = (|iteratedDeriv p g ξ| * (x - a) ^ p) / (p.factorial : ℝ) := by
            rw [hmp, hderiv_eq, abs_div, abs_mul, abs_of_pos hfac_pos,
              abs_of_nonneg (pow_nonneg hxa_nonneg p)]
      _ ≤ (M * (b - a) ^ p) / (p.factorial : ℝ) := by
            gcongr
            exact hM ξ hξ_Ioo
      _ = ((b - a) ^ p / (p.factorial : ℝ)) * M := by ring

private theorem taylorWithinEval_is_poly (g : ℝ → ℝ) (m : ℕ) (s : Set ℝ) (a : ℝ) :
    ∃ P : ℝ[X], P.degree < (m + 1 : ℕ) ∧ ∀ x : ℝ, P.eval x = taylorWithinEval g m s a x := by
  let P : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k g s a) *
      (Polynomial.X - Polynomial.C a) ^ k
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (m + 1))).mpr fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    let Qk : ℝ[X] := Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDerivWithin k g s a) *
      (Polynomial.X - Polynomial.C a) ^ k
    have hnat : Qk.natDegree ≤ k := (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (lt_of_le_of_lt hnat hkm))
  · rw [taylor_within_apply, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, smul_eq_mul]
    ring

/-- **Polynomial-exact quadrature Taylor remainder bound**: if `a ≤ b`, `1 ≤ p`, every node
`t c` lies in `[a, b]`, the quadrature rule `(w, t)` is exact on real polynomials of degree `< p`,
and `f : ℝ → E` is `C^p` on `[a, b]` with `‖iteratedDeriv p f ξ‖ ≤ M` for all `ξ ∈ [a, b]`,
then the quadrature error is at most `((b - a) ^ p / p!) * ((b - a) + ∑ c, |w c|) * M`. -/
theorem norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b M : ℝ} {w t : ι → ℝ} {p : ℕ} {f : ℝ → E}
    (hab : a ≤ b) (hp : 1 ≤ p) (ht : ∀ c : ι, t c ∈ Set.Icc a b)
    (hexact : IsExactOnPolyDegree a b w t p)
    (hf : ContDiffOn ℝ p f (Set.Icc a b))
    (hM : ∀ ξ ∈ Set.Icc a b, ‖iteratedDeriv p f ξ‖ ≤ M) (hM₀ : 0 ≤ M) :
    ‖weightedQuadSum w t f - ∫ x in a..b, f x‖ ≤
      ((b - a) ^ p / (p.factorial : ℝ)) * ((b - a) + ∑ c : ι, |w c|) * M := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have htc : ∀ c : ι, t c = a := fun c ↦ le_antisymm (ht c).2 (ht c).1
    have hp_pos : (0 : WithBot ℕ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
    have hw_sum : ∑ c : ι, w c = 0 := by
      have h1 := hexact 1 (by simpa using hp_pos)
      simpa using h1
    have hq_zero : weightedQuadSum w t f = 0 := by
      simp [weightedQuadSum_apply, htc, ← Finset.sum_smul, hw_sum]
    have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
    rw [hq_zero, intervalIntegral.integral_same, sub_self, norm_zero, sub_self, zero_pow hp_ne]
    simp
  · set v : E := weightedQuadSum w t f - ∫ x in a..b, f x
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ v
    let g : ℝ → ℝ := fun x ↦ φ (f x)
    have hg : ContDiffOn ℝ p g (Set.Icc a b) := φ.contDiff.comp_contDiffOn hf
    have hf_int : IntervalIntegrable f MeasureTheory.volume a b :=
      hf.continuousOn.intervalIntegrable_of_Icc hab_lt.le
    have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
      hg.continuousOn.intervalIntegrable_of_Icc hab_lt.le
    have hφ_v : φ v = (∑ c : ι, w c * g (t c)) - ∫ x in a..b, g x := by
      simp only [v, map_sub, weightedQuadSum_apply, map_sum, map_smul, smul_eq_mul, g]
      rw [← φ.intervalIntegral_comp_comm hf_int]
    let T : ℝ → ℝ := fun x ↦ taylorWithinEval g (p - 1) (Set.Icc a b) a x
    obtain ⟨P, hP_deg, hP_eval⟩ := taylorWithinEval_is_poly g (p - 1) (Set.Icc a b) a
    have hP_deg' : P.degree < p := by
      rwa [Nat.sub_add_cancel hp] at hP_deg
    have hT_exact : ∑ c : ι, w c * T (t c) = ∫ x in a..b, T x := by
      have h := hexact P hP_deg'
      simpa only [hP_eval] using h
    have hT_cont : Continuous T := by
      have hT_eq : T = fun x ↦ P.eval x := funext fun x ↦ (hP_eval x).symm
      rw [hT_eq]
      exact (poly_eval_contDiff P 0).continuous
    have hT_int : IntervalIntegrable T MeasureTheory.volume a b :=
      hT_cont.intervalIntegrable _ _
    have hφ_split : φ v =
        (∑ c : ι, w c * (g (t c) - T (t c))) - ∫ x in a..b, (g x - T x) := by
      rw [intervalIntegral.integral_sub hg_int hT_int, hφ_v, ← hT_exact]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hg_deriv : ∀ ξ ∈ Set.Ioo a b, |iteratedDeriv p g ξ| ≤ M := by
      intro ξ hξ
      have hnhds : Set.Icc a b ∈ nhds ξ := Icc_mem_nhds hξ.1 hξ.2
      have hξ_Icc : ξ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hξ
      have hcomp := φ.iteratedFDerivWithin_comp_left (hf ξ hξ_Icc) (uniqueDiffOn_Icc hab_lt)
        hξ_Icc le_rfl
      have hg_w : iteratedDerivWithin p g (Set.Icc a b) ξ =
          φ (iteratedDerivWithin p f (Set.Icc a b) ξ) := by
        change (iteratedFDerivWithin ℝ p (φ ∘ f) (Set.Icc a b) ξ) (fun _ ↦ 1) =
          φ ((iteratedFDerivWithin ℝ p f (Set.Icc a b) ξ) (fun _ ↦ 1))
        rw [hcomp]
        rfl
      rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab_lt)
            (hg.contDiffAt hnhds) hξ_Icc,
        hg_w,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab_lt)
            (hf.contDiffAt hnhds) hξ_Icc,
        ← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hM ξ hξ_Icc) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    set R : ℝ := ((b - a) ^ p / (p.factorial : ℝ)) * M
    have hrem : ∀ x ∈ Set.Icc a b, |g x - T x| ≤ R := fun x hx ↦
      scalar_taylor_lagrange_bound hab_lt hp hg hg_deriv hM₀ hx
    have hsum_bound : |∑ c : ι, w c * (g (t c) - T (t c))| ≤ (∑ c : ι, |w c|) * R := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hrem (t c) (ht c)) (abs_nonneg _)
    have hint_bound : |∫ x in a..b, (g x - T x)| ≤ R * (b - a) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := R)
        (f := fun x ↦ g x - T x) fun x hx ↦ by
          rw [Set.uIoc_of_le hab_lt.le] at hx
          rw [Real.norm_eq_abs]
          exact hrem x (Set.Ioc_subset_Icc_self hx)
      rwa [abs_of_pos (sub_pos.mpr hab_lt)] at h
    have hv_norm : ‖v‖ = |φ v| := by
      have h := congrArg (fun z : ℝ ↦ |z|) hφ_eq
      simpa [abs_of_nonneg (norm_nonneg v)] using h.symm
    calc ‖v‖ = |φ v| := hv_norm
      _ = |(∑ c : ι, w c * (g (t c) - T (t c))) - ∫ x in a..b, (g x - T x)| := by rw [hφ_split]
      _ ≤ |∑ c : ι, w c * (g (t c) - T (t c))| + |∫ x in a..b, (g x - T x)| := abs_sub _ _
      _ ≤ (∑ c : ι, |w c|) * R + R * (b - a) := add_le_add hsum_bound hint_bound
      _ = ((b - a) ^ p / (p.factorial : ℝ)) * ((b - a) + ∑ c : ι, |w c|) * M := by
            simp only [R]; ring

/-- Specialization of `Quadrature.norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree` to the
interval `[0, Δt]` with `0 < Δt`. -/
theorem norm_sub_weightedQuadSum_zero_le
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Δt M : ℝ} {w t : ι → ℝ} {p : ℕ} {f : ℝ → E}
    (hΔt : 0 < Δt) (hp : 1 ≤ p) (ht : ∀ c : ι, t c ∈ Set.Icc 0 Δt)
    (hexact : IsExactOnPolyDegree 0 Δt w t p)
    (hf : ContDiffOn ℝ p f (Set.Icc 0 Δt))
    (hM : ∀ ξ ∈ Set.Icc 0 Δt, ‖iteratedDeriv p f ξ‖ ≤ M) (hM₀ : 0 ≤ M) :
    ‖weightedQuadSum w t f - ∫ x in (0 : ℝ)..Δt, f x‖ ≤
      ((1 + (∑ c : ι, |w c|) / Δt) / (p.factorial : ℝ)) * Δt ^ (p + 1) * M := by
  have h := norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree hΔt.le hp ht hexact hf hM hM₀
  refine h.trans_eq ?_
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  simp only [sub_zero]
  field_simp [hΔt_ne]
  ring

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: the 1-point midpoint rule on `[0, Δt]` (`w = Δt`, `t = Δt / 2`) is exact on
real polynomials of degree `< 2`. -/
theorem isExactOnPolyDegree_midpoint_zero {Δt : ℝ} :
    IsExactOnPolyDegree (0 : ℝ) Δt (fun _ : Fin 1 ↦ Δt) (fun _ : Fin 1 ↦ Δt / 2) 2 := by
  rw [isExactOnPolyDegree_iff_pow]
  intro k hk
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp
  · simp only [pow_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero]
    ring

/-- Negative witness: for `0 < Δt`, the 1-point midpoint rule on `[0, Δt]` is not exact on
polynomials of degree `< 3` (`x ^ 2`). -/
theorem not_isExactOnPolyDegree_three_midpoint_zero {Δt : ℝ} (hΔt : 0 < Δt) :
    ¬ IsExactOnPolyDegree (0 : ℝ) Δt (fun _ : Fin 1 ↦ Δt) (fun _ : Fin 1 ↦ Δt / 2) 3 := by
  intro hexact
  have h2 := isExactOnPolyDegree_iff_pow.mp hexact 2 (by decide)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h2
  rw [integral_pow] at h2
  norm_num at h2
  have hpos : 0 < Δt ^ 3 := pow_pos hΔt 3
  linarith

/-- Concrete error bound for the 1-point midpoint rule on `[0, Δt]` (`0 < Δt`) applied to
`C^2` Banach-space functions: `‖Δt • f (Δt / 2) - ∫ x in 0..Δt, f x‖ ≤ Δt ^ 3 * M`. -/
theorem norm_sub_midpoint_zero_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Δt M : ℝ} {f : ℝ → E} (hΔt : 0 < Δt)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Δt))
    (hM : ∀ ξ ∈ Set.Icc 0 Δt, ‖iteratedDeriv 2 f ξ‖ ≤ M) (hM₀ : 0 ≤ M) :
    ‖Δt • f (Δt / 2) - ∫ x in (0 : ℝ)..Δt, f x‖ ≤ Δt ^ 3 * M := by
  have ht : ∀ _ : Fin 1, Δt / 2 ∈ Set.Icc (0 : ℝ) Δt := fun _ ↦ ⟨by linarith, by linarith⟩
  have h := norm_sub_weightedQuadSum_zero_le hΔt (by decide : 1 ≤ 2) ht
    isExactOnPolyDegree_midpoint_zero hf hM hM₀
  simp only [weightedQuadSum_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, abs_of_pos hΔt] at h
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  refine h.trans_eq ?_
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfac]
  field_simp [hΔt_ne]
  ring

/-- Positive witness: the 2-point trapezoidal rule on `[a, b]` (`a ≤ b`) is exact on real
polynomials of degree `< 2`. -/
theorem isExactOnPolyDegree_trapezoid {a b : ℝ} :
    IsExactOnPolyDegree a b ![(b - a) / 2, (b - a) / 2] ![a, b] 2 := by
  rw [isExactOnPolyDegree_iff_pow]
  intro k hk
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, integral_id]; ring

/-- Concrete error bound for the 2-point trapezoidal rule on `[a, b]` (`a ≤ b`) applied to
`C^2` Banach-space functions:
`‖((b - a) / 2) • f a + ((b - a) / 2) • f b - ∫ x in a..b, f x‖ ≤ (b - a) ^ 3 * M`. -/
theorem norm_sub_trapezoid_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b M : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hM : ∀ ξ ∈ Set.Icc a b, ‖iteratedDeriv 2 f ξ‖ ≤ M) (hM₀ : 0 ≤ M) :
    ‖((b - a) / 2) • f a + ((b - a) / 2) • f b - ∫ x in a..b, f x‖ ≤ (b - a) ^ 3 * M := by
  have ht : ∀ c : Fin 2, (![a, b] : Fin 2 → ℝ) c ∈ Set.Icc a b := fun c ↦ by
    fin_cases c <;> simp [hab]
  have h := norm_sub_weightedQuadSum_le_of_isExactOnPolyDegree hab (by decide : 1 ≤ 2) ht
    isExactOnPolyDegree_trapezoid hf hM hM₀
  have hab0 : 0 ≤ (b - a) / 2 := by linarith
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  simp only [weightedQuadSum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_of_nonneg hab0, hfac] at h
  exact h.trans_eq (by ring)

/-- The `p`-th iterated derivative of the monomial `x ↦ x ^ p` equals `p!` identically. -/
theorem iteratedDeriv_pow_self (p : ℕ) (ξ : ℝ) :
    iteratedDeriv p (fun x : ℝ ↦ x ^ p) ξ = (p.factorial : ℝ) := by
  induction p generalizing ξ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun x : ℝ ↦ x ^ (n + 1)) = fun x : ℝ ↦ ((n + 1 : ℝ)) * x ^ n := by
      ext x
      simp
    rw [hderiv, iteratedDeriv_const_mul_field, ih ξ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

/-- Sharpness witness on monomials `f(x) = x ^ p`: for any degree-`< p` exact rule on `[0, Δt]`
(`0 < Δt`, `1 ≤ p`), `norm_sub_weightedQuadSum_zero_le` yields the `O(Δt ^ (p + 1))` bound
`(1 + (∑ c, |w c|) / Δt) * Δt ^ (p + 1)`. -/
theorem norm_sub_weightedQuadSum_pow_zero_le
    {ι : Type*} [Fintype ι] {Δt : ℝ} {w t : ι → ℝ} {p : ℕ}
    (hΔt : 0 < Δt) (hp : 1 ≤ p) (ht : ∀ c : ι, t c ∈ Set.Icc 0 Δt)
    (hexact : IsExactOnPolyDegree 0 Δt w t p) :
    ‖weightedQuadSum w t (fun x : ℝ ↦ x ^ p) - ∫ x in (0 : ℝ)..Δt, x ^ p‖ ≤
      (1 + (∑ c : ι, |w c|) / Δt) * Δt ^ (p + 1) := by
  have hf : ContDiffOn ℝ p (fun x : ℝ ↦ x ^ p) (Set.Icc 0 Δt) :=
    (contDiff_id.pow p).contDiffOn
  have hM : ∀ ξ ∈ Set.Icc (0 : ℝ) Δt,
      ‖iteratedDeriv p (fun x : ℝ ↦ x ^ p) ξ‖ ≤ (p.factorial : ℝ) :=
    fun ξ _ ↦ by rw [iteratedDeriv_pow_self, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h := norm_sub_weightedQuadSum_zero_le hΔt hp ht hexact hf hM (Nat.cast_nonneg _)
  have hfac_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  refine h.trans_eq ?_
  field_simp [hfac_ne]

/-- Exact error of the 1-point left-endpoint rule (`w = Δt`, `t = 0`, exact for `p = 1`) on
`f(x) = x`: the residual equals `Δt ^ 2 / 2`, confirming `O(Δt ^ (p + 1))` scaling optimality. -/
theorem abs_sub_leftEndpoint_pow_one_zero (Δt : ℝ) :
    |weightedQuadSum (fun _ : Fin 1 ↦ Δt) (fun _ : Fin 1 ↦ (0 : ℝ)) (fun x : ℝ ↦ x) -
        ∫ x in (0 : ℝ)..Δt, x| =
      Δt ^ 2 / 2 := by
  simp only [weightedQuadSum_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, smul_eq_mul, mul_zero, integral_id, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_sub, abs_neg]
  exact abs_of_nonneg (by positivity)

end Quadrature
