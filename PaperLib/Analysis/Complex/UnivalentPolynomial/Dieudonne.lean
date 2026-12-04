module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Dieudonné's Univalence Criterion, Sharp Leading Coefficients, and Quadratic Disk Nonvanishing

This module develops foundational polynomial univalence infrastructure on the open unit disk
`Metric.ball (0 : ℂ) 1`. We define the bivariate divided-difference evaluation
`PaperLib.Polynomial.divDiff` of a complex polynomial, prove Dieudonné's univalence criterion in
both complex sphere and real trigonometric forms, establish the sharp upper bound $1 / N$ on the
degree-$N$ coefficient of a normalized injective polynomial together with critical-root equality on
the unit circle, prove the Cohn–Schur criterion characterizing real quadratics
$1 + \alpha w + \beta w^2$ without zeros in the open unit disk, and deduce the
Brannan–Cowling–Royster univalence criterion for real cubic polynomials.

## Main definitions

* `PaperLib.Polynomial.divDiff`: bivariate divided-difference evaluation
  $\sum_{k=0}^{\deg P} a_k \sum_{j=0}^{k-1} u^j v^{k-1-j}$ satisfying
  $(u - v) \Phi_P(u, v) = P(u) - P(v)$ and $\Phi_P(z, z) = P'(z)$.

## Main results

* `PaperLib.Polynomial.injOn_ball_iff_divDiff_ne_zero`,
  `PaperLib.Polynomial.isSchlicht_eval_iff_divDiff_ne_zero`,
  `PaperLib.Polynomial.injOn_ball_iff_trig`,
  `PaperLib.Polynomial.trigChordSum_pi_sub`,
  `PaperLib.Polynomial.isSchlicht_aeval_iff_trig`,
  `PaperLib.Polynomial.isSchlicht_aeval_iff_trig_Ioc`: Dieudonné's univalence criterion on the open
  unit disk in complex sphere and trigonometric forms, together with reflection symmetry and
  half-interval reduction for real polynomials.
* `PaperLib.Polynomial.norm_coeff_le_inv_of_injOn_ball`,
  `PaperLib.Polynomial.natDegree_eq_of_norm_coeff_eq_inv`,
  `PaperLib.Polynomial.norm_eq_one_of_isRoot_derivative_of_norm_coeff_eq_inv`,
  `PaperLib.Polynomial.norm_coeff_eq_inv_of_forall_isRoot_derivative_norm_eq_one`,
  `PaperLib.Polynomial.norm_coeff_eq_inv_iff_forall_isRoot_derivative_norm_eq_one`: sharp $1 / N$
  bound on the degree-$N$ coefficient and equivalence of equality with unit-circle location of all
  critical points.
* `PaperLib.Complex.forall_mem_ball_quadratic_ne_zero_iff`: Cohn–Schur unit-disk nonvanishing
  criterion $|\beta| \le 1 \wedge |\alpha| \le 1 + \beta$ for $1 + \alpha w + \beta w^2$,
  accompanied by concrete univalent and non-univalent quadratic benchmarks.
* `PaperLib.Polynomial.isSchlicht_aeval_cubic_iff`: Brannan–Cowling–Royster univalence criterion
  for real cubics $z + c_2 z^2 + c_3 z^3$ on the open unit disk $B(0, 1)$.

## References

* J. Dieudonné, *Recherches sur quelques problèmes relatifs aux polynômes et aux fonctions bornées
  d'une variable complexe*, Ann. Sci. Éc. Norm. Supér. (3) **48** (1931), 247–358.
  doi:10.24033/asens.812
* A. Cohn, *Über die Anzahl der Wurzeln einer algebraischen Gleichung in einem Kreise*,
  Math. Z. **14** (1922), 110–148. doi:10.1007/bf01215894
* I. Schur, *Über Potenzreihen, die im Innern des Einheitskreises beschränkt sind*,
  J. Reine Angew. Math. **147** (1917), 205–232. doi:10.1515/crll.1917.147.205
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, London Math. Soc. Monogr.
  (N.S.) **26**, Oxford University Press, 2002. doi:10.1093/oso/9780198534938.001.0001
-/

public section

open Filter Metric Set
open scoped Polynomial Real Topology

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Divided-difference bivariate evaluation -/

/-- Bivariate divided-difference evaluation of a complex polynomial `P`:
$\sum_{k=0}^{\deg P} P_k \sum_{j=0}^{k-1} u^j v^{k-1-j}$, agreeing with $(P(u) - P(v)) / (u - v)$
off the diagonal and with $P'(z)$ along the diagonal $u = v = z$. -/
noncomputable def divDiff (P : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)

/-- Definitional formula for `PaperLib.Polynomial.divDiff`. -/
theorem divDiff_def (P : ℂ[X]) (u v : ℂ) :
    divDiff P u v = ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j) := by
  rfl

private lemma divDiff_eq_sum_of_natDegree_le {P : ℂ[X]} {N : ℕ} (hN : P.natDegree ≤ N)
    (u v : ℂ) :
    divDiff P u v = ∑ k ∈ Finset.range (N + 1),
      P.coeff k * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j) := by
  rw [divDiff_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun k _ hnot ↦ ?_
  have hlt : P.natDegree < k := by
    rw [Finset.mem_range] at hnot
    omega
  rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

/-- Evaluating `PaperLib.Polynomial.divDiff` at `(0, 0)` extracts the linear coefficient
`P.coeff 1`. -/
@[grind =] theorem divDiff_zero_zero (P : ℂ[X]) : divDiff P 0 0 = P.coeff 1 := by
  rw [divDiff_eq_sum_of_natDegree_le (Nat.le_max_left P.natDegree 1)]
  have h1 : 1 ∈ Finset.range (max P.natDegree 1 + 1) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single_of_mem 1 h1]
  · simp
  · intro k _ hk1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · convert mul_zero (P.coeff k)
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [pow_zero, one_mul, zero_pow (by omega)]
      · rw [zero_pow hj0, zero_mul]

/-- Fundamental algebraic identity $(u - v) \Phi_P(u, v) = P(u) - P(v)$. -/
theorem mul_divDiff_eq_eval_sub_eval (P : ℂ[X]) (u v : ℂ) :
    (u - v) * divDiff P u v = P.eval u - P.eval v := by
  rw [divDiff_def, Finset.mul_sum, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    (u - v) * (P.coeff k * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j))
      = P.coeff k * ((u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)) := by ring
    _ = P.coeff k * (u ^ k - v ^ k) := by rw [(Commute.all u v).mul_geom_sum₂ k]
    _ = P.coeff k * u ^ k - P.coeff k * v ^ k := mul_sub _ _ _

/-- Diagonal evaluation of `PaperLib.Polynomial.divDiff` agrees with `P.derivative.eval z`. -/
@[simp, grind =] theorem divDiff_self (P : ℂ[X]) (z : ℂ) :
    divDiff P z z = P.derivative.eval z := by
  rw [divDiff_def]
  rcases eq_or_ne P.natDegree 0 with hdeg | hdeg
  · rw [eq_C_of_natDegree_eq_zero hdeg]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    rw [hm, Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hderiv_le : P.derivative.natDegree < m + 1 := by
      have := natDegree_derivative_le P
      omega
    rw [eval_eq_sum_range' hderiv_le]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [geom_sum₂_self, coeff_derivative]
    push_cast
    ring

/-- Symmetry of the divided difference: $\Phi_P(u, v) = \Phi_P(v, u)$. -/
theorem divDiff_comm (P : ℂ[X]) (u v : ℂ) : divDiff P u v = divDiff P v u := by
  simp only [divDiff_def, geom_sum₂_comm u v]

/-- The divided difference of a constant polynomial vanishes identically. -/
@[simp, grind =] theorem divDiff_C (c u v : ℂ) : divDiff (C c) u v = 0 := by
  rw [divDiff_def, natDegree_C]
  simp

/-- The divided difference of `X` is identically `1`. -/
@[simp, grind =] theorem divDiff_X (u v : ℂ) : divDiff (X : ℂ[X]) u v = 1 := by
  rw [divDiff_def, natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The divided difference of the zero polynomial vanishes identically. -/
@[simp, grind =] theorem divDiff_zero (u v : ℂ) : divDiff (0 : ℂ[X]) u v = 0 := by
  rw [← C_0, divDiff_C]

/-- The divided difference of `1` vanishes identically. -/
@[simp, grind =] theorem divDiff_one (u v : ℂ) : divDiff (1 : ℂ[X]) u v = 0 := by
  rw [← C_1, divDiff_C]

/-- Additivity of `PaperLib.Polynomial.divDiff` in the polynomial argument. -/
theorem divDiff_add (P Q : ℂ[X]) (u v : ℂ) :
    divDiff (P + Q) u v = divDiff P u v + divDiff Q u v := by
  rw [divDiff_eq_sum_of_natDegree_le ((natDegree_add_le P Q).trans le_rfl),
    divDiff_eq_sum_of_natDegree_le (le_max_left P.natDegree Q.natDegree),
    divDiff_eq_sum_of_natDegree_le (le_max_right P.natDegree Q.natDegree),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, add_mul]

/-- Scalar linearity of `PaperLib.Polynomial.divDiff` under multiplication by `C c`. -/
theorem divDiff_C_mul (c : ℂ) (P : ℂ[X]) (u v : ℂ) :
    divDiff (C c * P) u v = c * divDiff P u v := by
  rw [divDiff_eq_sum_of_natDegree_le (natDegree_C_mul_le c P), divDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, mul_assoc]

/-- Negation linearity of `PaperLib.Polynomial.divDiff` in the polynomial argument. -/
theorem divDiff_neg (P : ℂ[X]) (u v : ℂ) : divDiff (-P) u v = -divDiff P u v := by
  have h : -P = C (-1 : ℂ) * P := by simp
  rw [h, divDiff_C_mul, neg_one_mul]

/-- Subtraction linearity of `PaperLib.Polynomial.divDiff` in the polynomial argument. -/
theorem divDiff_sub (P Q : ℂ[X]) (u v : ℂ) :
    divDiff (P - Q) u v = divDiff P u v - divDiff Q u v := by
  rw [sub_eq_add_neg, divDiff_add, divDiff_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `PaperLib.Polynomial.divDiff` in the polynomial argument. -/
theorem divDiff_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (u v : ℂ) :
    divDiff (∑ i ∈ s, f i) u v = ∑ i ∈ s, divDiff (f i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, divDiff_add, ih, Finset.sum_insert ha]

/-- Divided difference of a monomial power `X ^ n`. -/
theorem divDiff_X_pow (n : ℕ) (u v : ℂ) :
    divDiff (X ^ n : ℂ[X]) u v = ∑ j ∈ Finset.range n, u ^ j * v ^ (n - 1 - j) := by
  rw [divDiff_def, natDegree_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hkn, zero_mul]
  · intro hn
    exact absurd (Finset.self_mem_range_succ n) hn

/-- Joint continuity of `(u, v) ↦ PaperLib.Polynomial.divDiff P u v` on `ℂ × ℂ`. -/
@[fun_prop]
theorem continuous_divDiff (P : ℂ[X]) : Continuous (fun p : ℂ × ℂ ↦ divDiff P p.1 p.2) := by
  simp only [divDiff_def]
  fun_prop

/-- Complex differentiability of `w ↦ PaperLib.Polynomial.divDiff P u (u * w)` for fixed `u : ℂ`.
-/
@[fun_prop]
theorem differentiable_divDiff_mul_right (P : ℂ[X]) (u : ℂ) :
    Differentiable ℂ (fun w ↦ divDiff P u (u * w)) := by
  simp only [divDiff_def]
  refine Differentiable.fun_sum fun k _ ↦ Differentiable.const_mul ?_ _
  refine Differentiable.fun_sum fun j _ ↦ Differentiable.const_mul ?_ _
  exact (differentiable_id.const_mul u).pow (k - 1 - j)

/-! ### Dieudonné's univalence criterion -/

private lemma divDiff_mul_ne_zero_of_ball_of_sphere {P : ℂ[X]} (h1 : P.coeff 1 ≠ 0)
    (hdiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      divDiff P z (ζ * z) ≠ 0)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    divDiff P z (w * z) ≠ 0 := by
  intro hzero
  let R₀ : ℝ := ‖z‖
  have hR₀_lt : R₀ < 1 := mem_ball_zero_iff.mp hz
  let F : ℂ × ℂ → ℂ := fun p ↦ divDiff P p.1 (p.2 * p.1)
  have hF_cont : Continuous F :=
    (continuous_divDiff P).comp (continuous_fst.prodMk (continuous_snd.mul continuous_fst))
  let K : Set (ℂ × ℂ) := (closedBall 0 R₀ ×ˢ closedBall 0 1) ∩ {p | F p = 0}
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R₀).prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
      (isClosed_eq hF_cont continuous_const)
  have hK_ne : K.Nonempty := ⟨(z, w), ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, hw⟩, hzero⟩⟩
  obtain ⟨⟨z_star, w_star⟩, ⟨⟨hz_cb, hw_cb⟩, hz_zero⟩, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_norm.comp continuous_fst).continuousOn
  have hz_lt_one : ‖z_star‖ < 1 := (mem_closedBall_zero_iff.mp hz_cb).trans_lt hR₀_lt
  have hz_ball : z_star ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt_one
  have hz_ne : z_star ≠ 0 := by
    rintro rfl
    change divDiff P 0 (w_star * 0) = 0 at hz_zero
    rw [mul_zero, divDiff_zero_zero] at hz_zero
    exact h1 hz_zero
  have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.mpr hz_ne
  have hsphere_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hcont_sphere : ContinuousOn (fun ζ : ℂ ↦ ‖divDiff P z_star (ζ * z_star)‖)
      (Metric.sphere 0 1) :=
    ((continuous_divDiff P).comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))).norm.continuousOn
  obtain ⟨ζ₀, hζ₀, hζ₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hsphere_ne hcont_sphere
  let m : ℝ := ‖divDiff P z_star (ζ₀ * z_star)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hdiv z_star hz_ball ζ₀ hζ₀)
  let Φ : ℝ × ℂ → ℂ := fun q ↦ divDiff P ((q.1 : ℂ) * z_star) (q.2 * ((q.1 : ℂ) * z_star))
  have hΦ_cont : Continuous Φ :=
    (continuous_divDiff P).comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).prodMk
        (continuous_snd.mul
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))
  let Cset : Set (ℝ × ℂ) := Set.Icc 0 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hC_uc : UniformContinuousOn Φ Cset :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).uniformContinuousOn_of_continuous
      hΦ_cont.continuousOn
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hC_uc (m / 2) (half_pos hm_pos)
  let ψ : ℝ → ℂ := fun s ↦ divDiff P ((s : ℂ) * z_star) (w_star * ((s : ℂ) * z_star))
  have hψ_cont : Continuous ψ :=
    (continuous_divDiff P).comp
      (((Complex.continuous_ofReal.mul continuous_const)).prodMk
        (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)))
  have hψ_one : ψ 1 = 0 := by simpa [ψ] using hz_zero
  obtain ⟨δ₂, hδ₂, hψ_lt⟩ :=
    Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := 1)) (m / 2) (half_pos hm_pos)
  let t : ℝ := max 0 (1 - min δ₁ δ₂ / 2)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_lt_one : t < 1 := max_lt zero_lt_one (by linarith [lt_min hδ₁ hδ₂])
  have ht_sub : 1 - t ≤ min δ₁ δ₂ / 2 := by
    have := le_max_right 0 (1 - min δ₁ δ₂ / 2)
    linarith
  have hdist_t1 : dist t 1 < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [lt_min hδ₁ hδ₂]
  let z' : ℂ := (t : ℂ) * z_star
  have hz'_norm : ‖z'‖ < ‖z_star‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
    exact mul_lt_of_lt_one_left hz_pos ht_lt_one
  have hz'_nz : ∀ w' ∈ Metric.closedBall (0 : ℂ) 1, divDiff P z' (w' * z') ≠ 0 := by
    intro w' hw' h0'
    have hmemK : (z', w') ∈ K :=
      ⟨⟨mem_closedBall_zero_iff.mpr (hz'_norm.le.trans (mem_closedBall_zero_iff.mp hz_cb)), hw'⟩,
        h0'⟩
    exact hz'_norm.not_ge (hmin hmemK)
  let g : ℂ → ℂ := fun w' ↦ (divDiff P z' (w' * z'))⁻¹
  have hg_diff : ∀ w' ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ g w' := by
    intro w' hw'
    have hd : DifferentiableAt ℂ (fun u : ℂ ↦ divDiff P z' (z' * u)) w' :=
      (differentiable_divDiff_mul_right P z') w'
    have hd' : DifferentiableAt ℂ (fun u : ℂ ↦ divDiff P z' (u * z')) w' := by
      simpa only [mul_comm z'] using hd
    exact hd'.inv (hz'_nz w' hw')
  have hg_dc : DiffContOnCl ℂ g (Metric.ball 0 1) := by
    refine ⟨fun w' hw' ↦ (hg_diff w' (ball_subset_closedBall hw')).differentiableWithinAt, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun w' hw' ↦ (hg_diff w' hw').continuousAt.continuousWithinAt
  have hg_front : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g ζ‖ ≤ (m / 2)⁻¹ := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro ζ hζ
    have htC : (t, ζ) ∈ Cset := ⟨⟨ht_nonneg, ht_lt_one.le⟩, hζ⟩
    have h1C : ((1 : ℝ), ζ) ∈ Cset := ⟨⟨zero_le_one, le_rfl⟩, hζ⟩
    have hdC : dist (t, ζ) (1, ζ) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist_t1.trans_le (min_le_left _ _)
    have hΦ_dist : dist (Φ (t, ζ)) (Φ (1, ζ)) < m / 2 := huc (t, ζ) htC (1, ζ) h1C hdC
    have hΦ1 : m ≤ ‖Φ (1, ζ)‖ := by
      have h1z : Φ (1, ζ) = divDiff P z_star (ζ * z_star) := by simp [Φ]
      rw [h1z]
      exact hζ₀_min hζ
    have hΦt : m / 2 ≤ ‖Φ (t, ζ)‖ := by
      rw [dist_eq_norm] at hΦ_dist
      have htri := norm_add_le (Φ (t, ζ)) (Φ (1, ζ) - Φ (t, ζ))
      rw [add_sub_cancel, norm_sub_rev] at htri
      linarith
    have hΦt_eq : Φ (t, ζ) = divDiff P z' (ζ * z') := rfl
    rw [hΦt_eq] at hΦt
    simp only [g, norm_inv]
    exact inv_anti₀ (half_pos hm_pos) hΦt
  have hw_cl : w_star ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hg_w : ‖g w_star‖ ≤ (m / 2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc hg_front hw_cl
  have hψ_w : ‖divDiff P z' (w_star * z')‖ < m / 2 := by
    have := hψ_lt (hdist_t1.trans_le (min_le_right _ _))
    rwa [hψ_one, dist_zero_right] at this
  have hpos_w : 0 < ‖divDiff P z' (w_star * z')‖ := norm_pos_iff.mpr (hz'_nz w_star hw_cb)
  have hg_gt : (m / 2)⁻¹ < ‖g w_star‖ := by
    simp only [g, norm_inv]
    exact inv_strictAnti₀ hpos_w hψ_w
  exact lt_irrefl _ (hg_w.trans_lt hg_gt)

/-- **Dieudonné's Univalence Criterion (injectivity form):** a polynomial $P \in \mathbb{C}[X]$
is injective on the open unit disk $B(0, 1)$ if and only if
$\Phi_P(z, \zeta z) \ne 0$ for all $z \in B(0, 1)$ and $\zeta \in S(0, 1)$. -/
theorem injOn_ball_iff_divDiff_ne_zero {P : ℂ[X]} :
    Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, divDiff P z (ζ * z) ≠ 0 := by
  constructor
  · intro hinj z hz ζ hζ hzero
    rcases eq_or_ne z 0 with rfl | hzne
    · rw [mul_zero, divDiff_zero_zero] at hzero
      have hderiv0 : deriv (fun w ↦ P.eval w) 0 = 0 := by
        rw [_root_.Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative]
        simp [hzero]
      exact TauCeti.deriv_ne_zero_of_injOn P.differentiableOn isOpen_ball hinj
        (mem_ball_self one_pos) hderiv0
    · rcases eq_or_ne ζ 1 with rfl | hζne
      · rw [one_mul, divDiff_self, ← _root_.Polynomial.deriv] at hzero
        exact TauCeti.deriv_ne_zero_of_injOn P.differentiableOn isOpen_ball hinj hz hzero
      · have hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hζ, one_mul]
          exact mem_ball_zero_iff.mp hz
        have hsub : P.eval z - P.eval (ζ * z) = 0 := by
          rw [← mul_divDiff_eq_eval_sub_eval, hzero, mul_zero]
        have heq : z = ζ * z := hinj hz hζz (sub_eq_zero.mp hsub)
        have hfac : (1 - ζ) * z = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hfac with h1ζ | hz0
        · exact hζne (sub_eq_zero.mp h1ζ).symm
        · exact hzne hz0
  · intro hdiv u hu v hv huv
    have h1 : P.coeff 1 ≠ 0 := by
      have h0 := hdiv 0 (mem_ball_self one_pos) 1 (mem_sphere_zero_iff_norm.mpr norm_one)
      rwa [mul_zero, divDiff_zero_zero] at h0
    by_contra hne
    change P.eval u = P.eval v at huv
    have hzero : divDiff P u v = 0 := by
      have hmul := mul_divDiff_eq_eval_sub_eval P u v
      rw [huv, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    rcases le_total ‖v‖ ‖u‖ with hvu | huv_norm
    · have hu0 : u ≠ 0 := by
        rintro rfl
        rw [norm_zero, norm_le_zero_iff] at hvu
        exact hne hvu.symm
      have hw : v / u ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div]
        exact div_le_one_of_le₀ hvu (norm_nonneg u)
      have hv_eq : v / u * u = v := div_mul_cancel₀ v hu0
      rw [← hv_eq] at hzero
      exact divDiff_mul_ne_zero_of_ball_of_sphere h1 hdiv hu hw hzero
    · have hv0 : v ≠ 0 := by
        rintro rfl
        rw [norm_zero, norm_le_zero_iff] at huv_norm
        exact hne huv_norm
      have hw : u / v ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_div]
        exact div_le_one_of_le₀ huv_norm (norm_nonneg v)
      have hu_eq : u / v * v = u := div_mul_cancel₀ u hv0
      rw [divDiff_comm, ← hu_eq] at hzero
      exact divDiff_mul_ne_zero_of_ball_of_sphere h1 hdiv hv hw hzero

/-- **Dieudonné's Univalence Criterion (`IsSchlicht` form):** a complex polynomial $P$ with
$P(0) = 0$ and $P'(0) = 1$ belongs to the normalized schlicht class $\mathcal{S}$ if and only if
$\Phi_P(z, \zeta z) \ne 0$ for all $z \in B(0, 1)$ and $\zeta \in S(0, 1)$. -/
theorem isSchlicht_eval_iff_divDiff_ne_zero {P : ℂ[X]} (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = 1) :
    Complex.IsSchlicht (fun z ↦ P.eval z) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, divDiff P z (ζ * z) ≠ 0 := by
  rw [Complex.isSchlicht_iff, injOn_ball_iff_divDiff_ne_zero]
  have heval0 : P.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, h0]
  have hderiv0 : deriv (fun z ↦ P.eval z) 0 = 1 := by
    rw [_root_.Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [h1]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨P.differentiableOn, h, heval0, hderiv0⟩⟩

private lemma exists_mem_Ioo_pi_exp_neg_two_mul_I_eq {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hne : ζ ≠ 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ζ = Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
  have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hexp : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hnorm, Complex.ofReal_one, one_mul] at h
  rcases lt_trichotomy (Complex.arg ζ) 0 with hlt | heq | hgt
  · refine ⟨-Complex.arg ζ / 2, ⟨by linarith, by linarith [Complex.neg_pi_lt_arg ζ]⟩, ?_⟩
    refine hexp.symm.trans ?_
    congr 1
    push_cast
    ring
  · exfalso
    rw [heq, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp
    exact hne hexp.symm
  · refine ⟨Real.pi - Complex.arg ζ / 2, ⟨by linarith [Complex.arg_le_pi ζ], by linarith⟩, ?_⟩
    have harg : -2 * Complex.I * ((Real.pi - Complex.arg ζ / 2 : ℝ) : ℂ) =
        (Complex.arg ζ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hexp]

/-- Symmetric chord expansion of `PaperLib.Polynomial.divDiff`: for every $\theta \in \mathbb{R}$
with $\sin\theta \ne 0$ and every $w \in \mathbb{C}$,
$\Phi_P(e^{-i\theta} w, e^{i\theta} w) =
\sum_{k=1}^{\deg P} P_k \frac{\sin(k\theta)}{\sin\theta} w^{k-1}$. -/
theorem divDiff_exp_neg_mul_exp_mul (P : ℂ[X]) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (w : ℂ) :
    divDiff P (Complex.exp (-Complex.I * (θ : ℂ)) * w)
        (Complex.exp (Complex.I * (θ : ℂ)) * w) =
      ∑ k ∈ Finset.Icc 1 P.natDegree,
        P.coeff k * ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * w ^ (k - 1) := by
  let e₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let e₂ : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  rw [divDiff_comm, divDiff_def]
  have hsub_range : Finset.Icc 1 P.natDegree ⊆ Finset.range (P.natDegree + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub_range]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have he_diff : e₁ - e₂ = 2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      dsimp only [e₁, e₂]
      rw [show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring,
        show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
      ring_nf; rw [Complex.I_sq]; ring
    have he_pow_diff : e₁ ^ k - e₂ ^ k = 2 * Complex.I * (Real.sin (k * θ) : ℂ) := by
      have hp1 : e₁ ^ k = Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [e₁]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hp2 : e₂ ^ k = Complex.exp (-(((k * θ : ℝ) : ℂ) * Complex.I)) := by
        dsimp only [e₂]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hp1, hp2, Complex.ofReal_sin, Complex.sin,
        show -((k * θ : ℝ) : ℂ) * Complex.I = -(((k * θ : ℝ) : ℂ) * Complex.I) by ring]
      ring_nf; rw [Complex.I_sq]; ring
    have hgeom : (∑ j ∈ Finset.range k, e₁ ^ j * e₂ ^ (k - 1 - j)) =
        ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) := by
      have hmul := (Commute.all e₁ e₂).mul_geom_sum₂ k
      rw [he_diff, he_pow_diff] at hmul
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne)
      rw [hmul, Complex.ofReal_div]
      field_simp [hsin_ne]
    have hinner : (∑ j ∈ Finset.range k, (e₁ * w) ^ j * (e₂ * w) ^ (k - 1 - j)) =
        w ^ (k - 1) * ∑ j ∈ Finset.range k, e₁ ^ j * e₂ ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_eq : j + (k - 1 - j) = k - 1 := by omega
      calc
        (e₁ * w) ^ j * (e₂ * w) ^ (k - 1 - j)
          = (w ^ j * w ^ (k - 1 - j)) * (e₁ ^ j * e₂ ^ (k - 1 - j)) := by
              rw [mul_pow, mul_pow]; ring
        _ = w ^ (k - 1) * (e₁ ^ j * e₂ ^ (k - 1 - j)) := by rw [← pow_add, hj_eq]
    rw [hinner, hgeom]; ring
  · intro k hk hnot
    have hk0 : k = 0 := by
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot; omega
    subst hk0; simp

private lemma divDiff_exp_trig (P : ℂ[X]) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (z : ℂ) :
    divDiff P (z * Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (-2 * Complex.I * (θ : ℂ)) * (z * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∑ k ∈ Finset.Icc 1 P.natDegree,
        P.coeff k * ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * z ^ (k - 1) := by
  have hprod : Complex.exp (-2 * Complex.I * (θ : ℂ)) * (z * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) * z := by
    calc
      Complex.exp (-2 * Complex.I * (θ : ℂ)) * (z * Complex.exp (Complex.I * (θ : ℂ)))
        = (Complex.exp (-2 * Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * z := by
            ring
      _ = Complex.exp (-2 * Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ)) * z := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-Complex.I * (θ : ℂ)) * z := by congr 2; ring
  rw [hprod, divDiff_comm, mul_comm z,
    divDiff_exp_neg_mul_exp_mul P (Real.sin_pos_of_mem_Ioo hθ).ne' z]

/-- **Dieudonné's Univalence Criterion (trigonometric form for complex polynomials):** a polynomial
$P \in \mathbb{C}[X]$ is injective on $B(0, 1)$ if and only if $P'(z) \ne 0$ on $B(0, 1)$ and
$\sum_{k=1}^{\deg P} P_k \frac{\sin(k\theta)}{\sin\theta} z^{k-1} \ne 0$ for all
$\theta \in (0, \pi)$ and $z \in B(0, 1)$. -/
theorem injOn_ball_iff_trig {P : ℂ[X]} :
    Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, P.derivative.eval z ≠ 0) ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (∑ k ∈ Finset.Icc 1 P.natDegree,
            P.coeff k * ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * z ^ (k - 1)) ≠ 0 := by
  rw [injOn_ball_iff_divDiff_ne_zero]
  constructor
  · intro hdiv
    refine ⟨fun z hz ↦ ?_, fun θ hθ z hz ↦ ?_⟩
    · have := hdiv z hz 1 (by simp)
      rwa [one_mul, divDiff_self] at this
    · rw [← divDiff_exp_trig P hθ z]
      have hw : z * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mem_ball_zero_iff.mp hz
      have hζ : Complex.exp (-2 * Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have : -2 * Complex.I * (θ : ℂ) = (((-2 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      exact hdiv _ hw _ hζ
  · rintro ⟨hderiv, htrig⟩ w hw ζ hζ
    rcases eq_or_ne ζ 1 with rfl | hζne
    · rw [one_mul, divDiff_self]
      exact hderiv w hw
    · obtain ⟨θ, hθ, rfl⟩ := exists_mem_Ioo_pi_exp_neg_two_mul_I_eq hζ hζne
      let z : ℂ := w * Complex.exp (-Complex.I * (θ : ℂ))
      have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hnorm : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
          have : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hnorm, mul_one]
        exact mem_ball_zero_iff.mp hw
      have hzw : z * Complex.exp (Complex.I * (θ : ℂ)) = w := by
        dsimp only [z]
        rw [mul_assoc, ← Complex.exp_add]
        have : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
      rw [← hzw, divDiff_exp_trig P hθ z]
      exact htrig θ hθ z hz

/-- Reflection symmetry $D_{P, \pi - \theta}(z) = D_{P, \theta}(-z)$ for the trigonometric
divided-difference polynomial of a real polynomial $P \in \mathbb{R}[X]$. -/
theorem trigChordSum_pi_sub (P : ℝ[X]) (θ : ℝ) (z : ℂ) :
    (∑ k ∈ Finset.Icc 1 P.natDegree,
      (((P.coeff k * Real.sin (k * (Real.pi - θ)) / Real.sin (Real.pi - θ) : ℝ) : ℂ) *
        z ^ (k - 1))) =
      ∑ k ∈ Finset.Icc 1 P.natDegree,
        (((P.coeff k * Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * (-z) ^ (k - 1)) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hsin_k : Real.sin (k * (Real.pi - θ)) = (-1 : ℝ) ^ (k - 1) * Real.sin (k * θ) := by
    rw [mul_sub, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have hpow : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    linarith [mul_comm ((-1 : ℝ) ^ k) (Real.sin (k * θ)),
      congrArg (· * Real.sin (k * θ)) hpow]
  have hreal :
      P.coeff k * Real.sin (k * (Real.pi - θ)) / Real.sin (Real.pi - θ) =
        (-1 : ℝ) ^ (k - 1) * (P.coeff k * Real.sin (k * θ) / Real.sin θ) := by
    rw [hsin_k, Real.sin_pi_sub]
    ring
  rw [hreal, neg_pow]
  push_cast
  ring

/-- **Dieudonné's Univalence Criterion (trigonometric form for real polynomials):** for
$P \in \mathbb{R}[X]$ with $P(0) = 0$ and $P'(0) = 1$, $z \mapsto P(z)$ belongs to the normalized
schlicht class $\mathcal{S}$ on $B(0, 1)$ if and only if $P'(z) \ne 0$ on $B(0, 1)$ and
$\sum_{k=1}^{\deg P} P_k \frac{\sin(k\theta)}{\sin\theta} z^{k-1} \ne 0$ for all
$\theta \in (0, \pi)$ and $z \in B(0, 1)$. -/
theorem isSchlicht_aeval_iff_trig {P : ℝ[X]} (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 1) :
    Complex.IsSchlicht (fun z : ℂ ↦ aeval z P) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (P.map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0) ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (∑ k ∈ Finset.Icc 1 P.natDegree,
            (((P.coeff k * Real.sin (k * θ) / Real.sin θ) : ℝ) : ℂ) * z ^ (k - 1)) ≠ 0 := by
  let Q : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hQ_eq : (fun z : ℂ ↦ aeval z P) = (fun z : ℂ ↦ Q.eval z) := by
    funext z
    exact (eval_map_algebraMap P z).symm
  have hQ0 : Q.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]; simp [Q, h0]
  have hQ1 : deriv (fun z ↦ Q.eval z) 0 = 1 := by
    rw [_root_.Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [Q, h1]
  have hsum : ∀ θ : ℝ, ∀ z : ℂ,
      (∑ k ∈ Finset.Icc 1 Q.natDegree,
        Q.coeff k * ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * z ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 1 P.natDegree,
        (((P.coeff k * Real.sin (k * θ) / Real.sin θ) : ℝ) : ℂ) * z ^ (k - 1) := by
    intro θ z
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_map]
    change (P.coeff k : ℂ) * ((Real.sin (k * θ) / Real.sin θ : ℝ) : ℂ) * z ^ (k - 1) = _
    push_cast; ring
  rw [hQ_eq, Complex.isSchlicht_iff, injOn_ball_iff_trig]
  simp_rw [hsum]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨Q.differentiableOn, h, hQ0, hQ1⟩⟩

/-- **Dieudonné's Univalence Criterion (half-interval trigonometric form for real polynomials):**
by reflection symmetry $D_{P, \pi - \theta}(z) = D_{P, \theta}(-z)$, a real polynomial
$P \in \mathbb{R}[X]$ with $P(0) = 0$ and $P'(0) = 1$ belongs to $\mathcal{S}$ if and only if
$P'(z) \ne 0$ on $B(0, 1)$ and $D_{P, \theta}(z) \ne 0$ for all $\theta \in (0, \pi / 2]$ and
$z \in B(0, 1)$. -/
theorem isSchlicht_aeval_iff_trig_Ioc {P : ℝ[X]} (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 1) :
    Complex.IsSchlicht (fun z : ℂ ↦ aeval z P) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (P.map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0) ∧
        ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (∑ k ∈ Finset.Icc 1 P.natDegree,
            (((P.coeff k * Real.sin (k * θ) / Real.sin θ) : ℝ) : ℂ) * z ^ (k - 1)) ≠ 0 := by
  rw [isSchlicht_aeval_iff_trig h0 h1]
  refine and_congr_right fun _ ↦ ⟨fun h θ hθ z hz ↦
    h θ ⟨hθ.1, hθ.2.trans_lt (half_lt_self Real.pi_pos)⟩ z hz, fun h θ hθ z hz ↦ ?_⟩
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact h θ ⟨hθ.1, hle⟩ z hz
  · have hsym := trigChordSum_pi_sub P (Real.pi - θ) z
    rw [sub_sub_cancel] at hsym
    rw [hsym]
    have hθ' : Real.pi - θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.2], by linarith⟩
    have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    exact h (Real.pi - θ) hθ' (-z) hneg

/-! ### Sharp leading-coefficient bound and critical-root equality -/

private lemma norm_derivative_roots_prod_mul_eq_one {P : ℂ[X]} {N : ℕ} (hN : 1 ≤ N)
    (hdeg : P.natDegree = N) (h1 : P.coeff 1 = 1) :
    (N : ℝ) * ‖P.coeff N‖ * (P.derivative.roots.map norm).prod = 1 := by
  have hp_ne : P ≠ 0 := by
    rintro rfl
    simp at h1
  have hderiv_eval0 : P.derivative.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [h1]
  have hlead_deriv : P.derivative.leadingCoeff = (N : ℂ) * P.coeff N := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have hd0 : P.derivative.natDegree = 0 := by
        have := natDegree_derivative_le P
        omega
      rw [leadingCoeff, hd0, coeff_derivative]
      push_cast
      ring
    · have hcoeffN_ne : P.coeff N ≠ 0 := by
        rw [← hdeg]
        exact leadingCoeff_ne_zero.mpr hp_ne
      have hd_coeff : P.derivative.coeff (N - 1) = (N : ℂ) * P.coeff N := by
        rw [coeff_derivative]
        have hN1 : N - 1 + 1 = N := by omega
        have hcast : ((N - 1 : ℕ) : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hN1
        rw [hN1, hcast, mul_comm]
      have hd_ne : P.derivative.coeff (N - 1) ≠ 0 := by
        rw [hd_coeff]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hcoeffN_ne
      have hd_deg : P.derivative.natDegree = N - 1 :=
        le_antisymm (hdeg ▸ natDegree_derivative_le P) (le_natDegree_of_ne_zero hd_ne)
      rw [leadingCoeff, hd_deg, hd_coeff]
  have hsplits := IsAlgClosed.splits P.derivative
  have hfac := hsplits.eq_prod_roots
  have heval := congrArg (eval 0) hfac
  rw [hderiv_eval0, eval_mul, eval_C, eval_multiset_prod] at heval
  have hnorm := congrArg norm heval
  rw [norm_one, norm_mul, hlead_deriv, norm_mul, Complex.norm_natCast, Multiset.norm_prod,
    Multiset.map_map, Multiset.map_map] at hnorm
  have hmap_eq : P.derivative.roots.map ((norm ∘ eval 0) ∘ fun a : ℂ ↦ X - C a) =
      P.derivative.roots.map norm := by
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp
  rw [hmap_eq] at hnorm
  exact hnorm.symm

private lemma one_le_norm_of_mem_roots_derivative_of_injOn {P : ℂ[X]}
    (hinj : Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1)) {r : ℂ}
    (hr : r ∈ P.derivative.roots) : 1 ≤ ‖r‖ := by
  by_contra hlt
  push Not at hlt
  have hmem : r ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
  have hroot : P.derivative.eval r = 0 := isRoot_of_mem_roots hr
  rw [← _root_.Polynomial.deriv] at hroot
  exact TauCeti.deriv_ne_zero_of_injOn P.differentiableOn isOpen_ball hinj hmem hroot

/-- **Sharp Leading-Coefficient Bound:** if $P \in \mathbb{C}[X]$ has degree at most $N \ge 1$,
satisfies $P'(0) = P_1 = 1$, and is injective on the open unit disk $B(0, 1)$, then
$|P_N| \le 1 / N$. -/
theorem norm_coeff_le_inv_of_injOn_ball {P : ℂ[X]} {N : ℕ} (hN : 1 ≤ N)
    (hdeg : P.natDegree ≤ N) (h1 : P.coeff 1 = 1)
    (hinj : Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1)) :
    ‖P.coeff N‖ ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne (P.coeff N) 0 with h0 | hne
  · rw [h0, norm_zero]
    positivity
  · have hdeg_eq : P.natDegree = N := le_antisymm hdeg (le_natDegree_of_ne_zero hne)
    have hprod_eq := norm_derivative_roots_prod_mul_eq_one hN hdeg_eq h1
    have hprod_ge : 1 ≤ (P.derivative.roots.map norm).prod := by
      refine Multiset.one_le_prod fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact one_le_norm_of_mem_roots_derivative_of_injOn hinj hr
    have hle : (N : ℝ) * ‖P.coeff N‖ ≤ 1 := by
      nlinarith [norm_nonneg (P.coeff N)]
    rwa [le_div_iff₀' hN_pos]

/-- Attaining $|P_N| = 1 / N$ for $N \ge 1$ under $\deg P \le N$ forces $\deg P = N$. -/
theorem natDegree_eq_of_norm_coeff_eq_inv {P : ℂ[X]} {N : ℕ} (hN : 1 ≤ N)
    (hdeg : P.natDegree ≤ N) (hcoeff : ‖P.coeff N‖ = 1 / (N : ℝ)) :
    P.natDegree = N := by
  refine le_antisymm hdeg (le_natDegree_of_ne_zero fun h0 ↦ ?_)
  rw [h0, norm_zero] at hcoeff
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  linarith

/-- **Critical-Root Equality:** if $P \in \mathbb{C}[X]$ has degree at most $N \ge 1$, satisfies
$P'(0) = P_1 = 1$, is injective on $B(0, 1)$, and attains the extremal leading-coefficient bound
$|P_N| = 1 / N$, then every root of $P'$ lies on the unit circle $|z| = 1$. -/
theorem norm_eq_one_of_isRoot_derivative_of_norm_coeff_eq_inv {P : ℂ[X]} {N : ℕ}
    (hN : 1 ≤ N) (hdeg : P.natDegree ≤ N) (h1 : P.coeff 1 = 1)
    (hinj : Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1))
    (hcoeff : ‖P.coeff N‖ = 1 / (N : ℝ)) {z : ℂ} (hz : P.derivative.IsRoot z) :
    ‖z‖ = 1 := by
  have hdeg_eq : P.natDegree = N := natDegree_eq_of_norm_coeff_eq_inv hN hdeg hcoeff
  have hprod_eq := norm_derivative_roots_prod_mul_eq_one hN hdeg_eq h1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcoeff, mul_one_div_cancel hN_ne, one_mul] at hprod_eq
  have hderiv_ne : P.derivative ≠ 0 := by
    intro h0
    have hderiv0 : P.derivative.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp [h1]
    rw [h0, eval_zero] at hderiv0
    exact zero_ne_one hderiv0
  have hz_mem : z ∈ P.derivative.roots := (mem_roots hderiv_ne).mpr hz
  let M : Multiset ℝ := P.derivative.roots.map norm
  have hx_mem : ‖z‖ ∈ M := Multiset.mem_map_of_mem norm hz_mem
  have hall_ge : ∀ x ∈ M, 1 ≤ x := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact one_le_norm_of_mem_roots_derivative_of_injOn hinj hr
  have herase_ge : 1 ≤ (M.erase ‖z‖).prod :=
    Multiset.one_le_prod fun y hy ↦ hall_ge y (Multiset.mem_of_mem_erase hy)
  have hcons : M.prod = ‖z‖ * (M.erase ‖z‖).prod := by
    rw [← Multiset.prod_cons, Multiset.cons_erase hx_mem]
  have hz_ge : 1 ≤ ‖z‖ := hall_ge ‖z‖ hx_mem
  change M.prod = 1 at hprod_eq
  nlinarith

/-- **Converse Critical-Root Equality:** if $P \in \mathbb{C}[X]$ has exact degree $N \ge 1$,
satisfies $P'(0) = P_1 = 1$, and every root of $P'$ lies on the unit circle $|z| = 1$, then
$|P_N| = 1 / N$. -/
theorem norm_coeff_eq_inv_of_forall_isRoot_derivative_norm_eq_one {P : ℂ[X]} {N : ℕ}
    (hN : 1 ≤ N) (hdeg : P.natDegree = N) (h1 : P.coeff 1 = 1)
    (hroots : ∀ z : ℂ, P.derivative.IsRoot z → ‖z‖ = 1) :
    ‖P.coeff N‖ = 1 / (N : ℝ) := by
  have hprod_eq := norm_derivative_roots_prod_mul_eq_one hN hdeg h1
  have hprod_one : (P.derivative.roots.map norm).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact hroots r (isRoot_of_mem_roots hr)
  rw [hprod_one, mul_one] at hprod_eq
  exact eq_one_div_of_mul_eq_one_right (by linarith)

/-- Equivalence between extremal leading coefficient $|P_N| = 1 / N$ and unit-circle location of
all critical points for a degree-$N$ polynomial injective on $B(0, 1)$ with $P_1 = 1$. -/
theorem norm_coeff_eq_inv_iff_forall_isRoot_derivative_norm_eq_one {P : ℂ[X]} {N : ℕ}
    (hN : 1 ≤ N) (hdeg : P.natDegree = N) (h1 : P.coeff 1 = 1)
    (hinj : Set.InjOn (fun z ↦ P.eval z) (Metric.ball 0 1)) :
    ‖P.coeff N‖ = 1 / (N : ℝ) ↔ ∀ z : ℂ, P.derivative.IsRoot z → ‖z‖ = 1 :=
  ⟨fun hcoeff _ hz ↦
    norm_eq_one_of_isRoot_derivative_of_norm_coeff_eq_inv hN hdeg.le h1 hinj hcoeff hz,
    norm_coeff_eq_inv_of_forall_isRoot_derivative_norm_eq_one hN hdeg h1⟩

/-! ### Concrete polynomial univalence benchmarks -/

/-- Positive benchmark: $P(z) = z + \frac{1}{2} z^2$ belongs to the normalized schlicht class
$\mathcal{S}$ on $B(0, 1)$. -/
theorem isSchlicht_eval_X_add_half_X_sq :
    Complex.IsSchlicht (fun z : ℂ ↦ (X + C (1 / 2 : ℂ) * X ^ 2).eval z) := by
  have h0 : (X + C (1 / 2 : ℂ) * X ^ 2).coeff 0 = 0 := by simp
  have h1 : (X + C (1 / 2 : ℂ) * X ^ 2).coeff 1 = 1 := by simp
  rw [isSchlicht_eval_iff_divDiff_ne_zero h0 h1]
  intro z hz ζ hζ hzero
  rw [divDiff_add, divDiff_X, divDiff_C_mul, divDiff_X_pow] at hzero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.reduceSub,
    pow_one, one_mul, mul_one] at hzero
  have hnorm_eq : ‖(1 / 2 : ℂ) * (ζ * z + z)‖ = 1 := by
    have : (1 / 2 : ℂ) * (ζ * z + z) = -1 := by linear_combination hzero
    rw [this, norm_neg, norm_one]
  have hnorm_lt : ‖(1 / 2 : ℂ) * (ζ * z + z)‖ < 1 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    calc
      ‖(1 / 2 : ℂ) * (ζ * z + z)‖
        = (1 / 2 : ℝ) * ‖ζ * z + z‖ := by rw [norm_mul]; norm_num
      _ ≤ (1 / 2 : ℝ) * (‖ζ * z‖ + ‖z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖z‖ := by rw [norm_mul, hζ1, one_mul]; ring
      _ < 1 := hz1
  linarith

/-- Extremal critical-point witness: the derivative of $z + \frac{1}{2} z^2$ vanishes at
$-1 \in S(0, 1)$. -/
theorem isRoot_derivative_X_add_half_X_sq_neg_one :
    (X + C (1 / 2 : ℂ) * X ^ 2).derivative.IsRoot (-1) ∧ (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  refine ⟨?_, by simp⟩
  simp [IsRoot]
  ring

/-- Negative benchmark: $P(z) = z + z^2$ fails injectivity on the open unit disk $B(0, 1)$. -/
theorem not_injOn_ball_X_add_X_sq :
    ¬ Set.InjOn (fun z : ℂ ↦ (X + X ^ 2).eval z) (Metric.ball 0 1) := by
  intro hinj
  have hdeg : (X + X ^ 2 : ℂ[X]).natDegree ≤ 2 := by compute_degree!
  have h1 : (X + X ^ 2 : ℂ[X]).coeff 1 = 1 := by simp
  have hle := norm_coeff_le_inv_of_injOn_ball (by omega : 1 ≤ 2) hdeg h1 hinj
  have hcoeff2 : (X + X ^ 2 : ℂ[X]).coeff 2 = 1 := by simp [coeff_X]
  rw [hcoeff2, norm_one] at hle
  norm_num at hle

end PaperLib.Polynomial

namespace PaperLib.Complex

open _root_.Complex

/-! ### Cohn–Schur unit-disk criterion for real quadratics -/

private lemma quadratic_ofReal_add_mul_I (α β u v : ℝ) :
    (1 : ℂ) + (α : ℂ) * ((u : ℂ) + (v : ℂ) * I) +
        (β : ℂ) * ((u : ℂ) + (v : ℂ) * I) ^ 2 =
      ((1 + α * u + β * (u ^ 2 - v ^ 2) : ℝ) : ℂ) +
        ((α * v + 2 * β * u * v : ℝ) : ℂ) * I := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Cohn–Schur Unit-Disk Criterion for Real Quadratics:** for $\alpha, \beta \in \mathbb{R}$,
the quadratic polynomial $1 + \alpha w + \beta w^2$ has no zeros in the open unit disk $B(0, 1)$
if and only if $|\beta| \le 1$ and $|\alpha| \le 1 + \beta$. -/
theorem forall_mem_ball_quadratic_ne_zero_iff {α β : ℝ} :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) + (α : ℂ) * w + (β : ℂ) * w ^ 2 ≠ 0) ↔
      |β| ≤ 1 ∧ |α| ≤ 1 + β := by
  constructor
  · intro h
    have hreal_nz : ∀ t : ℝ, |t| < 1 → 1 + α * t + β * t ^ 2 ≠ 0 := by
      intro t ht ht0
      have hw : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      refine h (t : ℂ) hw ?_
      exact_mod_cast ht0
    let g : ℝ → ℝ := fun t ↦ 1 + α * t + β * t ^ 2
    have hg_cont : Continuous g := by fun_prop
    have hg1 : 0 ≤ 1 + α + β := by
      by_contra hlt
      push Not at hlt
      have hg0 : 0 ≤ g 0 := by simp [g]
      have hg1' : g 1 ≤ 0 := by dsimp only [g]; linarith
      obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ :=
        intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1', hg0⟩
      have ht_ne0 : t ≠ 0 := by
        rintro rfl; simp [g] at hgt
      have ht_ne1 : t ≠ 1 := by
        rintro rfl; dsimp only [g] at hgt; linarith
      exact hreal_nz t (abs_lt.mpr ⟨by linarith, lt_of_le_of_ne ht1 ht_ne1⟩) hgt
    have hgm1 : 0 ≤ 1 - α + β := by
      by_contra hlt
      push Not at hlt
      have hgm1' : g (-1) ≤ 0 := by dsimp only [g]; linarith
      have hg0 : 0 ≤ g 0 := by simp [g]
      obtain ⟨t, ⟨htm1, ht0⟩, hgt⟩ :=
        intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hg_cont.continuousOn ⟨hgm1', hg0⟩
      have ht_nem1 : t ≠ -1 := by
        rintro rfl; dsimp only [g] at hgt; linarith
      have _ht_ne0 : t ≠ 0 := by
        rintro rfl; simp [g] at hgt
      exact hreal_nz t (abs_lt.mpr ⟨lt_of_le_of_ne htm1 ht_nem1.symm, by linarith⟩) hgt
    have hα : |α| ≤ 1 + β := abs_le.mpr ⟨by linarith, by linarith⟩
    have hβ_low : -1 ≤ β := by linarith [abs_nonneg α]
    have hβ_up : β ≤ 1 := by
      by_contra hβ_gt
      push Not at hβ_gt
      have hβ_pos : 0 < β := by linarith
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      rcases lt_or_ge (α ^ 2 - 4 * β) 0 with hdisc | hdisc
      · let s : ℝ := Real.sqrt (4 * β - α ^ 2) / (2 * β)
        let r : ℝ := -α / (2 * β)
        let w : ℂ := (r : ℂ) + (s : ℂ) * I
        have hs_sq : s ^ 2 = (4 * β - α ^ 2) / (4 * β ^ 2) := by
          dsimp only [s]
          rw [div_pow, Real.sq_sqrt (by linarith)]
          ring
        have hr_sq : r ^ 2 = α ^ 2 / (4 * β ^ 2) := by
          dsimp only [r]; ring
        have hnorm_sq : ‖w‖ ^ 2 = 1 / β := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : w.re = r := by simp [w]
          have him : w.im = s := by simp [w]
          rw [hre, him]
          have hsum_sq : r * r + s * s = r ^ 2 + s ^ 2 := by ring
          rw [hsum_sq, hr_sq, hs_sq]
          field_simp [hβ_ne]
          ring
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          have hlt1 : ‖w‖ ^ 2 < 1 := by
            rw [hnorm_sq, div_lt_one hβ_pos]
            exact hβ_gt
          nlinarith [norm_nonneg w]
        refine h w hw_ball ?_
        dsimp only [w]
        rw [quadratic_ofReal_add_mul_I]
        have hre0 : 1 + α * r + β * (r ^ 2 - s ^ 2) = 0 := by
          rw [hr_sq, hs_sq]
          dsimp only [r]
          field_simp [hβ_ne]
          ring
        have him0 : α * s + 2 * β * r * s = 0 := by
          dsimp only [r]
          field_simp [hβ_ne]
          ring
        rw [hre0, him0]
        simp
      · let d : ℝ := Real.sqrt (α ^ 2 - 4 * β)
        have hd_sq : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt hdisc
        let t₁ : ℝ := (-α - d) / (2 * β)
        let t₂ : ℝ := (-α + d) / (2 * β)
        have hroot1 : 1 + α * t₁ + β * t₁ ^ 2 = 0 := by
          dsimp only [t₁]
          field_simp [hβ_ne]
          linear_combination hd_sq
        have hroot2 : 1 + α * t₂ + β * t₂ ^ 2 = 0 := by
          dsimp only [t₂]
          field_simp [hβ_ne]
          linear_combination hd_sq
        have hprod : t₁ * t₂ = 1 / β := by
          dsimp only [t₁, t₂]
          field_simp [hβ_ne]
          linear_combination -hd_sq
        have habs_prod : |t₁| * |t₂| < 1 := by
          rw [← abs_mul, hprod, abs_of_pos (div_pos one_pos hβ_pos), div_lt_one hβ_pos]
          exact hβ_gt
        rcases lt_or_ge |t₁| 1 with ht₁ | ht₁
        · exact hreal_nz t₁ ht₁ hroot1
        · have ht₂ : |t₂| < 1 := by nlinarith [abs_nonneg t₂]
          exact hreal_nz t₂ ht₂ hroot2
    exact ⟨abs_le.mpr ⟨hβ_low, hβ_up⟩, hα⟩
  · rintro ⟨hβ, hα⟩ w hw hw0
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let x : ℝ := w.re
    let y : ℝ := w.im
    have hxy_sq : x ^ 2 + y ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [x, y]
      ring
    have hxy_lt : x ^ 2 + y ^ 2 < 1 := by
      rw [hxy_sq]
      nlinarith [norm_nonneg w]
    have hw_decomp : w = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im w).symm
    rw [hw_decomp, quadratic_ofReal_add_mul_I] at hw0
    have hre : 1 + α * x + β * (x ^ 2 - y ^ 2) = 0 := by
      have h1 := congrArg Complex.re hw0
      rw [add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_re] at h1
      linarith
    have him : y * (α + 2 * β * x) = 0 := by
      have h1 := congrArg Complex.im hw0
      rw [add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_im] at h1
      linarith
    have hβ1 : β ≤ 1 := (abs_le.mp hβ).2
    rcases eq_or_ne y 0 with hy0 | hy_ne
    · rw [hy0] at hre hxy_lt
      have hx_lt : |x| < 1 := by
        rw [← sq_lt_one_iff₀ (abs_nonneg x), sq_abs]
        linarith
      have hfac_pos : 0 < (1 - |x|) * (1 - β * |x|) := by
        refine mul_pos (by linarith) ?_
        rcases le_or_gt β 0 with _ | _
        · nlinarith [abs_nonneg x]
        · nlinarith [abs_nonneg x]
      have hαx : -(1 + β) * |x| ≤ α * x := by
        have h1 : -|α * x| ≤ α * x := neg_abs_le (α * x)
        rw [abs_mul] at h1
        have h2 : |α| * |x| ≤ (1 + β) * |x| := mul_le_mul_of_nonneg_right hα (abs_nonneg x)
        linarith
      have hge : (1 - |x|) * (1 - β * |x|) ≤ 1 + α * x + β * x ^ 2 := by
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith
      linarith
    · have hα_eq : α = -2 * β * x := by
        have := (mul_eq_zero.mp him).resolve_left hy_ne
        linarith
      rw [hα_eq] at hre
      rcases le_or_gt β 0 with _ | _
      · nlinarith
      · nlinarith

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- **Real Cubic Univalence Criterion (Brannan–Cowling–Royster):** a real cubic polynomial
$P(z) = z + c_2 z^2 + c_3 z^3 \in \mathbb{R}[X]$ belongs to the normalized schlicht class
$\mathcal{S}$ on $B(0, 1)$ if and only if $|c_3 (4 t^2 - 1)| \le 1$ and
$2 |c_2| t \le 1 + c_3 (4 t^2 - 1)$ for all $t \in [0, 1]$. -/
theorem isSchlicht_aeval_cubic_iff (c₂ c₃ : ℝ) :
    _root_.Complex.IsSchlicht (fun z : ℂ ↦ (X + C c₂ * X ^ 2 + C c₃ * X ^ 3).aeval z) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |c₃ * (4 * t ^ 2 - 1)| ≤ 1 ∧ 2 * |c₂| * t ≤ 1 + c₃ * (4 * t ^ 2 - 1) := by
  let P : ℝ[X] := X + C c₂ * X ^ 2 + C c₃ * X ^ 3
  have h0 : P.coeff 0 = 0 := by simp [P]
  have h1 : P.coeff 1 = 1 := by simp [P, coeff_X]
  have h2 : P.coeff 2 = c₂ := by simp [P, coeff_X]
  have h3 : P.coeff 3 = c₃ := by simp [P, coeff_X]
  have hdeg : P.natDegree ≤ 3 := by dsimp only [P]; compute_degree!
  have hderiv_eq : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).derivative.eval z =
      (1 : ℂ) + ((2 * c₂ : ℝ) : ℂ) * z + ((3 * c₃ : ℝ) : ℂ) * z ^ 2 := fun z ↦ by
    dsimp only [P]
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_mul, _root_.Polynomial.map_C,
      _root_.Polynomial.map_pow, _root_.Polynomial.map_X, derivative_add, derivative_X,
      derivative_C_mul_X_pow, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    change (1 : ℂ) + (c₂ : ℂ) * (2 : ℂ) * z ^ 1 + (c₃ : ℂ) * (3 : ℂ) * z ^ 2 = _
    push_cast; ring
  have htrig_eq : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ z : ℂ,
      (∑ k ∈ Finset.Icc 1 P.natDegree,
        (((P.coeff k * Real.sin (k * θ) / Real.sin θ) : ℝ) : ℂ) * z ^ (k - 1)) =
      (1 : ℂ) + ((2 * c₂ * Real.cos θ : ℝ) : ℂ) * z +
        ((c₃ * (4 * Real.cos θ ^ 2 - 1) : ℝ) : ℂ) * z ^ 2 := fun θ hθ z ↦ by
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
    have hsub : Finset.Icc 1 P.natDegree ⊆ Finset.Icc 1 3 := Finset.Icc_subset_Icc_right hdeg
    rw [Finset.sum_subset hsub]
    · rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, one_mul,
        Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one, Nat.reduceSub, pow_one, h1, h2, h3]
      have h2θ : Real.sin (2 * θ) / Real.sin θ = 2 * Real.cos θ := by
        rw [Real.sin_two_mul]; field_simp [hsin_ne]
      have h3θ : Real.sin (3 * θ) / Real.sin θ = 4 * Real.cos θ ^ 2 - 1 := by
        rw [Real.sin_three_mul, show 3 * Real.sin θ - 4 * Real.sin θ ^ 3 =
          Real.sin θ * (4 * Real.cos θ ^ 2 - 1) by
            linear_combination -4 * Real.sin θ * Real.sin_sq_add_cos_sq θ]
        field_simp [hsin_ne]
      rw [div_self hsin_ne, mul_div_assoc, h2θ, mul_div_assoc, h3θ]
      push_cast; ring
    · intro k hk hnot
      have hlt : P.natDegree < k := by rw [Finset.mem_Icc] at hk hnot; omega
      rw [coeff_eq_zero_of_natDegree_lt hlt]; simp
  change _root_.Complex.IsSchlicht (fun z : ℂ ↦ P.aeval z) ↔ _
  rw [isSchlicht_aeval_iff_trig h0 h1]
  simp_rw [hderiv_eq, PaperLib.Complex.forall_mem_ball_quadratic_ne_zero_iff]
  have htrig_iff :
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (∑ k ∈ Finset.Icc 1 P.natDegree,
          (((P.coeff k * Real.sin (k * θ) / Real.sin θ) : ℝ) : ℂ) * z ^ (k - 1)) ≠ 0) ↔
      ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        |c₃ * (4 * Real.cos θ ^ 2 - 1)| ≤ 1 ∧
          |2 * c₂ * Real.cos θ| ≤ 1 + c₃ * (4 * Real.cos θ ^ 2 - 1) := by
    refine forall₂_congr fun θ hθ ↦ ?_
    simp_rw [htrig_eq θ hθ, PaperLib.Complex.forall_mem_ball_quadratic_ne_zero_iff]
  rw [htrig_iff]
  constructor
  · rintro ⟨⟨h3c, h2c⟩, htrig⟩ t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · rw [show c₃ * (4 * (1 : ℝ) ^ 2 - 1) = 3 * c₃ by ring]
      rw [abs_mul, abs_of_pos two_pos] at h2c
      exact ⟨h3c, by linarith⟩
    · have hmem : t ∈ Set.Icc (Real.cos (Real.pi / 2)) (Real.cos 0) := by
        rw [Real.cos_pi_div_two, Real.cos_zero]; exact ⟨ht0, ht1⟩
      obtain ⟨θ, ⟨hθ0, hθpi2⟩, hcos⟩ :=
        intermediate_value_Icc' (half_pos Real.pi_pos).le Real.continuous_cos.continuousOn hmem
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 fun h0' ↦ by
        rw [← h0', Real.cos_zero] at hcos; exact ht_lt.ne hcos.symm
      have ⟨hb, ha⟩ := htrig θ ⟨hθ_pos, hθpi2.trans_lt (half_lt_self Real.pi_pos)⟩
      rw [hcos, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg ht0] at ha
      rw [hcos] at hb
      exact ⟨hb, ha⟩
  · intro h
    refine ⟨?_, fun θ _ ↦ ?_⟩
    · obtain ⟨hb, ha⟩ := h 1 ⟨zero_le_one, le_rfl⟩
      rw [show c₃ * (4 * (1 : ℝ) ^ 2 - 1) = 3 * c₃ by ring] at hb ha
      exact ⟨hb, by rw [abs_mul, abs_of_pos two_pos]; linarith⟩
    · obtain ⟨hb, ha⟩ := h |Real.cos θ| ⟨abs_nonneg _, Real.abs_cos_le_one θ⟩
      rw [sq_abs] at hb ha
      exact ⟨hb, by rwa [abs_mul, abs_mul, abs_of_pos two_pos]⟩

end PaperLib.Polynomial
