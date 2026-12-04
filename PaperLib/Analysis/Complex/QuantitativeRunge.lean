module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Quantitative Exponential Runge Polynomial Approximation

This module strengthens Runge's qualitative polynomial approximation theorem
(`Complex.runge_polynomial_approx`) to a quantitative geometric/exponential convergence rate for
functions holomorphic on an open neighborhood of a compact set $K \subseteq \mathbb{C}$ whose
complement has no bounded connected components (`TauCeti.filledHull K = K`, in particular whenever
$K^c$ is connected).

The proof uses only Cauchy's integral formula on a grid cycle $\Gamma$ around $K$ inside
$U \setminus K$ (`IsCompact.exists_cycle_windingNumber_eq_one`,
`TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous`), Runge's qualitative approximation of
the Cauchy kernel $z \mapsto (\zeta - z)^{-1}$ at finitely many centers covering
$\mathrm{trace}(\Gamma)$ via a continuous partition of unity, and geometric-series amplification:
if $\|1 - (w - z) q(z)\| \le \tfrac{1}{2}$ on $K$, then
$(w - z)^{-1} - q(z) \sum_{k=0}^{m-1} (1 - (w - z) q(z))^k = (w - z)^{-1} (1 - (w - z) q(z))^m$
approximates $(w - z)^{-1}$ geometrically in $m$ with polynomial degree linear in $m$.

## Main declarations

* `Complex.exists_poly_exp_approx_inv_sub`: local geometric-rate polynomial approximation of the
  Cauchy kernel $(w - z)^{-1}$ uniformly for $z \in K$ and $w$ near $\zeta \notin K$.
* `Complex.exists_poly_exp_approx_of_differentiableOn`: quantitative Runge / Walsh exponential
  polynomial approximation on compact $K \subseteq U$ with `TauCeti.filledHull K = K`, giving
  $\rho > 1$, a compact $L \subseteq U \setminus K$, and $A > 0$ depending only on $(K, U)$ such
  that every $f$ holomorphic on $U$ with $\sup_L \|f\| \le M$ admits degree-$\le n$ polynomials
  with uniform error $\le A M \rho^{-n}$ on $K$.
* `Complex.exists_poly_exp_approx_of_isConnected_compl`: specialization when $K^c$ is connected.
* `Complex.not_exists_poly_exp_approx_inv_sphere`: sharpness obstruction on the unit circle
  $\partial B(0, 1)$, where `TauCeti.filledHull K ≠ K`.
-/

public section

open Bornology Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped Interval Real

namespace Complex

private lemma sub_geom_poly_eval (w z : ℂ) (q : ℂ[X]) (m : ℕ) (hwz : w - z ≠ 0) :
    (w - z)⁻¹ - (q * ∑ k ∈ Finset.range m, (1 - (C w - X) * q) ^ k).eval z =
      (w - z)⁻¹ * (1 - (w - z) * q.eval z) ^ m := by
  set r : ℂ := 1 - (w - z) * q.eval z
  have hsum : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) = 1 - r ^ m := by
    have := geom_sum_mul r m
    linear_combination -this
  have h1r : 1 - r = (w - z) * q.eval z := by simp [r]
  have heval :
      (q * ∑ k ∈ Finset.range m, (1 - (C w - X) * q) ^ k).eval z =
        q.eval z * ∑ k ∈ Finset.range m, r ^ k := by
    rw [eval_mul, ← coe_evalRingHom, map_sum]
    simp [r]
  rw [heval]
  have hmul :
      (w - z) * ((w - z)⁻¹ - q.eval z * ∑ k ∈ Finset.range m, r ^ k) = r ^ m := by
    calc
      (w - z) * ((w - z)⁻¹ - q.eval z * ∑ k ∈ Finset.range m, r ^ k)
          = 1 - (∑ k ∈ Finset.range m, r ^ k) * ((w - z) * q.eval z) := by
              rw [mul_sub, mul_inv_cancel₀ hwz]; ring
      _ = 1 - (∑ k ∈ Finset.range m, r ^ k) * (1 - r) := by rw [h1r]
      _ = r ^ m := by rw [hsum]; ring
  calc
    (w - z)⁻¹ - q.eval z * ∑ k ∈ Finset.range m, r ^ k
        = (w - z)⁻¹ * ((w - z) * ((w - z)⁻¹ - q.eval z * ∑ k ∈ Finset.range m, r ^ k)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hwz, one_mul]
    _ = (w - z)⁻¹ * r ^ m := by rw [hmul]

private lemma natDegree_geom_poly_le (w : ℂ) (q : ℂ[X]) (m : ℕ) :
    (q * ∑ k ∈ Finset.range m, (1 - (C w - X) * q) ^ k).natDegree ≤ m * (q.natDegree + 1) := by
  cases m with
  | zero => simp
  | succ n =>
    have hstep : (1 - (C w - X) * q).natDegree ≤ q.natDegree + 1 := by
      have h1 : (C w - X).natDegree ≤ 1 := by
        calc
          (C w - X).natDegree ≤ max (C w).natDegree X.natDegree := natDegree_sub_le _ _
          _ ≤ 1 := by simp
      have h2 : ((C w - X) * q).natDegree ≤ 1 + q.natDegree :=
        (natDegree_mul_le).trans (Nat.add_le_add_right h1 _)
      calc
        (1 - (C w - X) * q).natDegree ≤ max (1 : ℂ[X]).natDegree ((C w - X) * q).natDegree :=
          natDegree_sub_le _ _
        _ ≤ q.natDegree + 1 := by
          simp only [natDegree_one, max_le_iff, Nat.zero_le, true_and]
          omega
    have hsum :
        (∑ k ∈ Finset.range (n + 1), (1 - (C w - X) * q) ^ k).natDegree ≤
          n * (q.natDegree + 1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        ((1 - (C w - X) * q) ^ k).natDegree ≤ k * (1 - (C w - X) * q).natDegree :=
          natDegree_pow_le
        _ ≤ n * (q.natDegree + 1) := Nat.mul_le_mul hkn hstep
    calc
      (q * ∑ k ∈ Finset.range (n + 1), (1 - (C w - X) * q) ^ k).natDegree
          ≤ q.natDegree + (∑ k ∈ Finset.range (n + 1), (1 - (C w - X) * q) ^ k).natDegree :=
            natDegree_mul_le
      _ ≤ q.natDegree + n * (q.natDegree + 1) := Nat.add_le_add_left hsum _
      _ ≤ (n + 1) * (q.natDegree + 1) := by nlinarith

/-- Local geometric-rate polynomial approximation of the Cauchy kernel `(w - z)⁻¹` on a compact
set `K ⊆ ℂ` with `TauCeti.filledHull K = K`: around any `ζ ∉ K`, there exist `δ > 0` and a
polynomial `q : ℂ[X]` such that `‖1 - (w - z) * q.eval z‖ ≤ 1 / 2` for all `w ∈ ball ζ δ` and
`z ∈ K`, yielding geometric approximation by degree-`≤ m * (q.natDegree + 1)` polynomials. -/
theorem exists_poly_exp_approx_inv_sub {K : Set ℂ} (hK : IsCompact K)
    (hK_fill : TauCeti.filledHull K = K) {ζ : ℂ} (hζ : ζ ∉ K) :
    ∃ (δ : ℝ) (q : ℂ[X]), 0 < δ ∧
      (∀ w ∈ ball ζ δ, ∀ z ∈ K, w ≠ z) ∧
      (∀ w ∈ ball ζ δ, ∀ z ∈ K, ‖1 - (w - z) * q.eval z‖ ≤ 1 / 2) ∧
      (∀ (m : ℕ) (w : ℂ), w ∈ ball ζ δ →
        let P : ℂ[X] := q * ∑ k ∈ Finset.range m, (1 - (C w - X) * q) ^ k
        P.natDegree ≤ m * (q.natDegree + 1) ∧
        ∀ z ∈ K, ‖(w - z)⁻¹ - P.eval z‖ ≤ ‖w - z‖⁻¹ * (1 / 2 : ℝ) ^ m) := by
  have hK_bd : IsBounded K := hK.isBounded
  obtain ⟨R, hR_pos, hKR⟩ : ∃ R > 0, ∀ z ∈ K, ‖ζ - z‖ ≤ R := by
    obtain ⟨C, hC⟩ := hK_bd.subset_closedBall ζ
    refine ⟨max C 1, by positivity, fun z hz ↦ ?_⟩
    have hdz : dist z ζ ≤ C := mem_closedBall.mp (hC hz)
    rw [dist_comm, Complex.dist_eq] at hdz
    exact hdz.trans (le_max_left _ _)
  have hopen : IsOpen ({ζ}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hsub : K ⊆ ({ζ}ᶜ : Set ℂ) := fun z hz hzeq ↦ hζ (hzeq ▸ hz)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (ζ - z)⁻¹) ({ζ}ᶜ : Set ℂ) := by
    intro z hz
    have hne : ζ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    exact ((differentiableAt_const ζ).sub differentiableAt_id).inv hne |>.differentiableWithinAt
  have hε : (0 : ℝ) < (4 * R)⁻¹ := by positivity
  obtain ⟨q, hq⟩ := runge_polynomial_approx hK hK_fill hopen hsub hdiff hε
  obtain ⟨M, hM_pos, hqM⟩ : ∃ M > 0, ∀ z ∈ K, ‖q.eval z‖ ≤ M := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖q.eval z‖) K :=
      q.continuous.norm.continuousOn
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
    · obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hcont
      exact ⟨max ‖q.eval z₀‖ 1, by positivity, fun z hz ↦ (hz₀ hz).trans (le_max_left _ _)⟩
  obtain ⟨r₀, hr₀_pos, hr₀_disj⟩ : ∃ r₀ > 0, Disjoint (ball ζ r₀) K := by
    have hmem : Kᶜ ∈ 𝓝 ζ := hK.isClosed.isOpen_compl.mem_nhds hζ
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨r₀, hr₀, Set.disjoint_left.mpr fun w hw hwk ↦ hball hw hwk⟩
  set δ : ℝ := min r₀ (4 * M)⁻¹
  have hδ_pos : 0 < δ := lt_min hr₀_pos (by positivity)
  refine ⟨δ, q, hδ_pos, ?_, ?_, ?_⟩
  · intro w hw z hz heq
    subst heq
    exact Set.disjoint_left.mp hr₀_disj (ball_subset_ball (min_le_left _ _) hw) hz
  · intro w hw z hz
    have hne : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ (h ▸ hz)
    have hq1 : ‖1 - (ζ - z) * q.eval z‖ ≤ 1 / 4 := by
      have h1 : 1 - (ζ - z) * q.eval z = (ζ - z) * ((ζ - z)⁻¹ - q.eval z) := by
        rw [mul_sub, mul_inv_cancel₀ hne]
      rw [h1, norm_mul]
      calc
        ‖ζ - z‖ * ‖(ζ - z)⁻¹ - q.eval z‖ ≤ R * (4 * R)⁻¹ := by
          gcongr
          · exact hKR z hz
          · exact (hq z hz).le
        _ = 1 / 4 := by field_simp
    have hwζ : ‖w - ζ‖ ≤ (4 * M)⁻¹ := by
      have hlt : dist w ζ < (4 * M)⁻¹ := (mem_ball.mp hw).trans_le (min_le_right _ _)
      rw [Complex.dist_eq] at hlt
      exact hlt.le
    have hq2 : ‖(w - ζ) * q.eval z‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc
        ‖w - ζ‖ * ‖q.eval z‖ ≤ (4 * M)⁻¹ * M := by gcongr; exact hqM z hz
        _ = 1 / 4 := by field_simp
    have hsplit : 1 - (w - z) * q.eval z = (1 - (ζ - z) * q.eval z) - (w - ζ) * q.eval z := by
      ring
    rw [hsplit]
    calc
      ‖(1 - (ζ - z) * q.eval z) - (w - ζ) * q.eval z‖
          ≤ ‖1 - (ζ - z) * q.eval z‖ + ‖(w - ζ) * q.eval z‖ := norm_sub_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hq1 hq2
      _ = 1 / 2 := by norm_num
  · intro m w hw
    refine ⟨natDegree_geom_poly_le w q m, fun z hz ↦ ?_⟩
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      subst heq
      exact Set.disjoint_left.mp hr₀_disj (ball_subset_ball (min_le_left _ _) hw) hz
    rw [sub_geom_poly_eval w z q m hwz, norm_mul, norm_inv, norm_pow]
    gcongr
    have hne : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ (h ▸ hz)
    have hq1 : ‖1 - (ζ - z) * q.eval z‖ ≤ 1 / 4 := by
      have h1 : 1 - (ζ - z) * q.eval z = (ζ - z) * ((ζ - z)⁻¹ - q.eval z) := by
        rw [mul_sub, mul_inv_cancel₀ hne]
      rw [h1, norm_mul]
      calc
        ‖ζ - z‖ * ‖(ζ - z)⁻¹ - q.eval z‖ ≤ R * (4 * R)⁻¹ := by
          gcongr
          · exact hKR z hz
          · exact (hq z hz).le
        _ = 1 / 4 := by field_simp
    have hwζ : ‖w - ζ‖ ≤ (4 * M)⁻¹ := by
      have hlt : dist w ζ < (4 * M)⁻¹ := (mem_ball.mp hw).trans_le (min_le_right _ _)
      rw [Complex.dist_eq] at hlt
      exact hlt.le
    have hq2 : ‖(w - ζ) * q.eval z‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc
        ‖w - ζ‖ * ‖q.eval z‖ ≤ (4 * M)⁻¹ * M := by gcongr; exact hqM z hz
        _ = 1 / 4 := by field_simp
    have hsplit : 1 - (w - z) * q.eval z = (1 - (ζ - z) * q.eval z) - (w - ζ) * q.eval z := by
      ring
    rw [hsplit]
    calc
      ‖(1 - (ζ - z) * q.eval z) - (w - ζ) * q.eval z‖
          ≤ ‖1 - (ζ - z) * q.eval z‖ + ‖(w - ζ) * q.eval z‖ := norm_sub_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hq1 hq2
      _ = 1 / 2 := by norm_num

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun w ↦ ∑ i ∈ s, f i w) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_poly_coeff_geom (q : ℂ[X]) (m k : ℕ) :
    Continuous (fun w : ℂ ↦ (q * ∑ j ∈ Finset.range m, (1 - (C w - X) * q) ^ j).coeff k) := by
  have hbase : ∀ (p : ℂ → ℂ[X]), (∀ r, Continuous fun w ↦ (p w).coeff r) →
      ∀ (p' : ℂ → ℂ[X]), (∀ r, Continuous fun w ↦ (p' w).coeff r) →
      ∀ r, Continuous fun w ↦ (p w * p' w).coeff r := by
    intro p hp p' hp' r
    simp only [Polynomial.coeff_mul]
    have hmul : ∀ ab ∈ Finset.antidiagonal r,
        Continuous (fun w ↦ (p w).coeff ab.1 * (p' w).coeff ab.2) :=
      fun ab _ ↦ (hp ab.1).mul (hp' ab.2)
    fun_prop
  have hconst : ∀ (P : ℂ[X]) (r : ℕ), Continuous (fun _ : ℂ ↦ P.coeff r) := fun _ _ ↦
    continuous_const
  have hlin : ∀ r : ℕ, Continuous (fun w : ℂ ↦ (1 - (C w - X) * q).coeff r) := by
    intro r
    have hCw : ∀ j, Continuous (fun w : ℂ ↦ ((C w - X : ℂ[X]).coeff j)) := by
      intro j
      simp only [coeff_sub, coeff_C, coeff_X]
      by_cases hj : j = 0
      · subst hj
        simpa only [↓reduceIte, one_ne_zero, sub_zero] using
          (continuous_id' : Continuous (fun w : ℂ ↦ w))
      · simpa only [hj, ↓reduceIte, zero_sub] using continuous_const
    have hmul := hbase (fun w ↦ C w - X) hCw (fun _ ↦ q) (hconst q) r
    have heq : (fun w : ℂ ↦ (1 - (C w - X) * q).coeff r) =
        fun w ↦ (1 : ℂ[X]).coeff r - ((C w - X) * q).coeff r := by
      ext w; simp
    rw [heq]
    exact continuous_const.sub hmul
  have hpow : ∀ (j r : ℕ), Continuous (fun w : ℂ ↦ ((1 - (C w - X) * q) ^ j).coeff r) := by
    intro j
    induction j with
    | zero => intro r; simp only [pow_zero]; exact hconst 1 r
    | succ j ih =>
      intro r
      simp only [pow_succ]
      exact hbase _ ih _ hlin r
  have hsum : ∀ r, Continuous
      (fun w : ℂ ↦ (∑ j ∈ Finset.range m, (1 - (C w - X) * q) ^ j).coeff r) := by
    intro r
    have heq : (fun w : ℂ ↦ (∑ j ∈ Finset.range m, (1 - (C w - X) * q) ^ j).coeff r) =
        fun w ↦ ∑ j ∈ Finset.range m, ((1 - (C w - X) * q) ^ j).coeff r := by
      ext w
      exact map_sum (lcoeff ℂ r) _ _
    rw [heq]
    have hterm : ∀ j ∈ Finset.range m,
        Continuous (fun w : ℂ ↦ ((1 - (C w - X) * q) ^ j).coeff r) :=
      fun j _ ↦ hpow j r
    fun_prop
  exact hbase (fun _ ↦ q) (hconst q) _ hsum k

private lemma cycle_integral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (Γ : TauCeti.Contour.Cycle) (hg : ∀ i ∈ s, ContinuousOn (g i) Γ.trace) :
    TauCeti.Contour.Cycle.integral (fun w ↦ ∑ i ∈ s, g i w) Γ =
      ∑ i ∈ s, TauCeti.Contour.Cycle.integral (g i) Γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [TauCeti.Contour.Cycle.integral_eq_sum_support]
  | @insert a s ha ih =>
    have ha_cont : ContinuousOn (g a) Γ.trace := hg a (Finset.mem_insert_self a s)
    have hs_cont : ContinuousOn (fun w ↦ ∑ i ∈ s, g i w) Γ.trace :=
      continuousOn_sum_aux s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h1 : (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w := by
      ext w; exact Finset.sum_insert ha
    rw [h1, TauCeti.Contour.Cycle.integral_add ha_cont hs_cont,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Quantitative Exponential Runge / Walsh Polynomial Approximation Theorem**:
For any compact `K ⊆ ℂ` with `TauCeti.filledHull K = K` and any open neighborhood `U ⊇ K`,
there exist a geometric rate `ρ > 1`, a compact contour trace `L ⊆ U \ K`, and a constant
`A > 0` (all depending only on `(K, U)`) such that for every function `f : ℂ → ℂ` holomorphic on
`U`, every bound `M ≥ 0` with `‖f ζ‖ ≤ M` on `L`, and every degree `n : ℕ`, there exists a
polynomial `P : ℂ[X]` with `P.natDegree ≤ n` satisfying `‖f z - P.eval z‖ ≤ A * M / ρ ^ n` for
all `z ∈ K`. -/
theorem exists_poly_exp_approx_of_differentiableOn {K U : Set ℂ} (hK : IsCompact K)
    (hK_fill : TauCeti.filledHull K = K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ρ : ℝ) (L : Set ℂ) (A : ℝ), 1 < ρ ∧ IsCompact L ∧ L ⊆ U \ K ∧ 0 < A ∧
      ∀ {f : ℂ → ℂ} {M : ℝ}, DifferentiableOn ℂ f U → 0 ≤ M →
        (∀ ζ ∈ L, ‖f ζ‖ ≤ M) → ∀ n : ℕ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
          ∀ z ∈ K, ‖f z - P.eval z‖ ≤ A * M / ρ ^ n := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨2, ∅, 1, by norm_num, isCompact_empty, empty_subset _, one_pos, ?_⟩
    intro _ _ _ _ _ n
    exact ⟨0, by simp, fun _ h ↦ h.elim⟩
  obtain ⟨Γ, hΓ_in, hΓ_null, hΓ_wind⟩ := hK.exists_cycle_windingNumber_eq_one hU hKU
  set L : Set ℂ := Γ.trace
  have hL_comp : IsCompact L := TauCeti.Contour.Cycle.isCompact_trace Γ
  have hL_sub : L ⊆ U \ K := TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in
  have hΓ_in_U : Γ.IsIn U := TauCeti.Contour.Cycle.isIn_iff.mpr (hL_sub.trans Set.sdiff_subset)
  have hL_disj : Disjoint L K := Set.disjoint_left.mpr fun w hw hwk ↦ (hL_sub hw).2 hwk
  -- Positive distance between compact disjoint sets L and K
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η > 0, ∀ w ∈ L, ∀ z ∈ K, η ≤ ‖w - z‖ := by
    rcases L.eq_empty_or_nonempty with hLe | hLne
    · exact ⟨1, one_pos, fun w hw ↦ by rw [hLe] at hw; exact hw.elim⟩
    · have hprod : IsCompact (L ×ˢ K) := hL_comp.prod hK
      have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) (L ×ˢ K) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨⟨w₀, z₀⟩, ⟨hw₀, hz₀⟩, hmin⟩ := hprod.exists_isMinOn (hLne.prod hKne) hcont
      have hne : w₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
        Set.disjoint_left.mp hL_disj hw₀ (h ▸ hz₀)
      refine ⟨‖w₀ - z₀‖, norm_pos_iff.mpr hne, fun w hw z hz ↦ ?_⟩
      exact hmin (show (w, z) ∈ L ×ˢ K from ⟨hw, hz⟩)
  -- Finite open cover of L by balls where Cauchy kernels admit geometric polynomial approximation
  have hcover_ex : ∀ ζ ∈ L, ∃ (δ : ℝ) (q : ℂ[X]), 0 < δ ∧
      (∀ w ∈ ball ζ δ, ∀ z ∈ K, ‖1 - (w - z) * q.eval z‖ ≤ 1 / 2) := by
    intro ζ hζ
    obtain ⟨δ, q, hδ, _, hhalf, _⟩ :=
      exists_poly_exp_approx_inv_sub hK hK_fill (hL_sub hζ).2
    exact ⟨δ, q, hδ, hhalf⟩
  choose δf qf hδf hhalf using fun ζ : L ↦ hcover_ex ζ.1 ζ.2
  have hL_cov : L ⊆ ⋃ ζ : L, ball ζ.1 (δf ζ) := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hδf ⟨w, hw⟩)⟩
  obtain ⟨s, hs_cov⟩ := hL_comp.elim_finite_subcover (fun ζ : L ↦ ball ζ.1 (δf ζ))
    (fun _ ↦ isOpen_ball) hL_cov
  -- Continuous partition of unity on L subordinate to {ball ζ.1 (δf ζ)}_{ζ ∈ s}
  let φ : L → ℂ → ℝ := fun ζ w ↦ max 0 (δf ζ - dist w ζ.1)
  let S : ℂ → ℝ := fun w ↦ ∑ ζ ∈ s, φ ζ w
  have hφ_cont : ∀ ζ : L, Continuous (φ ζ) := fun ζ ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hφ_nonneg : ∀ ζ w, 0 ≤ φ ζ w := fun ζ w ↦ le_max_left _ _
  have hS_cont : Continuous S := by
    change Continuous (fun w ↦ ∑ ζ ∈ s, φ ζ w)
    fun_prop
  have hS_pos : ∀ w ∈ L, 0 < S w := by
    intro w hw
    have hw' := hs_cov hw
    simp only [mem_iUnion, exists_prop] at hw'
    obtain ⟨ζ, hζs, hwb⟩ := hw'
    have hpos : 0 < φ ζ w := lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hwb))
    exact Finset.sum_pos' (fun i _ ↦ hφ_nonneg i w) ⟨ζ, hζs, hpos⟩
  let ψ : L → ℂ → ℂ := fun ζ w ↦ ((φ ζ w / S w : ℝ) : ℂ)
  have hψ_cont : ∀ ζ : L, ContinuousOn (ψ ζ) L := fun ζ ↦
    Complex.continuous_ofReal.comp_continuousOn <|
      (hφ_cont ζ).continuousOn.div hS_cont.continuousOn fun w hw ↦ (hS_pos w hw).ne'
  have hψ_sum : ∀ w ∈ L, ∑ ζ ∈ s, ψ ζ w = 1 := by
    intro w hw
    have hreal : ∑ ζ ∈ s, φ ζ w / S w = 1 := by
      rw [← Finset.sum_div]
      exact div_self (hS_pos w hw).ne'
    simpa only [ψ, ← Complex.ofReal_sum, Complex.ofReal_one] using congrArg Complex.ofReal hreal
  -- Maximum local degree step D ≥ 1
  set D : ℕ := max 1 (s.sup fun ζ ↦ (qf ζ).natDegree + 1)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hD_ge : ∀ ζ ∈ s, (qf ζ).natDegree + 1 ≤ D := fun ζ hζ ↦
    (Finset.le_sup (f := fun i : L ↦ (qf i).natDegree + 1) hζ).trans (le_max_right _ _)
  -- Cycle arc-length constant matching TauCeti.Contour.Cycle.norm_integral_le_of_norm_le_const
  set CΓ : ℝ := ∑ γ ∈ FreeAbelianGroup.support Γ,
    |(FreeAbelianGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv (↑γ : ℝ → ℂ) t‖
  have hCΓ_nonneg : 0 ≤ CΓ := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (abs_nonneg _) (setIntegral_nonneg measurableSet_uIoc fun _ _ ↦ norm_nonneg _)
  -- Rate ρ = 2^(1/D) > 1 and amplitude A
  set ρ : ℝ := (2 : ℝ) ^ ((D : ℝ)⁻¹)
  have hρ_gt : 1 < ρ := Real.one_lt_rpow (by norm_num) (by positivity)
  set A : ℝ := 2 * (2 * Real.pi)⁻¹ * CΓ * η⁻¹ + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ 2 * (2 * Real.pi)⁻¹ * CΓ * η⁻¹ := by positivity
    linarith
  refine ⟨ρ, L, A, hρ_gt, hL_comp, hL_sub, hA_pos, ?_⟩
  intro f M hf hM_nonneg hfM n
  set m : ℕ := n / D
  have hmD_le : m * D ≤ n := Nat.div_mul_le_self n D
  -- Build the polynomial-valued kernel Pkern m w
  let Pcomp : L → ℕ → ℂ → ℂ[X] := fun ζ m w ↦
    qf ζ * ∑ k ∈ Finset.range m, (1 - (C w - X) * qf ζ) ^ k
  let Pkern : ℂ → ℂ[X] := fun w ↦ ∑ ζ ∈ s, C (ψ ζ w) * Pcomp ζ m w
  have hPkern_deg : ∀ w : ℂ, (Pkern w).natDegree ≤ m * D := by
    intro w
    refine natDegree_sum_le_of_forall_le _ _ fun ζ hζ ↦ ?_
    calc
      (C (ψ ζ w) * Pcomp ζ m w).natDegree ≤ (Pcomp ζ m w).natDegree := natDegree_C_mul_le _ _
      _ ≤ m * ((qf ζ).natDegree + 1) := natDegree_geom_poly_le w (qf ζ) m
      _ ≤ m * D := Nat.mul_le_mul_left m (hD_ge ζ hζ)
  have hPkern_coeff_cont : ∀ k : ℕ, ContinuousOn (fun w : ℂ ↦ (Pkern w).coeff k) L := by
    intro k
    have heq : (fun w : ℂ ↦ (Pkern w).coeff k) =
        fun w : ℂ ↦ ∑ ζ ∈ s, ψ ζ w * (Pcomp ζ m w).coeff k := by
      ext w
      change (lcoeff ℂ k) (∑ ζ ∈ s, C (ψ ζ w) * Pcomp ζ m w) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      simp [lcoeff_apply, coeff_C_mul]
    rw [heq]
    exact continuousOn_sum_aux s fun ζ _ ↦
      (hψ_cont ζ).mul (continuous_poly_coeff_geom (qf ζ) m k).continuousOn
  have hf_cont_L : ContinuousOn f L :=
    hf.continuousOn.mono (hL_sub.trans Set.sdiff_subset)
  -- Integrate coefficients against (2πi)⁻¹ f(w) over Γ
  let c : ℕ → ℂ := fun k ↦
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      TauCeti.Contour.Cycle.integral (fun w ↦ f w * (Pkern w).coeff k) Γ
  let P : ℂ[X] := ∑ k ∈ Finset.range (m * D + 1), C (c k) * X ^ k
  refine ⟨P, ?_, ?_⟩
  · calc
      P.natDegree ≤ m * D := by
        refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
        calc
          (C (c k) * X ^ k).natDegree ≤ (X ^ k : ℂ[X]).natDegree := natDegree_C_mul_le _ _
          _ = k := natDegree_X_pow k
          _ ≤ m * D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      _ ≤ n := hmD_le
  · intro z hz
    have hznL : z ∉ L := Set.disjoint_right.mp hL_disj hz
    -- Cauchy integral formula for f z
    have hCIF : f z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun w ↦ f w / (w - z)) Γ := by
      have h0 := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
        hU hf hΓ_in_U hΓ_null hznL
      rw [hΓ_wind z hz, mul_one] at h0
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [h0, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    -- Evaluation of P at z as a cycle integral
    have hPeval : P.eval z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun w ↦ f w * (Pkern w).eval z) Γ := by
      have h1 : P.eval z =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∑ k ∈ Finset.range (m * D + 1),
              TauCeti.Contour.Cycle.integral (fun w ↦ f w * (Pkern w).coeff k * z ^ k) Γ := by
        have hevP : P.eval z = ∑ k ∈ Finset.range (m * D + 1), c k * z ^ k := by
          rw [← coe_evalRingHom, map_sum]
          simp [coe_evalRingHom]
        rw [hevP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsmul : TauCeti.Contour.Cycle.integral (fun w ↦ f w * (Pkern w).coeff k * z ^ k) Γ =
            z ^ k * TauCeti.Contour.Cycle.integral (fun w ↦ f w * (Pkern w).coeff k) Γ := by
          have := TauCeti.Contour.Cycle.integral_smul (z ^ k)
            (fun w ↦ f w * (Pkern w).coeff k) Γ
          simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
        rw [hsmul]
        simp only [c]
        ring
      rw [h1]
      congr 1
      rw [← cycle_integral_finset_sum (Finset.range (m * D + 1))
        (fun k w ↦ f w * (Pkern w).coeff k * z ^ k) Γ
        (fun k _ ↦ (hf_cont_L.mul (hPkern_coeff_cont k)).mul continuousOn_const)]
      refine TauCeti.Contour.Cycle.integral_congr fun w _ ↦ ?_
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hPkern_deg w)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    -- Subtract the two cycle integrals
    have hcont1 : ContinuousOn (fun w ↦ f w / (w - z)) L := by
      refine hf_cont_L.div (continuousOn_id.sub continuousOn_const) fun w hw ↦ ?_
      exact sub_ne_zero.mpr fun h ↦ hznL (h ▸ hw)
    have hcont2 : ContinuousOn (fun w ↦ f w * (Pkern w).eval z) L := by
      have heq : (fun w ↦ f w * (Pkern w).eval z) =
          fun w ↦ ∑ k ∈ Finset.range (m * D + 1), f w * (Pkern w).coeff k * z ^ k := by
        ext w
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hPkern_deg w)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]
      exact continuousOn_sum_aux _ fun k _ ↦
        (hf_cont_L.mul (hPkern_coeff_cont k)).mul continuousOn_const
    have hdiff_eq : f z - P.eval z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun w ↦ f w * ((w - z)⁻¹ - (Pkern w).eval z)) Γ := by
      rw [hCIF, hPeval, ← mul_sub, ← TauCeti.Contour.Cycle.integral_sub hcont1 hcont2]
      congr 1
      refine TauCeti.Contour.Cycle.integral_congr fun w _ ↦ ?_
      ring
    -- Pointwise bound on the integrand on L
    have hpt : ∀ w ∈ L, ‖f w * ((w - z)⁻¹ - (Pkern w).eval z)‖ ≤
        M * η⁻¹ * (1 / 2 : ℝ) ^ m := by
      intro w hw
      have hwz : w - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hznL (h ▸ hw)
      have hkern_sub : (w - z)⁻¹ - (Pkern w).eval z =
          ∑ ζ ∈ s, ψ ζ w * ((w - z)⁻¹ - (Pcomp ζ m w).eval z) := by
        have h1 : (w - z)⁻¹ = ∑ ζ ∈ s, ψ ζ w * (w - z)⁻¹ := by
          rw [← Finset.sum_mul, hψ_sum w hw, one_mul]
        have h2 : (Pkern w).eval z = ∑ ζ ∈ s, ψ ζ w * (Pcomp ζ m w).eval z := by
          rw [← coe_evalRingHom, map_sum]
          simp [coe_evalRingHom]
        calc
          (w - z)⁻¹ - (Pkern w).eval z
              = (∑ ζ ∈ s, ψ ζ w * (w - z)⁻¹) - ∑ ζ ∈ s, ψ ζ w * (Pcomp ζ m w).eval z := by
                  rw [← h1, h2]
          _ = ∑ ζ ∈ s, (ψ ζ w * (w - z)⁻¹ - ψ ζ w * (Pcomp ζ m w).eval z) :=
                (Finset.sum_sub_distrib _ _).symm
          _ = ∑ ζ ∈ s, ψ ζ w * ((w - z)⁻¹ - (Pcomp ζ m w).eval z) :=
                Finset.sum_congr rfl fun ζ _ ↦ by ring
      have hker_bd : ‖(w - z)⁻¹ - (Pkern w).eval z‖ ≤ η⁻¹ * (1 / 2 : ℝ) ^ m := by
        rw [hkern_sub]
        calc
          ‖∑ ζ ∈ s, ψ ζ w * ((w - z)⁻¹ - (Pcomp ζ m w).eval z)‖
              ≤ ∑ ζ ∈ s, ‖ψ ζ w * ((w - z)⁻¹ - (Pcomp ζ m w).eval z)‖ := norm_sum_le _ _
          _ ≤ ∑ ζ ∈ s, (φ ζ w / S w) * (η⁻¹ * (1 / 2 : ℝ) ^ m) := by
            refine Finset.sum_le_sum fun ζ _ ↦ ?_
            have hcoeff_nn : 0 ≤ φ ζ w / S w := div_nonneg (hφ_nonneg ζ w) (hS_pos w hw).le
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
            by_cases hφ0 : φ ζ w = 0
            · simp [hφ0]
            · have hφpos : 0 < φ ζ w := lt_of_le_of_ne (hφ_nonneg ζ w) (Ne.symm hφ0)
              have hwb : w ∈ ball ζ.1 (δf ζ) := by
                rw [mem_ball]
                have : 0 < δf ζ - dist w ζ.1 := by
                  rcases max_choice 0 (δf ζ - dist w ζ.1) with h0 | h1
                  · exfalso; exact hφpos.ne' h0
                  · exact h1 ▸ hφpos
                linarith
              have hterm : ‖(w - z)⁻¹ - (Pcomp ζ m w).eval z‖ ≤ η⁻¹ * (1 / 2 : ℝ) ^ m := by
                rw [sub_geom_poly_eval w z (qf ζ) m hwz, norm_mul, norm_inv, norm_pow]
                have hinv : ‖w - z‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη_pos (hη_le w hw z hz)
                have hpow : ‖1 - (w - z) * (qf ζ).eval z‖ ^ m ≤ (1 / 2 : ℝ) ^ m :=
                  pow_le_pow_left₀ (norm_nonneg _) (hhalf ζ w hwb z hz) m
                exact mul_le_mul hinv hpow (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hterm hcoeff_nn
          _ = (∑ ζ ∈ s, φ ζ w / S w) * (η⁻¹ * (1 / 2 : ℝ) ^ m) := by rw [Finset.sum_mul]
          _ = η⁻¹ * (1 / 2 : ℝ) ^ m := by
            rw [← Finset.sum_div, div_self (hS_pos w hw).ne', one_mul]
      rw [norm_mul]
      calc
        ‖f w‖ * ‖(w - z)⁻¹ - (Pkern w).eval z‖ ≤ M * (η⁻¹ * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul (hfM w hw) hker_bd (norm_nonneg _) hM_nonneg
        _ = M * η⁻¹ * (1 / 2 : ℝ) ^ m := by ring
    -- Apply cycle integral norm bound and convert (1/2)^m ≤ 2 / ρ^n
    have hint_bd :
        ‖TauCeti.Contour.Cycle.integral (fun w ↦ f w * ((w - z)⁻¹ - (Pkern w).eval z)) Γ‖ ≤
          CΓ * (M * η⁻¹ * (1 / 2 : ℝ) ^ m) :=
      TauCeti.Contour.Cycle.norm_integral_le_of_norm_le_const hpt
    have hpow_cmp : (1 / 2 : ℝ) ^ m ≤ 2 / ρ ^ n := by
      have hρ_pos : 0 < ρ := by linarith
      rw [le_div_iff₀ (pow_pos hρ_pos n)]
      have hρn : ρ ^ n = (2 : ℝ) ^ ((n : ℝ) / (D : ℝ)) := by
        rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_eq_div]
      have hhalf_m : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) m, Real.rpow_neg (by norm_num)]
      rw [hρn, hhalf_m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : -(m : ℝ) + (n : ℝ) / (D : ℝ) ≤ 1 := by
        have hlt : n < (m + 1) * D := by
          have := Nat.lt_div_mul_add (a := n) hD_pos
          simpa [m, Nat.add_mul, Nat.one_mul] using this
        have hltR : (n : ℝ) < ((m : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hlt
        have hDR : (0 : ℝ) < D := by exact_mod_cast hD_pos
        have hdiv : (n : ℝ) / (D : ℝ) ≤ (m : ℝ) + 1 := (div_le_iff₀ hDR).mpr hltR.le
        linarith
      calc
        (2 : ℝ) ^ (-(m : ℝ) + (n : ℝ) / (D : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 := Real.rpow_one 2
    rw [hdiff_eq, norm_mul, norm_inv]
    have hnorm2pi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm2pi]
    have hρn_pos : 0 < ρ ^ n := pow_pos (by linarith) n
    calc
      (2 * Real.pi)⁻¹ *
          ‖TauCeti.Contour.Cycle.integral (fun w ↦ f w * ((w - z)⁻¹ - (Pkern w).eval z)) Γ‖
          ≤ (2 * Real.pi)⁻¹ * (CΓ * (M * η⁻¹ * (1 / 2 : ℝ) ^ m)) := by
            gcongr
      _ = (2 * Real.pi)⁻¹ * CΓ * η⁻¹ * M * (1 / 2 : ℝ) ^ m := by ring
      _ ≤ (2 * Real.pi)⁻¹ * CΓ * η⁻¹ * M * (2 / ρ ^ n) := by
            gcongr
      _ = (2 * (2 * Real.pi)⁻¹ * CΓ * η⁻¹) * M / ρ ^ n := by ring
      _ ≤ A * M / ρ ^ n := by
            have hle : 2 * (2 * Real.pi)⁻¹ * CΓ * η⁻¹ ≤ A := by simp [A]
            gcongr

/-- Specialization of `Complex.exists_poly_exp_approx_of_differentiableOn` when `Kᶜ` is
connected (automatically implying `TauCeti.filledHull K = K`). -/
theorem exists_poly_exp_approx_of_isConnected_compl {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ρ : ℝ) (L : Set ℂ) (A : ℝ), 1 < ρ ∧ IsCompact L ∧ L ⊆ U \ K ∧ 0 < A ∧
      ∀ {f : ℂ → ℂ} {M : ℝ}, DifferentiableOn ℂ f U → 0 ≤ M →
        (∀ ζ ∈ L, ‖f ζ‖ ≤ M) → ∀ n : ℕ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
          ∀ z ∈ K, ‖f z - P.eval z‖ ≤ A * M / ρ ^ n := by
  have hK_unb : ¬ IsBounded Kᶜ := fun hbd ↦ by
    have huniv : IsBounded (univ : Set ℂ) := by
      rw [← Set.union_compl_self K]
      exact hK.isBounded.union hbd
    obtain ⟨R, hR⟩ := huniv.subset_closedBall (0 : ℂ)
    have hmem := mem_closedBall_zero_iff.mp (hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hmem
    linarith [le_max_left R 0]
  exact exists_poly_exp_approx_of_differentiableOn hK
    (TauCeti.filledHull_eq_self hKc.isPreconnected hK_unb) hU hKU

/-- Sharpness obstruction: on the unit circle `sphere 0 1`, whose complement is disconnected
(`TauCeti.filledHull (sphere 0 1) ≠ sphere 0 1`), the holomorphic function `z ↦ z⁻¹` on `{0}ᶜ`
cannot be approximated by polynomials at any geometric rate (or even with uniform error `< 1`). -/
theorem not_exists_poly_exp_approx_inv_sphere :
    ¬ ∃ (ρ A : ℝ), 1 < ρ ∧ 0 < A ∧
      ∀ n : ℕ, ∃ P : ℂ[X], P.natDegree ≤ n ∧
        ∀ z ∈ sphere (0 : ℂ) 1, ‖z⁻¹ - P.eval z‖ ≤ A / ρ ^ n := by
  rintro ⟨ρ, A, hρ, hA, happrox⟩
  have htend : Tendsto (fun n : ℕ ↦ A / ρ ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := A)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
          (inv_lt_one_of_one_lt₀ hρ))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨P, _, hP⟩ := happrox n
  exact not_exists_polynomial_norm_inv_lt_one_sphere ⟨P, fun z hz ↦ (hP z hz).trans_lt hn⟩

end Complex
