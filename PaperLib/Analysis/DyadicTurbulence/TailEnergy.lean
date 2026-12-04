module

public import PaperLib.Analysis.DyadicTurbulence.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tail Energy Bounds and Kolmogorov-Scale $L^3$ Integrability for Dyadic Leray–Hopf Solutions

This module establishes a priori tail-energy, one-sided shell amplitude, and Kolmogorov-scale
$L^3(0, T)$ shell integral estimates under standard Lean axioms for unforced Leray–Hopf solutions of
the viscous Desnyansky–Novikov dyadic shell system:

1. **Truncated tail energy inequality and universal one-sided lower bound**: subtracting the exact
   finite-prefix energy balance from the global Leray–Hopf energy inequality yields
   `DyadicModel.lerayHopf_tail_energy_le`, which combines with forward positivity conservation to
   prove `DyadicModel.lerayHopf_lower_bound_tail` and its asymptotic sub-self-similar specialization
   `DyadicModel.lerayHopf_eventually_lower_bound`.
2. **Uniform shell amplitude and Kolmogorov-scale $L^3(0, T)$ bounds**: uniform $\ell^2$ energy
   boundedness yields `DyadicModel.lerayHopf_mode_bound`, and a doubly-exponential sublinear
   iteration against $H^1$ dissipation proves `DyadicModel.lerayHopf_cube_integral_bound`.

## Main declarations

* `DyadicModel.lerayHopf_tail_energy_le`
* `DyadicModel.lerayHopf_lower_bound_tail`
* `DyadicModel.lerayHopf_eventually_lower_bound`
* `DyadicModel.lerayHopf_mode_bound`
* `DyadicModel.lerayHopf_cube_integral_bound`
-/

@[expose] public section

namespace DyadicModel

open MeasureTheory Set Filter Topology

/-! ### Initial-data summability, truncated tail energy inequality, and one-sided lower bound -/

private lemma summable_sq_of_isLittleO_subSelfSimilar {lam beta : ℝ} {a : ℕ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta)
    (ha : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ a (n + 1))
      (fun n : ℕ ↦ lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ)))) :
    Summable (fun n : ℕ ↦ a (n + 1) ^ 2) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have h_ev := Asymptotics.isLittleO_iff.1 ha zero_lt_one
  rw [eventually_atTop] at h_ev
  rcases h_ev with ⟨N₀, hN₀⟩
  set r : ℝ := lam ^ (2 * (2 - beta))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (le_of_lt hlam0) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  have hr_sum : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).comp_injective (add_left_injective 1)
  have hr_shift : Summable (fun k : ℕ ↦ r ^ (k + N₀ + 1)) := by
    simpa [Nat.add_assoc, Nat.add_comm] using (summable_nat_add_iff N₀).2 hr_sum
  refine (summable_nat_add_iff N₀).1 ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hr_shift
  have hb := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hlam0 _)] at hb
  have hsq : a (k + N₀ + 1) ^ 2 ≤ (lam ^ ((2 - beta) * ((k + N₀ + 1 : ℕ) : ℝ))) ^ 2 := by
    rw [← sq_abs (a (k + N₀ + 1))]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hr_eq : (lam ^ ((2 - beta) * ((k + N₀ + 1 : ℕ) : ℝ))) ^ 2 = r ^ (k + N₀ + 1) := by
    dsimp only [r]
    rw [← Real.rpow_natCast (lam ^ ((2 - beta) * _)), ← Real.rpow_natCast (lam ^ (2 * (2 - beta))),
      ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_mul (le_of_lt hlam0)]
    congr 1; push_cast; ring
  exact hsq.trans_eq hr_eq

private lemma prefix_energy_identity {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    (∑ n ∈ Finset.range N, (u (n + 1) t ^ 2 +
      2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2)) +
      2 * lam ^ (beta * ((N + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u N τ ^ 2 * u (N + 1) τ) =
    ∑ n ∈ Finset.range N, a (n + 1) ^ 2 := by
  induction N with
  | zero =>
    have h0 : ∫ τ in (0 : ℝ)..t, u 0 τ ^ 2 * u 1 τ = 0 := by
      refine (intervalIntegral.integral_congr (fun τ hτ ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le ht.1] at hτ
      simp [hu.1 τ ⟨hτ.1, le_trans hτ.2 ht.2⟩]
    simp [h0]
  | succ N ih =>
    have hmode := hu.energy_mode_identity hT N MemLp.zero ht
    simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, add_zero] at hmode
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hN2 : (N + 1 : ℕ) + 1 = N + 2 := rfl
    rw [hN2]
    linarith

/-- Truncated tail Leray–Hopf energy inequality: for any unforced Leray–Hopf solution $u$ on
$[0, T]$ ($\lambda > 0$, $T \ge 0$) with $\ell^2$ initial data $a$, subtracting the exact
low-frequency energy identity on shells $1, \dots, N$ from the global Leray–Hopf inequality yields
the tail energy bound starting at shell $N + 1$. -/
theorem lerayHopf_tail_energy_le {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u) (N : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑' n : ℕ, (u (n + N + 1) t ^ 2 +
      2 * lam ^ (2 * ((n + N + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + N + 1) τ ^ 2) ≤
    (∑' n : ℕ, a (n + N + 1) ^ 2) +
      2 * lam ^ (beta * ((N + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u N τ ^ 2 * u (N + 1) τ := by
  let L : ℕ → ℝ := fun n ↦
    u (n + 1) t ^ 2 + 2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + 1) τ ^ 2
  have hL_sum : Summable L := hu.summable_energy_lhs hlam hT ht
  have hL_split := hL_sum.sum_add_tsum_nat_add N
  have ha_split := ha_l2.sum_add_tsum_nat_add N
  have hglob := hu.2.2.2 t ht
  simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, add_zero] at hglob
  have hpref := prefix_energy_identity hu.1 hT ht N
  have hL_tail_eq : (∑' n : ℕ, L (n + N)) = ∑' n : ℕ, (u (n + N + 1) t ^ 2 +
      2 * lam ^ (2 * ((n + N + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + N + 1) τ ^ 2) := rfl
  have ha_tail_eq : (∑' n : ℕ, (fun m ↦ a (m + 1) ^ 2) (n + N)) =
      ∑' n : ℕ, a (n + N + 1) ^ 2 := rfl
  rw [← hL_tail_eq, ← ha_tail_eq]
  change (∑ n ∈ Finset.range N, L n) +
      2 * lam ^ (beta * ((N + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u N τ ^ 2 * u (N + 1) τ) =
      ∑ n ∈ Finset.range N, a (n + 1) ^ 2 at hpref
  change ∑' n : ℕ, L n ≤ ∑' n : ℕ, a (n + 1) ^ 2 at hglob
  linarith

/-- Universal tail-energy lower bound for unforced Leray–Hopf solutions: for every shell $N + 1$
and every $t \in [0, T]$, forward positivity conservation and `lerayHopf_tail_energy_le` prevent
any shell from dropping below $-\bigl(\sum_{n=0}^\infty a_{n+N+1}^2\bigr)^{1/2}$. -/
theorem lerayHopf_lower_bound_tail {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u) (N : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    -Real.sqrt (∑' n : ℕ, a (n + N + 1) ^ 2) ≤ u (N + 1) t := by
  by_cases hneg : u (N + 1) t < 0
  · have h_all_neg : ∀ τ ∈ Icc 0 t, u (N + 1) τ < 0 := by
      intro τ hτ
      by_contra h_ge
      push Not at h_ge
      have h_pos := dyadic_nonneg_of_initial_nonneg hu.1 (le_of_lt hlam) N (fun _ _ ↦ rfl)
        ⟨hτ.1, le_trans hτ.2 ht.2⟩ ⟨hτ.2, ht.2⟩ h_ge
      linarith
    have h_flux_nonpos : ∫ τ in (0 : ℝ)..t, u N τ ^ 2 * u (N + 1) τ ≤ 0 := by
      have h_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, -(u N τ ^ 2 * u (N + 1) τ) :=
        intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ by
          have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u N τ))
            (le_of_lt (h_all_neg τ hτ))
          linarith
      rw [intervalIntegral.integral_neg] at h_nn
      linarith
    have h_flux_term_nonpos :
        2 * lam ^ (beta * ((N + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..t, u N τ ^ 2 * u (N + 1) τ) ≤
          0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (Real.rpow_nonneg (le_of_lt hlam) _)) h_flux_nonpos
    have h_tail := lerayHopf_tail_energy_le hlam hT ha_l2 hu N ht
    have h_tail_sum : Summable (fun n : ℕ ↦ u (n + N + 1) t ^ 2 +
        2 * lam ^ (2 * ((n + N + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + N + 1) τ ^ 2) := by
      have h0 := hu.summable_energy_lhs hlam hT ht
      simpa [Nat.add_assoc] using (summable_nat_add_iff N).2 h0
    have h_term_nn : ∀ n : ℕ, 0 ≤ u (n + N + 1) t ^ 2 +
        2 * lam ^ (2 * ((n + N + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t, u (n + N + 1) τ ^ 2 := by
      intro n
      refine add_nonneg (sq_nonneg _) (mul_nonneg ?_ ?_)
      · exact mul_nonneg zero_le_two (Real.rpow_nonneg (le_of_lt hlam) _)
      · exact intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have h_zero_le := h_tail_sum.le_tsum 0 fun n _ ↦ h_term_nn n
    simp only [zero_add] at h_zero_le
    have hdiss0_nn : 0 ≤ 2 * lam ^ (2 * ((N + 1 : ℕ) : ℝ)) *
        ∫ τ in (0 : ℝ)..t, u (N + 1) τ ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (le_of_lt hlam) _))
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    have h_sq_le : u (N + 1) t ^ 2 ≤ ∑' n : ℕ, a (n + N + 1) ^ 2 := by linarith
    have h_sqrt := Real.sqrt_le_sqrt h_sq_le
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg] at h_sqrt
    linarith
  · push Not at hneg
    linarith [Real.sqrt_nonneg (∑' n : ℕ, a (n + N + 1) ^ 2)]

/-- Asymptotic sub-self-similar lower bound: for $\lambda > 1$, $\beta > 2$, $T \ge 0$, and
$a_{n+1} = o(\lambda^{(2 - \beta)(n + 1)})$, for every $\varepsilon > 0$ there exists $N_0$ such
that every unforced Leray–Hopf solution $u$ satisfies
$u_{N+1}(t) \ge -\varepsilon \lambda^{(2 - \beta)(N + 1)}$ for all $N \ge N_0$ and
$t \in [0, T]$. -/
theorem lerayHopf_eventually_lower_bound {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (ha : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ a (n + 1))
      (fun n : ℕ ↦ lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ))))
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      -ε * lam ^ ((2 - beta) * ((N + 1 : ℕ) : ℝ)) ≤ u (N + 1) t := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have ha_l2 := summable_sq_of_isLittleO_subSelfSimilar hlam hbeta ha
  set r : ℝ := lam ^ (2 * (2 - beta))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hlam0 _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.2 hr_lt_one
  let η : ℝ := ε * Real.sqrt (1 - r)
  have hη_pos : 0 < η := mul_pos hε (Real.sqrt_pos.2 h1mr)
  have h_ev := Asymptotics.isLittleO_iff.1 ha hη_pos
  rw [eventually_atTop] at h_ev
  rcases h_ev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN t ht ↦ ?_⟩
  have hlow := lerayHopf_lower_bound_tail hlam0 hT ha_l2 hu N ht
  have ha_tail_sum : Summable (fun n : ℕ ↦ a (n + N + 1) ^ 2) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff N).2 ha_l2
  let cN : ℝ := lam ^ ((2 - beta) * ((N + 1 : ℕ) : ℝ))
  have hcN_pos : 0 < cN := Real.rpow_pos_of_pos hlam0 _
  have hgeom_sum : Summable (fun n : ℕ ↦ (η * cN) ^ 2 * r ^ n) :=
    (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one).mul_left ((η * cN) ^ 2)
  have hterm_le : ∀ n : ℕ, a (n + N + 1) ^ 2 ≤ (η * cN) ^ 2 * r ^ n := by
    intro n
    have hb := hN₀ (n + N) (le_trans hN (Nat.le_add_left N n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hlam0 _)] at hb
    have hsq : a (n + N + 1) ^ 2 ≤
        (η * lam ^ ((2 - beta) * ((n + N + 1 : ℕ) : ℝ))) ^ 2 := by
      rw [← sq_abs (a (n + N + 1))]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hpow_eq : (lam ^ ((2 - beta) * ((n + N + 1 : ℕ) : ℝ))) ^ 2 = cN ^ 2 * r ^ n := by
      dsimp only [cN, r]
      rw [← Real.rpow_natCast (lam ^ ((2 - beta) * ((n + N + 1 : ℕ) : ℝ))),
        ← Real.rpow_natCast (lam ^ ((2 - beta) * ((N + 1 : ℕ) : ℝ))),
        ← Real.rpow_natCast (lam ^ (2 * (2 - beta))),
        ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_mul (le_of_lt hlam0),
        ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_add hlam0]
      congr 1; push_cast; ring
    calc a (n + N + 1) ^ 2
        ≤ (η * lam ^ ((2 - beta) * ((n + N + 1 : ℕ) : ℝ))) ^ 2 := hsq
      _ = η ^ 2 * (lam ^ ((2 - beta) * ((n + N + 1 : ℕ) : ℝ))) ^ 2 := mul_pow _ _ 2
      _ = η ^ 2 * (cN ^ 2 * r ^ n) := by rw [hpow_eq]
      _ = (η * cN) ^ 2 * r ^ n := by ring
  have htsum_le : ∑' n : ℕ, a (n + N + 1) ^ 2 ≤ (ε * cN) ^ 2 := by
    calc ∑' n : ℕ, a (n + N + 1) ^ 2
        ≤ ∑' n : ℕ, (η * cN) ^ 2 * r ^ n := ha_tail_sum.tsum_le_tsum hterm_le hgeom_sum
      _ = (η * cN) ^ 2 * ∑' n : ℕ, r ^ n := tsum_mul_left
      _ = (η * cN) ^ 2 * (1 - r)⁻¹ := by
          rw [tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one]
      _ = (ε * cN) ^ 2 := by
          dsimp only [η]
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1mr)]
          field_simp [ne_of_gt h1mr]
  have hsqrt_le : Real.sqrt (∑' n : ℕ, a (n + N + 1) ^ 2) ≤ ε * cN := by
    calc Real.sqrt (∑' n : ℕ, a (n + N + 1) ^ 2)
        ≤ Real.sqrt ((ε * cN) ^ 2) := Real.sqrt_le_sqrt htsum_le
      _ = ε * cN := Real.sqrt_sq (mul_nonneg (le_of_lt hε) (le_of_lt hcN_pos))
  dsimp only [cN] at hsqrt_le
  linarith

/-- Uniform shell amplitude bound for Leray–Hopf solutions: uniform $\ell^2$ boundedness on
$[0, T]$ implies a uniform $\ell^\infty$ bound across all shells $k \in \mathbb{N}$ and times
$t \in [0, T]$. -/
theorem lerayHopf_mode_bound {lam beta T : ℝ} {a : ℕ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hu : IsLerayHopfSolution lam beta T a f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, |u k t| ≤ C := by
  rcases hu.2.1 with ⟨M, hM⟩
  refine ⟨Real.sqrt (max M 0), Real.sqrt_nonneg _, fun k t ht ↦ ?_⟩
  cases k with
  | zero =>
    rw [hu.1.1 t ht, abs_zero]
    exact Real.sqrt_nonneg _
  | succ m =>
    have hsq : u (m + 1) t ^ 2 ≤ max M 0 :=
      ((hM t ht).1.le_tsum m fun _ _ ↦ sq_nonneg _).trans ((hM t ht).2.trans (le_max_left M 0))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-! ### Uniform Kolmogorov-scale $L^3(0, T)$ shell integral bound -/

private noncomputable def shellCubeIntegral (lam beta T : ℝ) (u : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, |u (m + 1) τ| ^ 3

private noncomputable def shellSkipIntegral (lam beta T : ℝ) (u : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 3) τ|

private noncomputable def shellFluxAbsIntegral (lam beta T : ℝ) (u : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 2) τ|

private noncomputable def shellCombinedIntegral (lam beta T : ℝ) (u : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  shellCubeIntegral lam beta T u (m + 1) + shellSkipIntegral lam beta T u m

private lemma abs_le_add_two_mul_of_neg_le {x ε : ℝ} (hε : 0 ≤ ε) (hx : -ε ≤ x) :
    |x| ≤ x + 2 * ε := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg (lt_of_not_ge h)]; linarith

private lemma abs_cube_le_cube_add_two_mul_sq {x ε : ℝ} (hε : 0 ≤ ε) (hx : -ε ≤ x) :
    |x| ^ 3 ≤ x ^ 3 + 2 * ε * x ^ 2 := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
    have : 0 ≤ 2 * ε * x ^ 2 := mul_nonneg (mul_nonneg zero_le_two hε) (sq_nonneg x)
    linarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    have hdiff : (-x) ^ 3 - x ^ 3 = 2 * (-x) * x ^ 2 := by ring
    have hle : 2 * (-x) * x ^ 2 ≤ 2 * ε * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    linarith

private lemma eventually_flux_abs_bound {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (ha : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ a (n + 1))
      (fun n : ℕ ↦ lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ))))
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u) :
    ∃ N₁ : ℕ, ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ m ≥ N₁, shellFluxAbsIntegral lam beta T u m ≤ C_F := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have ha_l2 := summable_sq_of_isLittleO_subSelfSimilar hlam hbeta ha
  rcases lerayHopf_eventually_lower_bound hlam hbeta hT ha hu zero_lt_one with ⟨N₁, hN₁⟩
  let E₀ : ℝ := ∑' n : ℕ, a (n + 1) ^ 2
  let D₀ : ℝ := ∑' n : ℕ, lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2
  have hE₀_nn : 0 ≤ E₀ := tsum_nonneg fun _ ↦ sq_nonneg _
  have hD₀_nn : 0 ≤ D₀ := tsum_nonneg fun n ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  let C_F : ℝ := (1 / 2 : ℝ) * E₀ + 2 * lam ^ 2 * D₀
  refine ⟨N₁, C_F, by positivity, fun m hm ↦ ?_⟩
  let εₘ : ℝ := lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ))
  have hεₘ_nn : 0 ≤ εₘ := Real.rpow_nonneg (le_of_lt hlam0) _
  have h_lhs_int : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2 * |u (m + 2) τ|) volume 0 T :=
    (((hu.1.continuousOn (m + 1)).pow 2).mul (hu.1.continuousOn (m + 2)).abs)
      |>.intervalIntegrable_of_Icc hT
  have h_signed_int : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2 * u (m + 2) τ) volume 0 T :=
    (((hu.1.continuousOn (m + 1)).pow 2).mul (hu.1.continuousOn (m + 2)))
      |>.intervalIntegrable_of_Icc hT
  have h_sq_int : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2) volume 0 T :=
    ((hu.1.continuousOn (m + 1)).pow 2).intervalIntegrable_of_Icc hT
  have h_mono : (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 2) τ|) ≤
      (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * u (m + 2) τ) +
        2 * εₘ * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 := by
    have hpt : ∀ τ ∈ Icc 0 T,
        u (m + 1) τ ^ 2 * |u (m + 2) τ| ≤
          u (m + 1) τ ^ 2 * u (m + 2) τ + 2 * εₘ * u (m + 1) τ ^ 2 := by
      intro τ hτ
      have hlow := hN₁ (m + 1) (le_trans hm (Nat.le_succ m)) τ hτ
      simp only [neg_one_mul] at hlow
      have habs := abs_le_add_two_mul_of_neg_le hεₘ_nn hlow
      have hmul := mul_le_mul_of_nonneg_left habs (sq_nonneg (u (m + 1) τ))
      dsimp only [εₘ]; linarith
    have hrhs_int : IntervalIntegrable
        (fun τ ↦ u (m + 1) τ ^ 2 * u (m + 2) τ + 2 * εₘ * u (m + 1) τ ^ 2) volume 0 T :=
      h_signed_int.add (h_sq_int.const_mul (2 * εₘ))
    calc (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 2) τ|)
        ≤ ∫ τ in (0 : ℝ)..T, (u (m + 1) τ ^ 2 * u (m + 2) τ + 2 * εₘ * u (m + 1) τ ^ 2) :=
          intervalIntegral.integral_mono_on hT h_lhs_int hrhs_int hpt
      _ = (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * u (m + 2) τ) +
            2 * εₘ * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 := by
          rw [intervalIntegral.integral_add h_signed_int (h_sq_int.const_mul _),
            intervalIntegral.integral_const_mul]
  have hpref := prefix_energy_identity hu.1 hT ⟨hT, le_rfl⟩ (m + 1)
  have hpref_nn : 0 ≤ ∑ n ∈ Finset.range (m + 1), (u (n + 1) T ^ 2 +
      2 * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2) := by
    refine Finset.sum_nonneg fun n _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg ?_ ?_)
    · exact mul_nonneg zero_le_two (Real.rpow_nonneg (le_of_lt hlam0) _)
    · exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have ha_part_le : ∑ n ∈ Finset.range (m + 1), a (n + 1) ^ 2 ≤ E₀ :=
    ha_l2.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ sq_nonneg _
  have hflux_le : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * u (m + 2) τ) ≤ (1 / 2 : ℝ) * E₀ := by
    have h2 : (m + 1 + 1 : ℕ) = m + 2 := rfl
    rw [h2] at hpref
    linarith
  have hdiss_le : lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) ≤ D₀ :=
    hu.2.2.1.le_tsum m fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  have hexp_eq : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (2 * εₘ) =
      2 * lam ^ 2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) := by
    dsimp only [εₘ]
    calc lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (2 * lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ)))
        = 2 * (lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ))) := by
            ring
      _ = 2 * lam ^ (2 * ((m + 2 : ℕ) : ℝ)) := by
            congr 1; rw [← Real.rpow_add hlam0]; congr 1; ring
      _ = 2 * (lam ^ 2 * lam ^ (2 * ((m + 1 : ℕ) : ℝ))) := by
            congr 1
            have hcast : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) = 2 + 2 * ((m + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hcast, Real.rpow_add hlam0, Real.rpow_two]
      _ = _ := by ring
  have hmul_mono := mul_le_mul_of_nonneg_left h_mono
    (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 2 : ℕ) : ℝ)))
  rw [mul_add, ← mul_assoc, hexp_eq, mul_assoc (2 * lam ^ 2)] at hmul_mono
  have h2lam_nn : 0 ≤ 2 * lam ^ 2 := by positivity
  have hdiss_scaled : (2 * lam ^ 2) *
      (lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) ≤
      (2 * lam ^ 2) * D₀ := mul_le_mul_of_nonneg_left hdiss_le h2lam_nn
  dsimp only [shellFluxAbsIntegral, C_F]
  linarith

private lemma integral_mul_le_sqrt_mul_sqrt {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    (∫ τ in (0 : ℝ)..T, f τ * g τ) ≤
      Real.sqrt (∫ τ in (0 : ℝ)..T, f τ ^ 2) * Real.sqrt (∫ τ in (0 : ℝ)..T, g τ ^ 2) := by
  let A : ℝ := ∫ τ in (0 : ℝ)..T, f τ ^ 2
  let B : ℝ := ∫ τ in (0 : ℝ)..T, f τ * g τ
  let C : ℝ := ∫ τ in (0 : ℝ)..T, g τ ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  by_cases hB : B ≤ 0
  · exact hB.trans (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C))
  · push Not at hB
    have hf2_int : IntervalIntegrable (fun τ ↦ f τ ^ 2) volume 0 T :=
      (hf.pow 2).intervalIntegrable_of_Icc hT
    have hfg_int : IntervalIntegrable (fun τ ↦ f τ * g τ) volume 0 T :=
      (hf.mul hg).intervalIntegrable_of_Icc hT
    have hg2_int : IntervalIntegrable (fun τ ↦ g τ ^ 2) volume 0 T :=
      (hg.pow 2).intervalIntegrable_of_Icc hT
    have hquad : ∀ x : ℝ, 0 ≤ x ^ 2 * A - 2 * x * B + C := by
      intro x
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..T, (x * f τ - g τ) ^ 2 :=
        intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
      have hexp : (fun τ ↦ (x * f τ - g τ) ^ 2) =
          fun τ ↦ (x ^ 2 * f τ ^ 2 - (2 * x) * (f τ * g τ)) + g τ ^ 2 := by
        ext τ; ring
      rw [hexp, intervalIntegral.integral_add ((hf2_int.const_mul _).sub (hfg_int.const_mul _))
        hg2_int, intervalIntegral.integral_sub (hf2_int.const_mul _) (hfg_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      dsimp only [A, B, C]; linarith
    have hA_pos : 0 < A := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hpos
      · exfalso
        have hq := hquad ((C + 1) / B)
        rw [← hA0, mul_zero, zero_sub] at hq
        have hsimp : 2 * ((C + 1) / B) * B = 2 * (C + 1) := by field_simp [ne_of_gt hB]
        linarith
      · exact hpos
    have hdisc : B ^ 2 ≤ A * C := by
      have hq := hquad (B / A)
      have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hA_pos)
      have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [ne_of_gt hA_pos]; ring
      linarith
    calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq (le_of_lt hB)).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

private lemma nat_mul_two_add_one_le_two_pow (R : ℕ) : R * (2 * R + 1) ≤ 2 ^ (2 * R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    cases R with
    | zero => decide
    | succ r =>
      have hpow : 2 ^ (2 * (r + 2)) = 4 * 2 ^ (2 * (r + 1)) := by
        have : 2 * (r + 2) = 2 * (r + 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hpow]
      nlinarith

private lemma nat_mul_linear_le_two_pow (R D : ℕ) :
    R * (2 * R + D + 1) ≤ 2 ^ (2 * R + D) := by
  induction D with
  | zero => simpa using nat_mul_two_add_one_le_two_pow R
  | succ D ih =>
    have hpow : 2 ^ (2 * R + (D + 1)) = 2 * 2 ^ (2 * R + D) := by
      have : 2 * R + (D + 1) = (2 * R + D) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]
    nlinarith

private lemma exists_nat_mul_lt_two_pow (R M : ℕ) : ∃ k : ℕ, R * (M + k) < 2 ^ k := by
  let S : ℕ := R * M + R + 1
  refine ⟨2 * S, ?_⟩
  have hle := nat_mul_linear_le_two_pow S 0
  simp only [add_zero] at hle
  have hlt : R * (M + 2 * S) < S * (2 * S + 1) := by
    have hS1 : R + 1 ≤ S := by dsimp only [S]; omega
    have hS2 : R * M < 2 * S := by
      dsimp only [S]
      have : 0 ≤ R * M := Nat.zero_le _
      omega
    calc R * (M + 2 * S) = R * M + R * (2 * S) := by ring
      _ < 2 * S + R * (2 * S) := Nat.add_lt_add_right hS2 _
      _ = (R + 1) * (2 * S) := by ring
      _ ≤ S * (2 * S) := Nat.mul_le_mul_right (2 * S) hS1
      _ ≤ S * (2 * S + 1) := Nat.mul_le_mul_left S (Nat.le_succ _)
  exact lt_of_lt_of_le hlt hle

private lemma seq_bdd_of_le_add_sqrt_of_exp_bound {Z : ℕ → ℝ} {C₁ C₂ A Λ : ℝ} {N₀ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ : 1 ≤ Λ)
    (hrec : ∀ m ≥ N₀, Z m ≤ C₁ + C₂ * Real.sqrt (Z (m + 1)))
    (hexp : ∀ m ≥ N₀, Z m ≤ A * Λ ^ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≥ N₀, Z m ≤ B := by
  let S : ℝ := max 1 (C₁ + C₂)
  have hS_ge1 : 1 ≤ S := le_max_left 1 _
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hC_sum : C₁ + C₂ ≤ S := le_max_right 1 _
  let B : ℝ := S ^ 2
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  refine ⟨B, le_of_lt hB_pos, fun m₀ hm₀ ↦ ?_⟩
  let W : ℕ → ℝ := fun m ↦ max (Z m) B
  let U : ℕ → ℝ := fun m ↦ W m / B
  have hU_ge1 : ∀ m : ℕ, 1 ≤ U m := fun m ↦ by
    dsimp only [U, W]
    exact (one_le_div hB_pos).2 (le_max_right _ _)
  have hU_sq_step : ∀ m ≥ N₀, U m ^ 2 ≤ U (m + 1) := by
    intro m hm
    have hW1_geB : B ≤ W (m + 1) := le_max_right _ _
    have hsqrt_geS : S ≤ Real.sqrt (W (m + 1)) := by
      calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq (le_of_lt hS_pos)).symm
        _ ≤ Real.sqrt (W (m + 1)) := Real.sqrt_le_sqrt hW1_geB
    have hsqrt_ge1 : 1 ≤ Real.sqrt (W (m + 1)) := le_trans hS_ge1 hsqrt_geS
    have hZ_step : Z m ≤ S * Real.sqrt (W (m + 1)) := by
      have hsqrt_mono : Real.sqrt (Z (m + 1)) ≤ Real.sqrt (W (m + 1)) :=
        Real.sqrt_le_sqrt (le_max_left _ _)
      calc Z m ≤ C₁ + C₂ * Real.sqrt (Z (m + 1)) := hrec m hm
        _ ≤ C₁ * Real.sqrt (W (m + 1)) + C₂ * Real.sqrt (W (m + 1)) := by nlinarith
        _ = (C₁ + C₂) * Real.sqrt (W (m + 1)) := by ring
        _ ≤ S * Real.sqrt (W (m + 1)) :=
            mul_le_mul_of_nonneg_right hC_sum (Real.sqrt_nonneg _)
    have hB_step : B ≤ S * Real.sqrt (W (m + 1)) := by dsimp only [B]; nlinarith
    have hW_step : W m ≤ S * Real.sqrt (W (m + 1)) := max_le hZ_step hB_step
    have hW_nn : 0 ≤ W m := le_trans (le_of_lt hB_pos) (le_max_right _ _)
    have hW_sq : W m ^ 2 ≤ B * W (m + 1) := by
      have hsq := pow_le_pow_left₀ hW_nn hW_step 2
      rw [mul_pow, Real.sq_sqrt (le_trans (le_of_lt hB_pos) hW1_geB)] at hsq
      exact hsq
    dsimp only [U]
    rw [div_pow, div_le_div_iff₀ (pow_pos hB_pos 2) hB_pos]
    nlinarith
  have hU_iter : ∀ k : ℕ, U m₀ ^ (2 ^ k) ≤ U (m₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hpow, pow_mul]
      have h1 : (U m₀ ^ (2 ^ k)) ^ 2 ≤ U (m₀ + k) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one (hU_ge1 m₀)) _) ih 2
      exact h1.trans (hU_sq_step (m₀ + k) (le_trans hm₀ (Nat.le_add_right m₀ k)))
  by_contra hgt
  push Not at hgt
  have hU_gt1 : 1 < U m₀ := by
    dsimp only [U, W]
    rw [one_lt_div hB_pos]
    exact lt_of_lt_of_le hgt (le_max_left _ _)
  let δ : ℝ := U m₀ - 1
  have hδ_pos : 0 < δ := sub_pos.2 hU_gt1
  obtain ⟨r, hr⟩ := exists_nat_gt (max Λ 2 / δ)
  have hUm_pow_r : max Λ 2 ≤ U m₀ ^ r := by
    have hbern : 1 + (r : ℝ) * δ ≤ (1 + δ) ^ r := one_add_mul_le_pow (by linarith) r
    have hmul : max Λ 2 < (r : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hr
    have heq : 1 + δ = U m₀ := by dsimp only [δ]; ring
    rw [heq] at hbern
    linarith
  have hUm_pow_ge2 : (2 : ℝ) ≤ U m₀ ^ r := le_trans (le_max_right Λ 2) hUm_pow_r
  have hUm_pow_geΛ : Λ ≤ U m₀ ^ r := le_trans (le_max_left Λ 2) hUm_pow_r
  let K₀ : ℝ := max (A / B) 1
  have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
  obtain ⟨q, hq⟩ := exists_nat_gt K₀
  have hK₀_le_pow : K₀ ≤ (2 : ℝ) ^ q := by
    have hq_nat : (q : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := q))
    exact (le_of_lt hq).trans hq_nat
  obtain ⟨k, hk⟩ := exists_nat_mul_lt_two_pow r (m₀ + q)
  have h_upper : U (m₀ + k) ≤ K₀ * Λ ^ (m₀ + k) := by
    dsimp only [U, W]
    rw [div_le_iff₀ hB_pos]
    have hΛ_ge1 : 1 ≤ Λ ^ (m₀ + k) := one_le_pow₀ hΛ
    have hZ_b := hexp (m₀ + k) (le_trans hm₀ (Nat.le_add_right m₀ k))
    have h1 : Z (m₀ + k) ≤ K₀ * Λ ^ (m₀ + k) * B := by
      have hAB : A ≤ K₀ * B := by
        have : A / B ≤ K₀ := le_max_left _ _
        rwa [div_le_iff₀ hB_pos] at this
      calc Z (m₀ + k) ≤ A * Λ ^ (m₀ + k) := hZ_b
        _ ≤ (K₀ * B) * Λ ^ (m₀ + k) :=
            mul_le_mul_of_nonneg_right hAB (pow_nonneg (le_trans zero_le_one hΛ) _)
        _ = K₀ * Λ ^ (m₀ + k) * B := by ring
    have h2 : B ≤ K₀ * Λ ^ (m₀ + k) * B := by
      have hprod_ge1 : 1 ≤ K₀ * Λ ^ (m₀ + k) := one_le_mul_of_one_le_of_one_le hK₀_ge1 hΛ_ge1
      nlinarith
    exact max_le h1 h2
  have h_lower : K₀ * Λ ^ (m₀ + k) < U m₀ ^ (2 ^ k) := by
    calc K₀ * Λ ^ (m₀ + k)
        ≤ (2 : ℝ) ^ q * Λ ^ (m₀ + k) :=
          mul_le_mul_of_nonneg_right hK₀_le_pow (pow_nonneg (le_trans zero_le_one hΛ) _)
      _ ≤ (U m₀ ^ r) ^ q * (U m₀ ^ r) ^ (m₀ + k) := by
          refine mul_le_mul (pow_le_pow_left₀ zero_le_two hUm_pow_ge2 q)
            (pow_le_pow_left₀ (le_trans zero_le_one hΛ) hUm_pow_geΛ (m₀ + k))
            (pow_nonneg (le_trans zero_le_one hΛ) _)
            (pow_nonneg (pow_nonneg (le_trans zero_le_one (le_of_lt hU_gt1)) r) q)
      _ = U m₀ ^ (r * (m₀ + k + q)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1; ring
      _ < U m₀ ^ (2 ^ k) := by
          refine pow_lt_pow_right₀ hU_gt1 ?_
          have : m₀ + k + q = m₀ + q + k := by omega
          rwa [this]
  linarith [hU_iter k]

private lemma cube_product_pointwise_bound {lam beta : ℝ} (hlam0 : 0 < lam) {u : ℕ → ℝ → ℝ}
    (m : ℕ) (τ : ℝ)
    (hlow2 : -lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ)) ≤ u (m + 2) τ)
    (hlow3 : -lam ^ ((2 - beta) * ((m + 3 : ℕ) : ℝ)) ≤ u (m + 3) τ) :
    lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * |u (m + 2) τ| ^ 3 +
        lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * |u (m + 3) τ|) ≤
      (dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 1) τ * u (m + 3) τ +
          u (m + 2) τ * dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 2) τ) +
        (2 * lam ^ (4 - beta)) * (lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2) +
        (2 * lam ^ beta + (1 + lam ^ 2) / (2 * lam)) *
          (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) * u (m + 2) τ ^ 2) +
        ((1 + lam ^ 2) / (2 * lam)) * (lam ^ (2 * ((m + 3 : ℕ) : ℝ)) * u (m + 3) τ ^ 2) +
        lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (|u (m + 2) τ| * u (m + 3) τ ^ 2) +
        lam ^ (beta * ((m + 4 : ℕ) : ℝ)) * (|u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|) := by
  let ε₂ : ℝ := lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ))
  let ε₃ : ℝ := lam ^ ((2 - beta) * ((m + 3 : ℕ) : ℝ))
  have hε₂_nn : 0 ≤ ε₂ := Real.rpow_nonneg (le_of_lt hlam0) _
  have hε₃_nn : 0 ≤ ε₃ := Real.rpow_nonneg (le_of_lt hlam0) _
  let c_b3 : ℝ := lam ^ (beta * ((m + 3 : ℕ) : ℝ))
  let c_b4 : ℝ := lam ^ (beta * ((m + 4 : ℕ) : ℝ))
  let g_prod : ℝ := dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 1) τ * u (m + 3) τ +
    u (m + 2) τ * dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 2) τ
  let g_d1 : ℝ := lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2
  let g_d2 : ℝ := lam ^ (2 * ((m + 2 : ℕ) : ℝ)) * u (m + 2) τ ^ 2
  let g_d3 : ℝ := lam ^ (2 * ((m + 3 : ℕ) : ℝ)) * u (m + 3) τ ^ 2
  let g_nl1 : ℝ := |u (m + 2) τ| * u (m + 3) τ ^ 2
  let g_nl2 : ℝ := |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|
  let k1 : ℝ := 2 * lam ^ (4 - beta)
  let k2 : ℝ := 2 * lam ^ beta + (1 + lam ^ 2) / (2 * lam)
  let k3 : ℝ := (1 + lam ^ 2) / (2 * lam)
  have h_cube := abs_cube_le_cube_add_two_mul_sq hε₂_nn hlow2
  have h_abs3 := abs_le_add_two_mul_of_neg_le hε₃_nn hlow3
  have h_r1 := mul_le_mul_of_nonneg_left h_cube
    (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 3 : ℕ) : ℝ)))
  have h_r2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h_abs3 (sq_nonneg (u (m + 1) τ)))
    (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 2 : ℕ) : ℝ)))
  have hexp2 : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (2 * ε₂ * u (m + 2) τ ^ 2) =
      2 * lam ^ beta * g_d2 := by
    dsimp only [ε₂, g_d2]
    have hcast : beta * ((m + 3 : ℕ) : ℝ) + (2 - beta) * ((m + 2 : ℕ) : ℝ) =
        beta + 2 * ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    calc lam ^ (beta * ((m + 3 : ℕ) : ℝ)) *
            (2 * lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ)) * u (m + 2) τ ^ 2)
        = 2 * (lam ^ (beta * ((m + 3 : ℕ) : ℝ)) *
            lam ^ ((2 - beta) * ((m + 2 : ℕ) : ℝ))) * u (m + 2) τ ^ 2 := by ring
      _ = 2 * lam ^ (beta + 2 * ((m + 2 : ℕ) : ℝ)) * u (m + 2) τ ^ 2 := by
            rw [← Real.rpow_add hlam0, hcast]
      _ = _ := by rw [Real.rpow_add hlam0]; ring
  have hexp3 : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * (2 * ε₃)) =
      k1 * g_d1 := by
    dsimp only [ε₃, k1, g_d1]
    have hcast : beta * ((m + 2 : ℕ) : ℝ) + (2 - beta) * ((m + 3 : ℕ) : ℝ) =
        (4 - beta) + 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    calc lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            (u (m + 1) τ ^ 2 * (2 * lam ^ ((2 - beta) * ((m + 3 : ℕ) : ℝ))))
        = 2 * (lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            lam ^ ((2 - beta) * ((m + 3 : ℕ) : ℝ))) * u (m + 1) τ ^ 2 := by ring
      _ = 2 * lam ^ ((4 - beta) + 2 * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2 := by
            rw [← Real.rpow_add hlam0, hcast]
      _ = _ := by rw [Real.rpow_add hlam0]; ring
  have h_visc : (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) + lam ^ (2 * ((m + 3 : ℕ) : ℝ))) *
      (u (m + 2) τ * u (m + 3) τ) ≤
      (1 + lam ^ 2) / (2 * lam) * (g_d2 + g_d3) := by
    set x : ℝ := lam ^ ((m + 2 : ℕ) : ℝ) * u (m + 2) τ
    set y : ℝ := lam ^ ((m + 3 : ℕ) : ℝ) * u (m + 3) τ
    have hx2 : x ^ 2 = g_d2 := by
      dsimp only [x, g_d2]; rw [mul_pow, sq (lam ^ _), ← Real.rpow_add hlam0, two_mul]
    have hy2 : y ^ 2 = g_d3 := by
      dsimp only [y, g_d3]; rw [mul_pow, sq (lam ^ _), ← Real.rpow_add hlam0, two_mul]
    have hxy : (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) + lam ^ (2 * ((m + 3 : ℕ) : ℝ))) *
        (u (m + 2) τ * u (m + 3) τ) = ((1 + lam ^ 2) / lam) * (x * y) := by
      dsimp only [x, y]
      have hc_23 : (2 : ℝ) * ((m + 3 : ℕ) : ℝ) = 2 + 2 * ((m + 2 : ℕ) : ℝ) := by
        push_cast; ring
      have hc_13 : ((m + 3 : ℕ) : ℝ) = 1 + ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      have hp23 : lam ^ (2 * ((m + 3 : ℕ) : ℝ)) = lam ^ 2 * lam ^ (2 * ((m + 2 : ℕ) : ℝ)) := by
        rw [hc_23, Real.rpow_add hlam0, Real.rpow_two]
      have hp13 : lam ^ ((m + 3 : ℕ) : ℝ) = lam * lam ^ ((m + 2 : ℕ) : ℝ) := by
        rw [hc_13, Real.rpow_add hlam0, Real.rpow_one]
      have hp22 : lam ^ ((m + 2 : ℕ) : ℝ) * lam ^ ((m + 2 : ℕ) : ℝ) =
          lam ^ (2 * ((m + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0, two_mul]
      rw [hp23, hp13]
      calc (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) + lam ^ 2 * lam ^ (2 * ((m + 2 : ℕ) : ℝ))) *
              (u (m + 2) τ * u (m + 3) τ)
          = (1 + lam ^ 2) * lam ^ (2 * ((m + 2 : ℕ) : ℝ)) *
              (u (m + 2) τ * u (m + 3) τ) := by ring
        _ = (1 + lam ^ 2) * (lam ^ ((m + 2 : ℕ) : ℝ) * lam ^ ((m + 2 : ℕ) : ℝ)) *
              (u (m + 2) τ * u (m + 3) τ) := by rw [hp22]
        _ = ((1 + lam ^ 2) / lam) * ((lam ^ ((m + 2 : ℕ) : ℝ) * u (m + 2) τ) *
              (lam * lam ^ ((m + 2 : ℕ) : ℝ) * u (m + 3) τ)) := by
              field_simp [ne_of_gt hlam0]
    rw [hxy, ← hx2, ← hy2]
    have hpos_c : 0 ≤ (1 + lam ^ 2) / (2 * lam) := by positivity
    have hxy_le : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hmul_c := mul_le_mul_of_nonneg_left hxy_le hpos_c
    have h_eq_c : (1 + lam ^ 2) / (2 * lam) * (2 * (x * y)) =
        ((1 + lam ^ 2) / lam) * (x * y) := by field_simp [ne_of_gt hlam0]
    linarith
  have hcb3 : 0 ≤ c_b3 := Real.rpow_nonneg (le_of_lt hlam0) _
  have hcb4 : 0 ≤ c_b4 := Real.rpow_nonneg (le_of_lt hlam0) _
  have h_nl1_le : c_b3 * (u (m + 2) τ * u (m + 3) τ ^ 2) ≤ c_b3 * g_nl1 :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hcb3
  have h_nl2_le : c_b4 * (u (m + 2) τ * u (m + 3) τ * u (m + 4) τ) ≤ c_b4 * g_nl2 := by
    refine mul_le_mul_of_nonneg_left ?_ hcb4
    dsimp only [g_nl2]
    rw [← abs_mul, ← abs_mul]
    exact le_abs_self _
  have hg_prod_eq : c_b3 * u (m + 2) τ ^ 3 +
      lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * u (m + 3) τ) =
      g_prod +
        (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) + lam ^ (2 * ((m + 3 : ℕ) : ℝ))) *
          (u (m + 2) τ * u (m + 3) τ) +
        c_b3 * (u (m + 2) τ * u (m + 3) τ ^ 2) +
        c_b4 * (u (m + 2) τ * u (m + 3) τ * u (m + 4) τ) := by
    dsimp only [g_prod, c_b3, c_b4]
    rw [dyadicRhs_def, dyadicRhs_def]
    have h23 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
    have h34 : ((m + 2 + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := rfl
    have h24 : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := rfl
    have h35 : ((m + 2 + 2 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := rfl
    rw [h23, h34, h24, h35]; ring
  rw [mul_add, hexp2] at h_r1
  rw [mul_add, mul_add, hexp3] at h_r2
  change c_b3 * |u (m + 2) τ| ^ 3 ≤ c_b3 * u (m + 2) τ ^ 3 + 2 * lam ^ beta * g_d2 at h_r1
  have hk23 : k2 * g_d2 + k3 * g_d3 =
      2 * lam ^ beta * g_d2 + (1 + lam ^ 2) / (2 * lam) * (g_d2 + g_d3) := by
    dsimp only [k2, k3]; ring
  change c_b3 * |u (m + 2) τ| ^ 3 +
      lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * |u (m + 3) τ|) ≤
    g_prod + k1 * g_d1 + k2 * g_d2 + k3 * g_d3 + c_b3 * g_nl1 + c_b4 * g_nl2
  linarith

private lemma cube_nl1_cs_bound {lam beta T C_F : ℝ} (hlam0 : 0 < lam) (hT : 0 ≤ T)
    {u : ℕ → ℝ → ℝ} {m : ℕ}
    (hc2 : ContinuousOn (u (m + 2)) (Icc 0 T)) (hc3 : ContinuousOn (u (m + 3)) (Icc 0 T))
    (hF : shellFluxAbsIntegral lam beta T u (m + 1) ≤ C_F) :
    lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u (m + 2) τ| * u (m + 3) τ ^ 2) ≤
      lam ^ (-beta / 2) * Real.sqrt C_F *
        Real.sqrt (shellCombinedIntegral lam beta T u (m + 1)) := by
  let f₁ : ℝ → ℝ := fun τ ↦ |u (m + 2) τ| * Real.sqrt |u (m + 3) τ|
  let g₁ : ℝ → ℝ := fun τ ↦ |u (m + 3) τ| * Real.sqrt |u (m + 3) τ|
  have hf₁_c : ContinuousOn f₁ (Icc 0 T) :=
    hc2.abs.mul (Real.continuous_sqrt.comp_continuousOn hc3.abs)
  have hg₁_c : ContinuousOn g₁ (Icc 0 T) :=
    hc3.abs.mul (Real.continuous_sqrt.comp_continuousOn hc3.abs)
  have hfg₁ : (fun τ ↦ |u (m + 2) τ| * u (m + 3) τ ^ 2) = fun τ ↦ f₁ τ * g₁ τ := by
    ext τ; dsimp only [f₁, g₁]
    calc |u (m + 2) τ| * u (m + 3) τ ^ 2
        = |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 3) τ| := by rw [mul_assoc, ← sq, sq_abs]
      _ = |u (m + 2) τ| * |u (m + 3) τ| * (Real.sqrt |u (m + 3) τ| ^ 2) := by
            rw [Real.sq_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have hf₁_sq : (fun τ ↦ f₁ τ ^ 2) = fun τ ↦ u (m + 2) τ ^ 2 * |u (m + 3) τ| := by
    ext τ; dsimp only [f₁]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
  have hg₁_sq : (fun τ ↦ g₁ τ ^ 2) = fun τ ↦ |u (m + 3) τ| ^ 3 := by
    ext τ; dsimp only [g₁]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  have hcs := integral_mul_le_sqrt_mul_sqrt hT hf₁_c hg₁_c
  rw [← hfg₁, hf₁_sq, hg₁_sq] at hcs
  have hexp_split : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) =
      lam ^ (-beta / 2) * Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
        Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) := by
    rw [mul_assoc, ← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _), ← Real.rpow_add hlam0,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_add hlam0]
    congr 1; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hcs
    (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 3 : ℕ) : ℝ)))
  have hrw : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) *
      (Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 3) τ|) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, |u (m + 3) τ| ^ 3)) =
      lam ^ (-beta / 2) * Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 1)) *
        Real.sqrt (shellCubeIntegral lam beta T u (m + 2)) := by
    rw [hexp_split]
    have hF1 : Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 3) τ|) =
        Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 1)) := by
      dsimp only [shellFluxAbsIntegral]
      rw [← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _)]
    have hQ2 : Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, |u (m + 3) τ| ^ 3) =
        Real.sqrt (shellCubeIntegral lam beta T u (m + 2)) := by
      dsimp only [shellCubeIntegral]
      rw [← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _)]
    calc lam ^ (-beta / 2) * Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
            Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
            (Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 3) τ|) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, |u (m + 3) τ| ^ 3))
        = lam ^ (-beta / 2) *
            (Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 3) τ|)) *
            (Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, |u (m + 3) τ| ^ 3)) := by ring
      _ = _ := by rw [hF1, hQ2]
  rw [hrw] at hmul
  have hF_le : Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 1)) ≤ Real.sqrt C_F :=
    Real.sqrt_le_sqrt hF
  have hR_nn : 0 ≤ shellSkipIntegral lam beta T u (m + 1) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hQ_le : Real.sqrt (shellCubeIntegral lam beta T u (m + 2)) ≤
      Real.sqrt (shellCombinedIntegral lam beta T u (m + 1)) :=
    Real.sqrt_le_sqrt (by dsimp only [shellCombinedIntegral]; linarith)
  refine hmul.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hF_le hQ_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (le_of_lt hlam0) _)

private lemma cube_nl2_cs_bound {lam beta T C_F : ℝ} (hlam0 : 0 < lam) (hT : 0 ≤ T)
    {u : ℕ → ℝ → ℝ} {m : ℕ}
    (hc2 : ContinuousOn (u (m + 2)) (Icc 0 T)) (hc3 : ContinuousOn (u (m + 3)) (Icc 0 T))
    (hc4 : ContinuousOn (u (m + 4)) (Icc 0 T))
    (hF : shellFluxAbsIntegral lam beta T u (m + 2) ≤ C_F) :
    lam ^ (beta * ((m + 4 : ℕ) : ℝ)) *
        (∫ τ in (0 : ℝ)..T, |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|) ≤
      lam ^ (beta / 2) * Real.sqrt C_F *
        Real.sqrt (shellCombinedIntegral lam beta T u (m + 1)) := by
  let f₂ : ℝ → ℝ := fun τ ↦ |u (m + 3) τ| * Real.sqrt |u (m + 4) τ|
  let g₂ : ℝ → ℝ := fun τ ↦ |u (m + 2) τ| * Real.sqrt |u (m + 4) τ|
  have hf₂_c : ContinuousOn f₂ (Icc 0 T) :=
    hc3.abs.mul (Real.continuous_sqrt.comp_continuousOn hc4.abs)
  have hg₂_c : ContinuousOn g₂ (Icc 0 T) :=
    hc2.abs.mul (Real.continuous_sqrt.comp_continuousOn hc4.abs)
  have hfg₂ : (fun τ ↦ |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|) =
      fun τ ↦ f₂ τ * g₂ τ := by
    ext τ; dsimp only [f₂, g₂]
    calc |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|
        = |u (m + 2) τ| * |u (m + 3) τ| * (Real.sqrt |u (m + 4) τ| ^ 2) := by
            rw [Real.sq_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have hf₂_sq : (fun τ ↦ f₂ τ ^ 2) = fun τ ↦ u (m + 3) τ ^ 2 * |u (m + 4) τ| := by
    ext τ; dsimp only [f₂]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
  have hg₂_sq : (fun τ ↦ g₂ τ ^ 2) = fun τ ↦ u (m + 2) τ ^ 2 * |u (m + 4) τ| := by
    ext τ; dsimp only [g₂]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
  have hcs := integral_mul_le_sqrt_mul_sqrt hT hf₂_c hg₂_c
  rw [← hfg₂, hf₂_sq, hg₂_sq] at hcs
  have hexp_split : lam ^ (beta * ((m + 4 : ℕ) : ℝ)) =
      lam ^ (beta / 2) * Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
        Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) := by
    rw [mul_assoc, ← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _), ← Real.rpow_add hlam0,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_add hlam0]
    congr 1; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hcs
    (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 4 : ℕ) : ℝ)))
  have hrw : lam ^ (beta * ((m + 4 : ℕ) : ℝ)) *
      (Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 3) τ ^ 2 * |u (m + 4) τ|) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 4) τ|)) =
      lam ^ (beta / 2) * Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 2)) *
        Real.sqrt (shellSkipIntegral lam beta T u (m + 1)) := by
    rw [hexp_split]
    have hF2 : Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 3) τ ^ 2 * |u (m + 4) τ|) =
        Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 2)) := by
      dsimp only [shellFluxAbsIntegral]
      rw [← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _)]
    have hR1 : Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 4) τ|) =
        Real.sqrt (shellSkipIntegral lam beta T u (m + 1)) := by
      dsimp only [shellSkipIntegral]
      rw [← Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hlam0) _)]
    calc lam ^ (beta / 2) * Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
            Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
            (Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 3) τ ^ 2 * |u (m + 4) τ|) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 4) τ|))
        = lam ^ (beta / 2) *
            (Real.sqrt (lam ^ (beta * ((m + 4 : ℕ) : ℝ))) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 3) τ ^ 2 * |u (m + 4) τ|)) *
            (Real.sqrt (lam ^ (beta * ((m + 3 : ℕ) : ℝ))) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 * |u (m + 4) τ|)) := by ring
      _ = _ := by rw [hF2, hR1]
  rw [hrw] at hmul
  have hF_le : Real.sqrt (shellFluxAbsIntegral lam beta T u (m + 2)) ≤ Real.sqrt C_F :=
    Real.sqrt_le_sqrt hF
  have hQ_nn : 0 ≤ shellCubeIntegral lam beta T u (m + 2) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ pow_nonneg (abs_nonneg _) 3)
  have hR_le : Real.sqrt (shellSkipIntegral lam beta T u (m + 1)) ≤
      Real.sqrt (shellCombinedIntegral lam beta T u (m + 1)) :=
    Real.sqrt_le_sqrt (by dsimp only [shellCombinedIntegral]; linarith)
  refine hmul.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hF_le hR_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (le_of_lt hlam0) _)

private lemma cube_single_exp_bound {lam beta T C_u : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u)
    (hCu_nn : 0 ≤ C_u) (hbnd_u : ∀ k : ℕ, ∀ t ∈ Icc 0 T, |u k t| ≤ C_u) (m : ℕ) :
    shellCombinedIntegral lam beta T u m ≤
      (C_u * (∑' n : ℕ, lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2) *
        (lam ^ (3 * beta - 4) + lam ^ (2 * beta - 2))) * (lam ^ (beta - 2)) ^ m := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  let D₀ : ℝ := ∑' n : ℕ, lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2
  let Λ : ℝ := lam ^ (beta - 2)
  have hΛ_ge1 : 1 ≤ Λ := Real.one_le_rpow (le_of_lt hlam) (by linarith)
  have hQ_exp : shellCubeIntegral lam beta T u (m + 1) ≤
      C_u * D₀ * lam ^ (3 * beta - 4) * Λ ^ m := by
    have h_int_le : (∫ τ in (0 : ℝ)..T, |u (m + 2) τ| ^ 3) ≤
        C_u * ∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 := by
      have hi1 : IntervalIntegrable (fun τ ↦ |u (m + 2) τ| ^ 3) volume 0 T :=
        ((hu.1.continuousOn (m + 2)).abs.pow 3).intervalIntegrable_of_Icc hT
      have hi2 : IntervalIntegrable (fun τ ↦ C_u * u (m + 2) τ ^ 2) volume 0 T :=
        (continuousOn_const.mul ((hu.1.continuousOn (m + 2)).pow 2)).intervalIntegrable_of_Icc hT
      calc (∫ τ in (0 : ℝ)..T, |u (m + 2) τ| ^ 3)
          ≤ ∫ τ in (0 : ℝ)..T, C_u * u (m + 2) τ ^ 2 := by
            refine intervalIntegral.integral_mono_on hT hi1 hi2 fun τ hτ ↦ ?_
            have hb := hbnd_u (m + 2) τ hτ
            calc |u (m + 2) τ| ^ 3 = |u (m + 2) τ| * u (m + 2) τ ^ 2 := by
                  rw [← sq_abs (u (m + 2) τ)]; ring
              _ ≤ C_u * u (m + 2) τ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = C_u * ∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2 := intervalIntegral.integral_const_mul _ _
    have hd2 : lam ^ (2 * ((m + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2) ≤ D₀ :=
      hu.2.2.1.le_tsum (m + 1) fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hexp : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) =
        lam ^ (3 * beta - 4) * Λ ^ m * lam ^ (2 * ((m + 2 : ℕ) : ℝ)) := by
      dsimp only [Λ]
      rw [← Real.rpow_natCast (lam ^ (beta - 2)), ← Real.rpow_mul (le_of_lt hlam0),
        ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      congr 1; push_cast; ring
    calc shellCubeIntegral lam beta T u (m + 1)
        = lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, |u (m + 2) τ| ^ 3 := rfl
      _ ≤ lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (C_u * ∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2) :=
          mul_le_mul_of_nonneg_left h_int_le (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = C_u * lam ^ (3 * beta - 4) * Λ ^ m *
            (lam ^ (2 * ((m + 2 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (m + 2) τ ^ 2) := by
          rw [hexp]; ring
      _ ≤ C_u * lam ^ (3 * beta - 4) * Λ ^ m * D₀ :=
          mul_le_mul_of_nonneg_left hd2
            (mul_nonneg (mul_nonneg hCu_nn (Real.rpow_nonneg (le_of_lt hlam0) _))
              (pow_nonneg (le_trans zero_le_one hΛ_ge1) _))
      _ = _ := by ring
  have hR_exp : shellSkipIntegral lam beta T u m ≤
      C_u * D₀ * lam ^ (2 * beta - 2) * Λ ^ m := by
    have h_int_le : (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 3) τ|) ≤
        C_u * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 := by
      have hi1 : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2 * |u (m + 3) τ|) volume 0 T :=
        (((hu.1.continuousOn (m + 1)).pow 2).mul (hu.1.continuousOn (m + 3)).abs)
          |>.intervalIntegrable_of_Icc hT
      have hi2 : IntervalIntegrable (fun τ ↦ C_u * u (m + 1) τ ^ 2) volume 0 T :=
        (continuousOn_const.mul ((hu.1.continuousOn (m + 1)).pow 2)).intervalIntegrable_of_Icc hT
      calc (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 3) τ|)
          ≤ ∫ τ in (0 : ℝ)..T, C_u * u (m + 1) τ ^ 2 := by
            refine intervalIntegral.integral_mono_on hT hi1 hi2 fun τ hτ ↦ ?_
            have hb := hbnd_u (m + 3) τ hτ
            rw [mul_comm C_u]
            exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = C_u * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 := intervalIntegral.integral_const_mul _ _
    have hd1 : lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) ≤ D₀ :=
      hu.2.2.1.le_tsum m fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hexp : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) =
        lam ^ (2 * beta - 2) * Λ ^ m * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp only [Λ]
      rw [← Real.rpow_natCast (lam ^ (beta - 2)), ← Real.rpow_mul (le_of_lt hlam0),
        ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      congr 1; push_cast; ring
    calc shellSkipIntegral lam beta T u m
        = lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2 * |u (m + 3) τ| := rfl
      _ ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (C_u * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) :=
          mul_le_mul_of_nonneg_left h_int_le (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = C_u * lam ^ (2 * beta - 2) * Λ ^ m *
            (lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (m + 1) τ ^ 2) := by
          rw [hexp]; ring
      _ ≤ C_u * lam ^ (2 * beta - 2) * Λ ^ m * D₀ :=
          mul_le_mul_of_nonneg_left hd1
            (mul_nonneg (mul_nonneg hCu_nn (Real.rpow_nonneg (le_of_lt hlam0) _))
              (pow_nonneg (le_trans zero_le_one hΛ_ge1) _))
      _ = _ := by ring
  change shellCubeIntegral lam beta T u (m + 1) + shellSkipIntegral lam beta T u m ≤
    C_u * D₀ * (lam ^ (3 * beta - 4) + lam ^ (2 * beta - 2)) * Λ ^ m
  linarith

/-- Uniform Kolmogorov-scale $L^3(0, T)$ shell integral bound: for $\lambda > 1$, $\beta > 2$,
$T \ge 0$, and $a_{n+1} = o(\lambda^{(2 - \beta)(n + 1)})$, every unforced Leray–Hopf solution on
$[0, T]$ satisfies $\sup_{m \ge N_0} \lambda^{\beta(m + 2)} \int_0^T |u_{m+1}(\tau)|^3\,d\tau <
\infty$. -/
theorem lerayHopf_cube_integral_bound {lam beta T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (ha : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ a (n + 1))
      (fun n : ℕ ↦ lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ))))
    (hu : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u) :
    ∃ N_cube : ℕ, ∃ C_cube : ℝ, 0 ≤ C_cube ∧ ∀ m ≥ N_cube,
      lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u (m + 1) τ| ^ 3) ≤ C_cube := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have ha_l2 := summable_sq_of_isLittleO_subSelfSimilar hlam hbeta ha
  rcases lerayHopf_mode_bound hu with ⟨C_u, hCu_nn, hbnd_u⟩
  rcases lerayHopf_eventually_lower_bound hlam hbeta hT ha hu zero_lt_one with ⟨N_low, hN_low⟩
  rcases eventually_flux_abs_bound hlam hbeta hT ha hu with ⟨N_fl, C_F, hCF_nn, hC_F⟩
  let N₀ : ℕ := max N_low N_fl
  let E₀ : ℝ := ∑' n : ℕ, a (n + 1) ^ 2
  let D₀ : ℝ := ∑' n : ℕ, lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2
  have hE₀_nn : 0 ≤ E₀ := tsum_nonneg fun _ ↦ sq_nonneg _
  have hD₀_nn : 0 ≤ D₀ := tsum_nonneg fun n ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  let Z : ℕ → ℝ := shellCombinedIntegral lam beta T u
  let C₁ : ℝ := C_u ^ 2 + E₀ +
    (2 * lam ^ beta + 2 * lam ^ (4 - beta) + (1 + lam ^ 2) / lam) * D₀
  let C₂ : ℝ := (lam ^ (-beta / 2) + lam ^ (beta / 2)) * Real.sqrt C_F
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hZ_rec : ∀ m ≥ N₀, Z m ≤ C₁ + C₂ * Real.sqrt (Z (m + 1)) := by
    intro m hm
    have hm_low : N_low ≤ m := le_trans (le_max_left _ _) hm
    have hm_fl : N_fl ≤ m := le_trans (le_max_right _ _) hm
    let rhs1 := dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 1)
    let rhs2 := dyadicRhs lam beta (fun _ _ ↦ 0) u (m + 2)
    have hrhs1_int : IntervalIntegrable rhs1 volume 0 T :=
      (hu.1.continuousOn_dyadicRhs_zero (m + 1)).intervalIntegrable_of_Icc hT
    have hrhs2_int : IntervalIntegrable rhs2 volume 0 T :=
      (hu.1.continuousOn_dyadicRhs_zero (m + 2)).intervalIntegrable_of_Icc hT
    have hprim1 : ∀ s ∈ Icc 0 T, u (m + 2) s = u (m + 2) 0 + ∫ τ in (0 : ℝ)..s, rhs1 τ := by
      intro s hs; rw [hu.1.2.2.1 (m + 1)]; exact hu.1.2.2.2 (m + 1) s hs
    have hprim2 : ∀ s ∈ Icc 0 T, u (m + 3) s = u (m + 3) 0 + ∫ τ in (0 : ℝ)..s, rhs2 τ := by
      intro s hs; rw [hu.1.2.2.1 (m + 2)]; exact hu.1.2.2.2 (m + 2) s hs
    have hprod := integral_mul_add_mul_of_eq_integral hT hrhs1_int hrhs2_int hprim1 hprim2
      ⟨hT, le_rfl⟩
    rw [hu.1.2.2.1 (m + 1), hu.1.2.2.1 (m + 2)] at hprod
    have hc1 : ContinuousOn (u (m + 1)) (Icc 0 T) := hu.1.continuousOn (m + 1)
    have hc2 : ContinuousOn (u (m + 2)) (Icc 0 T) := hu.1.continuousOn (m + 2)
    have hc3 : ContinuousOn (u (m + 3)) (Icc 0 T) := hu.1.continuousOn (m + 3)
    have hc4 : ContinuousOn (u (m + 4)) (Icc 0 T) := hu.1.continuousOn (m + 4)
    let c_b3 : ℝ := lam ^ (beta * ((m + 3 : ℕ) : ℝ))
    let c_b4 : ℝ := lam ^ (beta * ((m + 4 : ℕ) : ℝ))
    let g_prod : ℝ → ℝ := fun τ ↦ rhs1 τ * u (m + 3) τ + u (m + 2) τ * rhs2 τ
    let g_d1 : ℝ → ℝ := fun τ ↦ lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2
    let g_d2 : ℝ → ℝ := fun τ ↦ lam ^ (2 * ((m + 2 : ℕ) : ℝ)) * u (m + 2) τ ^ 2
    let g_d3 : ℝ → ℝ := fun τ ↦ lam ^ (2 * ((m + 3 : ℕ) : ℝ)) * u (m + 3) τ ^ 2
    let g_nl1 : ℝ → ℝ := fun τ ↦ |u (m + 2) τ| * u (m + 3) τ ^ 2
    let g_nl2 : ℝ → ℝ := fun τ ↦ |u (m + 2) τ| * |u (m + 3) τ| * |u (m + 4) τ|
    let k1 : ℝ := 2 * lam ^ (4 - beta)
    let k2 : ℝ := 2 * lam ^ beta + (1 + lam ^ 2) / (2 * lam)
    let k3 : ℝ := (1 + lam ^ 2) / (2 * lam)
    have hpt : ∀ τ ∈ Icc 0 T,
        c_b3 * |u (m + 2) τ| ^ 3 +
          lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * |u (m + 3) τ|) ≤
        g_prod τ + k1 * g_d1 τ + k2 * g_d2 τ + k3 * g_d3 τ +
          c_b3 * g_nl1 τ + c_b4 * g_nl2 τ := by
      intro τ hτ
      have hlow2 := hN_low (m + 1) (by omega) τ hτ
      have hlow3 := hN_low (m + 2) (by omega) τ hτ
      simp only [neg_one_mul] at hlow2 hlow3
      exact cube_product_pointwise_bound hlam0 m τ hlow2 hlow3
    have h_lhs_i1 : IntervalIntegrable (fun τ ↦ c_b3 * |u (m + 2) τ| ^ 3) volume 0 T :=
      (continuousOn_const.mul (hc2.abs.pow 3)).intervalIntegrable_of_Icc hT
    have h_lhs_i2 : IntervalIntegrable
        (fun τ ↦ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (u (m + 1) τ ^ 2 * |u (m + 3) τ|))
        volume 0 T :=
      (continuousOn_const.mul ((hc1.pow 2).mul hc3.abs)).intervalIntegrable_of_Icc hT
    have h_prod_i : IntervalIntegrable g_prod volume 0 T :=
      ((hu.1.continuousOn_dyadicRhs_zero (m + 1)).mul hc3 |>.add
        (hc2.mul (hu.1.continuousOn_dyadicRhs_zero (m + 2)))).intervalIntegrable_of_Icc hT
    have h_d1_i : IntervalIntegrable g_d1 volume 0 T :=
      (continuousOn_const.mul (hc1.pow 2)).intervalIntegrable_of_Icc hT
    have h_d2_i : IntervalIntegrable g_d2 volume 0 T :=
      (continuousOn_const.mul (hc2.pow 2)).intervalIntegrable_of_Icc hT
    have h_d3_i : IntervalIntegrable g_d3 volume 0 T :=
      (continuousOn_const.mul (hc3.pow 2)).intervalIntegrable_of_Icc hT
    have h_nl1_i : IntervalIntegrable g_nl1 volume 0 T :=
      (hc2.abs.mul (hc3.pow 2)).intervalIntegrable_of_Icc hT
    have h_nl2_i : IntervalIntegrable g_nl2 volume 0 T :=
      ((hc2.abs.mul hc3.abs).mul hc4.abs).intervalIntegrable_of_Icc hT
    have h_int_mono := intervalIntegral.integral_mono_on hT (h_lhs_i1.add h_lhs_i2)
      ((((((h_prod_i.add (h_d1_i.const_mul k1)).add (h_d2_i.const_mul k2)).add
        (h_d3_i.const_mul k3)).add (h_nl1_i.const_mul c_b3)).add (h_nl2_i.const_mul c_b4))) hpt
    rw [intervalIntegral.integral_add h_lhs_i1 h_lhs_i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_int_mono
    rw [intervalIntegral.integral_add
        ((((h_prod_i.add (h_d1_i.const_mul k1)).add (h_d2_i.const_mul k2)).add
          (h_d3_i.const_mul k3)).add (h_nl1_i.const_mul c_b3)) (h_nl2_i.const_mul c_b4),
      intervalIntegral.integral_add
        (((h_prod_i.add (h_d1_i.const_mul k1)).add (h_d2_i.const_mul k2)).add
          (h_d3_i.const_mul k3)) (h_nl1_i.const_mul c_b3),
      intervalIntegral.integral_add
        ((h_prod_i.add (h_d1_i.const_mul k1)).add (h_d2_i.const_mul k2))
        (h_d3_i.const_mul k3),
      intervalIntegral.integral_add (h_prod_i.add (h_d1_i.const_mul k1)) (h_d2_i.const_mul k2),
      intervalIntegral.integral_add h_prod_i (h_d1_i.const_mul k1),
      intervalIntegral.integral_const_mul k1 g_d1,
      intervalIntegral.integral_const_mul k2 g_d2,
      intervalIntegral.integral_const_mul k3 g_d3,
      intervalIntegral.integral_const_mul c_b3 g_nl1,
      intervalIntegral.integral_const_mul c_b4 g_nl2] at h_int_mono
    have h_prod_bnd : ∫ τ in (0 : ℝ)..T, g_prod τ ≤ C_u ^ 2 + E₀ := by
      rw [← hprod]
      have hT_bnd : u (m + 2) T * u (m + 3) T ≤ C_u ^ 2 := by
        calc u (m + 2) T * u (m + 3) T
            ≤ |u (m + 2) T * u (m + 3) T| := le_abs_self _
          _ = |u (m + 2) T| * |u (m + 3) T| := abs_mul _ _
          _ ≤ C_u * C_u := mul_le_mul (hbnd_u (m + 2) T ⟨hT, le_rfl⟩)
              (hbnd_u (m + 3) T ⟨hT, le_rfl⟩) (abs_nonneg _) hCu_nn
          _ = C_u ^ 2 := (sq C_u).symm
      have ha_bnd : -(a (m + 2) * a (m + 3)) ≤ E₀ := by
        have h_amgm : -(a (m + 2) * a (m + 3)) ≤ (1 / 2 : ℝ) * (a (m + 2) ^ 2 + a (m + 3) ^ 2) := by
          nlinarith [sq_nonneg (a (m + 2) + a (m + 3))]
        have h2 : a (m + 2) ^ 2 ≤ E₀ := ha_l2.le_tsum (m + 1) fun _ _ ↦ sq_nonneg _
        have h3 : a (m + 3) ^ 2 ≤ E₀ := ha_l2.le_tsum (m + 2) fun _ _ ↦ sq_nonneg _
        linarith
      linarith
    have hd1_le : ∫ τ in (0 : ℝ)..T, g_d1 τ ≤ D₀ := by
      dsimp only [g_d1]; rw [intervalIntegral.integral_const_mul]
      exact hu.2.2.1.le_tsum m fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hd2_le : ∫ τ in (0 : ℝ)..T, g_d2 τ ≤ D₀ := by
      dsimp only [g_d2]; rw [intervalIntegral.integral_const_mul]
      exact hu.2.2.1.le_tsum (m + 1) fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hd3_le : ∫ τ in (0 : ℝ)..T, g_d3 τ ≤ D₀ := by
      dsimp only [g_d3]; rw [intervalIntegral.integral_const_mul]
      exact hu.2.2.1.le_tsum (m + 2) fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hd_sum : k1 * (∫ τ in (0 : ℝ)..T, g_d1 τ) + k2 * (∫ τ in (0 : ℝ)..T, g_d2 τ) +
        k3 * (∫ τ in (0 : ℝ)..T, g_d3 τ) ≤
        (2 * lam ^ beta + 2 * lam ^ (4 - beta) + (1 + lam ^ 2) / lam) * D₀ := by
      have hk1_nn : 0 ≤ k1 := by dsimp only [k1]; positivity
      have hk2_nn : 0 ≤ k2 := by dsimp only [k2]; positivity
      have hk3_nn : 0 ≤ k3 := by dsimp only [k3]; positivity
      have h1 := mul_le_mul_of_nonneg_left hd1_le hk1_nn
      have h2 := mul_le_mul_of_nonneg_left hd2_le hk2_nn
      have h3 := mul_le_mul_of_nonneg_left hd3_le hk3_nn
      have hk_eq : (k1 + k2 + k3) * D₀ =
          (2 * lam ^ beta + 2 * lam ^ (4 - beta) + (1 + lam ^ 2) / lam) * D₀ := by
        congr 1; dsimp only [k1, k2, k3]; field_simp [ne_of_gt hlam0]; ring
      calc k1 * (∫ τ in (0 : ℝ)..T, g_d1 τ) + k2 * (∫ τ in (0 : ℝ)..T, g_d2 τ) +
              k3 * (∫ τ in (0 : ℝ)..T, g_d3 τ)
          ≤ k1 * D₀ + k2 * D₀ + k3 * D₀ := add_le_add (add_le_add h1 h2) h3
        _ = (k1 + k2 + k3) * D₀ := by ring
        _ = _ := hk_eq
    have h_cs1 := cube_nl1_cs_bound hlam0 hT hc2 hc3 (hC_F (m + 1) (by omega))
    have h_cs2 := cube_nl2_cs_bound hlam0 hT hc2 hc3 hc4 (hC_F (m + 2) (by omega))
    change c_b3 * (∫ τ in (0 : ℝ)..T, g_nl1 τ) ≤
        lam ^ (-beta / 2) * Real.sqrt C_F * Real.sqrt (Z (m + 1)) at h_cs1
    change c_b4 * (∫ τ in (0 : ℝ)..T, g_nl2 τ) ≤
        lam ^ (beta / 2) * Real.sqrt C_F * Real.sqrt (Z (m + 1)) at h_cs2
    have h_cs_sum : lam ^ (-beta / 2) * Real.sqrt C_F * Real.sqrt (Z (m + 1)) +
        lam ^ (beta / 2) * Real.sqrt C_F * Real.sqrt (Z (m + 1)) =
        C₂ * Real.sqrt (Z (m + 1)) := by dsimp only [C₂]; ring
    change Z m ≤ _ at h_int_mono ⊢
    dsimp only [C₁]
    linarith
  have hΛ_ge1 : 1 ≤ lam ^ (beta - 2) := Real.one_le_rpow (le_of_lt hlam) (by linarith)
  have hZ_exp : ∀ m ≥ N₀, Z m ≤
      (C_u * D₀ * (lam ^ (3 * beta - 4) + lam ^ (2 * beta - 2))) * (lam ^ (beta - 2)) ^ m :=
    fun m _ ↦ cube_single_exp_bound hlam hbeta hT hu hCu_nn hbnd_u m
  rcases seq_bdd_of_le_add_sqrt_of_exp_bound hC₁_nn hC₂_nn hΛ_ge1 hZ_rec hZ_exp with
    ⟨B, hB_nn, hB⟩
  refine ⟨N₀ + 1, B, hB_nn, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hZm := hB m (by omega)
  have hR_nn : 0 ≤ shellSkipIntegral lam beta T u m :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
  change shellCubeIntegral lam beta T u (m + 1) + shellSkipIntegral lam beta T u m ≤ B at hZm
  change shellCubeIntegral lam beta T u (m + 1) ≤ B
  linarith

end DyadicModel

end
