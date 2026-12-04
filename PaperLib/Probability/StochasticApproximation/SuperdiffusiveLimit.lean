module

public import PaperLib.Probability.StochasticApproximation.HarmonicRegimes
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.StochasticApproximation.HarmonicProduct
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Superdiffusive Stochastic Approximation Limits

This module establishes pathwise almost-sure superdiffusive scaling limits for harmonic-step
stochastic approximation recursions
$\theta_{n+1} = \theta_n + (n + 1)^{-1} (h(\theta_n) + \xi_n + r_n)$ in finite-dimensional real
normed spaces under standard Lean axioms.

When the drift linearization $A$ is continuously diagonalizable via $T$ with damping rates
$\lambda_i \ge \rho$ in the superdiffusive regime $0 < \rho < 1/2$, the $n^\rho$-scaled
centered iterates $n^\rho \cdot (\theta_n - x_\star)$ converge almost surely to a measurable
limiting random vector $L : \Omega \to E$. Modes with $\lambda_i > \rho$ vanish asymptotically,
while critical superdiffusive modes ($\lambda_i = \rho$) lock onto a convergent weighted
martingale-difference series plus initial-state and remainder contributions.

## Main declarations

* `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive`: almost-sure $n^\rho$-scaled limit under
  an almost-sure $O(m)$ cumulative conditional-variance bound on the martingale-difference noise.
* `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_l1`: almost-sure $n^\rho$-scaled
  limit under a deterministic $O(m)$ bound on cumulative second moments.
* `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_affine`,
  `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_l1_affine`,
  `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_linear`,
  `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_l1_linear`: affine and linear drift
  specializations.
* `ProbabilityTheory.exists_sa_superdiffusive_witness`: concrete non-degenerate one-dimensional
  Rademacher-product witness at damping rate $\rho = 1/4$ whose limit $L$ is not almost everywhere
  constant.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Private algebraic, Abel-summation, and coordinate helpers -/

private lemma sa_choose_k0_mono {d : ℕ} (lam : Fin d → ℝ) (ρ : ℝ) :
    ∃ k₀ : ℕ, (∀ i : Fin d, 2 * |lam i| ≤ (k₀ : ℝ) + 1) ∧ 2 * |ρ| ≤ (k₀ : ℝ) + 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2 * |ρ| + ∑ i : Fin d, 2 * |lam i|)
  have hsum : 0 ≤ ∑ i : Fin d, 2 * |lam i| := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨k₀, fun i ↦ ?_, by linarith [abs_nonneg ρ]⟩
  exact (Finset.single_le_sum (f := fun j : Fin d ↦ 2 * |lam j|)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (by linarith [abs_nonneg ρ])

private lemma sa_harmonicProd_pos {k₀ : ℕ} (lam : ℝ) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    {k : ℕ} (hk : k₀ ≤ k) (n : ℕ) : 0 < harmonicProd lam k n :=
  harmonicProd_pos fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hk.trans (Finset.mem_Ico.mp hj).1) 1
    linarith [le_abs_self lam]

private lemma sa_coord_linearRec {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E} {lam : Fin d → ℝ}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    {h : E → E} {xStar : E} {θ ξ r : ℕ → Ω → E} {ω : Ω}
    (hrec : ∀ n, θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    {k₀ n : ℕ} (hkn : k₀ ≤ n) (i : Fin d) :
    T (θ n ω - xStar) i = harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
      ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n * (T (ξ j ω) i / ((j : ℝ) + 1)) +
      ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
        (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)) := by
  let r_eff : ℕ → E := fun k ↦ r k ω + (h (θ k ω) - A (θ k ω - xStar))
  have hlin := harmonicLinearRec_eq (lam := lam i) (z := fun k ↦ T (θ k ω - xStar) i)
    (ζ := fun k ↦ T (ξ k ω) i + T (r_eff k) i) hkn fun k _ ↦ by
    have hdiff : θ (k + 1) ω - xStar = (θ k ω - xStar) + (1 / ((k : ℝ) + 1)) •
        (A (θ k ω - xStar) + ξ k ω + r_eff k) := by
      dsimp [r_eff]; rw [hrec k]; module
    rw [hdiff, map_add, map_smul, map_add, map_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.add_apply, PiLp.add_apply, hdiag (θ k ω - xStar) i, smul_eq_mul, one_div]; ring
  rw [hlin, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [r_eff]; ring

private lemma sa_sum_Ico_mul_sub_eq_abel (w g : ℕ → ℝ) {k₀ n : ℕ} (h : k₀ < n) :
    ∑ k ∈ Finset.Ico k₀ n, w k * (g (k + 1) - g k) = w (n - 1) * g n - w k₀ * g k₀ +
      ∑ k ∈ Finset.Ico k₀ (n - 1), (w k - w (k + 1)) * g (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k₀ ≤ m := Nat.lt_succ_iff.mp h; clear h; rw [Nat.add_sub_cancel]
  induction m, hkm using Nat.le_induction with
  | base => simp [mul_sub]
  | succ r hkr ih =>
    rw [Finset.sum_Ico_succ_top (hkr.trans r.le_succ), ih, Finset.sum_Ico_succ_top hkr]; ring

private lemma sa_sum_range_add_eq_sum_Ico (f : ℕ → ℝ) (m d : ℕ) :
    ∑ i ∈ Finset.range d, f (i + m) = ∑ j ∈ Finset.Ico m (d + m), f j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_comm]

private lemma sa_summable_rpow_neg_two_mul_of_sum_bigO {p' : ℝ} {q : ℕ → ℝ}
    (hp' : 1 / 2 < p') (hq_nn : ∀ k, 0 ≤ q k)
    (hq : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, q k) =O[atTop] fun m : ℕ ↦ (m : ℝ)) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 * p') * q k := by
  have hp'_pos : 0 < p' := by linarith
  have h2p' : 1 < 2 * p' := by linarith
  obtain ⟨C, hC_ev⟩ := hq.bound
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hC_ev
  set N : ℕ := max N₂ 1
  have hS_bound : ∀ m ≥ N, ∑ j ∈ Finset.range m, q j ≤ C * (m : ℝ) := fun m hm ↦ by
    have h := hN₂ m ((le_max_left N₂ 1).trans hm)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hq_nn _),
      abs_of_nonneg (Nat.cast_nonneg m)] at h
  have hC_nn : 0 ≤ C := by
    have h0 := hS_bound N le_rfl
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    nlinarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦ hq_nn k]
  have hp_sum : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * p') :=
    ((summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_rpow (p := 2 * p')).mpr h2p')).congr
      fun _ ↦ by push_cast; rfl
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, q j
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-2 * p')
  have hdiff_le : ∀ k : ℕ, a k - a (k + 1) ≤ (2 * p') / ((k : ℝ) + 1) ^ (2 * p' + 1) :=
    fun k ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-2 * p'))
        (fun x ↦ (-2 * p') * x ^ (-2 * p' - 1)) (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
        (fun t ht ↦
          (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (p := -2 * p') (Or.inl (by linarith [ht.1])))
      rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one] at hmvt
      have hdeq : a k - a (k + 1) = (2 * p') * c ^ (-2 * p' - 1) := by
        dsimp [a]; rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]; linarith
      rw [hdeq, show (2 * p') / ((k : ℝ) + 1) ^ (2 * p' + 1) =
        (2 * p') * ((k : ℝ) + 1) ^ (-2 * p' - 1) by
        rw [show (2 * p' + 1 : ℝ) = -(-2 * p' - 1) by ring, Real.rpow_neg hk1.le, div_inv_eq_mul]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk1 hc.1.le (by linarith))
        (by linarith)
  refine (summable_nat_add_iff N).mp (summable_of_sum_range_le
    (fun _ ↦ mul_nonneg (by positivity) (hq_nn _))
    (c := C + (2 * p') * C * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * p')) fun n ↦ ?_)
  rw [sa_sum_range_add_eq_sum_Ico (fun k : ℕ ↦ a k * q k) N n]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
    exact add_nonneg hC_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
  · have hrew : ∑ k ∈ Finset.Ico N (n + N), a k * q k =
        ∑ k ∈ Finset.Ico N (n + N), a k * (S (k + 1) - S k) :=
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [S]; rw [Finset.sum_range_succ]; ring
    rw [hrew, sa_sum_Ico_mul_sub_eq_abel a S (by omega)]
    have h1 : a (n + N - 1) * S (n + N) ≤ C := by
      have heq : ((n + N - 1 : ℕ) : ℝ) + 1 = ((n + N : ℕ) : ℝ) := by
        exact_mod_cast (show (n + N - 1) + 1 = n + N by omega)
      have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + N by omega)
      calc
        a (n + N - 1) * S (n + N)
          ≤ ((n + N : ℕ) : ℝ) ^ (-2 * p') * (C * ((n + N : ℕ) : ℝ)) := by
            dsimp [a]; rw [heq]
            exact mul_le_mul_of_nonneg_left (hS_bound (n + N) (by omega)) (by positivity)
        _ = C * ((n + N : ℕ) : ℝ) ^ (1 - 2 * p') := by
            rw [show (1 - 2 * p' : ℝ) = (-2 * p') + 1 by ring, Real.rpow_add hpos,
              Real.rpow_one]; ring
        _ ≤ C := (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (show 1 ≤ n + N by omega)) (by linarith)) hC_nn).trans_eq (mul_one _)
    have h3 : ∑ k ∈ Finset.Ico N (n + N - 1), (a k - a (k + 1)) * S (k + 1) ≤
        (2 * p') * C * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * p') := by
      calc
        ∑ k ∈ Finset.Ico N (n + N - 1), (a k - a (k + 1)) * S (k + 1)
          ≤ ((2 * p') * C) *
              ∑ k ∈ Finset.Ico N (n + N - 1), (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * p') := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 0 < (k : ℝ) + 1 := by positivity
            have hSk : S (k + 1) ≤ C * ((k : ℝ) + 1) := by
              simpa [Nat.cast_add, Nat.cast_one] using
                hS_bound (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)
            exact (mul_le_mul (hdiff_le k) hSk (Finset.sum_nonneg fun _ _ ↦ hq_nn _)
              (by positivity)).trans_eq (by
                rw [show (2 * p' + 1 : ℝ) = 2 * p' + 1 by ring, Real.rpow_add hk1, Real.rpow_one]
                field_simp [hk1.ne', (Real.rpow_pos_of_pos hk1 (2 * p')).ne'])
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp_sum.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by positivity)
    linarith [show 0 ≤ a N * S N from
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hq_nn _)]

private lemma sa_isMartingaleDifference_coord {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E}
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let L : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap
    IsMartingaleDifference (fun j ω ↦ T (ξ j ω) i) ℱ P ∧
      (∀ j, MemLp (fun ω ↦ T (ξ j ω) i) 2 P) ∧
      (∀ j, P[fun ω' ↦ (T (ξ j ω') i) ^ 2 | ℱ j] ≤ᵐ[P]
        fun ω ↦ ‖L‖ ^ 2 * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω) := by
  have _ : FiniteDimensional ℝ E := T.toLinearEquiv.symm.finiteDimensional
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap
  refine ⟨isMartingaleDifference_iff.mpr
      ⟨fun j ↦ L.continuous.comp_stronglyMeasurable (hξ_md.stronglyMeasurable_succ j),
      fun j ↦ L.integrable_comp (hξ_md.integrable j), fun j ↦ ?_⟩,
    fun j ↦ L.comp_memLp' (hξ_L2 j), fun j ↦ ?_⟩
  · exact (L.comp_condExp_comm (hξ_md.integrable j) (m := ℱ j)).symm.trans
      ((hξ_md.condExp_ae_eq_zero j).mono fun ω hω ↦ by simp [hω])
  · have hint_L : Integrable (fun ω' ↦ (T (ξ j ω') i) ^ 2) P := by
      simpa only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
        EuclideanSpace.coe_proj ℝ, ContinuousLinearEquiv.coe_coe, Real.norm_eq_abs, sq_abs] using
        (L.comp_memLp' (hξ_L2 j)).integrable_norm_pow (by norm_num)
    have hint_ξ : Integrable (fun ω' ↦ ‖ξ j ω'‖ ^ 2) P :=
      (hξ_L2 j).integrable_norm_pow (by norm_num)
    have hpt : (fun ω' ↦ (T (ξ j ω') i) ^ 2) ≤ᵐ[P] fun ω' ↦ ‖L‖ ^ 2 * ‖ξ j ω'‖ ^ 2 :=
      ae_of_all _ fun ω' ↦ by
        have hle : |L (ξ j ω')| ≤ ‖L‖ * ‖ξ j ω'‖ := L.le_opNorm (ξ j ω')
        exact (sq_abs (L (ξ j ω')) ▸ pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq
          (mul_pow _ _ 2)
    exact (condExp_mono hint_L (hint_ξ.const_mul (‖L‖ ^ 2)) hpt).trans
      (condExp_smul (‖L‖ ^ 2) (fun ω' ↦ ‖ξ j ω'‖ ^ 2) (ℱ j)).le

private lemma sa_tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  exact h1.congr fun n ↦ by
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [sub_eq_iff_eq_add]; field_simp [hn1.ne']

private lemma sa_tendsto_rpow_mul_harmonicProd_nat {ρ lam : ℝ} {k₀ : ℕ}
    (hρlam : ρ ≤ lam) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * harmonicProd lam k₀ n) atTop
      (𝓝 (if lam = ρ then harmonicProdConst ρ k₀ else 0)) := by
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) atTop (𝓝 ((1 : ℝ) ^ ρ)) :=
      (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.comp sa_tendsto_nat_div_succ
    rwa [Real.one_rpow] at hc
  rcases hρlam.eq_or_lt with rfl | hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hm : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ *
        (((n : ℝ) + 1) ^ ρ * harmonicProd ρ k₀ n)) atTop (𝓝 (harmonicProdConst ρ k₀)) := by
      simpa [one_mul] using hrat.mul (tendsto_rpow_mul_harmonicProd hk₀)
    exact hm.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      rw [Real.div_rpow (Nat.cast_nonneg n) hn1.le, ← mul_assoc,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn1 ρ).ne'])
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne']
    have hneg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(lam - ρ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hm : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ *
        ((n : ℝ) + 1) ^ (-(lam - ρ)) *
        (((n : ℝ) + 1) ^ lam * harmonicProd lam k₀ n)) atTop (𝓝 0) := by
      simpa [mul_zero] using ((hrat.mul hneg).mul (tendsto_rpow_mul_harmonicProd hk₀))
    exact hm.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      rw [Real.div_rpow (Nat.cast_nonneg n) hn1.le, div_eq_mul_inv, ← Real.rpow_neg hn1.le,
        mul_assoc _ (((n : ℝ) + 1) ^ (-ρ)), ← Real.rpow_add hn1,
        show -ρ + -(lam - ρ) = -lam by ring, mul_assoc _ (((n : ℝ) + 1) ^ (-lam)),
        ← mul_assoc (((n : ℝ) + 1) ^ (-lam)), ← Real.rpow_add hn1, neg_add_cancel,
        Real.rpow_zero, one_mul])

private lemma sa_ae_tendsto_superdiffusive_noise_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P) (hd_L2 : ∀ n, MemLp (d n) 2 P)
    {ρ lam : ℝ} {k₀ : ℕ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hgt : ρ < lam)
    (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1) :
    let p' : ℝ := 3 / 4 - ρ / 2
    ∀ᵐ ω ∂P, Summable (fun j : ℕ ↦
        ((j : ℝ) + 1) ^ (-2 * p') * P[fun ω' ↦ (d j ω') ^ 2 | ℱ j] ω) →
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) * ∑ k ∈ Finset.Ico k₀ n,
        harmonicProd lam (k + 1) n * (d k ω / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  intro p'
  have hp' : 1 / 2 < p' := by dsimp [p']; linarith
  have hp'_pos : 0 < p' := by linarith
  have hp'_lt : p' < 1 - ρ := by dsimp [p']; linarith
  set δ₀ : ℝ := (1 - ρ - p') / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ p'
  have hb_pos : ∀ k : ℕ, 0 < b k := fun _ ↦ Real.rpow_pos_of_pos (by positivity) p'
  have hb_mono : Monotone b := fun _ _ hmn ↦
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hp'_pos.le
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop hp'_pos).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2
    (fun k ↦ (b k)⁻¹)] with ω hω hsum_ω
  have hsum_b : Summable fun j : ℕ ↦ (b j)⁻¹ ^ 2 * P[fun ω' ↦ ‖d j ω'‖ ^ 2 | ℱ j] ω := by
    refine hsum_ω.congr fun j ↦ ?_
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    simp_rw [Real.norm_eq_abs, sq_abs]
    congr 1
    dsimp [b]
    rw [inv_pow, ← Real.rpow_natCast (((j : ℝ) + 1) ^ p') 2, ← Real.rpow_mul hj1.le,
      ← Real.rpow_neg hj1.le]
    congr 1; push_cast; ring
  obtain ⟨s, hs⟩ := hω hsum_b
  have hkr : Tendsto (fun m : ℕ ↦ (b m)⁻¹ * ∑ k ∈ Finset.range m, d k ω) atTop (𝓝 0) := by
    refine (Filter.tendsto_inv_smul_sum_kronecker (a := fun k ↦ (b k)⁻¹ • d k ω)
      hb_pos hb_mono hb_top (by simpa only [weightedNoiseSum_def] using hs)).congr fun m ↦ ?_
    rw [smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hb_pos k).ne', one_mul]
  have hfac : Tendsto (fun m : ℕ ↦ b m / (m : ℝ) ^ (1 - ρ - δ₀)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ p' * (m : ℝ) ^ (-δ₀)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ₀).comp tendsto_natCast_atTop_atTop).const_mul
        ((2 : ℝ) ^ p')
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun m hm ↦ ?_) hpow
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hbm : b m ≤ (2 : ℝ) ^ p' * (m : ℝ) ^ p' := by
      dsimp [b]; rw [← Real.mul_rpow zero_le_two hm_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
        hp'_pos.le
    refine (div_le_div_of_nonneg_right hbm (by positivity)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hm_pos]; congr 2; dsimp [δ₀]; ring
  have hdiv0 : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, d k ω) / (m : ℝ) ^ (1 - ρ - δ₀))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (hkr.mul hfac).congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      field_simp [(hb_pos m).ne'])
  have ho : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, d k ω) =o[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ((eventually_ge_atTop 1).mono fun m hm h0 ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact absurd h0 (Real.rpow_pos_of_pos hm_pos _).ne')]
    exact hdiv0
  obtain ⟨S, hS, hrem⟩ := exists_tendsto_superdiffusive_harmonicProd_rem hρ0 hgt.le hk₀ hδ₀ ho
  rwa [hS hgt] at hrem

private lemma sa_ae_tendsto_superdiffusive_noise_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ P) (hd_L2 : ∀ n, MemLp (d n) 2 P)
    {ρ : ℝ} {k₀ : ℕ} (hk₀ : 2 * |ρ| ≤ (k₀ : ℝ) + 1) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ ↦
        (harmonicProd ρ k₀ (j + 1) * ((j : ℝ) + 1))⁻¹ ^ 2 *
          P[fun ω' ↦ (d j ω') ^ 2 | ℱ j] ω) →
      ∃ s : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) * ∑ k ∈ Finset.Ico k₀ n,
        harmonicProd ρ (k + 1) n * (d k ω / ((k : ℝ) + 1))) atTop (𝓝 s) := by
  let a : ℕ → ℝ := fun j ↦ (harmonicProd ρ k₀ (j + 1) * ((j : ℝ) + 1))⁻¹
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 a]
    with ω hω hsum_ω
  obtain ⟨s, hs⟩ := hω (hsum_ω.congr fun j ↦ by simp only [Real.norm_eq_abs, sq_abs, a])
  have hP_sc : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * harmonicProd ρ k₀ n) atTop
      (𝓝 (harmonicProdConst ρ k₀)) := by
    simpa only [↓reduceIte] using sa_tendsto_rpow_mul_harmonicProd_nat le_rfl hk₀
  have htail : Tendsto (fun n : ℕ ↦
      weightedNoiseSum (fun j _ ↦ a j) d n ω - weightedNoiseSum (fun j _ ↦ a j) d k₀ ω)
      atTop (𝓝 (s - weightedNoiseSum (fun j _ ↦ a j) d k₀ ω)) :=
    hs.sub tendsto_const_nhds
  refine ⟨harmonicProdConst ρ k₀ * (s - weightedNoiseSum (fun j _ ↦ a j) d k₀ ω),
    (hP_sc.mul htail).congr' ((eventually_ge_atTop k₀).mono fun n hkn ↦ ?_)⟩
  rw [weightedNoiseSum_sub_of_le (fun j _ ↦ a j) d hkn ω, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hkj, hjn⟩ := Finset.mem_Ico.mp hj
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hPpos := sa_harmonicProd_pos ρ hk₀ le_rfl (j + 1)
  rw [smul_eq_mul, ← harmonicProd_mul ρ (hkj.trans j.le_succ) hjn]
  dsimp [a]; field_simp [hPpos.ne', hj1.ne']

private lemma sa_tendsto_superdiffusive_rem_coord {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d k₀ : ℕ}
    (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ} {ρ δ₀ : ℝ}
    (hρ0 : 0 < ρ) (hρlam : ∀ i, ρ ≤ lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    (hδ₀ : 0 < δ₀) {r_eff : ℕ → E}
    (hr : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, r_eff j) =o[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) (i : Fin d) :
    ∃ S : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) * ∑ k ∈ Finset.Ico k₀ n,
        harmonicProd (lam i) (k + 1) n * (T (r_eff k) i / ((k : ℝ) + 1))) atTop (𝓝 S) := by
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap
  have hr_i : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, T (r_eff j) i) =o[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀) := by
    have hO : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, T (r_eff j) i) =O[atTop]
        fun m : ℕ ↦ ∑ j ∈ Finset.range m, r_eff j :=
      Asymptotics.IsBigO.of_bound ‖L‖ (Eventually.of_forall fun m ↦ by
        rw [show (∑ j ∈ Finset.range m, T (r_eff j) i) =
          L (∑ j ∈ Finset.range m, r_eff j) from (map_sum L r_eff _).symm]
        exact L.le_opNorm _)
    exact hO.trans_isLittleO hr
  obtain ⟨S, _, hrem⟩ :=
    exists_tendsto_superdiffusive_harmonicProd_rem hρ0 (hρlam i) (hk₀ i) hδ₀ hr_i
  exact ⟨S, hrem⟩

private lemma sa_superdiffusive_extract_measurable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {ρ : ℝ} {xStar : E} {θ : ℕ → Ω → E}
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hconv : ∀ᵐ ω ∂P, ∃ l : E,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 l)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  have _ : SecondCountableTopology E := T.toHomeomorph.isInducing.secondCountableTopology
  let f : ℕ → Ω → E := fun n ω ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)
  let L₀ : Ω → E := fun ω ↦ limUnder atTop (fun n ↦ f n ω)
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) P := fun n ↦
    ((continuous_const_smul ((n : ℝ) ^ ρ)).measurable.comp_aemeasurable
      ((hθ_meas n).sub_const xStar)).aestronglyMeasurable
  have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (L₀ ω)) :=
    hconv.mono fun _ hω ↦ tendsto_nhds_limUnder hω
  have hL₀ : AEStronglyMeasurable L₀ P := aestronglyMeasurable_of_tendsto_ae atTop hf_meas hf_lim
  refine ⟨hL₀.mk L₀, hL₀.stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [hf_lim, hL₀.ae_eq_mk] with ω hω h_eq
  exact h_eq ▸ hω

private lemma sa_superdiffusive_ae_of_condExp_summable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    (hk₀_lam : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1) (hk₀_ρ : 2 * |ρ| ≤ (k₀ : ℝ) + 1)
    {h : E → E} {xStar : E} {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hsum_ρ : ∀ᵐ ω ∂P, Summable fun j : ℕ ↦
      (harmonicProd ρ k₀ (j + 1) * ((j : ℝ) + 1))⁻¹ ^ 2 * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω)
    (hsum_p' : ∀ᵐ ω ∂P, Summable fun j : ℕ ↦
      ((j : ℝ) + 1) ^ (-2 * (3 / 4 - ρ / 2)) * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω)
    (hr_eff : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (r j ω + (h (θ j ω) - A (θ j ω - xStar))))
        =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  have hnoise_i : ∀ i : Fin d, ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) * ∑ k ∈ Finset.Ico k₀ n,
        harmonicProd (lam i) (k + 1) n * (T (ξ k ω) i / ((k : ℝ) + 1))) atTop (𝓝 s) := by
    intro i
    obtain ⟨hmd_i, hL2_i, hce_le_i⟩ := sa_isMartingaleDifference_coord hξ_md hξ_L2 T i
    let L_i : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap
    have hnn_i : ∀ j : ℕ, 0 ≤ᵐ[P] P[fun ω' ↦ (T (ξ j ω') i) ^ 2 | ℱ j] :=
      fun j ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    rcases (hρlam i).eq_or_lt with heq | hgt
    · rw [← heq]
      filter_upwards [sa_ae_tendsto_superdiffusive_noise_eq hmd_i hL2_i hk₀_ρ,
        hsum_ρ, ae_all_iff.mpr hnn_i, ae_all_iff.mpr hce_le_i] with ω hω hs h0 hle
      exact hω (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (h0 j))
        (fun j ↦ (mul_le_mul_of_nonneg_left (hle j) (sq_nonneg _)).trans_eq (by ring))
        (hs.mul_left (‖L_i‖ ^ 2)))
    · filter_upwards [sa_ae_tendsto_superdiffusive_noise_gt hmd_i hL2_i hρ0 hρ1 hgt (hk₀_lam i),
        hsum_p', ae_all_iff.mpr hnn_i, ae_all_iff.mpr hce_le_i] with ω hω hs h0 hle
      refine ⟨0, hω (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (h0 j))
        (fun j ↦ (mul_le_mul_of_nonneg_left (hle j) (by positivity)).trans_eq (by ring))
        (hs.mul_left (‖L_i‖ ^ 2)))⟩
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin d, ∃ z : ℝ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) * T (θ n ω - xStar) i) atTop (𝓝 z) := by
    filter_upwards [hrec, hr_eff, ae_all_iff.mpr hnoise_i] with ω hω ⟨δ₀, hδ₀, hrω⟩ hns i
    obtain ⟨s, hs⟩ := hns i
    obtain ⟨S, hS⟩ := sa_tendsto_superdiffusive_rem_coord T hρ0 hρlam hk₀_lam hδ₀ hrω i
    have hinit := (sa_tendsto_rpow_mul_harmonicProd_nat (hρlam i) (hk₀_lam i)).mul_const
      (T (θ k₀ ω - xStar) i)
    refine ⟨_, ((hinit.add hs).add hS).congr' ((eventually_ge_atTop k₀).mono fun n hkn ↦ ?_)⟩
    dsimp only
    rw [sa_coord_linearRec T hdiag hω hkn i]; ring
  have hconv : ∀ᵐ ω ∂P, ∃ l : E,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 l) := by
    filter_upwards [hcoord] with ω hω
    choose z hz using hω
    refine ⟨T.symm (WithLp.toLp 2 z), ?_⟩
    have hpi : Tendsto (fun n : ℕ ↦ fun i : Fin d ↦ T (((n : ℝ) ^ ρ) • (θ n ω - xStar)) i)
        atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ (hz i).congr fun n ↦ by
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    have hvec := ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).continuousAt.tendsto).comp hpi
    have hE := (T.symm.continuous.continuousAt.tendsto).comp hvec
    exact hE.congr fun n ↦ by
      change T.symm (WithLp.toLp 2 fun i ↦ T (((n : ℝ) ^ ρ) • (θ n ω - xStar)) i) = _
      rw [show (WithLp.toLp 2 fun i ↦ T (((n : ℝ) ^ ρ) • (θ n ω - xStar)) i) =
        T (((n : ℝ) ^ ρ) • (θ n ω - xStar)) from PiLp.ext fun _ ↦ rfl, T.symm_apply_apply]
  exact sa_superdiffusive_extract_measurable T hθ_meas hconv

/-! ### 2. Superdiffusive stochastic approximation limit theorems -/

/-- **Superdiffusive-regime stochastic approximation convergence (conditional-variance form)**:
for a harmonic-step recursion `θ (n + 1) = θ n + (n + 1)⁻¹ • (h (θ n) + ξ n + r n)` where
`T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` diagonalizes `A` with eigenvalues `-lam i ≤ -ρ` in the
superdiffusive range `0 < ρ < 1 / 2`, if `ξ` is an `L²` martingale-difference sequence whose
cumulative conditional second moments grow almost surely as `O(m)` and the effective remainder
`r j ω + (h (θ j ω) - A (θ j ω - xStar))` has cumulative sums `o(m ^ (1 - ρ - δ₀))` almost
surely for some path-dependent `δ₀ > 0`, then there exists a measurable random vector `L : Ω → E`
such that `((n : ℝ) ^ ρ) • (θ n ω - xStar) → L ω` almost surely. -/
theorem ae_exists_tendsto_sa_superdiffusive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {h : E → E} {xStar : E} {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℕ,
      ∑ j ∈ Finset.range m, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω ≤ C * (m : ℝ))
    (hr_eff : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (r j ω + (h (θ j ω) - A (θ j ω - xStar))))
        =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  obtain ⟨k₀, hk₀_lam, hk₀_ρ⟩ := sa_choose_k0_mono lam ρ
  have hnn : ∀ j : ℕ, 0 ≤ᵐ[P] P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] :=
    fun j ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  have hbigO : ∀ᵐ ω ∂P,
      (∀ j, 0 ≤ P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω) ∧
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) := by
    filter_upwards [ae_all_iff.mpr hnn, hξ_var] with ω h0 ⟨C, hC⟩
    refine ⟨h0, Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun m ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j), abs_of_nonneg (Nat.cast_nonneg m)]
    exact hC m
  have hsum_ρ : ∀ᵐ ω ∂P, Summable fun j : ℕ ↦
      (harmonicProd ρ k₀ (j + 1) * ((j : ℝ) + 1))⁻¹ ^ 2 * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω :=
    hbigO.mono fun _ ⟨h0, hO⟩ ↦ summable_inv_sq_harmonicProd_mul_of_sum_bigO hρ0 hρ1 hk₀_ρ h0 hO
  have hsum_p' : ∀ᵐ ω ∂P, Summable fun j : ℕ ↦
      ((j : ℝ) + 1) ^ (-2 * (3 / 4 - ρ / 2)) * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω :=
    hbigO.mono fun _ ⟨h0, hO⟩ ↦
      sa_summable_rpow_neg_two_mul_of_sum_bigO (by linarith) h0 hO
  exact sa_superdiffusive_ae_of_condExp_summable T hρ0 hρ1 hρlam hk₀_lam hk₀_ρ hdiag hrec
    hθ_meas hξ_md hξ_L2 hsum_ρ hsum_p' hr_eff

/-- **Superdiffusive-regime stochastic approximation convergence (deterministic `L²` bound)**:
replaces the almost-sure conditional-variance bound in
`ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive` by the deterministic second-moment growth
bound `(fun m ↦ ∑ j ∈ range m, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =O[atTop] fun m ↦ (m : ℝ)`. -/
theorem ae_exists_tendsto_sa_superdiffusive_of_l1 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {h : E → E} {xStar : E} {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_l1 : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =O[atTop]
      fun m : ℕ ↦ (m : ℝ))
    (hr_eff : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (r j ω + (h (θ j ω) - A (θ j ω - xStar))))
        =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  obtain ⟨k₀, hk₀_lam, hk₀_ρ⟩ := sa_choose_k0_mono lam ρ
  let q : ℕ → ℝ := fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂P
  have hq_nn : ∀ j, 0 ≤ q j := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hnn : ∀ j : ℕ, 0 ≤ᵐ[P] P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] :=
    fun j ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  have hae_of_det : ∀ (w : ℕ → ℝ), (∀ j, 0 ≤ w j) →
      Summable (fun j ↦ w j * q j) →
      ∀ᵐ ω ∂P, Summable fun j : ℕ ↦ w j * P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω := by
    intro w hw hsum
    refine ae_summable_of_nonneg_of_summable_integral
      (fun j ↦ integrable_condExp.const_mul (w j))
      (fun j ↦ (hnn j).mono fun _ hω ↦ mul_nonneg (hw j) hω) ?_
    refine hsum.congr fun j ↦ ?_
    rw [integral_const_mul, integral_condExp (ℱ.le j)]
  have hsum_ρ := hae_of_det (fun j ↦ (harmonicProd ρ k₀ (j + 1) * ((j : ℝ) + 1))⁻¹ ^ 2)
    (fun _ ↦ sq_nonneg _) (summable_inv_sq_harmonicProd_mul_of_sum_bigO hρ0 hρ1 hk₀_ρ hq_nn hξ_l1)
  have hsum_p' := hae_of_det (fun j ↦ ((j : ℝ) + 1) ^ (-2 * (3 / 4 - ρ / 2)))
    (fun _ ↦ by positivity) (sa_summable_rpow_neg_two_mul_of_sum_bigO (by linarith) hq_nn hξ_l1)
  exact sa_superdiffusive_ae_of_condExp_summable T hρ0 hρ1 hρlam hk₀_lam hk₀_ρ hdiag hrec
    hθ_meas hξ_md hξ_L2 hsum_ρ hsum_p' hr_eff

/-- **Affine superdiffusive-regime stochastic approximation convergence (conditional-variance
form)**: specialization of `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive` to affine drift
`h x = A x + b` with equilibrium `A xStar + b = 0`. -/
theorem ae_exists_tendsto_sa_superdiffusive_of_affine {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {b xStar : E} (hxStar : A xStar + b = 0) {h : E → E} (hh : ∀ x : E, h x = A x + b)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℕ,
      ∑ j ∈ Finset.range m, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω ≤ C * (m : ℝ))
    (hr : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, r j ω) =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  refine ae_exists_tendsto_sa_superdiffusive T hρ0 hρ1 hρlam hdiag hrec hθ_meas hξ_md hξ_L2
    hξ_var (hr.mono fun ω ⟨δ₀, hδ₀, hrω⟩ ↦ ⟨δ₀, hδ₀, ?_⟩)
  refine hrω.congr' (Eventually.of_forall fun m ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    EventuallyEq.rfl
  rw [hh (θ j ω), map_sub, add_sub_sub_cancel, add_comm b (A xStar), hxStar, add_zero]

/-- **Affine superdiffusive-regime stochastic approximation convergence (deterministic `L²`
bound)**: specialization of `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_l1` to
affine drift `h x = A x + b` with equilibrium `A xStar + b = 0`. -/
theorem ae_exists_tendsto_sa_superdiffusive_of_l1_affine {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {b xStar : E} (hxStar : A xStar + b = 0) {h : E → E} (hh : ∀ x : E, h x = A x + b)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_l1 : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =O[atTop]
      fun m : ℕ ↦ (m : ℝ))
    (hr : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, r j ω) =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • (θ n ω - xStar)) atTop (𝓝 (L ω)) := by
  refine ae_exists_tendsto_sa_superdiffusive_of_l1 T hρ0 hρ1 hρlam hdiag hrec hθ_meas hξ_md hξ_L2
    hξ_l1 (hr.mono fun ω ⟨δ₀, hδ₀, hrω⟩ ↦ ⟨δ₀, hδ₀, ?_⟩)
  refine hrω.congr' (Eventually.of_forall fun m ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    EventuallyEq.rfl
  rw [hh (θ j ω), map_sub, add_sub_sub_cancel, add_comm b (A xStar), hxStar, add_zero]

/-- **Linear superdiffusive-regime stochastic approximation convergence (conditional-variance
form)**: specialization of `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_affine` to
linear drift `h = A` and `xStar = 0`. -/
theorem ae_exists_tendsto_sa_superdiffusive_linear {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (A (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℕ,
      ∑ j ∈ Finset.range m, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω ≤ C * (m : ℝ))
    (hr : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, r j ω) =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • θ n ω) atTop (𝓝 (L ω)) := by
  simpa only [sub_zero] using
    ae_exists_tendsto_sa_superdiffusive_of_affine T hρ0 hρ1 hρlam (b := 0) (xStar := 0)
      (by simp) (h := A) (fun _ ↦ (add_zero _).symm) hdiag hrec hθ_meas hξ_md hξ_L2 hξ_var hr

/-- **Linear superdiffusive-regime stochastic approximation convergence (`L²` bound)**:
specialization of `ProbabilityTheory.ae_exists_tendsto_sa_superdiffusive_of_l1_affine` to linear
drift `h = A` and `xStar = 0`. -/
theorem ae_exists_tendsto_sa_superdiffusive_of_l1_linear {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hρlam : ∀ i, ρ ≤ lam i)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (A (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hξ_l1 : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =O[atTop]
      fun m : ℕ ↦ (m : ℝ))
    (hr : ∀ᵐ ω ∂P, ∃ δ₀ > 0,
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m, r j ω) =o[atTop] fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ L : Ω → E, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) • θ n ω) atTop (𝓝 (L ω)) := by
  simpa only [sub_zero] using
    ae_exists_tendsto_sa_superdiffusive_of_l1_affine T hρ0 hρ1 hρlam (b := 0) (xStar := 0)
      (by simp) (h := A) (fun _ ↦ (add_zero _).symm) hdiag hrec hθ_meas hξ_md hξ_L2 hξ_l1 hr

/-! ### 3. Concrete Rademacher-product witness at ρ = 1 / 4 -/

/-- **Non-degenerate one-dimensional Rademacher-product witness at `ρ = 1 / 4`**: on the infinite
Rademacher product probability space `(ℕ → ℝ, P)`, the harmonic linear recursion
`θ (n + 1) ω = θ n ω + (n + 1)⁻¹ • (-(1 / 4) * θ n ω + ω n)` starting from `θ 0 ω = 1`
converges after `n ^ (1 / 4)` scaling almost surely to a measurable random variable `L` that is
not almost everywhere constant. -/
theorem exists_sa_superdiffusive_witness :
    ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
      (θ ξ : ℕ → (ℕ → ℝ) → ℝ) (L : (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      IsMartingaleDifference ξ ℱ P ∧ (∀ n, MemLp (ξ n) 2 P) ∧
      (∀ ω, θ 0 ω = 1) ∧
      (∀ n ω, θ (n + 1) ω =
        θ n ω + (1 / ((n : ℝ) + 1)) • (-(1 / 4 : ℝ) * θ n ω + ξ n ω)) ∧
      Measurable L ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) • θ n ω) atTop (𝓝 (L ω))) ∧
      ¬ (∃ c : ℝ, L =ᵐ[P] fun _ ↦ c) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun n ↦ cylinderEvents (Set.Iio n)
      mono' := fun _ _ hij ↦ cylinderEvents_mono (Set.Iio_subset_Iio hij)
      le' := fun _ ↦ cylinderEvents_le_pi }
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let θ : ℕ → (ℕ → ℝ) → ℝ := Nat.rec (fun _ ↦ (1 : ℝ))
    fun n prev ω ↦ prev ω + (1 / ((n : ℝ) + 1)) • (-(1 / 4 : ℝ) * prev ω + ξ n ω)
  have hξ_pm : ∀ n, ∀ᵐ ω ∂P, ξ n ω = 1 ∨ ξ n ω = -1 := fun n ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n)
  have hξ_norm : ∀ n, ∀ᵐ ω ∂P, ‖ξ n ω‖ = 1 := fun n ↦
    (hξ_pm n).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hξ_sq : ∀ n, ∀ᵐ ω ∂P, ‖ξ n ω‖ ^ 2 = 1 := fun n ↦
    (hξ_norm n).mono fun ω hω ↦ by rw [hω, one_pow]
  have hξ_L2 : ∀ n, MemLp (ξ n) 2 P := fun n ↦
    MemLp.of_bound (measurable_pi_apply n).aestronglyMeasurable 1
      ((hξ_norm n).mono fun ω hω ↦ hω.le)
  have hξ_int0 : ∀ n, ∫ ω, ξ n ω ∂P = 0 := fun n ↦ by
    have hmap : Measure.map (ξ n) P = TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
    have hint := integral_map (μ := P) (φ := ξ n) (measurable_pi_apply n).aemeasurable
      measurable_id.aestronglyMeasurable
    simp only [id_eq, hmap, TauCeti.Probability.integral_id_rademacherMeasure] at hint
    exact hint.symm
  have hξ_md : IsMartingaleDifference ξ ℱ P := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun n ↦ (measurable_cylinderEvent_apply (X := fun _ : ℕ ↦ ℝ)
        (Set.mem_Iio.mpr (Nat.lt_succ_self n))).stronglyMeasurable,
      fun n ↦ (hξ_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hind_all : iIndep (fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i)) P :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        fun _ ↦ measurable_id).iIndep
    have hind : Indep ((inferInstance : MeasurableSpace ℝ).comap (ξ n)) (ℱ n) P := by
      have hdisj : Disjoint ({n} : Set ℕ) (Set.Iio n) :=
        Set.disjoint_singleton_left.mpr (lt_irrefl n)
      have hsup := indep_iSup_of_disjoint
        (m := fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i))
        (fun i ↦ (measurable_pi_apply i : Measurable (ξ i)).comap_le) hind_all hdisj
      rwa [_root_.iSup_singleton] at hsup
    have hm1 : (inferInstance : MeasurableSpace ℝ).comap (ξ n) ≤ MeasurableSpace.pi :=
      (measurable_pi_apply n : Measurable (ξ n)).comap_le
    have hmeas1 : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap (ξ n)] (ξ n) :=
      (Measurable.of_comap_le (m₁ := (inferInstance : MeasurableSpace ℝ).comap (ξ n))
        le_rfl).stronglyMeasurable
    filter_upwards [condExp_indep_eq hm1 (ℱ.le n) hmeas1 hind] with ω hω
    simpa [hξ_int0 n] using hω
  have hθ_meas : ∀ n, AEMeasurable (θ n) P := fun n ↦ by
    have hm : ∀ k, Measurable (θ k) := by
      intro k; induction k with
      | zero => exact measurable_const
      | succ m ih =>
        exact ih.add (((ih.const_mul (-(1 / 4 : ℝ))).add (measurable_pi_apply m)).const_smul
          (1 / ((m : ℝ) + 1)))
    exact (hm n).aemeasurable
  have hξ_var : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ m : ℕ,
      ∑ j ∈ Finset.range m, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω ≤ C * (m : ℝ) := by
    have hce1 : ∀ j : ℕ, P[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] =ᵐ[P] fun _ ↦ (1 : ℝ) := fun j ↦
      (condExp_congr_ae (hξ_sq j)).trans (by rw [condExp_const (ℱ.le j) (1 : ℝ)])
    filter_upwards [ae_all_iff.mpr hce1] with ω hω
    refine ⟨1, fun m ↦ ?_⟩
    rw [Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul]
  let T : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let A : ℝ →L[ℝ] ℝ := -(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let lam : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hdiag : ∀ (x : ℝ) (i : Fin 1), T (A x) i = (-lam i) * T x i := fun x i ↦ by
    simp [T, A, lam, neg_mul]
  have hrec : ∀ᵐ ω ∂P, ∀ n, θ (n + 1) ω =
      θ n ω + (1 / ((n : ℝ) + 1)) • (A (θ n ω) + ξ n ω + (0 : ℕ → (ℕ → ℝ) → ℝ) n ω) :=
    ae_of_all _ fun ω n ↦ by simp [θ, A, add_zero]
  obtain ⟨L, hL_meas, hL_tendsto⟩ := ae_exists_tendsto_sa_superdiffusive_linear T
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (fun _ ↦ le_rfl) hdiag hrec hθ_meas hξ_md hξ_L2 hξ_var
    (ae_of_all _ fun _ ↦ ⟨1 / 4, by norm_num, by simp⟩)
  refine ⟨P, ℱ, θ, ξ, L, inferInstance, hξ_md, hξ_L2, fun _ ↦ rfl, fun _ _ ↦ rfl,
    hL_meas, hL_tendsto, ?_⟩
  rintro ⟨c, hc⟩
  have hk₀ : 2 * |(1 : ℝ) / 4| ≤ ((0 : ℕ) : ℝ) + 1 := by norm_num
  let a : ℕ → ℝ := fun j ↦ (harmonicProd (1 / 4) 0 (j + 1) * ((j : ℝ) + 1))⁻¹
  have hq_O : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) := by
    have hq1 : ∀ j : ℕ, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = 1 := fun j ↦ by
      rw [integral_congr_ae (hξ_sq j), integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp_rw [hq1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Asymptotics.isBigO_refl _ _
  have hsum_L2 : Summable fun j : ℕ ↦ ∫ ω, a j ^ 2 * ‖ξ j ω‖ ^ 2 ∂P := by
    have hraw := summable_inv_sq_harmonicProd_mul_of_sum_bigO (ρ := 1 / 4) (k₀ := 0)
      (by norm_num) (by norm_num) hk₀ (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hq_O
    exact hraw.congr fun j ↦ by rw [← integral_const_mul]
  obtain ⟨S_lim, _, hS_L2, hS_ae⟩ := hξ_md.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (w := fun j _ ↦ a j) (fun _ ↦ stronglyMeasurable_const)
    (fun j ↦ (hξ_L2 j).const_smul (a j)) hsum_L2
  have hθ_exp : ∀ n ω, θ n ω = harmonicProd (1 / 4) 0 n *
      (1 + weightedNoiseSum (fun j _ ↦ a j) ξ n ω) := fun n ω ↦ by
    have hlin := harmonicLinearRec_eq (lam := 1 / 4) (z := fun k ↦ θ k ω)
      (ζ := fun k ↦ ξ k ω) (Nat.zero_le n) fun k _ ↦ by
        simp only [θ, smul_eq_mul, one_div]; ring
    rw [hlin, show θ 0 ω = 1 from rfl, Nat.Ico_zero_eq_range, weightedNoiseSum_def, mul_add,
      mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hPpos := sa_harmonicProd_pos (1 / 4) hk₀ le_rfl (j + 1)
    rw [smul_eq_mul, ← harmonicProd_mul (1 / 4) (Nat.zero_le (j + 1)) (Finset.mem_range.mp hj)]
    dsimp [a]; field_simp [hPpos.ne', hj1.ne']
  have hP_sc : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) * harmonicProd (1 / 4) 0 n) atTop
      (𝓝 (harmonicProdConst (1 / 4) 0)) := by
    simpa only [↓reduceIte] using sa_tendsto_rpow_mul_harmonicProd_nat le_rfl hk₀
  have hL_eq : L =ᵐ[P] fun ω ↦ harmonicProdConst (1 / 4) 0 * (1 + S_lim ω) := by
    filter_upwards [hL_tendsto, hS_ae] with ω hLω hSω
    have h1 := hP_sc.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hSω)
    have h2 := h1.congr fun n ↦ by rw [mul_assoc, ← hθ_exp n ω]
    exact tendsto_nhds_unique (by simpa only [smul_eq_mul] using hLω) h2
  set c₀ : ℝ := harmonicProdConst (1 / 4) 0
  have hc₀ : 0 < c₀ := harmonicProdConst_pos hk₀
  let c' : ℝ := c / c₀ - 1
  have hSlim_c : S_lim =ᵐ[P] fun _ ↦ c' := by
    filter_upwards [hc, hL_eq] with ω h1 h2
    have h3 : c₀ * (1 + S_lim ω) = c := h2.symm.trans h1
    dsimp [c']; rw [← h3]; field_simp [hc₀.ne']; ring
  let Sn : ℕ → (ℕ → ℝ) → ℝ := fun n ↦ weightedNoiseSum (fun j _ ↦ a j) ξ n
  have ha0 : 0 < a 0 ^ 2 := by
    have hP1 : harmonicProd (1 / 4) 0 1 = 3 / 4 := by
      rw [harmonicProd_succ_right _ le_rfl, harmonicProd_self]; norm_num
    dsimp [a]; rw [hP1]; norm_num
  have hlb : ∀ n ≥ 1, a 0 ^ 2 ≤ ∫ ω, (Sn n ω - c') ^ 2 ∂P := fun n hn ↦ by
    have hSn_L2 : MemLp (Sn n) 2 P :=
      memLp_weightedNoiseSum (fun j ↦ (hξ_L2 j).const_smul (a j)) n
    have hSn_sq_int : Integrable (fun ω ↦ Sn n ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hSn_L2.integrable_norm_pow (by norm_num)
    have hSn_int : Integrable (Sn n) P := hSn_L2.integrable one_le_two
    have hpt : (fun ω ↦ (Sn n ω - c') ^ 2) =
        fun ω ↦ (Sn n ω ^ 2 - 2 * c' * Sn n ω) + c' ^ 2 := funext fun ω ↦ by ring
    have hint1 : ∫ ω, Sn n ω ^ 2 ∂P = ∑ j ∈ Finset.range n, a j ^ 2 * ∫ ω, ‖ξ j ω‖ ^ 2 ∂P := by
      have h0 := hξ_md.integral_norm_weightedNoiseSum_sq_eq (w := fun j _ ↦ a j)
        (fun _ ↦ stronglyMeasurable_const) (fun j ↦ (hξ_L2 j).const_smul (a j)) n
      simp only [Sn, Real.norm_eq_abs, sq_abs] at h0 ⊢
      refine h0.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [integral_const_mul]
    have hsq1 : ∀ j : ℕ, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = 1 := fun j ↦ by
      rw [integral_congr_ae (hξ_sq j), integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hint2 : ∫ ω, Sn n ω ∂P = 0 := by
      simp only [Sn, weightedNoiseSum_def, smul_eq_mul]
      rw [integral_finsetSum _ fun j _ ↦ ((hξ_L2 j).integrable one_le_two).const_mul (a j)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hξ_int0 j, mul_zero]
    have hdiff_int : Integrable (fun ω ↦ Sn n ω ^ 2 - 2 * c' * Sn n ω) P :=
      hSn_sq_int.sub (hSn_int.const_mul (2 * c'))
    rw [hpt, integral_add hdiff_int (integrable_const (c' ^ 2)),
      integral_sub hSn_sq_int (hSn_int.const_mul (2 * c')), integral_const_mul, hint2, mul_zero,
      sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, hint1]
    simp_rw [hsq1, mul_one]
    have h0 := Finset.single_le_sum (f := fun j : ℕ ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr hn)
    linarith [sq_nonneg c']
  have hlim0 : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (Sn n ω - c') ^ 2 ∂P)) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n ↦ eLpNorm (Sn n - S_lim) 2 P ^ 2) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n ↦ eLpNorm (weightedNoiseSum (fun j _ ↦ a j) ξ n - S_lim) 2 P ^ 2)
          atTop (𝓝 ((0 : ℝ≥0∞) ^ 2)) := ((ENNReal.continuous_pow 2).tendsto 0).comp hS_L2
      simpa only [zero_pow two_ne_zero] using hcomp
    refine hsq_lim.congr fun n ↦ ?_
    have hSn_L2 : MemLp (Sn n) 2 P :=
      memLp_weightedNoiseSum (fun j ↦ (hξ_L2 j).const_smul (a j)) n
    have hdiff_L2 : MemLp (Sn n - S_lim) 2 P :=
      hSn_L2.sub (MemLp.ae_eq hSlim_c.symm (memLp_const c'))
    have hcongr : (Sn n - S_lim) =ᵐ[P] fun ω ↦ Sn n ω - c' :=
      hSlim_c.mono fun ω hω ↦ by simp only [Pi.sub_apply, hω]
    rw [eLpNorm_congr_ae hcongr,
      (hdiff_L2.ae_eq hcongr).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _), inv_mul_cancel₀ two_ne_zero,
      Real.rpow_one]
  have hle0 : (ENNReal.ofReal (a 0 ^ 2) : ℝ≥0∞) ≤ 0 := ge_of_tendsto hlim0
    ((eventually_ge_atTop 1).mono fun n hn ↦ ENNReal.ofReal_le_ofReal (hlb n hn))
  exact absurd (ENNReal.ofReal_pos.mpr ha0) (not_lt.mpr hle0)

end ProbabilityTheory
