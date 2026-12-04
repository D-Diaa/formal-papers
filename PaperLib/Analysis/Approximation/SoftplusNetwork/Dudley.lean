/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit Covering Numbers, Dudley Entropy Integrals, and Nontrivial Witnesses

Completes the Layer 3 metric-entropy and Dudley integral analysis for rescaled Softplus two-layer
neural network classes on the unit cube $[0, 1]^d$:

1. **Explicit $L^\infty([0, 1]^d)$ covering bounds and large-$\delta$ sharpness**:
   always-valid $(+1)$-covering bounds `coveringBoundPlus` for all $\delta > 0$, exact
   multiplicative bounds `coveringBound` on $0 < \delta \le \min(4B\Lambda, \Lambda)$, explicit
   `Finset` uniform $\delta$-nets for `sqClass` and `energyDensityClass`, and a counterexample
   witness showing `coveringBound < 1` for large $\delta$.
2. **Elementary Dudley integral evaluation**:
   $\int_0^M \sqrt{\ln(M/\varepsilon)}\,d\varepsilon \le M$, the functional `dudleyZ`, explicit
   Dudley integral bounds for `coveringBoundPlus`, and polynomial-constant
   $O(\sqrt{m}(\sqrt{\ln m} + 1))$ bounds for `sqClass` and `energyDensityClass` at
   $\tau = \sqrt{m}$.
3. **`[Nontrivial]` positive and negative witnesses**:
   concrete $\tau = 1$ Softplus evaluation, $\tau \to 0^+$ divergence, and an explicit width-$1$
   two-layer Softplus network on $[0, 1]^2$ with membership and non-membership witnesses.

## Main declarations

* `SoftplusNetwork.coveringBound`, `SoftplusNetwork.coveringBoundPlus`,
  `SoftplusNetwork.one_le_coveringBoundPlus`,
  `SoftplusNetwork.coveringNumber_admissibleParams_le_plus`,
  `SoftplusNetwork.coveringNumber_admissibleParams_le`,
  `SoftplusNetwork.coveringNumber_sqClass_le_plus`, `SoftplusNetwork.coveringNumber_sqClass_le`,
  `SoftplusNetwork.coveringNumber_energyDensityClass_le_plus`,
  `SoftplusNetwork.coveringNumber_energyDensityClass_le`,
  `SoftplusNetwork.exists_finset_uniform_cover_sqClass_plus`,
  `SoftplusNetwork.exists_finset_uniform_cover_energyDensityClass_plus`,
  `SoftplusNetwork.coveringBound_lt_one_witness`.
* `SoftplusNetwork.integral_sqrt_log_div_le`, `SoftplusNetwork.integral_sqrt_log_one_div_le_one`,
  `SoftplusNetwork.dudleyZ`, `SoftplusNetwork.integral_sqrt_log_coveringBoundPlus_le`,
  `SoftplusNetwork.integral_sqrt_log_coveringBoundPlus_sqClass_le`,
  `SoftplusNetwork.integral_sqrt_log_coveringBoundPlus_energyDensityClass_le`.
* `SoftplusNetwork.rescaledSoftplus_one_zero_witness`,
  `SoftplusNetwork.exists_rescaledSoftplus_zero_gt`,
  `SoftplusNetwork.widthOneSoftplusFinTwo`,
  `SoftplusNetwork.widthOneSoftplusFinTwo_mem_admissibleParams`,
  `SoftplusNetwork.eval_widthOneSoftplusFinTwo_mem_twoLayerClass`,
  `SoftplusNetwork.eval_widthOneSoftplusFinTwo_not_mem_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal UniformConvergence

namespace SoftplusNetwork

open PaperLib.SoftplusNetwork

/-! ### 1. Explicit Covering Bounds, `Finset` $\delta$-Nets, and Large-$\delta$ Sharpness -/

section CoveringBounds

/-- Multiplicative covering bound
$\mathcal{M}(\delta, \Lambda, m, d) = \frac{4B\Lambda}{\delta}
\left(\frac{12B\Lambda}{\delta}\right)^m \left(\frac{3\Lambda}{\delta}\right)^{dm}
\left(\frac{3\Lambda}{\delta}\right)^m$. -/
def coveringBound (B Λ : ℝ) (m d : ℕ) (δ : ℝ) : ℝ :=
  (4 * B * Λ / δ) * (12 * B * Λ / δ) ^ m * (3 * Λ / δ) ^ (d * m) * (3 * Λ / δ) ^ m

/-- Definitional expansion of `SoftplusNetwork.coveringBound`. -/
theorem coveringBound_def (B Λ : ℝ) (m d : ℕ) (δ : ℝ) :
    coveringBound B Λ m d δ =
      (4 * B * Λ / δ) * (12 * B * Λ / δ) ^ m * (3 * Λ / δ) ^ (d * m) * (3 * Λ / δ) ^ m := rfl

@[simp]
theorem coveringBound_zero_width (B Λ δ : ℝ) (d : ℕ) :
    coveringBound B Λ 0 d δ = 4 * B * Λ / δ := by
  simp [coveringBound]

/-- Always-valid $(+1)$-covering bound
$\mathcal{M}_+(\delta, \Lambda, m, d) = \left(\frac{4B\Lambda}{\delta} + 1\right)
\left(\frac{8B\Lambda}{\delta} + 1\right)^m \left(\frac{2\Lambda}{\delta} + 1\right)^{dm}
\left(\frac{2\Lambda}{\delta} + 1\right)^m$. -/
def coveringBoundPlus (B Λ : ℝ) (m d : ℕ) (δ : ℝ) : ℝ :=
  (4 * B * Λ / δ + 1) * (8 * B * Λ / δ + 1) ^ m * (2 * Λ / δ + 1) ^ (d * m) *
    (2 * Λ / δ + 1) ^ m

/-- Definitional expansion of `SoftplusNetwork.coveringBoundPlus`. -/
theorem coveringBoundPlus_def (B Λ : ℝ) (m d : ℕ) (δ : ℝ) :
    coveringBoundPlus B Λ m d δ =
      (4 * B * Λ / δ + 1) * (8 * B * Λ / δ + 1) ^ m * (2 * Λ / δ + 1) ^ (d * m) *
        (2 * Λ / δ + 1) ^ m := rfl

@[simp]
theorem coveringBoundPlus_zero_width (B Λ δ : ℝ) (d : ℕ) :
    coveringBoundPlus B Λ 0 d δ = 4 * B * Λ / δ + 1 := by
  simp [coveringBoundPlus]

/-- `coveringBoundPlus B Λ m d δ ≥ 1` whenever $B, \Lambda \ge 0$ and $\delta > 0$. -/
theorem one_le_coveringBoundPlus {B Λ δ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (m d : ℕ) :
    1 ≤ coveringBoundPlus B Λ m d δ := by
  rw [coveringBoundPlus_def]
  have h1 : 1 ≤ 4 * B * Λ / δ + 1 := by linarith [show 0 ≤ 4 * B * Λ / δ by positivity]
  have h2 : 1 ≤ (8 * B * Λ / δ + 1) ^ m :=
    one_le_pow₀ (by linarith [show 0 ≤ 8 * B * Λ / δ by positivity])
  have h3 : 1 ≤ (2 * Λ / δ + 1) ^ (d * m) :=
    one_le_pow₀ (by linarith [show 0 ≤ 2 * Λ / δ by positivity])
  have h4 : 1 ≤ (2 * Λ / δ + 1) ^ m :=
    one_le_pow₀ (by linarith [show 0 ≤ 2 * Λ / δ by positivity])
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4

private lemma finrank_piLp_fin (k : ℕ) :
    Module.finrank ℝ (PiLp 1 (fun _ : Fin k ↦ ℝ)) = k := by
  rw [(WithLp.linearEquiv 1 ℝ (Fin k → ℝ)).finrank_eq]
  simp

private lemma admissibleParams_image_paramEquiv (d m : ℕ) (B : ℝ) :
    (TwoLayerNetParams.paramEquiv d m) '' (admissibleParams d m (2 * B) (4 * B) 1) =
      Icc (-(2 * B)) (2 * B) ×ˢ
        (Metric.closedBall (0 : PiLp 1 (fun _ : Fin m ↦ ℝ)) (4 * B) ×ˢ
          (Set.pi Set.univ (fun _ : Fin m ↦
              {w : PiLp 1 (fun _ : Fin d ↦ ℝ) | ∑ j : Fin d, |w.ofLp j| = 1}) ×ˢ
            Set.pi Set.univ (fun _ : Fin m ↦ Icc (-1 : ℝ) 1))) := by
  ext ⟨c, γ, w, t⟩
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hc : p.bias = c := congrArg Prod.fst hpeq
    have hγ : WithLp.toLp 1 p.weights = γ := congrArg (Prod.fst ∘ Prod.snd) hpeq
    have hw : (fun i ↦ WithLp.toLp 1 (p.dirs i).ofLp) = w :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hpeq
    have ht : p.thresholds = t := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hpeq
    refine ⟨abs_le.mp (hc ▸ hp.1), ?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← hγ, PiLp.norm_eq_of_L1]
      simpa only [Real.norm_eq_abs] using hp.2.2.2
    · intro i _; rw [← hw]; exact hp.2.1 i
    · intro i _; rw [← ht]; exact abs_le.mp (hp.2.2.1 i)
  · rintro ⟨hc, hγ, hw, ht⟩
    refine ⟨(TwoLayerNetParams.paramEquiv d m).symm (c, γ, w, t), ?_,
      (TwoLayerNetParams.paramEquiv d m).apply_symm_apply _⟩
    refine ⟨abs_le.mpr hc, fun i ↦ hw i trivial, fun i ↦ abs_le.mpr (ht i trivial), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1] at hγ
    change ∑ i : Fin m, |γ.ofLp i| ≤ 4 * B
    simpa only [Real.norm_eq_abs] using hγ

private lemma coveringNumber_admissibleParams_factor_bounds (d m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) ≤
      Metric.coveringNumber r (Icc (-(2 * B)) (2 * B)) *
        ((Nat.floor ((2 * (4 * B) / (r : ℝ) + 1) ^ m) : ℕ∞) *
          ((Nat.floor ((2 * (1 : ℝ) / (r : ℝ) + 1) ^ d) : ℕ∞) ^ m *
            (Metric.coveringNumber r (Icc (-1 : ℝ) 1)) ^ m)) := by
  rw [← (TwoLayerNetParams.isometry_paramEquiv d m).coveringNumber_image,
    admissibleParams_image_paramEquiv]
  refine (coveringNumber_prod_le r _ _).trans ?_
  gcongr
  refine (coveringNumber_prod_le r _ _).trans ?_
  gcongr
  · have hcov := coveringNumber_le_of_subset_closedBall
      (E := PiLp 1 (fun _ : Fin m ↦ ℝ)) (by positivity : 0 ≤ 4 * B) Subset.rfl hr
    rwa [finrank_piLp_fin m] at hcov
  · refine (coveringNumber_prod_le r _ _).trans ?_
    gcongr
    · refine (coveringNumber_pi_univ_le (ι := Fin m) r _).trans ?_
      rw [Fintype.card_fin]
      gcongr
      have hsub : {w : PiLp 1 (fun _ : Fin d ↦ ℝ) | ∑ j : Fin d, |w.ofLp j| = 1} ⊆
          Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) 1 := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1]
        simpa only [Real.norm_eq_abs] using hw.le
      have hcov := coveringNumber_le_of_subset_closedBall
        (E := PiLp 1 (fun _ : Fin d ↦ ℝ)) zero_le_one hsub hr
      rwa [finrank_piLp_fin d] at hcov
    · simpa only [Fintype.card_fin] using coveringNumber_pi_univ_le (ι := Fin m) r (Icc (-1 : ℝ) 1)

/-- Always-valid parameter-space covering bound for ALL $r > 0$ and $B \ge 0$:
$\mathcal{N}(r, \Theta_{d,m}(2B, 4B, 1)) < \infty$ and
$\mathcal{N}(r, \Theta_{d,m}(2B, 4B, 1)) \le \mathcal{M}_+(r, 1, m, d)$. -/
theorem coveringNumber_admissibleParams_le_plus (d m : ℕ) {B : ℝ} (hB : 0 ≤ B) {r : ℝ≥0}
    (hr : 0 < r) :
    Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) ≠ ⊤ ∧
      ((Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat : ℝ) ≤
        coveringBoundPlus B 1 m d r := by
  have hrR : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have h1 : Metric.coveringNumber r (Icc (-(2 * B)) (2 * B)) ≤
      (Nat.floor (4 * B / (r : ℝ) + 1) : ℕ∞) := by
    rcases hB.eq_or_lt with rfl | hBpos
    · have hsing : Icc (-(2 * (0 : ℝ))) (2 * 0) = {0} := by ext x; simp [le_antisymm_iff]
      rw [hsing, Metric.coveringNumber_singleton]; norm_num
    · refine (coveringNumber_Icc_neg_self_le (by positivity : 0 < 2 * B) hr).trans ?_
      refine Nat.cast_le.mpr (Nat.le_floor ?_)
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * B / (r : ℝ))).le
      have hdoub : 4 * B / (r : ℝ) = 2 * (2 * B / (r : ℝ)) := by ring
      linarith [show 0 ≤ 2 * B / (r : ℝ) by positivity]
  have h4 : Metric.coveringNumber r (Icc (-1 : ℝ) 1) ≤ (Nat.floor (2 / (r : ℝ) + 1) : ℕ∞) := by
    refine (coveringNumber_Icc_neg_self_le zero_lt_one hr).trans ?_
    refine Nat.cast_le.mpr (Nat.le_floor ?_)
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (r : ℝ))).le
    have hdoub : 2 / (r : ℝ) = 2 * (1 / (r : ℝ)) := by ring
    linarith [show 0 ≤ 1 / (r : ℝ) by positivity]
  have htot := (coveringNumber_admissibleParams_factor_bounds d m hB hr).trans
    (mul_le_mul' h1 (mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h4 m))))
  set N₁ := Nat.floor (4 * B / (r : ℝ) + 1)
  set N₂ := Nat.floor ((2 * (4 * B) / (r : ℝ) + 1) ^ m)
  set N₃ := Nat.floor ((2 * (1 : ℝ) / (r : ℝ) + 1) ^ d)
  set N₄ := Nat.floor (2 / (r : ℝ) + 1)
  have hcast : (N₁ : ℕ∞) * ((N₂ : ℕ∞) * ((N₃ : ℕ∞) ^ m * (N₄ : ℕ∞) ^ m)) =
      ((N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast] at htot
  have hne : Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) htot
  refine ⟨hne, ?_⟩
  have hle_nat : (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat ≤
      N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ htot
  have hf1 : (N₁ : ℝ) ≤ 4 * B / (r : ℝ) + 1 := Nat.floor_le (by positivity)
  have hf2 : (N₂ : ℝ) ≤ (8 * B / (r : ℝ) + 1) ^ m := by
    have hle := Nat.floor_le (a := (2 * (4 * B) / (r : ℝ) + 1) ^ m) (by positivity)
    exact hle.trans_eq (by ring)
  have hf3 : (N₃ : ℝ) ≤ (2 / (r : ℝ) + 1) ^ d := by
    have hle := Nat.floor_le (a := (2 * (1 : ℝ) / (r : ℝ) + 1) ^ d) (by positivity)
    exact hle.trans_eq (by ring)
  have hf4 : (N₄ : ℝ) ≤ 2 / (r : ℝ) + 1 := Nat.floor_le (by positivity)
  calc ((Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat : ℝ)
      ≤ ((N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    _ = (N₁ : ℝ) * (N₂ : ℝ) * ((N₃ : ℝ) ^ m) * ((N₄ : ℝ) ^ m) := by push_cast; ring
    _ ≤ (4 * B / (r : ℝ) + 1) * ((8 * B / (r : ℝ) + 1) ^ m) *
          (((2 / (r : ℝ) + 1) ^ d) ^ m) * ((2 / (r : ℝ) + 1) ^ m) := by gcongr
    _ = coveringBoundPlus B 1 m d r := by
        rw [coveringBoundPlus_def, ← pow_mul]; simp only [mul_one]

/-- Small-scale multiplicative parameter-space covering bound for $0 < r \le \min(4B, 1)$:
$\mathcal{N}(r, \Theta_{d,m}(2B, 4B, 1)) \le \mathcal{M}(r, 1, m, d)$. -/
theorem coveringNumber_admissibleParams_le (d m : ℕ) {B : ℝ} (hB : 0 < B) {r : ℝ≥0}
    (hr : 0 < r) (hrB : (r : ℝ) ≤ 4 * B) (hr1 : (r : ℝ) ≤ 1) :
    ((Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat : ℝ) ≤
      coveringBound B 1 m d r := by
  have hrR : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have h1 : Metric.coveringNumber r (Icc (-(2 * B)) (2 * B)) ≤
      (Nat.ceil (2 * B / (r : ℝ)) : ℕ∞) :=
    coveringNumber_Icc_neg_self_le (by positivity) hr
  have h4 : Metric.coveringNumber r (Icc (-1 : ℝ) 1) ≤ (Nat.ceil (1 / (r : ℝ)) : ℕ∞) :=
    coveringNumber_Icc_neg_self_le zero_lt_one hr
  have htot := (coveringNumber_admissibleParams_factor_bounds d m hB.le hr).trans
    (mul_le_mul' h1 (mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h4 m))))
  set N₁ := Nat.ceil (2 * B / (r : ℝ))
  set N₂ := Nat.floor ((2 * (4 * B) / (r : ℝ) + 1) ^ m)
  set N₃ := Nat.floor ((2 * (1 : ℝ) / (r : ℝ) + 1) ^ d)
  set N₄ := Nat.ceil (1 / (r : ℝ))
  have hcast : (N₁ : ℕ∞) * ((N₂ : ℕ∞) * ((N₃ : ℕ∞) ^ m * (N₄ : ℕ∞) ^ m)) =
      ((N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast] at htot
  have hne : Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) htot
  have hle_nat : (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat ≤
      N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ htot
  have hc1 : (N₁ : ℝ) ≤ 4 * B / (r : ℝ) := by
    by_cases h2B : (r : ℝ) ≤ 2 * B
    · have hge1 : 1 ≤ 2 * B / (r : ℝ) := (one_le_div hrR).mpr h2B
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * B / (r : ℝ))).le
      have hdoub : 4 * B / (r : ℝ) = 2 * (2 * B / (r : ℝ)) := by ring
      linarith
    · have hle1 : 2 * B / (r : ℝ) ≤ 1 := (div_le_one hrR).mpr (le_of_not_ge h2B)
      have hceil1 : N₁ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
      have hge1 : 1 ≤ 4 * B / (r : ℝ) := (one_le_div hrR).mpr hrB
      exact (Nat.cast_le.mpr hceil1).trans (by simpa using hge1)
  have hc2 : (N₂ : ℝ) ≤ (12 * B / (r : ℝ)) ^ m := by
    refine (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ m)
    have hge1 : 1 ≤ 4 * B / (r : ℝ) := (one_le_div hrR).mpr hrB
    linarith [show 2 * (4 * B) / (r : ℝ) + 4 * B / (r : ℝ) = 12 * B / (r : ℝ) by ring]
  have hc3 : (N₃ : ℝ) ≤ (3 / (r : ℝ)) ^ d := by
    refine (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have hge1 : 1 ≤ 1 / (r : ℝ) := (one_le_div hrR).mpr hr1
    linarith [show 2 * (1 : ℝ) / (r : ℝ) + 1 / (r : ℝ) = 3 / (r : ℝ) by ring]
  have hc4 : (N₄ : ℝ) ≤ 3 / (r : ℝ) := by
    have hge1 : 1 ≤ 1 / (r : ℝ) := (one_le_div hrR).mpr hr1
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (r : ℝ))).le
    have htrp : 3 / (r : ℝ) = 3 * (1 / (r : ℝ)) := by ring
    linarith
  calc ((Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat : ℝ)
      ≤ ((N₁ * (N₂ * (N₃ ^ m * N₄ ^ m)) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    _ = (N₁ : ℝ) * (N₂ : ℝ) * ((N₃ : ℝ) ^ m) * ((N₄ : ℝ) ^ m) := by push_cast; ring
    _ ≤ (4 * B / (r : ℝ)) * ((12 * B / (r : ℝ)) ^ m) *
          (((3 / (r : ℝ)) ^ d) ^ m) * ((3 / (r : ℝ)) ^ m) := by gcongr
    _ = coveringBound B 1 m d r := by
        rw [coveringBound_def, ← pow_mul]; simp only [mul_one]

private lemma image_sqClass_eq (τ : ℝ) (d m : ℕ) (B : ℝ) :
    uniformRestrict d '' sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1 =
      (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦ (eval (Real.rescaledSoftplus τ) p x) ^ 2)) ''
          admissibleParams d m (2 * B) (4 * B) 1 := by
  ext f; constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

/-- Energy-density function class
$\mathcal{G}_{\phi, m, 2}(B, V) =
\{\|\nabla u\|^2 + V u^2 : u \in \mathcal{F}_{\phi, m}(2B, 4B, 1)\}$. -/
def energyDensityClass (φ : ℝ → ℝ) (d m : ℕ) (B : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ u ∈ twoLayerClass φ d m (2 * B) (4 * B) 1,
    (fun x ↦ ‖gradient u x‖ ^ 2 + V x * (u x) ^ 2) = g}

private lemma image_energyDensityClass_eq (τ : ℝ) (d m : ℕ) (B : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V =
      (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦
          ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 +
            V x * (eval (Real.rescaledSoftplus τ) p x) ^ 2)) ''
          admissibleParams d m (2 * B) (4 * B) 1 := by
  ext f; constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

/-- Always-valid uniform $L^\infty([0, 1]^d)$ covering-number bound for
`sqClass (rescaledSoftplus τ) d m (2 * B) (4 * B) 1` for ALL $\delta > 0$, $\tau \ge 1$, $B > 0$. -/
theorem coveringNumber_sqClass_le_plus {τ B : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B) (d m : ℕ)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Metric.coveringNumber δ
      (uniformRestrict d '' sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1) ≠ ⊤ ∧
      ((Metric.coveringNumber δ
          (uniformRestrict d ''
            sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1)).toNat : ℝ) ≤
        coveringBoundPlus B (sqLipschitzConst B) m d δ := by
  set Λ : ℝ≥0 := Real.toNNReal (sqLipschitzConst B)
  have hΛpos : 0 < Λ := Real.toNNReal_pos.mpr (sqLipschitzConst_pos hB)
  have hΛcoe : (Λ : ℝ) = sqLipschitzConst B := Real.coe_toNNReal _ (sqLipschitzConst_pos hB).le
  set r : ℝ≥0 := δ / Λ
  have hr : 0 < r := div_pos hδ hΛpos
  have hmul : Λ * r = δ := mul_div_cancel₀ δ hΛpos.ne'
  have hcov : Metric.coveringNumber δ
      (uniformRestrict d '' sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1) ≤
      Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) := by
    rw [image_sqClass_eq, ← hmul]
    exact coveringNumber_image_le_of_lipschitzOnWith
      (lipschitzOnWith_uniformRestrict_sq (d := d) (m := m) hτ hB.le) r
  obtain ⟨hne_r, hbd_r⟩ := coveringNumber_admissibleParams_le_plus d m hB.le hr
  have hne := ne_top_of_le_ne_top hne_r hcov
  refine ⟨hne, ?_⟩
  have hle_nat :
      (Metric.coveringNumber δ
        (uniformRestrict d ''
          sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1)).toNat ≤
      (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ (ENat.natCast_toNat hne_r).symm ▸ hcov
  refine (Nat.cast_le.mpr hle_nat).trans (hbd_r.trans_eq ?_)
  simp only [coveringBoundPlus_def, r, NNReal.coe_div, hΛcoe, mul_one, div_div_eq_mul_div]

/-- Small-scale multiplicative uniform $L^\infty([0, 1]^d)$ covering-number bound for
`sqClass (rescaledSoftplus τ) d m (2 * B) (4 * B) 1` on
$0 < \delta \le \min(4B\Lambda_1, \Lambda_1)$. -/
theorem coveringNumber_sqClass_le {τ B : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B) (d m : ℕ)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδB : (δ : ℝ) ≤ 4 * B * sqLipschitzConst B)
    (hδ1 : (δ : ℝ) ≤ sqLipschitzConst B) :
    ((Metric.coveringNumber δ
        (uniformRestrict d ''
          sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1)).toNat : ℝ) ≤
      coveringBound B (sqLipschitzConst B) m d δ := by
  set Λ : ℝ≥0 := Real.toNNReal (sqLipschitzConst B)
  have hΛpos : 0 < Λ := Real.toNNReal_pos.mpr (sqLipschitzConst_pos hB)
  have hΛcoe : (Λ : ℝ) = sqLipschitzConst B := Real.coe_toNNReal _ (sqLipschitzConst_pos hB).le
  set r : ℝ≥0 := δ / Λ
  have hr : 0 < r := div_pos hδ hΛpos
  have hrB : (r : ℝ) ≤ 4 * B := by
    simp only [r, NNReal.coe_div, hΛcoe]
    exact (div_le_iff₀ (sqLipschitzConst_pos hB)).mpr hδB
  have hr1 : (r : ℝ) ≤ 1 := by
    simp only [r, NNReal.coe_div, hΛcoe]
    exact (div_le_one (sqLipschitzConst_pos hB)).mpr hδ1
  have hmul : Λ * r = δ := mul_div_cancel₀ δ hΛpos.ne'
  have hcov : Metric.coveringNumber δ
      (uniformRestrict d '' sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1) ≤
      Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) := by
    rw [image_sqClass_eq, ← hmul]
    exact coveringNumber_image_le_of_lipschitzOnWith
      (lipschitzOnWith_uniformRestrict_sq (d := d) (m := m) hτ hB.le) r
  have hne_r := (coveringNumber_admissibleParams_le_plus d m hB.le hr).1
  have hne := ne_top_of_le_ne_top hne_r hcov
  have hle_nat :
      (Metric.coveringNumber δ
        (uniformRestrict d ''
          sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1)).toNat ≤
      (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ (ENat.natCast_toNat hne_r).symm ▸ hcov
  refine (Nat.cast_le.mpr hle_nat).trans
    ((coveringNumber_admissibleParams_le d m hB hr hrB hr1).trans_eq ?_)
  simp only [coveringBound_def, r, NNReal.coe_div, hΛcoe, mul_one, div_div_eq_mul_div]

/-- Always-valid uniform $L^\infty([0, 1]^d)$ covering-number bound for
`energyDensityClass (rescaledSoftplus τ) d m B V` for ALL $\delta > 0$, $\tau \ge 1$, $B > 0$,
$|V| \le V_{\max}$. -/
theorem coveringNumber_energyDensityClass_le_plus {τ B Vmax : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B)
    (hVmax : 0 ≤ Vmax) (d m : ℕ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ∀ x ∈ unitClosedCube d, |V x| ≤ Vmax) {δ : ℝ≥0} (hδ : 0 < δ) :
    Metric.coveringNumber δ
      (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V) ≠ ⊤ ∧
      ((Metric.coveringNumber δ
          (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V)).toNat : ℝ) ≤
        coveringBoundPlus B (energyLipschitzConst B τ Vmax) m d δ := by
  have hΛposR : 0 < energyLipschitzConst B τ Vmax :=
    energyLipschitzConst_pos hB (by linarith) hVmax
  set Λ : ℝ≥0 := Real.toNNReal (energyLipschitzConst B τ Vmax)
  have hΛpos : 0 < Λ := Real.toNNReal_pos.mpr hΛposR
  have hΛcoe : (Λ : ℝ) = energyLipschitzConst B τ Vmax := Real.coe_toNNReal _ hΛposR.le
  set r : ℝ≥0 := δ / Λ
  have hr : 0 < r := div_pos hδ hΛpos
  have hmul : Λ * r = δ := mul_div_cancel₀ δ hΛpos.ne'
  have hcov : Metric.coveringNumber δ
      (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V) ≤
      Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) := by
    rw [image_energyDensityClass_eq, ← hmul]
    exact coveringNumber_image_le_of_lipschitzOnWith
      (lipschitzOnWith_uniformRestrict_energyDensity (d := d) (m := m) hτ hB.le hVmax hV) r
  obtain ⟨hne_r, hbd_r⟩ := coveringNumber_admissibleParams_le_plus d m hB.le hr
  have hne := ne_top_of_le_ne_top hne_r hcov
  refine ⟨hne, ?_⟩
  have hle_nat :
      (Metric.coveringNumber δ
        (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V)).toNat ≤
      (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ (ENat.natCast_toNat hne_r).symm ▸ hcov
  refine (Nat.cast_le.mpr hle_nat).trans (hbd_r.trans_eq ?_)
  simp only [coveringBoundPlus_def, r, NNReal.coe_div, hΛcoe, mul_one, div_div_eq_mul_div]

/-- Small-scale multiplicative uniform $L^\infty([0, 1]^d)$ covering-number bound for
`energyDensityClass (rescaledSoftplus τ) d m B V` on
$0 < \delta \le \min(4B\Lambda_2, \Lambda_2)$. -/
theorem coveringNumber_energyDensityClass_le {τ B Vmax : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B)
    (hVmax : 0 ≤ Vmax) (d m : ℕ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ∀ x ∈ unitClosedCube d, |V x| ≤ Vmax) {δ : ℝ≥0} (hδ : 0 < δ)
    (hδB : (δ : ℝ) ≤ 4 * B * energyLipschitzConst B τ Vmax)
    (hδ1 : (δ : ℝ) ≤ energyLipschitzConst B τ Vmax) :
    ((Metric.coveringNumber δ
        (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V)).toNat : ℝ) ≤
      coveringBound B (energyLipschitzConst B τ Vmax) m d δ := by
  have hΛposR : 0 < energyLipschitzConst B τ Vmax :=
    energyLipschitzConst_pos hB (by linarith) hVmax
  set Λ : ℝ≥0 := Real.toNNReal (energyLipschitzConst B τ Vmax)
  have hΛpos : 0 < Λ := Real.toNNReal_pos.mpr hΛposR
  have hΛcoe : (Λ : ℝ) = energyLipschitzConst B τ Vmax := Real.coe_toNNReal _ hΛposR.le
  set r : ℝ≥0 := δ / Λ
  have hr : 0 < r := div_pos hδ hΛpos
  have hrB : (r : ℝ) ≤ 4 * B := by
    simp only [r, NNReal.coe_div, hΛcoe]; exact (div_le_iff₀ hΛposR).mpr hδB
  have hr1 : (r : ℝ) ≤ 1 := by
    simp only [r, NNReal.coe_div, hΛcoe]; exact (div_le_one hΛposR).mpr hδ1
  have hmul : Λ * r = δ := mul_div_cancel₀ δ hΛpos.ne'
  have hcov : Metric.coveringNumber δ
      (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V) ≤
      Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1) := by
    rw [image_energyDensityClass_eq, ← hmul]
    exact coveringNumber_image_le_of_lipschitzOnWith
      (lipschitzOnWith_uniformRestrict_energyDensity (d := d) (m := m) hτ hB.le hVmax hV) r
  have hne_r := (coveringNumber_admissibleParams_le_plus d m hB.le hr).1
  have hne := ne_top_of_le_ne_top hne_r hcov
  have hle_nat :
      (Metric.coveringNumber δ
        (uniformRestrict d '' energyDensityClass (Real.rescaledSoftplus τ) d m B V)).toNat ≤
      (Metric.coveringNumber r (admissibleParams d m (2 * B) (4 * B) 1)).toNat := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ (ENat.natCast_toNat hne_r).symm ▸ hcov
  refine (Nat.cast_le.mpr hle_nat).trans
    ((coveringNumber_admissibleParams_le d m hB hr hrB hr1).trans_eq ?_)
  simp only [coveringBound_def, r, NNReal.coe_div, hΛcoe, mul_one, div_div_eq_mul_div]

private lemma exists_finset_uniform_cover_of_coveringNumber {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {δ : ℝ≥0} {M : ℝ}
    (hne : Metric.coveringNumber δ (uniformRestrict d '' G) ≠ ⊤)
    (hbd : ((Metric.coveringNumber δ (uniformRestrict d '' G)).toNat : ℝ) ≤ M) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ), (S : Set _) ⊆ G ∧
      (∀ g ∈ G, ∃ h ∈ S, ∀ x ∈ unitClosedCube d, |g x - h x| ≤ (δ : ℝ)) ∧
      (S.card : ℝ) ≤ M := by
  classical
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hne
  have hchoose : ∀ c ∈ C, ∃ g ∈ G, uniformRestrict d g = c := fun c hc ↦ hC_sub hc
  choose lift hliftG hlift_eq using hchoose
  let S : Finset (EuclideanSpace ℝ (Fin d) → ℝ) :=
    hC_fin.toFinset.attach.image (fun c ↦ lift c.1 (hC_fin.mem_toFinset.mp c.2))
  refine ⟨S, ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨c, _, rfl⟩
    exact hliftG c.1 (hC_fin.mem_toFinset.mp c.2)
  · intro g hg
    obtain ⟨c, hcC, hdist⟩ := hC_cov ⟨g, hg, rfl⟩
    refine ⟨lift c hcC, Finset.mem_image.mpr
      ⟨⟨c, hC_fin.mem_toFinset.mpr hcC⟩, Finset.mem_attach _ _, rfl⟩, fun x hx ↦ ?_⟩
    have hpt : edist (g x) (lift c hcC x) ≤ (δ : ℝ≥0∞) := by
      have h1 := UniformFun.edist_le.mp hdist ⟨x, hx⟩
      rwa [uniformRestrict_toFun, ← hlift_eq c hcC, uniformRestrict_toFun] at h1
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg δ)] at hpt
    exact hpt
  · have hScard : S.card ≤ hC_fin.toFinset.card := Finset.card_image_le.trans (by simp)
    have hCnat : hC_fin.toFinset.card =
        (Metric.coveringNumber δ (uniformRestrict d '' G)).toNat := by
      have h1 : (hC_fin.toFinset.card : ℕ∞) = Metric.coveringNumber δ (uniformRestrict d '' G) := by
        rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]
      rw [← h1]; simp
    exact (Nat.cast_le.mpr (hScard.trans_eq hCnat)).trans hbd

/-- Explicit finite uniform $\delta$-net in `sqClass (rescaledSoftplus τ) d m (2 * B) (4 * B) 1` of
cardinality at most `coveringBoundPlus B (sqLipschitzConst B) m d δ`. -/
theorem exists_finset_uniform_cover_sqClass_plus {τ B : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B) (d m : ℕ)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (S : Set _) ⊆ sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1 ∧
      (∀ g ∈ sqClass (Real.rescaledSoftplus τ) d m (2 * B) (4 * B) 1,
        ∃ h ∈ S, ∀ x ∈ unitClosedCube d, |g x - h x| ≤ (δ : ℝ)) ∧
      (S.card : ℝ) ≤ coveringBoundPlus B (sqLipschitzConst B) m d δ := by
  obtain ⟨hne, hbd⟩ := coveringNumber_sqClass_le_plus hτ hB d m hδ
  exact exists_finset_uniform_cover_of_coveringNumber hne hbd

/-- Explicit finite uniform $\delta$-net in `energyDensityClass (rescaledSoftplus τ) d m B V` of
cardinality at most `coveringBoundPlus B (energyLipschitzConst B τ Vmax) m d δ`. -/
theorem exists_finset_uniform_cover_energyDensityClass_plus {τ B Vmax : ℝ} (hτ : 1 ≤ τ) (hB : 0 < B)
    (hVmax : 0 ≤ Vmax) (d m : ℕ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ∀ x ∈ unitClosedCube d, |V x| ≤ Vmax) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (S : Set _) ⊆ energyDensityClass (Real.rescaledSoftplus τ) d m B V ∧
      (∀ g ∈ energyDensityClass (Real.rescaledSoftplus τ) d m B V,
        ∃ h ∈ S, ∀ x ∈ unitClosedCube d, |g x - h x| ≤ (δ : ℝ)) ∧
      (S.card : ℝ) ≤ coveringBoundPlus B (energyLipschitzConst B τ Vmax) m d δ := by
  obtain ⟨hne, hbd⟩ := coveringNumber_energyDensityClass_le_plus hτ hB hVmax d m hV hδ
  exact exists_finset_uniform_cover_of_coveringNumber hne hbd

/-- Counterexample showing the multiplicative bound `coveringBound` (without `+ 1`) drops strictly
below `1` for large $\delta$ both at unit Lipschitz constant ($\Lambda = 1, \delta = 13$) and at the
exact squared-class Lipschitz constant ($\Lambda = \Lambda_1 = 468, \delta = 6084$), refuting an
unguarded $\forall \delta > 0$ covering inequality. -/
theorem coveringBound_lt_one_witness :
    coveringBound 1 (sqLipschitzConst 1) 1 1 6084 < 1 ∧
      (1 : ℝ) ≤ ((Metric.coveringNumber (6084 : ℝ≥0)
        (uniformRestrict 1 ''
          sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1)).toNat : ℝ) := by
  constructor
  · rw [coveringBound_def, sqLipschitzConst_def]; norm_num
  · have hne_set :
        (uniformRestrict 1 ''
          sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1).Nonempty :=
      ⟨uniformRestrict 1 0, 0,
        zero_mem_sqClass _ le_rfl 1 (by norm_num) (by norm_num) zero_le_one, rfl⟩
    have hpos : 0 < Metric.coveringNumber (6084 : ℝ≥0)
        (uniformRestrict 1 ''
          sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1) :=
      Metric.coveringNumber_pos_iff.mpr hne_set
    have hfin := (coveringNumber_sqClass_le_plus (τ := 1) (B := 1) le_rfl zero_lt_one 1 1
      (by norm_num : (0 : ℝ≥0) < 6084)).1
    have hnat_pos : 0 < (Metric.coveringNumber (6084 : ℝ≥0)
        (uniformRestrict 1 ''
          sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1)).toNat := by
      by_contra h0
      have heq0 : (Metric.coveringNumber (6084 : ℝ≥0)
          (uniformRestrict 1 ''
            sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1)).toNat = 0 := by omega
      have : Metric.coveringNumber (6084 : ℝ≥0)
          (uniformRestrict 1 ''
            sqClass (Real.rescaledSoftplus 1) 1 1 (2 * 1) (4 * 1) 1) = 0 := by
        rw [← ENat.natCast_toNat hfin, heq0]; rfl
      exact hpos.ne' this
    exact_mod_cast Nat.succ_le_of_lt hnat_pos

end CoveringBounds

/-! ### 2. Elementary Dudley Integral Evaluation -/

section DudleyIntegral

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Elementary entropy integral bound: $\int_0^M \sqrt{\ln(M / \varepsilon)}\,d\varepsilon \le M$
for every $M > 0$. -/
theorem integral_sqrt_log_div_le {M : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun ε : ℝ ↦ Real.sqrt (Real.log (M / ε))) volume 0 M ∧
      ∫ ε in (0 : ℝ)..M, Real.sqrt (Real.log (M / ε)) ≤ M := by
  have hdom_int : IntervalIntegrable (fun ε : ℝ ↦ (1 + Real.log M - Real.log ε) / 2) volume 0 M :=
    ((intervalIntegrable_const (c := 1 + Real.log M)).sub
      intervalIntegral.intervalIntegrable_log').div_const 2
  have hmeas : AEStronglyMeasurable (fun ε : ℝ ↦ Real.sqrt (Real.log (M / ε)))
      (volume.restrict (Set.uIoc 0 M)) := by
    rw [Set.uIoc_of_le hM.le]
    have hcont : ContinuousOn (fun ε : ℝ ↦ Real.sqrt (Real.log (M / ε))) (Ioc 0 M) := fun ε hε ↦
      (Real.continuous_sqrt.continuousAt.comp
        ((Real.continuousAt_log (div_pos hM hε.1).ne').comp
          (continuousAt_const.div continuousAt_id hε.1.ne'))).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) M,
      Real.sqrt (Real.log (M / ε)) ≤ (1 + Real.log M - Real.log ε) / 2 := by
    intro ε hε
    have hlog_eq : Real.log (M / ε) = Real.log M - Real.log ε := Real.log_div hM.ne' hε.1.ne'
    have hlog_nn : 0 ≤ Real.log (M / ε) := Real.log_nonneg ((one_le_div hε.1).mpr hε.2)
    have h1 : Real.sqrt (Real.log (M / ε)) ≤ (1 + Real.log (M / ε)) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (Real.log (M / ε)) - 1), Real.sq_sqrt hlog_nn]
    linarith
  have hint : IntervalIntegrable (fun ε : ℝ ↦ Real.sqrt (Real.log (M / ε))) volume 0 M := by
    refine hdom_int.mono_fun hmeas ?_
    rw [Set.uIoc_of_le hM.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ε hε ↦ ?_)
    have hle := hpt ε hε
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans hle)]
    exact hle
  refine ⟨hint, ?_⟩
  have hdom_val : ∫ ε in (0 : ℝ)..M, (1 + Real.log M - Real.log ε) / 2 = M := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (intervalIntegrable_const (c := 1 + Real.log M))
        intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log]
    simp only [zero_mul, sub_zero, add_zero]
    ring
  refine (intervalIntegral.integral_mono_ae_restrict hM.le hint hdom_int ?_).trans_eq hdom_val
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hpt)

/-- Special case $M = 1$: $\int_0^1 \sqrt{\ln(1 / u)}\,du \le 1$. -/
theorem integral_sqrt_log_one_div_le_one :
    ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 / u)) ≤ 1 :=
  (integral_sqrt_log_div_le zero_lt_one).2

/-- Explicit Dudley entropy integral functional $\mathcal{Z}(M, \Lambda, d)$. -/
def dudleyZ (B M Λ : ℝ) (d : ℕ) : ℝ :=
  M * (Real.sqrt (max 0 (Real.log (4 * B * Λ))) +
      Real.sqrt (max 0 (Real.log (12 * B * Λ) + (d : ℝ) * Real.log (3 * Λ) +
        Real.log (3 * Λ)))) +
    Real.sqrt ((d : ℝ) + 3) * ∫ ε in (0 : ℝ)..M, Real.sqrt (max 0 (Real.log (1 / ε)))

/-- Definitional expansion of `SoftplusNetwork.dudleyZ`. -/
theorem dudleyZ_def (B M Λ : ℝ) (d : ℕ) :
    dudleyZ B M Λ d =
      M * (Real.sqrt (max 0 (Real.log (4 * B * Λ))) +
          Real.sqrt (max 0 (Real.log (12 * B * Λ) + (d : ℝ) * Real.log (3 * Λ) +
            Real.log (3 * Λ)))) +
        Real.sqrt ((d : ℝ) + 3) * ∫ ε in (0 : ℝ)..M, Real.sqrt (max 0 (Real.log (1 / ε))) := rfl

@[simp]
theorem dudleyZ_zero (B Λ : ℝ) (d : ℕ) : dudleyZ B 0 Λ d = 0 := by
  simp [dudleyZ]

private lemma log_div_add_one_le {A M ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hεM : ε ≤ M) :
    Real.log (A / ε + 1) ≤ Real.log (A / M + 1) + Real.log (M / ε) := by
  have hM : 0 < M := hε.trans_le hεM
  have h1 : 0 < A / ε + 1 := by positivity
  have h2 : 0 < A / M + 1 := by positivity
  have h3 : 0 < M / ε := div_pos hM hε
  rw [← Real.log_mul h2.ne' h3.ne']
  refine Real.log_le_log h1 ?_
  have hprod : (A / M + 1) * (M / ε) = A / ε + M / ε := by field_simp [hM.ne', hε.ne']
  rw [hprod]
  linarith [(one_le_div hε).mpr hεM]

/-- Explicit Dudley integral bound for `coveringBoundPlus B Λ m d` on $(0, M]$ ($m \ge 1, M > 0$):
$$\int_0^M \sqrt{\ln \mathcal{M}_+(\varepsilon, \Lambda, m, d)}\,d\varepsilon \le
M \sqrt{m} \left(\sqrt{\ln(4B\Lambda/M + 1) + \ln(8B\Lambda/M + 1) +
(d+1)\ln(2\Lambda/M + 1)} + \sqrt{d+3}\right).$$ -/
theorem integral_sqrt_log_coveringBoundPlus_le {B Λ M : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hM : 0 < M)
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∫ ε in (0 : ℝ)..M, Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε)) ≤
      M * Real.sqrt (m : ℝ) *
        (Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
          ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) + Real.sqrt ((d : ℝ) + 3)) := by
  set K : ℝ := Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
    ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)
  have hKnn : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (4 * B * Λ / M + 1) :=
      Real.log_nonneg (by linarith [show 0 ≤ 4 * B * Λ / M by positivity])
    have h2 : 0 ≤ Real.log (8 * B * Λ / M + 1) :=
      Real.log_nonneg (by linarith [show 0 ≤ 8 * B * Λ / M by positivity])
    have h3 : 0 ≤ Real.log (2 * Λ / M + 1) :=
      Real.log_nonneg (by linarith [show 0 ≤ 2 * Λ / M by positivity])
    positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) M,
      Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε)) ≤
        Real.sqrt (m : ℝ) *
          (Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * Real.sqrt (Real.log (M / ε))) := by
    intro ε hε
    have hp1 : 0 < 4 * B * Λ / ε + 1 := by have := hε.1; positivity
    have hp2 : 0 < 8 * B * Λ / ε + 1 := by have := hε.1; positivity
    have hp3 : 0 < 2 * Λ / ε + 1 := by have := hε.1; positivity
    have hlog_exp : Real.log (coveringBoundPlus B Λ m d ε) =
        Real.log (4 * B * Λ / ε + 1) + (m : ℝ) * Real.log (8 * B * Λ / ε + 1) +
          ((d : ℝ) * (m : ℝ)) * Real.log (2 * Λ / ε + 1) +
          (m : ℝ) * Real.log (2 * Λ / ε + 1) := by
      rw [coveringBoundPlus_def,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul hp1.ne' (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul]
    have hl1 := log_div_add_one_le (by positivity : 0 ≤ 4 * B * Λ) hε.1 hε.2
    have hl2 := log_div_add_one_le (by positivity : 0 ≤ 8 * B * Λ) hε.1 hε.2
    have hl3 := log_div_add_one_le (by positivity : 0 ≤ 2 * Λ) hε.1 hε.2
    have hlog_nn : 0 ≤ Real.log (M / ε) := Real.log_nonneg ((one_le_div hε.1).mpr hε.2)
    have hlog_c1 : 0 ≤ Real.log (4 * B * Λ / M + 1) :=
      Real.log_nonneg (by linarith [show 0 ≤ 4 * B * Λ / M by positivity])
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hlog_le : Real.log (coveringBoundPlus B Λ m d ε) ≤
        (m : ℝ) * (K + ((d : ℝ) + 3) * Real.log (M / ε)) := by
      rw [hlog_exp]
      have hterm1 : Real.log (4 * B * Λ / ε + 1) ≤
          (m : ℝ) * (Real.log (4 * B * Λ / M + 1) + Real.log (M / ε)) :=
        hl1.trans (le_mul_of_one_le_left (add_nonneg hlog_c1 hlog_nn) hm1)
      have hterm2 : (m : ℝ) * Real.log (8 * B * Λ / ε + 1) ≤
          (m : ℝ) * (Real.log (8 * B * Λ / M + 1) + Real.log (M / ε)) :=
        mul_le_mul_of_nonneg_left hl2 hm0
      have hterm3 : ((d : ℝ) * (m : ℝ)) * Real.log (2 * Λ / ε + 1) ≤
          ((d : ℝ) * (m : ℝ)) * (Real.log (2 * Λ / M + 1) + Real.log (M / ε)) :=
        mul_le_mul_of_nonneg_left hl3 (mul_nonneg hd0 hm0)
      have hterm4 : (m : ℝ) * Real.log (2 * Λ / ε + 1) ≤
          (m : ℝ) * (Real.log (2 * Λ / M + 1) + Real.log (M / ε)) :=
        mul_le_mul_of_nonneg_left hl3 hm0
      have hsum :
          (m : ℝ) * (Real.log (4 * B * Λ / M + 1) + Real.log (M / ε)) +
            (m : ℝ) * (Real.log (8 * B * Λ / M + 1) + Real.log (M / ε)) +
            ((d : ℝ) * (m : ℝ)) * (Real.log (2 * Λ / M + 1) + Real.log (M / ε)) +
            (m : ℝ) * (Real.log (2 * Λ / M + 1) + Real.log (M / ε)) =
          (m : ℝ) * (K + ((d : ℝ) + 3) * Real.log (M / ε)) := by
        simp only [K]; ring
      linarith
    have hsqrt1 : Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε)) ≤
        Real.sqrt (m : ℝ) * Real.sqrt (K + ((d : ℝ) + 3) * Real.log (M / ε)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
      exact Real.sqrt_le_sqrt hlog_le
    have hsqrt2 : Real.sqrt (K + ((d : ℝ) + 3) * Real.log (M / ε)) ≤
        Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * Real.sqrt (Real.log (M / ε)) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3)]
      exact sqrt_add_le_sqrt_add_sqrt hKnn (by positivity)
    exact hsqrt1.trans (mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg _))
  obtain ⟨hlog_int, hlog_bd⟩ := integral_sqrt_log_div_le hM
  have hrhs_int : IntervalIntegrable
      (fun ε : ℝ ↦ Real.sqrt (m : ℝ) *
        (Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * Real.sqrt (Real.log (M / ε)))) volume 0 M :=
    ((intervalIntegrable_const (c := Real.sqrt K)).add
      (hlog_int.const_mul (Real.sqrt ((d : ℝ) + 3)))).const_mul (Real.sqrt (m : ℝ))
  have hlhs_meas : AEStronglyMeasurable
      (fun ε : ℝ ↦ Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε)))
      (volume.restrict (Set.uIoc 0 M)) := by
    rw [Set.uIoc_of_le hM.le]
    have hcont : ContinuousOn
        (fun ε : ℝ ↦ Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε))) (Ioc 0 M) := by
      intro ε hε
      have hpos : 0 < coveringBoundPlus B Λ m d ε :=
        zero_lt_one.trans_le (one_le_coveringBoundPlus hB hΛ hε.1 m d)
      have hcb : ContinuousAt (fun t ↦ coveringBoundPlus B Λ m d t) ε := by
        simp only [coveringBoundPlus_def]
        have hlin : ∀ c : ℝ, ContinuousAt (fun t ↦ c / t + 1) ε := fun c ↦
          (continuousAt_const.div continuousAt_id hε.1.ne').add continuousAt_const
        exact (((hlin (4 * B * Λ)).mul ((hlin (8 * B * Λ)).pow m)).mul
          ((hlin (2 * Λ)).pow (d * m))).mul ((hlin (2 * Λ)).pow m)
      exact (Real.continuous_sqrt.continuousAt.comp
        ((Real.continuousAt_log hpos.ne').comp hcb)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hlhs_int : IntervalIntegrable
      (fun ε : ℝ ↦ Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε))) volume 0 M := by
    refine hrhs_int.mono_fun hlhs_meas ?_
    rw [Set.uIoc_of_le hM.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ε hε ↦ ?_)
    have hle := hpt ε hε
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans hle)]
    exact hle
  have hmono : ∫ ε in (0 : ℝ)..M, Real.sqrt (Real.log (coveringBoundPlus B Λ m d ε)) ≤
      ∫ ε in (0 : ℝ)..M, Real.sqrt (m : ℝ) *
        (Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * Real.sqrt (Real.log (M / ε))) := by
    refine intervalIntegral.integral_mono_ae_restrict hM.le hlhs_int hrhs_int ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hpt)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const (c := Real.sqrt K))
      (hlog_int.const_mul (Real.sqrt ((d : ℝ) + 3))),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
  have hstep : M * Real.sqrt K + Real.sqrt ((d : ℝ) + 3) *
      ∫ ε in (0 : ℝ)..M, Real.sqrt (Real.log (M / ε)) ≤
      M * Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * M := by gcongr
  calc Real.sqrt (m : ℝ) * _
      ≤ Real.sqrt (m : ℝ) * (M * Real.sqrt K + Real.sqrt ((d : ℝ) + 3) * M) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (m : ℝ) * (Real.sqrt K + Real.sqrt ((d : ℝ) + 3)) := by ring

/-- Explicit polynomial-constant Dudley integral bound for `sqClass`:
$\int_0^{(16B)^2} \sqrt{\ln \mathcal{M}_+(\varepsilon, \Lambda_1, m, d)}\,d\varepsilon \le
C_1(B, d) \sqrt{m}$ with explicit polynomial $C_1(B, d)$. -/
theorem integral_sqrt_log_coveringBoundPlus_sqClass_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (d : ℕ) :
    ∫ ε in (0 : ℝ)..(16 * B) ^ 2,
      Real.sqrt (Real.log (coveringBoundPlus B (sqLipschitzConst B) m d ε)) ≤
      ((16 * B) ^ 2 * ((d : ℝ) + 4) +
        (12 * B + 2 * ((d : ℝ) + 1)) * sqLipschitzConst B) * Real.sqrt (m : ℝ) := by
  set M : ℝ := (16 * B) ^ 2
  set Λ : ℝ := sqLipschitzConst B
  have hM : 0 < M := by positivity
  have hΛ : 0 ≤ Λ := (sqLipschitzConst_pos hB).le
  have hbase := integral_sqrt_log_coveringBoundPlus_le hB.le hΛ hM hm d
  have hK_le : Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
      ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1) ≤
      (12 * B + 2 * ((d : ℝ) + 1)) * Λ / M := by
    have hl1 : Real.log (4 * B * Λ / M + 1) ≤ 4 * B * Λ / M := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * B * Λ / M + 1)]
    have hl2 : Real.log (8 * B * Λ / M + 1) ≤ 8 * B * Λ / M := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * B * Λ / M + 1)]
    have hl3 : Real.log (2 * Λ / M + 1) ≤ 2 * Λ / M := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Λ / M + 1)]
    have hd1 : 0 ≤ (d : ℝ) + 1 := by positivity
    have hmul3 := mul_le_mul_of_nonneg_left hl3 hd1
    have hsum : 4 * B * Λ / M + 8 * B * Λ / M + ((d : ℝ) + 1) * (2 * Λ / M) =
        (12 * B + 2 * ((d : ℝ) + 1)) * Λ / M := by ring
    linarith
  have hsqrtK : M * Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
      ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) ≤
      M + (12 * B + 2 * ((d : ℝ) + 1)) * Λ := by
    have hsq1 : Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) ≤
        Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ / M) := Real.sqrt_le_sqrt hK_le
    have hamgm : Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ / M) ≤
        1 + (12 * B + 2 * ((d : ℝ) + 1)) * Λ / M := by
      nlinarith [sq_nonneg (Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ / M) - 1),
        Real.sq_sqrt (by positivity : 0 ≤ (12 * B + 2 * ((d : ℝ) + 1)) * Λ / M)]
    calc M * Real.sqrt _ ≤ M * (1 + (12 * B + 2 * ((d : ℝ) + 1)) * Λ / M) :=
          mul_le_mul_of_nonneg_left (hsq1.trans hamgm) hM.le
      _ = M + (12 * B + 2 * ((d : ℝ) + 1)) * Λ := by field_simp [hM.ne']
  have hsqrtd : Real.sqrt ((d : ℝ) + 3) ≤ (d : ℝ) + 3 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3),
      show (1 : ℝ) ≤ (d : ℝ) + 3 by linarith [Nat.cast_nonneg (α := ℝ) d]]
  refine hbase.trans ?_
  have hfac : M * Real.sqrt (m : ℝ) *
      (Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) + Real.sqrt ((d : ℝ) + 3)) =
      (M * Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) + M * Real.sqrt ((d : ℝ) + 3)) *
        Real.sqrt (m : ℝ) := by ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  nlinarith

/-- Explicit polynomial-constant Dudley integral bound for `energyDensityClass` at
$\tau = \sqrt{m}$:
$$\int_0^{(1+V_{\max})(16B)^2} \sqrt{\ln \mathcal{M}_+(\varepsilon, \Lambda_2, m, d)}\,d\varepsilon
\le C_2(B, d, V_{\max}) \sqrt{m} (\sqrt{\ln m} + 1),$$
with an explicit polynomial $C_2(B, d, V_{\max})$ in $B, d, V_{\max}$. -/
theorem integral_sqrt_log_coveringBoundPlus_energyDensityClass_le {B Vmax : ℝ} (hB : 0 < B)
    (hVmax : 0 ≤ Vmax) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∫ ε in (0 : ℝ)..(1 + Vmax) * (16 * B) ^ 2,
      Real.sqrt (Real.log
        (coveringBoundPlus B (energyLipschitzConst B (Real.sqrt (m : ℝ)) Vmax) m d ε)) ≤
      ((1 + Vmax) * (16 * B) ^ 2 * ((d : ℝ) + 4) +
        (12 * B + 2 * ((d : ℝ) + 1)) * energyLipschitzConst B 1 Vmax) *
        Real.sqrt (m : ℝ) * (Real.sqrt (Real.log (m : ℝ)) + 1) := by
  set M : ℝ := (1 + Vmax) * (16 * B) ^ 2
  set Λ : ℝ := energyLipschitzConst B (Real.sqrt (m : ℝ)) Vmax
  set Λ₀ : ℝ := energyLipschitzConst B 1 Vmax
  have hM : 0 < M := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsqrtm : 1 ≤ Real.sqrt (m : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
  have hΛ : 0 ≤ Λ := energyLipschitzConst_nonneg hB.le (Real.sqrt_nonneg _) hVmax
  have hΛ₀ : 0 ≤ Λ₀ := energyLipschitzConst_nonneg hB.le zero_le_one hVmax
  have hΛ_le : Λ ≤ Λ₀ * Real.sqrt (m : ℝ) := by
    simp only [Λ, Λ₀, energyLipschitzConst_def]
    have hnonneg : 0 ≤ 8 * B + 36 * Vmax * B * (5 + 8 * B) := by positivity
    nlinarith
  have hbase := integral_sqrt_log_coveringBoundPlus_le hB.le hΛ hM hm d
  have hlog_step : ∀ c : ℝ, 0 ≤ c →
      Real.log (c * Λ / M + 1) ≤ c * Λ₀ / M + Real.log (m : ℝ) := by
    intro c hc
    have h1 : c * Λ / M + 1 ≤ (c * Λ₀ / M + 1) * Real.sqrt (m : ℝ) := by
      have hmul : c * Λ / M ≤ (c * Λ₀ / M) * Real.sqrt (m : ℝ) := by
        calc c * Λ / M ≤ c * (Λ₀ * Real.sqrt (m : ℝ)) / M := by gcongr
          _ = (c * Λ₀ / M) * Real.sqrt (m : ℝ) := by ring
      nlinarith
    have h2 : Real.log (c * Λ / M + 1) ≤
        Real.log (c * Λ₀ / M + 1) + Real.log (Real.sqrt (m : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (c * Λ₀ / M + 1) ≤ c * Λ₀ / M := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < c * Λ₀ / M + 1)]
    have h4 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.log (m : ℝ) := by
      rw [Real.log_sqrt (by positivity)]
      linarith [Real.log_nonneg hm1]
    linarith
  have hK_le : Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
      ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1) ≤
      (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M + ((d : ℝ) + 3) * Real.log (m : ℝ) := by
    have hl1 := hlog_step (4 * B) (by positivity)
    have hl2 := hlog_step (8 * B) (by positivity)
    have hl3 := hlog_step 2 zero_le_two
    have hd1 : 0 ≤ (d : ℝ) + 1 := by positivity
    have hmul3 := mul_le_mul_of_nonneg_left hl3 hd1
    have hsum1 : 4 * B * Λ₀ / M + 8 * B * Λ₀ / M + ((d : ℝ) + 1) * (2 * Λ₀ / M) =
        (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M := by ring
    have hsum2 : Real.log (m : ℝ) + Real.log (m : ℝ) + ((d : ℝ) + 1) * Real.log (m : ℝ) =
        ((d : ℝ) + 3) * Real.log (m : ℝ) := by ring
    linarith
  have hsqrtd : Real.sqrt ((d : ℝ) + 3) ≤ (d : ℝ) + 3 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3),
      show (1 : ℝ) ≤ (d : ℝ) + 3 by linarith [Nat.cast_nonneg (α := ℝ) d]]
  have hsqrtK : M * Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
      ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) ≤
      (M + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀) +
        M * ((d : ℝ) + 3) * Real.sqrt (Real.log (m : ℝ)) := by
    have hsq1 : Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) ≤
        Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M) +
          Real.sqrt ((d : ℝ) + 3) * Real.sqrt (Real.log (m : ℝ)) := by
      refine (Real.sqrt_le_sqrt hK_le).trans ?_
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3)]
      exact sqrt_add_le_sqrt_add_sqrt (by positivity)
        (mul_nonneg (by positivity) (Real.log_nonneg hm1))
    have hamgm : Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M) ≤
        1 + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M := by
      nlinarith [sq_nonneg (Real.sqrt ((12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M) - 1),
        Real.sq_sqrt (by positivity : 0 ≤ (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M)]
    have hcomb : Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) ≤
        (1 + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M) +
          ((d : ℝ) + 3) * Real.sqrt (Real.log (m : ℝ)) := by
      have hmul_d := mul_le_mul_of_nonneg_right hsqrtd (Real.sqrt_nonneg (Real.log (m : ℝ)))
      linarith
    calc M * Real.sqrt _ ≤ M * ((1 + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ / M) +
          ((d : ℝ) + 3) * Real.sqrt (Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hcomb hM.le
      _ = (M + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀) +
          M * ((d : ℝ) + 3) * Real.sqrt (Real.log (m : ℝ)) := by
          field_simp [hM.ne']
  refine hbase.trans ?_
  have hfac1 : M * Real.sqrt (m : ℝ) *
      (Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) + Real.sqrt ((d : ℝ) + 3)) =
      (M * Real.sqrt (Real.log (4 * B * Λ / M + 1) + Real.log (8 * B * Λ / M + 1) +
        ((d : ℝ) + 1) * Real.log (2 * Λ / M + 1)) + M * Real.sqrt ((d : ℝ) + 3)) *
        Real.sqrt (m : ℝ) := by ring
  have hfac2 : (M * ((d : ℝ) + 4) + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀) * Real.sqrt (m : ℝ) *
      (Real.sqrt (Real.log (m : ℝ)) + 1) =
      ((M * ((d : ℝ) + 4) + (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀) *
        (Real.sqrt (Real.log (m : ℝ)) + 1)) * Real.sqrt (m : ℝ) := by ring
  rw [hfac1, hfac2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hlog_sqrt_nn : 0 ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_nonneg _
  have hΛ₀_term : 0 ≤ (12 * B + 2 * ((d : ℝ) + 1)) * Λ₀ := by positivity
  nlinarith

end DudleyIntegral

/-! ### 3. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete $\tau = 1$ Softplus evaluation and ReLU approximation witness at $z = 0$. -/
theorem rescaledSoftplus_one_zero_witness :
    Real.rescaledSoftplus 1 0 = Real.log 2 ∧
      0 < Real.rescaledSoftplus 1 0 - Real.relu 0 ∧
      Real.rescaledSoftplus 1 0 - Real.relu 0 ≤ Real.log 2 := by
  refine ⟨by simp, ?_, by simp⟩
  simpa using Real.rescaledSoftplus_sub_relu_pos zero_lt_one 0

/-- Explicit divergence witness as $\tau \to 0^+$: for every threshold $M \in \mathbb{R}$, there
exists $\tau > 0$ such that $\mathrm{sp}_\tau(0) > M$. -/
theorem exists_rescaledSoftplus_zero_gt (M : ℝ) :
    ∃ τ > 0, M < Real.rescaledSoftplus τ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  refine ⟨Real.log 2 / (max M 0 + 1), div_pos hlog2 hden, ?_⟩
  rw [Real.rescaledSoftplus_zero, div_div_cancel₀ hlog2.ne']
  linarith [le_max_left M 0]

/-- Explicit nontrivial width-$1$ two-layer Softplus network on $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) with bias $1$, weight $1$, direction $(1/2, 1/2)$, and threshold
$0$. -/
@[simps]
def widthOneSoftplusFinTwo : TwoLayerNetParams 2 1 where
  bias := 1
  weights := fun _ ↦ 1
  dirs := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  thresholds := fun _ ↦ 0

/-- `widthOneSoftplusFinTwo` lies in `admissibleParams 2 1 2 4 1`. -/
theorem widthOneSoftplusFinTwo_mem_admissibleParams :
    widthOneSoftplusFinTwo ∈ admissibleParams 2 1 2 4 1 := by
  refine ⟨by norm_num [widthOneSoftplusFinTwo], fun _ ↦ ?_,
    fun _ ↦ by norm_num [widthOneSoftplusFinTwo], by norm_num [widthOneSoftplusFinTwo]⟩
  simp [widthOneSoftplusFinTwo]

/-- `eval (rescaledSoftplus 1) widthOneSoftplusFinTwo` belongs to
`twoLayerClass (rescaledSoftplus 1) 2 1 2 4 1`. -/
theorem eval_widthOneSoftplusFinTwo_mem_twoLayerClass :
    eval (Real.rescaledSoftplus 1) widthOneSoftplusFinTwo ∈
      twoLayerClass (Real.rescaledSoftplus 1) 2 1 2 4 1 :=
  ⟨widthOneSoftplusFinTwo, widthOneSoftplusFinTwo_mem_admissibleParams, rfl⟩

/-- Negative witness: `eval (rescaledSoftplus 1) widthOneSoftplusFinTwo` does NOT belong to
`twoLayerClass (rescaledSoftplus 1) 2 1 0 0 1` (since its value at $0$ is $1 + \ln 2 > 0$). -/
theorem eval_widthOneSoftplusFinTwo_not_mem_zero :
    eval (Real.rescaledSoftplus 1) widthOneSoftplusFinTwo ∉
      twoLayerClass (Real.rescaledSoftplus 1) 2 1 0 0 1 := by
  rintro ⟨p, hp, hpeq⟩
  have hval := congrFun hpeq 0
  have h0 : eval (Real.rescaledSoftplus 1) p 0 = 0 := by
    have hbd := abs_eval_rescaledSoftplus_le_of_one_le (τ := 1) le_rfl zero_le_one hp
      (zero_mem_unitClosedCube 2)
    simpa using hbd
  have hpos : 0 < eval (Real.rescaledSoftplus 1) widthOneSoftplusFinTwo 0 := by
    simp only [eval_def, widthOneSoftplusFinTwo, Fin.sum_univ_one, inner_zero_right, sub_zero,
      one_mul, Real.rescaledSoftplus_zero, div_one]
    linarith [Real.log_pos one_lt_two]
  linarith

end Witnesses

end SoftplusNetwork
