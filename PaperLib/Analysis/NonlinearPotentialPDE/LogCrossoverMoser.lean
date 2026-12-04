/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli

import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Local Weak Harnack Inequality via Moser Iteration and John–Nirenberg Crossover

Under standard Lean axioms, this module establishes the logarithmic BMO / John–Nirenberg
crossover and negative Moser iteration ingredients for the local weak Harnack inequality of
clean nonnegative renormalized `p`-Laplace solutions (`1 < p ≤ N`) on concentric Euclidean balls.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.wolffBeta`,
  `PaperLib.Analysis.NonlinearPotentialPDE.wolffExp` (and `_def` / strict-inequality lemmas):
  exact weak-Harnack exponents `β_*` and `q_*` satisfying `0 < β_* < p - 1`,
  `p - 1 - β_* < q_*`, and `(β_* + 1) * (p - 1) < q_*`.
* `PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf` (and `_def`, `ballEssInf_top`,
  `ballEssInf_ae_le`, `le_ballEssInf_iff`, `ballEssInf_le_of_subset`, `ballEssInf_mono_radius`,
  `ballEssInf_le_essLiminfOn`, `iSup_ballEssInf_eq_essLiminfOn`): essential infimum of an
  `EReal`-valued function on Euclidean balls and its monotone identification with `essLiminfOn`.
* `PaperLib.Analysis.NonlinearPotentialPDE.ae_bounds_trunc_sub_add`: pointwise a.e. range bounds
  for `symmTruncEReal k (u x) - a + ε`.
* `PaperLib.Analysis.NonlinearPotentialPDE.exists_log_crossover_const`: logarithmic BMO
  (`negPow_caccioppoli` with `β = p - 1` + `W1p` Poincaré–Wirtinger) combined with
  John–Nirenberg crossover and ball chaining on `B(y, r) ⊂ B(y, τ * r) ⊆ Ω` (`1 < τ`).
* `PaperLib.Analysis.NonlinearPotentialPDE.exists_negMoser_const`: negative Moser `L^{q₀} → L^∞`
  iteration for `(T_k(u) - a + ε)⁻¹` on concentric balls `B(y, r) ⊂ B(y, 2 * r) ⊆ Ω`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math. 14
  (1961), 415–426, DOI: 10.1002/cpa.3160140317.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14
  (1961), 577–591, DOI: 10.1002/cpa.3160140329.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. 20 (1967), 721–747, DOI: 10.1002/cpa.3160200406.
* J. Malý and W. P. Ziemer, *Fine Regularity of Solutions of Elliptic Partial Differential
  Equations*, Math. Surveys Monogr. 51, AMS (1997), DOI: 10.1090/surv/051.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), DOI: 10.1007/978-3-642-61798-0.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti.PDE

/-! ### 1. Weak Harnack and Wolff Gradient Exponents -/

section WolffExponents

/-- Auxiliary exponent `β_* = (κ - 1)(p - 1) / (2(p - 1 + κ))` with `κ = sobolevGain N p`. -/
@[expose] def wolffBeta (N : ℕ) (p : ℝ) : ℝ :=
  (sobolevGain N p - 1) * (p - 1) / (2 * (p - 1 + sobolevGain N p))

/-- Definitional unfolding of `wolffBeta N p`. -/
theorem wolffBeta_def (N : ℕ) (p : ℝ) :
    wolffBeta N p = (sobolevGain N p - 1) * (p - 1) / (2 * (p - 1 + sobolevGain N p)) := rfl

/-- Target weak-Harnack integrability exponent `q_* = κ (p - 1 - β_*)`. -/
@[expose] def wolffExp (N : ℕ) (p : ℝ) : ℝ :=
  sobolevGain N p * (p - 1 - wolffBeta N p)

/-- Definitional unfolding of `wolffExp N p`. -/
theorem wolffExp_def (N : ℕ) (p : ℝ) :
    wolffExp N p = sobolevGain N p * (p - 1 - wolffBeta N p) := rfl

/-- Positivity of the auxiliary weak-Harnack exponent `wolffBeta N p` for `1 < p ≤ N`. -/
theorem wolffBeta_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < wolffBeta N p := by
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  unfold wolffBeta
  have h1 : 0 < sobolevGain N p - 1 := sub_pos.mpr hκ1
  have h2 : 0 < p - 1 := sub_pos.mpr hp1
  have h3 : 0 < 2 * (p - 1 + sobolevGain N p) := by linarith
  positivity

/-- Upper bound `wolffBeta N p < p - 1` for `1 < p ≤ N`. -/
theorem wolffBeta_lt_sub_one {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    wolffBeta N p < p - 1 := by
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hp : 0 < p - 1 := sub_pos.mpr hp1
  have hden : 0 < 2 * (p - 1 + sobolevGain N p) := by linarith
  unfold wolffBeta
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Positivity of the shifted exponent `p - 1 - wolffBeta N p` for `1 < p ≤ N`. -/
theorem sub_one_sub_wolffBeta_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < p - 1 - wolffBeta N p :=
  sub_pos.mpr (wolffBeta_lt_sub_one hp1 hpN)

/-- Positivity of the target weak-Harnack integrability exponent `wolffExp N p` for
`1 < p ≤ N`. -/
theorem wolffExp_pos {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    0 < wolffExp N p := by
  unfold wolffExp
  exact mul_pos (zero_lt_one.trans (one_lt_sobolevGain hp1 hpN))
    (sub_one_sub_wolffBeta_pos hp1 hpN)

/-- Strict gain `p - 1 - wolffBeta N p < wolffExp N p` for `1 < p ≤ N`. -/
theorem sub_one_sub_wolffBeta_lt_wolffExp {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    p - 1 - wolffBeta N p < wolffExp N p := by
  unfold wolffExp
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hpos : 0 < p - 1 - wolffBeta N p := sub_one_sub_wolffBeta_pos hp1 hpN
  nlinarith

/-- Strict inequality `(wolffBeta N p + 1) * (p - 1) < wolffExp N p` for `1 < p ≤ N`,
ensuring that the gradient Caccioppoli exponent lies strictly below `wolffExp N p`. -/
theorem mul_sub_one_lt_wolffExp {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    (wolffBeta N p + 1) * (p - 1) < wolffExp N p := by
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hp : 0 < p - 1 := sub_pos.mpr hp1
  have hden : (0 : ℝ) < p - 1 + sobolevGain N p := by linarith
  unfold wolffExp wolffBeta
  have hdiff : sobolevGain N p *
      (p - 1 - (sobolevGain N p - 1) * (p - 1) / (2 * (p - 1 + sobolevGain N p))) -
      ((sobolevGain N p - 1) * (p - 1) / (2 * (p - 1 + sobolevGain N p)) + 1) * (p - 1) =
      (1 / 2) * (sobolevGain N p - 1) * (p - 1) := by
    field_simp [hden.ne']
    ring
  have hpos : 0 < (1 / 2) * (sobolevGain N p - 1) * (p - 1) := by nlinarith
  linarith

end WolffExponents

/-! ### 2. Essential Infimum on Balls -/

section BallEssInf

variable {N : ℕ}

/-- Essential infimum of `u` on `Metric.ball x r` with respect to Lebesgue measure. -/
def ballEssInf (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : EReal :=
  sSup {c : EReal | ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), c ≤ u y}

/-- Definitional unfolding of `ballEssInf u x r` as the supremum of essential lower bounds on
`Metric.ball x r`. -/
theorem ballEssInf_def (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ballEssInf u x r =
      sSup {c : EReal | ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), c ≤ u y} := by rfl

/-- The essential infimum of the constant `⊤` function on any ball is `⊤`. -/
@[simp]
theorem ballEssInf_top (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ballEssInf (fun _ ↦ (⊤ : EReal)) x r = ⊤ :=
  eq_top_iff.mpr (le_sSup (Set.mem_ofPred.mpr (Eventually.of_forall fun _ ↦ le_rfl)))

/-- The essential infimum `ballEssInf u x r` is an essential lower bound for `u` on
`Metric.ball x r`. -/
theorem ballEssInf_ae_le (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), ballEssInf u x r ≤ u y := by
  set S : Set EReal := {c : EReal | ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), c ≤ u y}
  change ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), sSup S ≤ u y
  cases hs : sSup S with
  | bot => exact Eventually.of_forall fun _ ↦ bot_le
  | top =>
    have hnat : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), (n : EReal) ≤ u y := fun n ↦ by
      have hlt : (n : EReal) < sSup S := by rw [hs]; exact EReal.coe_lt_top (n : ℝ)
      obtain ⟨c, hcS, hnc⟩ := lt_sSup_iff.mp hlt
      exact hcS.mono fun y hy ↦ hnc.le.trans hy
    filter_upwards [ae_all_iff.mpr hnat] with y hy
    cases huy : u y with
    | bot =>
      have h0 := hy 0
      rw [huy, Nat.cast_zero] at h0
      exact absurd h0 (not_le.mpr (EReal.bot_lt_coe (0 : ℝ)))
    | top => exact le_rfl
    | coe s =>
      obtain ⟨n, hn⟩ := exists_nat_gt s
      have h1 := hy n
      rw [huy] at h1
      have h2 : (n : ℝ) ≤ s := by exact_mod_cast h1
      linarith
  | coe t =>
    have hnat : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
        ((t - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) ≤ u y := fun n ↦ by
      have hlt : ((t - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) < sSup S := by
        rw [hs, EReal.coe_lt_coe_iff]
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      obtain ⟨c, hcS, hnc⟩ := lt_sSup_iff.mp hlt
      exact hcS.mono fun y hy ↦ hnc.le.trans hy
    filter_upwards [ae_all_iff.mpr hnat] with y hy
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    cases a with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe s =>
      have hst : s < t := EReal.coe_lt_coe_iff.mp ha
      obtain ⟨n, hn⟩ := exists_nat_gt (t - s)⁻¹
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ t - s := by
        rw [inv_le_comm₀ (by positivity) (sub_pos.mpr hst)]; linarith
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hy n)

/-- Characterization of lower bounds on `ballEssInf u x r` via a.e. domination on
`Metric.ball x r`. -/
theorem le_ballEssInf_iff {u : EuclideanSpace ℝ (Fin N) → EReal}
    {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} {c : EReal} :
    c ≤ ballEssInf u x r ↔ ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), c ≤ u y :=
  ⟨fun h ↦ (ballEssInf_ae_le u x r).mono fun _ hy ↦ h.trans hy, fun h ↦ le_sSup h⟩

/-- Antitonicity of `ballEssInf` under inclusion of Euclidean balls. -/
theorem ballEssInf_le_of_subset {u : EuclideanSpace ℝ (Fin N) → EReal}
    {x₁ x₂ : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ}
    (hsub : Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂) :
    ballEssInf u x₂ r₂ ≤ ballEssInf u x₁ r₁ :=
  le_ballEssInf_iff.mpr (ae_mono (Measure.restrict_mono hsub le_rfl) (ballEssInf_ae_le u x₂ r₂))

/-- Antitonicity of `ballEssInf u x r` with respect to the radius `r`. -/
theorem ballEssInf_mono_radius {u : EuclideanSpace ℝ (Fin N) → EReal}
    {x : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    ballEssInf u x r₂ ≤ ballEssInf u x r₁ :=
  ballEssInf_le_of_subset (Metric.ball_subset_ball h)

/-- For `0 < r` with `Metric.ball x r ⊆ Ω`, `ballEssInf u x r` is bounded above by
`essLiminfOn Ω u x`. -/
theorem ballEssInf_le_essLiminfOn {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} {x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hr : 0 < r) (hBΩ : Metric.ball x r ⊆ Ω) :
    ballEssInf u x r ≤ essLiminfOn Ω u x := by
  rw [essLiminfOn_def]
  refine le_sSup ⟨r, hr, ?_⟩
  rw [inter_eq_left.mpr hBΩ]
  exact ballEssInf_ae_le u x r

/-- Dyadic limit identity: for `0 < R` with `Metric.ball x R ⊆ Ω`, the supremum of
`ballEssInf u x (R / 2 ^ n)` over `n : ℕ` equals `essLiminfOn Ω u x`. -/
theorem iSup_ballEssInf_eq_essLiminfOn {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} {x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (hBΩ : Metric.ball x R ⊆ Ω) :
    (⨆ n : ℕ, ballEssInf u x (R / (2 : ℝ) ^ n)) = essLiminfOn Ω u x := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ballEssInf_le_essLiminfOn (by positivity) ?_
    refine (Metric.ball_subset_ball ?_).trans hBΩ
    exact div_le_self hR.le (one_le_pow₀ one_le_two)
  · rw [essLiminfOn_def]
    refine sSup_le fun c ⟨r, hr, hcr⟩ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (R / r)
    have hpow : R / (2 : ℝ) ^ n ≤ r := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have h2 : R / r < (2 : ℝ) ^ n := hn.trans_le h1
      rw [div_le_iff₀ (pow_pos two_pos n)]
      rw [div_lt_iff₀ hr] at h2
      linarith
    have hsub : Metric.ball x (R / (2 : ℝ) ^ n) ⊆ Metric.ball x r ∩ Ω :=
      subset_inter (Metric.ball_subset_ball hpow)
        ((Metric.ball_subset_ball (div_le_self hR.le (one_le_pow₀ one_le_two))).trans hBΩ)
    exact le_iSup_of_le n
      (le_ballEssInf_iff.mpr (ae_mono (Measure.restrict_mono hsub le_rfl) hcr))

end BallEssInf

/-! ### 3. Logarithmic BMO and John–Nirenberg Crossover -/

section LogCrossover

variable {N : ℕ}

/-- If `0 ≤ a < k` and `(a : EReal) ≤ u` `μ`-a.e., then `symmTruncEReal k (u x)` lies in `[a, k]`
and `symmTruncEReal k (u x) - a + ε` lies in `[ε, k - a + ε]` `μ`-a.e. -/
theorem ae_bounds_trunc_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → EReal} {a k ε : ℝ} (ha : 0 ≤ a) (hak : a < k)
    (ha_le : ∀ᵐ x ∂μ, (a : EReal) ≤ u x) :
    ∀ᵐ x ∂μ,
      a ≤ symmTruncEReal k (u x) ∧ symmTruncEReal k (u x) ≤ k ∧
        ε ≤ symmTruncEReal k (u x) - a + ε ∧
        symmTruncEReal k (u x) - a + ε ≤ k - a + ε := by
  have hk0 : 0 < k := ha.trans_lt hak
  filter_upwards [ha_le] with x hxa
  have hwa : a ≤ symmTruncEReal k (u x) := by
    cases hux : u x with
    | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
    | top => simp [hak.le]
    | coe s =>
      rw [hux] at hxa
      have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
      simp only [symmTruncEReal_coe, symmTrunc_def]
      exact (le_min hak.le hs).trans (le_max_right _ _)
  have hwk : symmTruncEReal k (u x) ≤ k :=
    (le_abs_self _).trans (abs_symmTruncEReal_le hk0.le (u x))
  exact ⟨hwa, hwk, by linarith, by linarith⟩

private theorem log_crossover_cover [NeZero N] {y : EuclideanSpace ℝ (Fin N)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 1 < τ)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_m : Measurable v)
    {q₀ C₀ : ℝ} (hq₀ : 0 < q₀) (hC₀ : 0 < C₀)
    (hv_pos_ball : ∀ z : EuclideanSpace ℝ (Fin N),
      dist z y < r + (τ - 1) / (8 * √(N : ℝ)) * r →
      ∀ᵐ x ∂(volume.restrict (Metric.ball z ((τ - 1) / (8 * √(N : ℝ)) * r))), 0 < v x)
    (hJN_local : ∀ z : EuclideanSpace ℝ (Fin N),
      dist z y < r + (τ - 1) / (8 * √(N : ℝ)) * r →
      (⨍⁻ x in Metric.ball z ((τ - 1) / (8 * √(N : ℝ)) * r),
          ENNReal.ofReal (v x) ^ q₀ ∂volume) *
        (⨍⁻ x in Metric.ball z ((τ - 1) / (8 * √(N : ℝ)) * r),
          ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) ≤
        ENNReal.ofReal C₀) :
    let ratio_δ := (τ - 1) / (8 * √(N : ℝ))
    let C_step := (4 : ℝ) ^ N * C₀
    let M_ch := Nat.ceil (8 * √(N : ℝ) / (τ - 1)) + 2
    let B_nat := Nat.ceil (8 * (N : ℝ) / (τ - 1)) + 1
    let N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ N
    (⨍⁻ x in Metric.ball y r, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
      (⨍⁻ x in Metric.ball y r, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) ≤
      ENNReal.ofReal ((ratio_δ ^ N * N_grid * C_step ^ M_ch) ^ 2 * C₀) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hτ_sub : 0 < τ - 1 := sub_pos.mpr hτ
  set ratio_δ : ℝ := (τ - 1) / (8 * √(N : ℝ))
  have hratio_pos : 0 < ratio_δ := by dsimp only [ratio_δ]; positivity
  set δ : ℝ := ratio_δ * r
  have hδ : 0 < δ := mul_pos hratio_pos hr
  set C_step : ℝ := (4 : ℝ) ^ N * C₀
  have hC_step : 0 < C_step := by dsimp only [C_step]; positivity
  set M_ch : ℕ := Nat.ceil (8 * √(N : ℝ) / (τ - 1)) + 2
  set B_nat : ℕ := Nat.ceil (8 * (N : ℝ) / (τ - 1)) + 1
  set B_int : ℤ := (B_nat : ℤ)
  set N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ N
  change ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
    ∀ᵐ x ∂(volume.restrict (Metric.ball z δ)), 0 < v x at hv_pos_ball
  change ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
    (⨍⁻ x in Metric.ball z δ, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
      (⨍⁻ x in Metric.ball z δ, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) ≤
      ENNReal.ofReal C₀ at hJN_local
  let I_pos : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun z ↦
    ⨍⁻ x in Metric.ball z δ, ENNReal.ofReal (v x) ^ q₀ ∂volume
  let I_neg : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun z ↦
    ⨍⁻ x in Metric.ball z δ, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume
  have hm_sub : ∀ a b : EuclideanSpace ℝ (Fin N), dist a b < δ →
      Metric.ball ((2 : ℝ)⁻¹ • (a + b)) (δ / 2) ⊆ Metric.ball a δ := fun a b hab x hx ↦ by
    have hsub : (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) := by module
    have hdm : dist ((2 : ℝ)⁻¹ • (a + b)) a < δ / 2 := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm, dist_comm]
      linarith
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x ((2 : ℝ)⁻¹ • (a + b)) a]
  have havg_half : ∀ {m_pt z : EuclideanSpace ℝ (Fin N)}
      (F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞),
      Metric.ball m_pt (δ / 2) ⊆ Metric.ball z δ →
      ⨍⁻ x in Metric.ball m_pt (δ / 2), F x ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) * ⨍⁻ x in Metric.ball z δ, F x ∂volume :=
    fun {m_pt z} F hsub ↦ by
      have hvol : volume (Metric.ball z δ) =
          ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball m_pt (δ / 2)) := by
        rw [volume_ball_eq_ofReal_pow z hδ, volume_ball_eq_ofReal_pow m_pt (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [← mul_pow]; congr 1; ring
      rw [setLAverage_eq, setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        one_mul]
      exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
  -- Overlap Cauchy–Schwarz bound on `ball ((2 : ℝ)⁻¹ • (z₁ + z₂)) (δ / 2)`.
  have hoverlap_pair : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin N),
      dist z₁ y < r + δ → dist z₁ z₂ < δ →
      1 ≤ ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₁ * I_neg z₂) := fun z₁ z₂ hz₁ hz₁₂ ↦ by
    let m_pt : EuclideanSpace ℝ (Fin N) := (2 : ℝ)⁻¹ • (z₁ + z₂)
    have hm1 : Metric.ball m_pt (δ / 2) ⊆ Metric.ball z₁ δ := hm_sub z₁ z₂ hz₁₂
    have hm2 : Metric.ball m_pt (δ / 2) ⊆ Metric.ball z₂ δ := by
      simpa only [m_pt, add_comm z₁ z₂] using hm_sub z₂ z₁ (by rw [dist_comm]; exact hz₁₂)
    let B_m : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball m_pt (δ / 2)
    let f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (v x) ^ (q₀ / 2)
    let g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((v x)⁻¹) ^ (q₀ / 2)
    have hf_am : AEMeasurable f (volume.restrict B_m) :=
      ((ENNReal.continuous_ofReal.measurable.comp hv_m).pow_const _).aemeasurable.restrict
    have hg_am : AEMeasurable g (volume.restrict B_m) :=
      ((ENNReal.continuous_ofReal.measurable.comp hv_m.inv).pow_const _).aemeasurable.restrict
    have hBm0 : volume B_m ≠ 0 := (measure_ball_pos volume m_pt (by positivity)).ne'
    have hBmtop : volume B_m ≠ ⊤ := measure_ball_lt_top.ne
    have hfg_ae : (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume.restrict B_m] (f * g) := by
      filter_upwards [ae_mono (Measure.restrict_mono hm1 le_rfl)
        (hv_pos_ball z₁ hz₁)] with x hxv
      dsimp only [Pi.mul_apply, f, g]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hxv.le,
        mul_inv_cancel₀ hxv.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_m)
      Real.HolderConjugate.two_two hf_am hg_am
    rw [← lintegral_congr_ae hfg_ae, setLIntegral_one] at hcs
    have hf2 : (fun x ↦ f x ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (v x) ^ q₀ := by
      ext x; dsimp only [f]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    have hg2 : (fun x ↦ g x ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((v x)⁻¹) ^ q₀ := by
      ext x; dsimp only [g]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    rw [hf2, hg2] at hcs
    have hcs2 := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_two] at hcs2
    have havg_sq : 1 ≤
        (⨍⁻ x in B_m, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
        (⨍⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      have hV2 : (volume B_m)⁻¹ * (volume B_m)⁻¹ = (volume B_m ^ 2)⁻¹ := by
        rw [sq, ENNReal.mul_inv (Or.inl hBm0) (Or.inl hBmtop)]
      calc (1 : ℝ≥0∞) = (volume B_m ^ 2)⁻¹ * (volume B_m ^ 2) :=
            (ENNReal.inv_mul_cancel (pow_ne_zero 2 hBm0) (ENNReal.pow_ne_top hBmtop)).symm
        _ ≤ (volume B_m ^ 2)⁻¹ * ((∫⁻ x in B_m, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
              (∫⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume)) := mul_le_mul' le_rfl hcs2
        _ = ((volume B_m)⁻¹ * ∫⁻ x in B_m, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
              ((volume B_m)⁻¹ * ∫⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) := by
            rw [← hV2]; ring
    have hpos_m := havg_half (fun x ↦ ENNReal.ofReal (v x) ^ q₀) hm1
    have hneg_m := havg_half (fun x ↦ ENNReal.ofReal ((v x)⁻¹) ^ q₀) hm2
    calc (1 : ℝ≥0∞) ≤ (⨍⁻ x in B_m, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
            (⨍⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) := havg_sq
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ N) * I_pos z₁) *
            (ENNReal.ofReal ((2 : ℝ) ^ N) * I_neg z₂) := mul_le_mul' hpos_m hneg_m
      _ = (ENNReal.ofReal ((2 : ℝ) ^ N) * ENNReal.ofReal ((2 : ℝ) ^ N)) *
            (I_pos z₁ * I_neg z₂) := by ring
      _ = ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₁ * I_neg z₂) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  have hstep_pos : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin N),
      dist z₁ y < r + δ → dist z₂ y < r + δ → dist z₁ z₂ < δ →
      I_pos z₂ ≤ ENNReal.ofReal C_step * I_pos z₁ := fun z₁ z₂ hz₁ hz₂ hz₁₂ ↦
    calc I_pos z₂ = I_pos z₂ * 1 := (mul_one _).symm
      _ ≤ I_pos z₂ * (ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₁ * I_neg z₂)) :=
          mul_le_mul' le_rfl (hoverlap_pair z₁ z₂ hz₁ hz₁₂)
      _ = ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₂ * I_neg z₂) * I_pos z₁ := by ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ N) * ENNReal.ofReal C₀ * I_pos z₁ :=
          mul_le_mul' (mul_le_mul' le_rfl (hJN_local z₂ hz₂)) le_rfl
      _ = ENNReal.ofReal C_step * I_pos z₁ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hstep_neg : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin N),
      dist z₁ y < r + δ → dist z₂ y < r + δ → dist z₁ z₂ < δ →
      I_neg z₂ ≤ ENNReal.ofReal C_step * I_neg z₁ := fun z₁ z₂ hz₁ hz₂ hz₁₂ ↦
    calc I_neg z₂ = I_neg z₂ * 1 := (mul_one _).symm
      _ ≤ I_neg z₂ * (ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₂ * I_neg z₁)) :=
          mul_le_mul' le_rfl (hoverlap_pair z₂ z₁ hz₂ (by rw [dist_comm]; exact hz₁₂))
      _ = ENNReal.ofReal ((4 : ℝ) ^ N) * (I_pos z₂ * I_neg z₂) * I_neg z₁ := by ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ N) * ENNReal.ofReal C₀ * I_neg z₁ :=
          mul_le_mul' (mul_le_mul' le_rfl (hJN_local z₂ hz₂)) le_rfl
      _ = ENNReal.ofReal C_step * I_neg z₁ := by rw [← ENNReal.ofReal_mul (by positivity)]
  -- Straight-line chaining from `y` to any `z` with `dist z y < r + δ`.
  have hchain : ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
      I_pos z ≤ ENNReal.ofReal (C_step ^ M_ch) * I_pos y ∧
        I_neg z ≤ ENNReal.ofReal (C_step ^ M_ch) * I_neg y := fun z hz ↦ by
    let z_pt : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦
      y + ((j : ℝ) / (M_ch : ℝ)) • (z - y)
    have hM_pos : (0 : ℝ) < (M_ch : ℝ) := by dsimp only [M_ch]; positivity
    have hceil_lt : (1 / (M_ch : ℝ)) * (r + δ) < δ := by
      have hceil : 8 * √(N : ℝ) / (τ - 1) ≤ (Nat.ceil (8 * √(N : ℝ) / (τ - 1)) : ℝ) :=
        Nat.le_ceil _
      have hM_cast : (M_ch : ℝ) = (Nat.ceil (8 * √(N : ℝ) / (τ - 1)) : ℝ) + 2 := by
        dsimp only [M_ch]; push_cast; ring
      have hinv : 1 / ratio_δ = 8 * √(N : ℝ) / (τ - 1) := by
        dsimp only [ratio_δ]; field_simp [hτ_sub.ne', hsN_pos.ne']
      have hM_gt : 1 + ratio_δ < (M_ch : ℝ) * ratio_δ := by
        have hdiv_lt : 1 / ratio_δ + 1 < (M_ch : ℝ) := by linarith
        calc 1 + ratio_δ = (1 / ratio_δ + 1) * ratio_δ := by field_simp [hratio_pos.ne']
          _ < (M_ch : ℝ) * ratio_δ := mul_lt_mul_of_pos_right hdiv_lt hratio_pos
      calc (1 / (M_ch : ℝ)) * (r + δ) = ((1 + ratio_δ) * r) / (M_ch : ℝ) := by
            dsimp only [δ]; ring
        _ < (((M_ch : ℝ) * ratio_δ) * r) / (M_ch : ℝ) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hM_gt hr) hM_pos
        _ = δ := by dsimp only [δ]; field_simp [hM_pos.ne']
    have hz_dist : ∀ j : ℕ, j ≤ M_ch → dist (z_pt j) y < r + δ := fun j hj ↦ by
      have h1 : dist (z_pt j) y = ((j : ℝ) / (M_ch : ℝ)) * dist z y := by
        rw [dist_eq_norm, show z_pt j - y = ((j : ℝ) / (M_ch : ℝ)) • (z - y) by simp [z_pt],
          norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
      have hfrac : (j : ℝ) / (M_ch : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hj)
      rw [h1]
      exact (mul_le_of_le_one_left dist_nonneg hfrac).trans_lt hz
    have hind : ∀ j : ℕ, j ≤ M_ch →
        I_pos (z_pt j) ≤ ENNReal.ofReal (C_step ^ j) * I_pos y ∧
          I_neg (z_pt j) ≤ ENNReal.ofReal (C_step ^ j) * I_neg y := by
      intro j
      induction j with
      | zero =>
        intro _
        have hz0 : z_pt 0 = y := by simp [z_pt]
        simp only [hz0, pow_zero, ENNReal.ofReal_one, one_mul]
        exact ⟨le_rfl, le_rfl⟩
      | succ j ih =>
        intro hj
        have hj_le : j ≤ M_ch := Nat.le_of_succ_le hj
        have hstep_dist : dist (z_pt j) (z_pt (j + 1)) < δ := by
          have h1 : z_pt (j + 1) - z_pt j = ((1 : ℝ) / (M_ch : ℝ)) • (z - y) := by
            dsimp only [z_pt]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
          rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity),
            ← dist_eq_norm]
          exact (mul_lt_mul_of_pos_left hz (by positivity)).trans hceil_lt
        obtain ⟨ihp, ihn⟩ := ih hj_le
        refine ⟨?_, ?_⟩
        · calc I_pos (z_pt (j + 1)) ≤ ENNReal.ofReal C_step * I_pos (z_pt j) :=
                hstep_pos (z_pt j) (z_pt (j + 1)) (hz_dist j hj_le) (hz_dist (j + 1) hj)
                  hstep_dist
            _ ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (C_step ^ j) * I_pos y) :=
                mul_le_mul' le_rfl ihp
            _ = ENNReal.ofReal (C_step ^ (j + 1)) * I_pos y := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
        · calc I_neg (z_pt (j + 1)) ≤ ENNReal.ofReal C_step * I_neg (z_pt j) :=
                hstep_neg (z_pt j) (z_pt (j + 1)) (hz_dist j hj_le) (hz_dist (j + 1) hj)
                  hstep_dist
            _ ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (C_step ^ j) * I_neg y) :=
                mul_le_mul' le_rfl ihn
            _ = ENNReal.ofReal (C_step ^ (j + 1)) * I_neg y := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
    have hzM : z_pt M_ch = z := by
      dsimp only [z_pt]; rw [div_self hM_pos.ne', one_smul, add_sub_cancel]
    simpa only [hzM] using hind M_ch le_rfl
  -- Finite integer-grid cover of `ball y r`.
  set h : ℝ := δ / √(N : ℝ)
  have hh_pos : 0 < h := div_pos hδ hsN_pos
  let I_grid : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-B_int) B_int
  let gridPt : (Fin N → ℤ) → EuclideanSpace ℝ (Fin N) := fun g ↦
    y + WithLp.toLp 2 (fun i : Fin N ↦ (g i : ℝ) * h)
  let S_grid : Finset (Fin N → ℤ) := I_grid.filter fun g ↦ dist (gridPt g) y < r + δ
  have hcover : Metric.ball y r ⊆ ⋃ g ∈ S_grid, Metric.ball (gridPt g) δ := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    let g : Fin N → ℤ := fun i ↦ ⌊((x - y) i) / h⌋
    have hg_dist : dist x (gridPt g) < δ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum_lt : ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < δ ^ 2 := by
        have hterm : ∀ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < h ^ 2 := fun i ↦ by
          have hcoord : (x - gridPt g) i = (x - y) i - (g i : ℝ) * h := by
            dsimp only [gridPt]; rw [PiLp.sub_apply, PiLp.add_apply, PiLp.sub_apply]
            change x i - (y i + (g i : ℝ) * h) = x i - y i - (g i : ℝ) * h; ring
          rw [hcoord, Real.norm_eq_abs]
          have hlo : 0 ≤ (x - y) i - (g i : ℝ) * h := by
            have := (le_div_iff₀ hh_pos).mp (Int.floor_le (((x - y) i) / h)); linarith
          have hhi : (x - y) i - (g i : ℝ) * h < h := by
            have := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (((x - y) i) / h)); linarith
          rw [abs_of_nonneg hlo]; nlinarith
        calc ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2
            < ∑ _ : Fin N, h ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
          _ = (N : ℝ) * h ^ 2 := by simp
          _ = δ ^ 2 := by
              dsimp only [h]; rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
      calc √(∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2) < √(δ ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
        _ = δ := Real.sqrt_sq hδ.le
    have hg_center : dist (gridPt g) y < r + δ := by
      calc dist (gridPt g) y ≤ dist (gridPt g) x + dist x y := dist_triangle _ _ _
        _ = dist x (gridPt g) + dist x y := by rw [dist_comm]
        _ < δ + r := add_lt_add hg_dist hx
        _ = r + δ := add_comm _ _
    have hg_mem_I : g ∈ I_grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hci : |(x - y) i| ≤ r := by
        have h1 : |(x - y) i| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        rw [← dist_eq_norm] at h1; exact h1.trans hx.le
      have hh_eq : h = (τ - 1) * r / (8 * (N : ℝ)) := by
        dsimp only [h, δ, ratio_δ]
        rw [div_mul_eq_mul_div, div_div, mul_assoc (8 : ℝ), Real.mul_self_sqrt hN_pos.le]
      have hdiv_le : |(x - y) i / h| ≤ 8 * (N : ℝ) / (τ - 1) := by
        rw [abs_div, abs_of_pos hh_pos]
        calc |(x - y) i| / h ≤ r / h := div_le_div_of_nonneg_right hci hh_pos.le
          _ = 8 * (N : ℝ) / (τ - 1) := by
              rw [hh_eq]; field_simp [hr.ne', hτ_sub.ne', hN_pos.ne']
      have hceil_N : 8 * (N : ℝ) / (τ - 1) ≤ (Nat.ceil (8 * (N : ℝ) / (τ - 1)) : ℝ) :=
        Nat.le_ceil _
      have hB_cast : (B_int : ℝ) = (Nat.ceil (8 * (N : ℝ) / (τ - 1)) : ℝ) + 1 := by
        dsimp only [B_int, B_nat]; push_cast; ring
      exact ⟨Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [(abs_le.mp hdiv_le).1]),
        Int.floor_le_iff.mpr (by linarith [(abs_le.mp hdiv_le).2])⟩
    exact mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_mem_I, hg_center⟩, hg_dist⟩
  have hcard_le : (S_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h1 : S_grid.card ≤ I_grid.card := Finset.card_filter_le _ _
    have h2 : I_grid.card = (2 * B_nat + 1) ^ N := by
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-B_int) B_int).card = 2 * B_nat + 1 := by
        rw [Int.card_Icc]
        have hsub : B_int + 1 - -B_int = ((2 * B_nat + 1 : ℕ) : ℤ) := by
          dsimp only [B_int]; push_cast; ring
        rw [hsub, Int.toNat_natCast]
      simp [hIcc]
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (S_grid.card : ℝ) ≤ (I_grid.card : ℝ) := by exact_mod_cast h1
      _ = N_grid := by rw [h2]; dsimp only [N_grid]; push_cast; rfl
  have hvol_small : ∀ g : Fin N → ℤ,
      volume (Metric.ball (gridPt g) δ) =
        ENNReal.ofReal (ratio_δ ^ N) * volume (Metric.ball y r) := fun g ↦ by
    rw [volume_ball_eq_ofReal_pow (gridPt g) hδ, volume_ball_eq_ofReal_pow y hr,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp only [δ]; rw [mul_pow]
  have havg_cover : ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (A_val : ℝ≥0∞),
      (∀ g ∈ S_grid, ⨍⁻ x in Metric.ball (gridPt g) δ, F x ∂volume ≤ A_val) →
      ⨍⁻ x in Metric.ball y r, F x ∂volume ≤
        ENNReal.ofReal (ratio_δ ^ N * N_grid) * A_val := fun F A_val hF ↦ by
    have hball_int : ∀ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) δ, F x ∂volume ≤
        (ENNReal.ofReal (ratio_δ ^ N) * A_val) * volume (Metric.ball y r) := fun g hg ↦ by
      have h1 := hF g hg
      rw [setLAverage_eq, ENNReal.div_le_iff
        (measure_ball_pos volume (gridPt g) hδ).ne' measure_ball_lt_top.ne] at h1
      calc ∫⁻ x in Metric.ball (gridPt g) δ, F x ∂volume
          ≤ A_val * volume (Metric.ball (gridPt g) δ) := h1
        _ = (ENNReal.ofReal (ratio_δ ^ N) * A_val) * volume (Metric.ball y r) := by
            rw [hvol_small g]; ring
    have hsum_le : ∫⁻ x in Metric.ball y r, F x ∂volume ≤
        (ENNReal.ofReal (ratio_δ ^ N * N_grid) * A_val) * volume (Metric.ball y r) := by
      calc ∫⁻ x in Metric.ball y r, F x ∂volume
          ≤ ∫⁻ x in ⋃ g ∈ S_grid, Metric.ball (gridPt g) δ, F x ∂volume :=
            lintegral_mono_set hcover
        _ ≤ ∑ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) δ, F x ∂volume := by
            refine Finset.induction_on S_grid (by simp) fun g s hgs ih ↦ ?_
            rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        _ ≤ ∑ _ ∈ S_grid, (ENNReal.ofReal (ratio_δ ^ N) * A_val) * volume (Metric.ball y r) :=
            Finset.sum_le_sum hball_int
        _ = (S_grid.card : ℝ≥0∞) *
              ((ENNReal.ofReal (ratio_δ ^ N) * A_val) * volume (Metric.ball y r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal N_grid *
              ((ENNReal.ofReal (ratio_δ ^ N) * A_val) * volume (Metric.ball y r)) :=
            mul_le_mul' hcard_le le_rfl
        _ = (ENNReal.ofReal (ratio_δ ^ N * N_grid) * A_val) * volume (Metric.ball y r) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              mul_comm N_grid]
    rw [setLAverage_eq, ENNReal.div_le_iff
      (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne]
    exact hsum_le
  have havg_pos : ⨍⁻ x in Metric.ball y r, ENNReal.ofReal (v x) ^ q₀ ∂volume ≤
      ENNReal.ofReal (ratio_δ ^ N * N_grid * C_step ^ M_ch) * I_pos y := by
    have h1 := havg_cover _ _ fun g hg ↦ (hchain (gridPt g) (Finset.mem_filter.mp hg).2).1
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
  have havg_neg : ⨍⁻ x in Metric.ball y r, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume ≤
      ENNReal.ofReal (ratio_δ ^ N * N_grid * C_step ^ M_ch) * I_neg y := by
    have h1 := havg_cover _ _ fun g hg ↦ (hchain (gridPt g) (Finset.mem_filter.mp hg).2).2
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
  have hy0 : dist y y < r + δ := by rw [dist_self]; positivity
  set C_fac : ℝ := ratio_δ ^ N * N_grid * C_step ^ M_ch
  calc (⨍⁻ x in Metric.ball y r, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
        (⨍⁻ x in Metric.ball y r, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume)
      ≤ (ENNReal.ofReal C_fac * I_pos y) * (ENNReal.ofReal C_fac * I_neg y) :=
        mul_le_mul' havg_pos havg_neg
    _ = ENNReal.ofReal (C_fac ^ 2) * (I_pos y * I_neg y) := by
        rw [show ENNReal.ofReal C_fac * I_pos y * (ENNReal.ofReal C_fac * I_neg y) =
            (ENNReal.ofReal C_fac * ENNReal.ofReal C_fac) * (I_pos y * I_neg y) by ring,
          ← ENNReal.ofReal_mul (by positivity), ← sq]
    _ ≤ ENNReal.ofReal (C_fac ^ 2) * ENNReal.ofReal C₀ := mul_le_mul' le_rfl (hJN_local y hy0)
    _ = ENNReal.ofReal (C_fac ^ 2 * C₀) := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- Logarithmic BMO + John–Nirenberg crossover for `v = T_k(u) - a + ε` on `B(y, r)` whenever
`B(y, τ * r) ⊆ Ω` (`1 < τ`) and `β < p - 1`. Returns a fixed integer `m` (so
`q₀ = (p - 1 - β) / κ ^ m`) and a crossover constant `C_JN > 0`. -/
theorem exists_log_crossover_const [NeZero N] {p β τ : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hβ : β < p - 1) (hτ : 1 < τ) :
    ∃ m : ℕ, ∃ C_JN : ℝ, 0 < C_JN ∧
      let q₀ := (p - 1 - β) / sobolevGain N p ^ m
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {r a k ε : ℝ},
            0 < r → 0 ≤ a → a < k → 0 < ε →
            Metric.ball y (τ * r) ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball y (τ * r))), (a : EReal) ≤ u x) →
            (⨍⁻ x in Metric.ball y r,
                ENNReal.ofReal (symmTruncEReal k (u x) - a + ε) ^ q₀ ∂volume) *
              (⨍⁻ x in Metric.ball y r,
                ENNReal.ofReal ((symmTruncEReal k (u x) - a + ε)⁻¹) ^ q₀ ∂volume) ≤
              ENNReal.ofReal C_JN := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < sobolevGain N p := zero_lt_one.trans hκ1
  have hβ_rem : 0 < p - 1 - β := sub_pos.mpr hβ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hτ_sub : 0 < τ - 1 := sub_pos.mpr hτ
  have hτ_add : 0 < 1 + τ := by linarith
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  obtain ⟨A_JN, hA_JN, C_JN_nn, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := Fin N)
  set θ : ℝ := 2 * τ / (1 + τ)
  have hθ1 : 1 < θ := by dsimp only [θ]; rw [one_lt_div hτ_add]; linarith
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hθ_sub : 0 < θ - 1 := sub_pos.mpr hθ1
  set c_eff : ℝ := c_η / (θ - 1)
  have hc_eff : 0 < c_eff := div_pos hc_η hθ_sub
  set n : ℕ := Nat.ceil p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : p ≤ (n : ℝ) := Nat.le_ceil p; linarith
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / (p - 1) ^ p
  have hC_cac_pos : 0 < C_cac := by
    dsimp only [C_cac]
    have : 0 < p - 1 := sub_pos.mpr hp1
    positivity
  set C_grad : ℝ := (C_cac * c_eff ^ p * θ ^ N) ^ (1 / p)
  have hC_grad_pos : 0 < C_grad := by dsimp only [C_grad]; positivity
  set M_real : ℝ := (2 : ℝ) ^ (N + 1) * C_grad
  have hM_pos : 0 < M_real := by dsimp only [M_real]; positivity
  set M_nn : ℝ≥0 := M_real.toNNReal
  have hM_coe : (M_nn : ℝ) = M_real := Real.coe_toNNReal M_real hM_pos.le
  obtain ⟨m, hm⟩ :=
    exists_nat_gt (((p - 1 - β) * M_real / A_JN) / (sobolevGain N p - 1))
  set q₀ : ℝ := (p - 1 - β) / sobolevGain N p ^ m
  have hq₀_pos : 0 < q₀ := div_pos hβ_rem (pow_pos hκ0 m)
  have hq₀_M : |q₀| * (M_nn : ℝ) ≤ A_JN := by
    rw [abs_of_pos hq₀_pos, hM_coe]
    have hbern : 1 + (m : ℝ) * (sobolevGain N p - 1) ≤ sobolevGain N p ^ m := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ sobolevGain N p - 1 by linarith) m
      simpa using h1
    have hκm_gt : (p - 1 - β) * M_real / A_JN < sobolevGain N p ^ m := by
      have h1 : (p - 1 - β) * M_real / A_JN < (m : ℝ) * (sobolevGain N p - 1) :=
        (div_lt_iff₀ (sub_pos.mpr hκ1)).mp hm
      linarith
    have h2 : (p - 1 - β) * M_real ≤ A_JN * sobolevGain N p ^ m := by
      have := (div_lt_iff₀ hA_JN).mp hκm_gt
      linarith
    dsimp only [q₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hκ0 m)]
    exact h2
  set C₀ : ℝ := (C_JN_nn : ℝ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  set ratio_δ : ℝ := (τ - 1) / (8 * √(N : ℝ))
  have hratio_pos : 0 < ratio_δ := by dsimp only [ratio_δ]; positivity
  set C_step : ℝ := (4 : ℝ) ^ N * C₀
  set M_ch : ℕ := Nat.ceil (8 * √(N : ℝ) / (τ - 1)) + 2
  set B_nat : ℕ := Nat.ceil (8 * (N : ℝ) / (τ - 1)) + 1
  set N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ N
  set C_JN : ℝ := (ratio_δ ^ N * N_grid * C_step ^ M_ch) ^ 2 * C₀
  have hC_JN_pos : 0 < C_JN := by dsimp only [C_JN, C_step, N_grid]; positivity
  refine ⟨m, C_JN, hC_JN_pos, ?_⟩
  dsimp only
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol y r a k ε hr ha hak hε hBΩ ha_le
  have hk0 : 0 < k := ha.trans_lt hak
  set R_mid : ℝ := ((1 + τ) / 2) * r
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; positivity
  have hR_mid_lt : R_mid < τ * r := by dsimp only [R_mid]; nlinarith
  have hθR : θ * R_mid = τ * r := by
    dsimp only [θ, R_mid]; field_simp [hτ_add.ne']
  have hBR_sub : Metric.ball y R_mid ⊆ Metric.ball y (τ * r) :=
    Metric.ball_subset_ball hR_mid_lt.le
  set s_loc : ℝ := ((τ - 1) / 4) * r
  have hs_loc_pos : 0 < s_loc := by dsimp only [s_loc]; positivity
  set δ : ℝ := ratio_δ * r
  have hδ_pos : 0 < δ := mul_pos hratio_pos hr
  have hsN1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := N))
  have hδ_le : δ ≤ ((τ - 1) / 8) * r := by
    dsimp only [δ, ratio_δ]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hτ_sub.le (by positivity) (by linarith)) hr.le
  have hδ_lt_s : δ < s_loc := by dsimp only [s_loc]; nlinarith
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set gw := gradTrunc k
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - a + ε
  have hv_m : Measurable v :=
    (((continuous_symmTruncEReal hk0.le).measurable.comp hsol.u_meas).sub measurable_const).add
      measurable_const
  -- Construct `W : W1p volume (ball y R_mid) (ofReal p)` representing `log v` on `ball y R_mid`.
  obtain ⟨η_big, hηb_sm, hηb_c, _, hηb_one, hηb_B, _⟩ := hcut y hR_mid_pos.le hR_mid_lt
  have hηb_cd : ContDiff ℝ 1 η_big := hηb_sm.of_le (by simp)
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η_big x * logTest a ε (w x)
  set gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (η_big x * deriv (logTest a ε) (w x)) • gw x +
      logTest a ε (w x) • gradient η_big x
  have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ := by
    simpa only [gφ, smul_smul] using
      (hsol.gradTrunc_wdg k hk0).mul_comp_contDiff_of_tsupport hp1.le hΩ.measurableSet
        hηb_cd hηb_c (hηb_B.trans hBΩ) (contDiff_logTest hε) (by positivity)
        (abs_deriv_logTest_le hε)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y R_mid, Metric.isOpen_ball⟩
  obtain ⟨W, hWv, hWg⟩ := hφ_wdg.exists_w1p hp1.le U (hBR_sub.trans hBΩ)
  have hv_ae_τ := ae_bounds_trunc_sub_add (ε := ε) ha hak ha_le
  have hv_ae_R := ae_mono (Measure.restrict_mono hBR_sub le_rfl) hv_ae_τ
  have hW_log : ∀ᵐ x ∂(volume.restrict (Metric.ball y R_mid)),
      TauCeti.W1p.value W x = Real.log (v x) ∧
        TauCeti.W1p.gradient W x = (v x)⁻¹ • gw x := by
    filter_upwards [hWv, hWg, hv_ae_R, ae_restrict_mem measurableSet_ball] with x hxv hxg hvb hxR
    have hη1 : η_big x = 1 := hηb_one x (Metric.ball_subset_closedBall hxR)
    have hgη0 : gradient η_big x = 0 := by
      have hev : η_big =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hxR)
          fun z hz ↦ hηb_one z (Metric.ball_subset_closedBall hz)
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
    refine ⟨?_, ?_⟩
    · rw [hxv]; dsimp only [φ, v]; rw [hη1, one_mul, logTest_eq_of_ge hvb.1]
    · rw [hxg]; dsimp only [gφ, v]
      rw [indicator_of_mem (hBΩ (hBR_sub hxR)), hη1, one_mul, hgη0, smul_zero, add_zero,
        deriv_logTest_eq_of_ge hε hvb.1]
  -- Mean oscillation bound on every subball `ball z s ⊆ ball y R_mid`.
  have hBMO : ∀ z s, Metric.ball z s ⊆ Metric.ball y R_mid →
      ⨍⁻ x in Metric.ball z s,
        ‖TauCeti.W1p.value W x - ⨍ t in Metric.ball z s, TauCeti.W1p.value W t ∂volume‖ₑ ∂volume ≤
        M_nn := fun z s hsub ↦ by
    rcases le_or_gt s 0 with hs | hs
    · simp [Metric.ball_eq_empty.mpr hs]
    have h2s_sub : Metric.ball z (θ * s) ⊆ Metric.ball y (τ * r) := by
      have hdist : s + dist z y ≤ R_mid := (TauCeti.ball_subset_ball_iff hs).mp hsub
      have hdy : dist z y ≤ θ * dist z y := le_mul_of_one_le_left dist_nonneg hθ1.le
      have hmul : θ * (s + dist z y) ≤ θ * R_mid := mul_le_mul_of_nonneg_left hdist hθ0.le
      exact Metric.ball_subset_ball' (by linarith)
    have h2s_Ω : Metric.ball z (θ * s) ⊆ Ω := h2s_sub.trans hBΩ
    have ha_2s : ∀ᵐ x ∂(volume.restrict (Metric.ball z (θ * s))), (a : EReal) ≤ u x :=
      ae_mono (Measure.restrict_mono h2s_sub le_rfl) ha_le
    obtain ⟨η_z, hηz_sm, hηz_c, hηz_01, hηz_one, hηz_B, hηz_grad⟩ :=
      hcut z hs.le (lt_mul_of_one_lt_left hs hθ1)
    have hηz_cd : ContDiff ℝ 1 η_z := hηz_sm.of_le (by simp)
    have hcac := negPow_caccioppoli hp1 hΩ hsol ha hak hε (sub_pos.mpr hp1) h2s_Ω ha_2s
      hηz_cd hηz_c hηz_01 hηz_B
    have hsub_s : Metric.ball z s ⊆ Metric.ball z (θ * s) :=
      Metric.ball_subset_ball (le_mul_of_one_le_left hs.le hθ1.le)
    have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) (Metric.ball z (θ * s)) volume := by
      have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg k hk0)).2.2.1
      have hi : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume := by
        change Integrable _ (volume.restrict Ω)
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      exact hi.mono_set h2s_Ω
    have hv_ae_2s : ∀ᵐ x ∂(volume.restrict (Metric.ball z (θ * s))),
        a ≤ symmTruncEReal k (u x) ∧ symmTruncEReal k (u x) ≤ k ∧
          ε ≤ symmTruncEReal k (u x) - a + ε ∧
          symmTruncEReal k (u x) - a + ε ≤ k - a + ε :=
      ae_mono (Measure.restrict_mono h2s_sub le_rfl) hv_ae_τ
    have hLHS_int : IntegrableOn (fun x ↦ η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p)
        (Metric.ball z (θ * s)) volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p)
          (volume.restrict (Metric.ball z (θ * s))) :=
        (((hηz_cd.continuous.pow n).measurable.mul (hv_m.pow_const _)).aestronglyMeasurable
          |>.restrict)
          |>.mul hgw_int.aestronglyMeasurable
      refine (hgw_int.const_mul (ε ^ (-(p - 1) - 1))).mono' hmeas ?_
      filter_upwards [hv_ae_2s] with x hxb
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hηz_01 x).1 n)
        (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) p))]
      calc η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p
          ≤ 1 * ε ^ (-(p - 1) - 1) * ‖gw x‖ ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hηz_01 x).1 (hηz_01 x).2)
              (Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith))
              (Real.rpow_nonneg hv_pos.le _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
        _ = ε ^ (-(p - 1) - 1) * ‖gw x‖ ^ p := by ring
    have hgηz_cont : Continuous (gradient η_z) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hηz_cd.continuous_fderiv one_ne_zero)
    have hgrad_ηz : ∀ x, ‖gradient η_z x‖ ≤ c_eff / s := fun x ↦ by
      have h1 := hηz_grad x
      have hdiff : θ * s - s = (θ - 1) * s := by ring
      rw [hdiff] at h1
      rwa [show c_η / ((θ - 1) * s) = c_eff / s by dsimp only [c_eff]; rw [div_mul_eq_div_div]]
        at h1
    have hRHS_le : ∫ x in Metric.ball z (θ * s),
        v x ^ (p - 1 - (p - 1)) * ‖gradient η_z x‖ ^ p ∂volume ≤
        (c_eff / s) ^ p * (volume (Metric.ball z (θ * s))).toReal := by
      have hzero : p - 1 - (p - 1) = 0 := sub_self _
      simp_rw [hzero, Real.rpow_zero, one_mul]
      have hint_g : IntegrableOn (fun x ↦ ‖gradient η_z x‖ ^ p)
          (Metric.ball z (θ * s)) volume :=
        (integrableOn_const (C := (c_eff / s) ^ p) measure_ball_lt_top.ne).mono'
          (hgηz_cont.norm.measurable.pow_const p).aestronglyMeasurable.restrict
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hgrad_ηz x) hp0.le)
      calc ∫ x in Metric.ball z (θ * s), ‖gradient η_z x‖ ^ p ∂volume
          ≤ ∫ _ in Metric.ball z (θ * s), (c_eff / s) ^ p ∂volume :=
            integral_mono hint_g (integrableOn_const measure_ball_lt_top.ne) fun x ↦
              Real.rpow_le_rpow (norm_nonneg _) (hgrad_ηz x) hp0.le
        _ = (volume (Metric.ball z (θ * s))).toReal * (c_eff / s) ^ p := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = (c_eff / s) ^ p * (volume (Metric.ball z (θ * s))).toReal := mul_comm _ _
    have hgrad_lp : eLpNorm (TauCeti.W1p.gradient W) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball z s)) ≤
        ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹ := by
      have hcongr : eLpNorm (TauCeti.W1p.gradient W) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball z s)) =
          (∫⁻ x in Metric.ball z s, ‖(v x)⁻¹ • gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        have hW_asm : AEStronglyMeasurable (TauCeti.W1p.gradient W)
            (volume.restrict (Metric.ball z s)) :=
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient W)).mono_measure
            (Measure.restrict_mono hsub le_rfl)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hW_asm, ENNReal.toReal_ofReal hp0.le]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hW_log] with x hx
        rw [hx.2]
      rw [hcongr]
      have hlint_le : ∫⁻ x in Metric.ball z s, ‖(v x)⁻¹ • gw x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s) := by
        have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball z s)),
            ‖(v x)⁻¹ • gw x‖ₑ ^ p ≤
              ENNReal.ofReal (η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p) := by
          filter_upwards [ae_mono (Measure.restrict_mono hsub_s le_rfl) hv_ae_2s,
            ae_restrict_mem measurableSet_ball] with x hxb hxs
          have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
          have hη1 : η_z x ^ n = 1 := by
            rw [hηz_one x (Metric.ball_subset_closedBall hxs), one_pow]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, hη1, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
            Real.mul_rpow (inv_nonneg.mpr hv_pos.le) (norm_nonneg _),
            Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]
          have heq_e : -(p - 1) - 1 = -p := by ring
          rw [heq_e]
        have hvol_2s : (volume (Metric.ball z (θ * s))).toReal =
            θ ^ N * (volume (Metric.ball z s)).toReal := by
          rw [volume_ball_eq_ofReal_pow z (by positivity), volume_ball_eq_ofReal_pow z hs,
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            mul_pow, mul_assoc]
        have hC_eq : C_cac * (c_eff / s) ^ p * θ ^ N = (C_grad / s) ^ p := by
          rw [Real.div_rpow hc_eff.le hs.le, Real.div_rpow hC_grad_pos.le hs.le]
          dsimp only [C_grad]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
          ring
        have hreal_bound : ∫ x in Metric.ball z (θ * s),
            η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p ∂volume ≤
            (C_grad / s) ^ p * (volume (Metric.ball z s)).toReal := by
          calc ∫ x in Metric.ball z (θ * s), η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p
              ≤ C_cac * ∫ x in Metric.ball z (θ * s),
                  v x ^ (p - 1 - (p - 1)) * ‖gradient η_z x‖ ^ p := hcac
            _ ≤ C_cac * ((c_eff / s) ^ p * (volume (Metric.ball z (θ * s))).toReal) :=
                mul_le_mul_of_nonneg_left hRHS_le hC_cac_pos.le
            _ = (C_cac * (c_eff / s) ^ p * θ ^ N) * (volume (Metric.ball z s)).toReal := by
                rw [hvol_2s]; ring
            _ = (C_grad / s) ^ p * (volume (Metric.ball z s)).toReal := by rw [hC_eq]
        have hnn_2s : ∀ᵐ x ∂(volume.restrict (Metric.ball z (θ * s))),
            0 ≤ η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p :=
          hv_ae_2s.mono fun x hxb ↦ mul_nonneg (mul_nonneg (pow_nonneg (hηz_01 x).1 n)
            (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)) (Real.rpow_nonneg (norm_nonneg _) p)
        calc ∫⁻ x in Metric.ball z s, ‖(v x)⁻¹ • gw x‖ₑ ^ p ∂volume
            ≤ ∫⁻ x in Metric.ball z s, ENNReal.ofReal
                (η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p) ∂volume := lintegral_mono_ae hpt
          _ ≤ ∫⁻ x in Metric.ball z (θ * s), ENNReal.ofReal
                (η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p) ∂volume := lintegral_mono_set hsub_s
          _ = ENNReal.ofReal (∫ x in Metric.ball z (θ * s),
                η_z x ^ n * v x ^ (-(p - 1) - 1) * ‖gw x‖ ^ p) :=
              (ofReal_integral_eq_lintegral_ofReal hLHS_int hnn_2s).symm
          _ ≤ ENNReal.ofReal ((C_grad / s) ^ p * (volume (Metric.ball z s)).toReal) :=
              ENNReal.ofReal_le_ofReal hreal_bound
          _ = ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      calc (∫⁻ x in Metric.ball z s, ‖(v x)⁻¹ • gw x‖ₑ ^ p ∂volume) ^ (1 / p)
          ≤ (ENNReal.ofReal ((C_grad / s) ^ p) * volume (Metric.ball z s)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ENNReal.ofReal ((C_grad / s) ^ p) ^ (1 / p) * volume (Metric.ball z s) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹ := by
            rw [one_div, ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (C_grad / s) ^ p by positivity)
              (inv_nonneg.mpr hp0.le), ← Real.rpow_mul (div_nonneg hC_grad_pos.le hs.le),
              mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    have hPW := TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow
      (mu := volume) (Omega := U) (p := ENNReal.ofReal p) hsub W
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp0.le] at hPW
    have hB0 : volume (Metric.ball z s) ≠ 0 := (measure_ball_pos volume z hs).ne'
    have hBtop : volume (Metric.ball z s) ≠ ⊤ := measure_ball_lt_top.ne
    calc ⨍⁻ x in Metric.ball z s, ‖TauCeti.W1p.value W x -
            ⨍ t in Metric.ball z s, TauCeti.W1p.value W t ∂volume‖ₑ ∂volume
        ≤ ENNReal.ofReal (2 ^ (N + 1) * s) * volume (Metric.ball z s) ^ (-p⁻¹) *
            eLpNorm (TauCeti.W1p.gradient W) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball z s)) := hPW
      _ ≤ ENNReal.ofReal (2 ^ (N + 1) * s) * volume (Metric.ball z s) ^ (-p⁻¹) *
            (ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p⁻¹) :=
          mul_le_mul' le_rfl hgrad_lp
      _ = (ENNReal.ofReal (2 ^ (N + 1) * s) * ENNReal.ofReal (C_grad / s)) *
            (volume (Metric.ball z s) ^ (-p⁻¹) * volume (Metric.ball z s) ^ p⁻¹) := by ring
      _ = ENNReal.ofReal M_real * 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.rpow_add _ _ hB0 hBtop,
            neg_add_cancel, ENNReal.rpow_zero]
          congr 2; dsimp only [M_real]; field_simp [hs.ne']
      _ = M_nn := by rw [mul_one, ← hM_coe, ENNReal.ofReal_coe_nnreal]
  -- Apply John–Nirenberg crossover on `ball z s_loc` for every `z` with `dist z y < r + δ`.
  have hW_int : IntegrableOn (TauCeti.W1p.value W) (Metric.ball y R_mid) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball y R_mid)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (Lp.memLp (TauCeti.W1p.value W)).integrable Fact.out
  have hsub_R_of_dist : ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
      Metric.ball z s_loc ⊆ Metric.ball y R_mid := fun z hz x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    have hsum_le : s_loc + (r + δ) ≤ R_mid := by dsimp only [s_loc, R_mid]; nlinarith
    linarith [dist_triangle x z y]
  have hv_pos_ball : ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
      ∀ᵐ x ∂(volume.restrict (Metric.ball z δ)), 0 < v x := fun z hz ↦ by
    have hsub_R : Metric.ball z δ ⊆ Metric.ball y R_mid :=
      (Metric.ball_subset_ball hδ_lt_s.le).trans (hsub_R_of_dist z hz)
    filter_upwards [ae_mono (Measure.restrict_mono hsub_R le_rfl) hv_ae_R] with x hxb
    exact hε.trans_le hxb.2.2.1
  have hJN_local : ∀ z : EuclideanSpace ℝ (Fin N), dist z y < r + δ →
      (⨍⁻ x in Metric.ball z δ, ENNReal.ofReal (v x) ^ q₀ ∂volume) *
        (⨍⁻ x in Metric.ball z δ, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) ≤
        ENNReal.ofReal C₀ := fun z hz ↦ by
    have hsub_loc : Metric.ball z s_loc ⊆ Metric.ball y R_mid := hsub_R_of_dist z hz
    have hW_int_z : IntegrableOn (TauCeti.W1p.value W) (Metric.ball z s_loc) volume :=
      hW_int.mono_set hsub_loc
    have hBMO_z : ∀ w s, Metric.ball w s ⊆ Metric.ball z s_loc →
        ⨍⁻ x in Metric.ball w s,
          ‖TauCeti.W1p.value W x - ⨍ t in Metric.ball w s, TauCeti.W1p.value W t ∂volume‖ₑ
            ∂volume ≤ M_nn := fun w s hw ↦ hBMO w s (hw.trans hsub_loc)
    have hJ := hJN (μ := volume) hW_int_z hBMO_z hq₀_M
    have hrad_eq : s_loc / (2 * √(Fintype.card (Fin N) : ℝ)) = δ := by
      rw [Fintype.card_fin]
      dsimp only [s_loc, δ, ratio_δ]
      field_simp [hsN_pos.ne']; ring
    rw [hrad_eq] at hJ
    have hδ_sub_R : Metric.ball z δ ⊆ Metric.ball y R_mid :=
      (Metric.ball_subset_ball hδ_lt_s.le).trans hsub_loc
    have hpos_z : ∀ᵐ x ∂(volume.restrict (Metric.ball z δ)),
        0 < v x ∧ TauCeti.W1p.value W x = Real.log (v x) := by
      filter_upwards [ae_mono (Measure.restrict_mono hδ_sub_R le_rfl) hv_ae_R,
        ae_mono (Measure.restrict_mono hδ_sub_R le_rfl) hW_log] with x hxb hwl
      exact ⟨hε.trans_le hxb.2.2.1, hwl.1⟩
    have hexp_pos : ∫⁻ x in Metric.ball z δ, ENNReal.ofReal (v x) ^ q₀ ∂volume =
        ∫⁻ x in Metric.ball z δ,
          ENNReal.ofReal (Real.exp (q₀ * TauCeti.W1p.value W x)) ∂volume := by
      refine lintegral_congr_ae (hpos_z.mono fun x ⟨hvpos, hlog⟩ ↦ ?_)
      dsimp only
      rw [hlog, ENNReal.ofReal_rpow_of_pos hvpos, Real.rpow_def_of_pos hvpos, mul_comm]
    have hexp_neg : ∫⁻ x in Metric.ball z δ, ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume =
        ∫⁻ x in Metric.ball z δ,
          ENNReal.ofReal (Real.exp (-(q₀ * TauCeti.W1p.value W x))) ∂volume := by
      refine lintegral_congr_ae (hpos_z.mono fun x ⟨hvpos, hlog⟩ ↦ ?_)
      dsimp only
      rw [hlog, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hvpos),
        Real.inv_rpow hvpos.le, ← Real.rpow_neg hvpos.le, Real.rpow_def_of_pos hvpos]
      congr 2; ring
    have hBz0 : volume (Metric.ball z δ) ≠ 0 := (measure_ball_pos volume z hδ_pos).ne'
    have hBztop : volume (Metric.ball z δ) ≠ ⊤ := measure_ball_lt_top.ne
    set P := ∫⁻ x in Metric.ball z δ,
      ENNReal.ofReal (Real.exp (q₀ * TauCeti.W1p.value W x)) ∂volume
    set Q := ∫⁻ x in Metric.ball z δ,
      ENNReal.ofReal (Real.exp (-(q₀ * TauCeti.W1p.value W x))) ∂volume
    have hV2 : (volume (Metric.ball z δ))⁻¹ * (volume (Metric.ball z δ))⁻¹ =
        (volume (Metric.ball z δ) ^ 2)⁻¹ := by
      rw [sq, ENNReal.mul_inv (Or.inl hBz0) (Or.inl hBztop)]
    rw [setLAverage_eq, setLAverage_eq, hexp_pos, hexp_neg, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul]
    calc ((volume (Metric.ball z δ))⁻¹ * P) * ((volume (Metric.ball z δ))⁻¹ * Q)
        = (volume (Metric.ball z δ) ^ 2)⁻¹ * (P * Q) := by rw [← hV2]; ring
      _ ≤ (volume (Metric.ball z δ) ^ 2)⁻¹ * ((C_JN_nn : ℝ≥0∞) * volume (Metric.ball z δ) ^ 2) :=
          mul_le_mul' le_rfl hJ
      _ = (C_JN_nn : ℝ≥0∞) := by
          rw [mul_comm, mul_assoc,
            ENNReal.mul_inv_cancel (pow_ne_zero 2 hBz0) (ENNReal.pow_ne_top hBztop), mul_one]
      _ ≤ ENNReal.ofReal C₀ := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C₀]; linarith)
  exact log_crossover_cover hr hτ hv_m hq₀_pos hC₀_pos hv_pos_ball hJN_local

end LogCrossover

/-! ### 4. Negative Moser `L^{q₀} → L^∞` Iteration -/

section NegativeMoser

variable {N : ℕ}

/-- Negative Moser `L^{q₀} → L^∞` estimate for `(T_k(u) - a + ε)⁻¹` on concentric balls
`B(y, r) ⊂ B(y, 2 * r) ⊆ Ω`. -/
theorem exists_negMoser_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ C_neg : ℝ, 0 < C_neg ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {r a k ε : ℝ},
            0 < r → 0 ≤ a → a < k → 0 < ε →
            Metric.ball y (2 * r) ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * r))), (a : EReal) ≤ u x) →
            ∀ᵐ x ∂(volume.restrict (Metric.ball y r)),
              ENNReal.ofReal ((symmTruncEReal k (u x) - a + ε)⁻¹) ≤
                ENNReal.ofReal C_neg *
                  (⨍⁻ z in Metric.ball y (2 * r),
                    ENNReal.ofReal ((symmTruncEReal k (u z) - a + ε)⁻¹) ^ q₀ ∂volume) ^
                    (1 / q₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := sobolev_ball_mul_comp (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / p ^ p
  have hC_cac_nn : 0 ≤ C_cac := by dsimp only [C_cac]; have := sub_pos.mpr hp1; positivity
  set A₀ : ℝ := max 1 (2 ^ ((N : ℝ) / (κ * p)) * C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * c_η)
  have hA₀1 : 1 ≤ A₀ := le_max_left _ _
  set C_M : ℝ := (A₀ * 4) ^ (p * κ / (q₀ * (κ - 1))) * 2 ^ (p * κ / (q₀ * (κ - 1) ^ 2))
  refine ⟨C_M, by dsimp only [C_M]; have := sub_pos.mpr hκ1; positivity, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol y r a k ε hr ha hak hε hB2Ω ha_big
  have hk0 : 0 < k := ha.trans_lt hak
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - a + ε
  set F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((v x)⁻¹)
  have hv_m : Measurable v :=
    (((continuous_symmTruncEReal hk0.le).measurable.comp hsol.u_meas).sub measurable_const).add
      measurable_const
  have hF_m : AEMeasurable F (volume.restrict (Metric.ball y (2 * r))) :=
    (ENNReal.continuous_ofReal.measurable.comp hv_m.inv).aemeasurable.restrict
  have hv_ae_big := ae_bounds_trunc_sub_add (ε := ε) ha hak ha_big
  have hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, (2 * r) / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * r → q₀ ≤ γ →
      (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A₀ * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
          (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / γ) := by
    intro ρ₁ ρ₂ γ hlo h12 hhi hγ
    have hρ₁ : 0 < ρ₁ := by linarith
    have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
    have hγ0 : 0 < γ := hq₀.trans_le hγ
    have hB₂4 : Metric.ball y ρ₂ ⊆ Metric.ball y (2 * r) := Metric.ball_subset_ball hhi
    have hB₂Ω : Metric.ball y ρ₂ ⊆ Ω := hB₂4.trans hB2Ω
    have ha_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), (a : EReal) ≤ u x :=
      ae_mono (Measure.restrict_mono hB₂4 le_rfl) ha_big
    have hv_ae_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        a ≤ symmTruncEReal k (u x) ∧ symmTruncEReal k (u x) ≤ k ∧
          ε ≤ symmTruncEReal k (u x) - a + ε ∧
          symmTruncEReal k (u x) - a + ε ≤ k - a + ε :=
      ae_mono (Measure.restrict_mono hB₂4 le_rfl) hv_ae_big
    set q : ℝ := γ / p
    have hq0 : 0 < q := div_pos hγ0 hp0
    set β : ℝ := γ + p - 1
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    have hq_div_β : q / β ≤ 1 / p := by
      dsimp only [q, β]
      rw [div_div, div_le_div_iff₀ (by positivity) hp0]
      nlinarith
    obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcut y hρ₁.le h12
    have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
    set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
    have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
    have hn_ne : n ≠ 0 := by omega
    have hηn_supp : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hηc hn_ne
    have hηn_B : tsupport ηn ⊆ Metric.ball y ρ₂ := (tsupport_pow_le hn_ne).trans hηB
    have hcac := negPow_caccioppoli hp1 hΩ hsol ha hak hε hβ0 hB₂Ω ha_2 hη_cd hηc hη01 hηB
    have hsob_q := hsob hΩ.measurableSet hρ₂ (hsol.gradTrunc_wdg k hk0) hηn_cd hηn_supp hηn_B
      (hηn_B.trans hB₂Ω) (contDiff_negPowTest (a := a) (ε := ε) (β := q) hε)
      (by positivity) (abs_deriv_negPowTest_le hε hq0)
    have hκγ_eq : κ * γ = (κ * p) * q := by dsimp only [q]; field_simp [hp0.ne']
    have h1_le : (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
          (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
            (1 / (κ * p)) := by
      have havg_eq : ⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume =
          ⨍⁻ x in Metric.ball y ρ₁, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume := by
        rw [setLAverage_eq, setLAverage_eq]; congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h12.le) le_rfl)
          hv_ae_2, ae_restrict_mem measurableSet_ball] with x hxb hx1
        have hη1 : ηn x = 1 := by
          simp only [ηn, hη_one x (Metric.ball_subset_closedBall hx1), one_pow]
        have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
        rw [hη1, one_mul, negPowTest_eq_of_ge hxb.1,
          Real.eNorm_eq_ofReal (Real.rpow_nonneg hv_pos.le _)]
        have hinv_eq : (v x) ^ (-q) = ((v x)⁻¹) ^ q := by
          rw [Real.inv_rpow hv_pos.le, Real.rpow_neg hv_pos.le]
        rw [hinv_eq, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv_pos), ← ENNReal.rpow_mul,
          hκγ_eq, mul_comm (κ * p) q]
      rw [havg_eq]
      have hmono := setLAverage_ball_mono_radius (x₀ := y) hρ₁ h12.le
        (fun x ↦ ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p))
      calc (⨍⁻ x in Metric.ball y ρ₁, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p))
          ≤ (ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) *
              ⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p)) := ENNReal.rpow_le_rpow hmono (by positivity)
        _ = ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p)) *
              (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
                (1 / (κ * p)) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
              (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * negPowTest a ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
                (1 / (κ * p)) := by
            refine mul_le_mul' ?_ le_rfl
            have hpow_l : ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p)) =
                ENNReal.ofReal (((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p))) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
            rw [hpow_l, ← Real.rpow_natCast (ρ₂ / ρ₁) N, ← Real.rpow_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (ρ₂ / ρ₁) ^ ((N : ℝ) * (1 / (κ * p)))
                ≤ 2 ^ ((N : ℝ) * (1 / (κ * p))) :=
                  Real.rpow_le_rpow (by positivity)
                    (by rw [div_le_iff₀ hρ₁]; linarith) (by positivity)
              _ = 2 ^ ((N : ℝ) / (κ * p)) := by rw [mul_one_div]
    -- Bound gradient integral via `negPow_caccioppoli`.
    have hgrad_le : ∫⁻ x in Metric.ball y ρ₂,
        ‖Ω.indicator (fun x ↦ (ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x +
          negPowTest a ε q (w x) • gradient ηn x) x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
          ∫⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
      have hpt_g : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
          ‖Ω.indicator (fun z ↦ (ηn z * deriv (negPowTest a ε q) (w z)) • gradTrunc k z +
            negPowTest a ε q (w z) • gradient ηn z) x‖ₑ ^ p ≤
          ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
            (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p))) := by
        filter_upwards [hv_ae_2, ae_restrict_mem measurableSet_ball] with x hxb hx2
        have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
        rw [indicator_of_mem (hB₂Ω hx2), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri := norm_add_le
          ((ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x)
          (negPowTest a ε q (w x) • gradient ηn x)
        have h1 : ‖(ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x‖ ^ p ≤
            q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by
          have hd : |deriv (negPowTest a ε q) (w x)| = q * v x ^ (-q - 1) := by
            rw [deriv_negPowTest_eq_of_ge hε hxb.1, abs_neg,
              abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _))]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hη01 x).1 n), hd,
            Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _))) (norm_nonneg _),
            Real.mul_rpow (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _)),
            Real.mul_rpow hq0.le (Real.rpow_nonneg hv_pos.le _), ← Real.rpow_mul hv_pos.le]
          have hexp : (-q - 1) * p = -β - 1 := by dsimp only [q, β]; field_simp [hp0.ne']; ring
          have hηnp : (ηn x) ^ p ≤ η x ^ n := by
            dsimp only [ηn]
            rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 n) with h0 | hpos
            · rw [← h0, Real.zero_rpow hp0.ne']
            · calc (η x ^ n) ^ p ≤ (η x ^ n) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos
                    (pow_le_one₀ (hη01 x).1 (hη01 x).2) hp1.le
                _ = η x ^ n := Real.rpow_one _
          rw [hexp]
          have hfac_nn : 0 ≤ q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le p) (Real.rpow_nonneg hv_pos.le _))
              (Real.rpow_nonneg (norm_nonneg _) p)
          calc (ηn x) ^ p * (q ^ p * v x ^ (-β - 1)) * ‖gradTrunc k x‖ ^ p
              = (ηn x) ^ p * (q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by ring
            _ ≤ η x ^ n * (q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) :=
                mul_le_mul_of_nonneg_right hηnp hfac_nn
            _ = q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by ring
        have h2 : ‖negPowTest a ε q (w x) • gradient ηn x‖ ^ p ≤
            (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p) := by
          rw [negPowTest_eq_of_ge hxb.1, gradient_pow_apply hη_cd n x, smul_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
              (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))]
          have hle1 : η x ^ (n - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
          have hnorm_le : v x ^ (-q) * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖ ≤
              (n : ℝ) * v x ^ (-q) * ‖gradient η x‖ := by
            have : 0 ≤ v x ^ (-q) * (n : ℝ) * ‖gradient η x‖ :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (Nat.cast_nonneg n))
                (norm_nonneg _)
            nlinarith
          calc (v x ^ (-q) * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖) ^ p
              ≤ ((n : ℝ) * v x ^ (-q) * ‖gradient η x‖) ^ p :=
                Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
                  (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))
                  (norm_nonneg _)) hnorm_le hp0.le
            _ = (n : ℝ) ^ p * (v x ^ (-q)) ^ p * ‖gradient η x‖ ^ p := by
                rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hv_pos.le _))
                    (norm_nonneg _),
                  Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hv_pos.le _)]
            _ = (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p) := by
                rw [← Real.rpow_mul hv_pos.le]
                have hqp : (-q) * p = -γ := by dsimp only [q]; field_simp [hp0.ne']
                rw [hqp]; ring
        calc ‖(ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x +
                negPowTest a ε q (w x) • gradient ηn x‖ ^ p
            ≤ (‖(ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x‖ +
                ‖negPowTest a ε q (w x) • gradient ηn x‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
          _ ≤ 2 ^ p * (‖(ηn x * deriv (negPowTest a ε q) (w x)) • gradTrunc k x‖ ^ p +
                ‖negPowTest a ε q (w x) • gradient ηn x‖ ^ p) :=
              rpow_add_le_two_rpow hp0.le (norm_nonneg _) (norm_nonneg _)
          _ ≤ 2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
                (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p)) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg zero_le_two p)
      have hβ_exp : p - 1 - β = -γ := by dsimp only [β]; ring
      rw [hβ_exp] at hcac
      have hgw_int : IntegrableOn (fun x ↦ ‖gradTrunc k x‖ ^ p) (Metric.ball y ρ₂) volume := by
        have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg k hk0)).2.2.1
        have hi : IntegrableOn (fun x ↦ ‖gradTrunc k x‖ ^ p) Ω volume := by
          change Integrable _ (volume.restrict Ω)
          simpa [ENNReal.toReal_ofReal hp0.le] using
            hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        exact hi.mono_set hB₂Ω
      have hI1_int : IntegrableOn (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p)
          (Metric.ball y ρ₂) volume := by
        have hmeas : AEStronglyMeasurable
            (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p)
            (volume.restrict (Metric.ball y ρ₂)) :=
          (((hη_cd.continuous.pow n).measurable.mul (hv_m.pow_const _)).aestronglyMeasurable
            |>.restrict)
            |>.mul hgw_int.aestronglyMeasurable
        refine (hgw_int.const_mul (ε ^ (-β - 1))).mono' hmeas ?_
        filter_upwards [hv_ae_2] with x hxb
        have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
          (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) p))]
        calc η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p
            ≤ 1 * ε ^ (-β - 1) * ‖gradTrunc k x‖ ^ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
                (Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith))
                (Real.rpow_nonneg hv_pos.le _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
          _ = ε ^ (-β - 1) * ‖gradTrunc k x‖ ^ p := by ring
      have hgη_cont : Continuous (gradient η) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
      have hI2_int : IntegrableOn (fun x ↦ v x ^ (-γ) * ‖gradient η x‖ ^ p)
          (Metric.ball y ρ₂) volume := by
        have hmeas : AEStronglyMeasurable (fun x ↦ v x ^ (-γ) * ‖gradient η x‖ ^ p)
            (volume.restrict (Metric.ball y ρ₂)) :=
          ((hv_m.pow_const (-γ)).mul (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable
            |>.restrict
        refine (integrableOn_const (C := ε ^ (-γ) * (c_η / (ρ₂ - ρ₁)) ^ p)
          measure_ball_lt_top.ne).mono' hmeas ?_
        filter_upwards [hv_ae_2] with x hxb
        have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
          (Real.rpow_nonneg (norm_nonneg _) p))]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith))
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
          (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hε.le _)
      have hV_int : IntegrableOn (fun x ↦ v x ^ (-γ)) (Metric.ball y ρ₂) volume := by
        refine (integrableOn_const (C := ε ^ (-γ)) measure_ball_lt_top.ne).mono'
          (hv_m.pow_const (-γ)).aestronglyMeasurable.restrict ?_
        filter_upwards [hv_ae_2] with x hxb
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
        exact Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith)
      have hI2_le : ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume ≤
          (c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono_ae hI2_int (hV_int.const_mul _) ?_
        filter_upwards [hv_ae_2] with x hxb
        rw [mul_comm ((c_η / (ρ₂ - ρ₁)) ^ p)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
          (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
      have hq_cac : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) ≤ C_cac := by
        have hqp_le : (q / β) ^ p ≤ (1 / p) ^ p := Real.rpow_le_rpow (by positivity) hq_div_β hp0.le
        rw [Real.div_rpow hq0.le hβ0.le, Real.div_rpow zero_le_one hp0.le, Real.one_rpow] at hqp_le
        dsimp only [C_cac]
        have hrew : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) =
            2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (q ^ p / β ^ p) := by ring
        rw [hrew, div_eq_mul_inv (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p)]
        rw [one_div] at hqp_le
        exact mul_le_mul_of_nonneg_left hqp_le (by have := sub_pos.mpr hp1; positivity)
      have hsum_real : ∫ x in Metric.ball y ρ₂,
          2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
            (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p)) ∂volume ≤
          2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
            ∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume := by
        rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
          integral_const_mul, integral_const_mul]
        have hI2_nn : 0 ≤ ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume :=
          integral_nonneg_of_ae (hv_ae_2.mono fun x hxb ↦
            mul_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
              (Real.rpow_nonneg (norm_nonneg _) p))
        have h1 : q ^ p * ∫ x in Metric.ball y ρ₂,
            η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume ≤
            C_cac * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume := by
          calc q ^ p * ∫ x in Metric.ball y ρ₂,
                η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume
              ≤ q ^ p * ((2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) *
                  ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume) :=
                mul_le_mul_of_nonneg_left hcac (by positivity)
            _ = (q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p)) *
                  ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume := by ring
            _ ≤ C_cac * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume :=
                mul_le_mul_of_nonneg_right hq_cac hI2_nn
        calc 2 ^ p * (q ^ p * ∫ x in Metric.ball y ρ₂,
                η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume +
              (n : ℝ) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume)
            ≤ 2 ^ p * (C_cac * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume +
              (n : ℝ) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
          _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) *
              ∫ x in Metric.ball y ρ₂, v x ^ (-γ) * ‖gradient η x‖ ^ p ∂volume := by ring
          _ ≤ 2 ^ p * (C_cac + (n : ℝ) ^ p) *
              ((c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume) :=
              mul_le_mul_of_nonneg_left hI2_le (by positivity)
          _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
              ∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume := by ring
      have hsum_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
          0 ≤ 2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
            (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p)) :=
        hv_ae_2.mono fun x hxb ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two p)
            (add_nonneg
              (mul_nonneg (Real.rpow_nonneg hq0.le p)
                (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
                  (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _))
                  (Real.rpow_nonneg (norm_nonneg _) p)))
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
                (mul_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
                  (Real.rpow_nonneg (norm_nonneg _) p))))
      calc ∫⁻ x in Metric.ball y ρ₂,
              ‖Ω.indicator (fun z ↦ (ηn z * deriv (negPowTest a ε q) (w z)) • gradTrunc k z +
                negPowTest a ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume
          ≤ ∫⁻ x in Metric.ball y ρ₂,
              ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
                (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p))) ∂volume :=
            lintegral_mono_ae hpt_g
        _ = ENNReal.ofReal (∫ x in Metric.ball y ρ₂,
              2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
                (n : ℝ) ^ p * (v x ^ (-γ) * ‖gradient η x‖ ^ p)) ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal
              (((hI1_int.const_mul _).add (hI2_int.const_mul _)).const_mul _) hsum_nn).symm
        _ ≤ ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
              ∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume) := ENNReal.ofReal_le_ofReal hsum_real
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ENNReal.ofReal (∫ x in Metric.ball y ρ₂, v x ^ (-γ) ∂volume) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ∫⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
            congr 1
            rw [ofReal_integral_eq_lintegral_ofReal hV_int
              (hv_ae_2.mono fun x hxb ↦ Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
            refine lintegral_congr_ae (hv_ae_2.mono fun x hxb ↦ ?_)
            have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
            dsimp only [F]
            rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv_pos),
              Real.inv_rpow hv_pos.le, Real.rpow_neg hv_pos.le]
    have havg_grad : (⨍⁻ x in Metric.ball y ρ₂,
        ‖Ω.indicator (fun z ↦ (ηn z * deriv (negPowTest a ε q) (w z)) • gradTrunc k z +
          negPowTest a ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      have h1 : ⨍⁻ x in Metric.ball y ρ₂,
          ‖Ω.indicator (fun z ↦ (ηn z * deriv (negPowTest a ε q) (w z)) • gradTrunc k z +
            negPowTest a ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          mul_left_comm]
        exact mul_le_mul' le_rfl hgrad_le
      calc _ ≤ (ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) ^ (1 / p) *
              (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg
              (show 0 ≤ 2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p by positivity)
              (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul (div_nonneg hc_η.le (sub_pos.mpr h12).le),
              mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
    have hcomb : (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (A₀ * (ρ₂ / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      calc (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p))
          ≤ ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
              (ENNReal.ofReal (C_S * ρ₂) *
                (ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
                  (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p))) :=
            h1_le.trans (mul_le_mul' le_rfl (hsob_q.trans (mul_le_mul' le_rfl havg_grad)))
        _ = ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p)) * C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) *
              c_η * (ρ₂ / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (A₀ * (ρ₂ / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (le_max_right 1 _) (div_nonneg hρ₂.le (sub_pos.mpr h12).le))) le_rfl
    have hpow := ENNReal.rpow_le_rpow hcomb (show 0 ≤ p / γ by positivity)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ A₀ * (ρ₂ / (ρ₂ - ρ₁)) by positivity)
        (by positivity)] at hpow
    have he1 : 1 / (κ * p) * (p / γ) = 1 / (κ * γ) := by field_simp [hp0.ne', hκ0.ne', hγ0.ne']
    have he2 : 1 / p * (p / γ) = 1 / γ := by field_simp [hp0.ne', hγ0.ne']
    rwa [he1, he2] at hpow
  have hmoser := moser_iteration hκ1 hp0 hq₀ hA₀1 (by positivity : 0 < 2 * r) hF_m hstep
  have hr_eq : 2 * r / 2 = r := by ring
  rwa [hr_eq] at hmoser

end NegativeMoser

end PaperLib.Analysis.NonlinearPotentialPDE
