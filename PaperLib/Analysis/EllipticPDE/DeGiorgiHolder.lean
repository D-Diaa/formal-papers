module

public import PaperLib.Analysis.EllipticPDE.DeGiorgiClass
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.DeGiorgi

/-!
# Oscillation Decay and Interior Hölder Continuity for De Giorgi Classes

This module completes the interior De Giorgi regularity theory in the subcritical regime
$1 < p < \dim E$ for functions in the level-unrestricted De Giorgi classes
`MeasureTheory.MemDeGiorgiFreePlus` and `MeasureTheory.MemDeGiorgiFree` on an open subset
$\Omega$ of a finite-dimensional real inner product space $E$ equipped with an additive Haar
measure $\mu$.

Building on the density-to-supremum lemma
(`MeasureTheory.exists_density_threshold_of_memDeGiorgiFreePlus`) and De Giorgi's isoperimetric
inequality (`TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_ball_subset`), we prove three
main results:

1. **Level-set measure decay** (`MeasureTheory.exists_levelSet_decay_of_memDeGiorgiFreePlus`,
   Giusti Lemma 7.3): if $v \in \mathrm{DG}_{\mathrm{free}}^+(\Omega; p, D_1, D_2, \varepsilon,
   R_0)$ satisfies $v \le M$ almost everywhere on $B_{2R}(x_0)$ and the sublevel set
   $\{v \le k_0\} \cap B_R(x_0)$ has measure at least half of $B_R(x_0)$, then for any target
   density $\theta_0 > 0$ there is a universal number of dyadic steps $s \ge 1$ such that the
   superlevel set $\{v > M - (M - k_0)/2^s\} \cap B_R(x_0)$ has relative measure at most
   $\theta_0$, provided the inhomogeneous gap condition holds.
2. **One-step oscillation decay** (`MeasureTheory.exists_oscillation_step_of_memDeGiorgiFree`):
   combining level-set decay with the density-to-supremum lemma on both $v$ and $-v$ yields
   universal constants $\delta \in (0, 1)$ and $C_\chi > 0$ such that the essential oscillation of
   $v \in \mathrm{DG}_{\mathrm{free}}$ on $B_{R/2}(x_0)$ contracts by $1 - \delta$ relative to
   $B_{2R}(x_0)$ up to the inhomogeneous error $C_\chi D_2^{1/p} R^{n \varepsilon / p}$.
3. **Interior Hölder continuity**
   (`MeasureTheory.exists_holderOnWith_preciseRepresentative_of_memDeGiorgiFree`, Giusti
   Theorem 7.6): iterating the one-step oscillation decay along $4$-adic scales shows that every
   bounded function in $\mathrm{DG}_{\mathrm{free}}$ has a locally Hölder continuous precise
   representative (which agrees almost everywhere on $\Omega$ with `TauCeti.W1p.value v` by
   `TauCeti.W1p.ae_eq_preciseRepresentative`), with a universal Hölder exponent
   $\beta_0 \in (0, 1)$ depending only on $(E, \mu, p, D_1, \varepsilon)$.

## Main declarations

* `MeasureTheory.exists_levelSet_decay_of_memDeGiorgiFreePlus`: Giusti Lemma 7.3 (level-set
  measure decay via De Giorgi's isoperimetric inequality and Hölder's inequality).
* `MeasureTheory.exists_oscillation_step_of_memDeGiorgiFree`: one-step oscillation reduction on
  concentric balls $B_{R/2}(x_0) \subset B_{2R}(x_0)$.
* `MeasureTheory.exists_holderOnWith_preciseRepresentative_of_memDeGiorgiFree`: Giusti
  Theorem 7.6 (interior Hölder continuity of the precise representative on compact subsets).

## References

* E. Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, 2003, Chapter 7
  (Proposition 7.1, Lemma 7.2, Lemma 7.3, and Theorem 7.6).
* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino Cl. Sci. Fis. Mat. Nat. (3) 3 (1957), 25--43.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

section HolderRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Auxiliary scaling and energy bounds -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem finrank_pos_of_one_lt_lt {p : ℝ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ)) :
    0 < Module.finrank ℝ E := by
  by_contra h
  rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at hpn
  linarith

private theorem measureReal_ball_eq_pow_mul (x₀ : E) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball x₀ r) =
      r ^ (Module.finrank ℝ E) * μ.real (Metric.ball (0 : E) 1) := by
  rw [measureReal_def, μ.addHaar_ball_of_pos x₀ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]

omit [BorelSpace E] in
private theorem measureReal_unitBall_pos :
    0 < μ.real (Metric.ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne

omit [BorelSpace E] in
private theorem measureReal_ball_pos (x₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (measure_ball_pos μ x₀ hr).ne' measure_ball_lt_top.ne

private theorem gradient_energy_le_of_memDeGiorgiFreePlus
    {Ω : Opens E} {p D1 D2 eps R0 : ℝ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD1 : 0 < D1) (hD2 : 0 ≤ D2) (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hv : MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v)
    {x₀ : E} {R k M : ℝ} (hR : 0 < R) (h2R0 : 2 * R < R0)
    (hsub : Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E))
    (hkM : k < M)
    (hleM : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)), TauCeti.W1p.value v x ≤ M)
    (hgap : D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k) :
    ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
      (D1 * (2 : ℝ) ^ (Module.finrank ℝ E) +
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
          (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ))) *
      (M - k) ^ p / R ^ p * μ.real (Metric.ball x₀ R) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_pos : 0 < Module.finrank ℝ E := finrank_pos_of_one_lt_lt hp1 hpn
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 hn_pos
  have h2R : 0 < 2 * R := by linarith
  have hMk : 0 < M - k := sub_pos.2 hkM
  have hω : 0 < μ.real (Metric.ball (0 : E) 1) := measureReal_unitBall_pos
  have hVR : μ.real (Metric.ball x₀ R) =
      R ^ (Module.finrank ℝ E) * μ.real (Metric.ball (0 : E) 1) :=
    measureReal_ball_eq_pow_mul x₀ hR
  have hV2R : μ.real (Metric.ball x₀ (2 * R)) =
      (2 * R) ^ (Module.finrank ℝ E) * μ.real (Metric.ball (0 : E) 1) :=
    measureReal_ball_eq_pow_mul x₀ h2R
  have hV2R_eq : μ.real (Metric.ball x₀ (2 * R)) =
      (2 : ℝ) ^ (Module.finrank ℝ E) * μ.real (Metric.ball x₀ R) := by
    rw [hV2R, hVR, mul_pow]; ring
  have hdg := (memDeGiorgiFreePlus_iff.mp hv) k x₀ R (2 * R) hR (by linarith) h2R0 hsub
  rw [show 2 * R - R = R by ring] at hdg
  set A2 : Set E := Metric.ball x₀ (2 * R) ∩ {y | k < TauCeti.W1p.value v y}
  have hA2_meas : MeasurableSet A2 := Metric.isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hA2_fin : μ A2 ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hA2_le : μ.real A2 ≤ μ.real (Metric.ball x₀ (2 * R)) :=
    measureReal_mono inter_subset_left measure_ball_lt_top.ne
  -- Bound the first (Caccioppoli) term via `v ≤ M` a.e. on `B_{2R}(x₀)`.
  have hterm1 : D1 / R ^ p * ∫ x in A2, (TauCeti.W1p.value v x - k) ^ p ∂μ ≤
      D1 * (2 : ℝ) ^ (Module.finrank ℝ E) * (M - k) ^ p / R ^ p *
        μ.real (Metric.ball x₀ R) := by
    have hint : IntegrableOn (fun x => (TauCeti.W1p.value v x - k) ^ p) A2 μ := by
      have : IsFiniteMeasure (μ.restrict (Metric.ball x₀ (2 * R))) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have hmem : MemLp (fun x => TauCeti.W1p.value v x - k) (ENNReal.ofReal p)
          (μ.restrict (Metric.ball x₀ (2 * R))) :=
        ((Lp.memLp (TauCeti.W1p.value v)).mono_measure
          (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl)).sub
          (memLp_const k)
      have h0 := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h0
      refine (h0.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem hA2_meas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.2.le)]
    have hbound : ∀ᵐ x ∂μ.restrict A2, (TauCeti.W1p.value v x - k) ^ p ≤ (M - k) ^ p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hleM,
        ae_restrict_mem hA2_meas] with x hxM hxA2
      exact Real.rpow_le_rpow (sub_nonneg.2 hxA2.2.le) (by linarith) hp0.le
    have hI : ∫ x in A2, (TauCeti.W1p.value v x - k) ^ p ∂μ ≤
        (M - k) ^ p * ((2 : ℝ) ^ (Module.finrank ℝ E) * μ.real (Metric.ball x₀ R)) := by
      calc ∫ x in A2, (TauCeti.W1p.value v x - k) ^ p ∂μ
          ≤ ∫ _ in A2, (M - k) ^ p ∂μ :=
            integral_mono_ae hint (integrableOn_const hA2_fin) hbound
        _ = (M - k) ^ p * μ.real A2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (M - k) ^ p * ((2 : ℝ) ^ (Module.finrank ℝ E) * μ.real (Metric.ball x₀ R)) := by
            rw [← hV2R_eq]; gcongr
    calc D1 / R ^ p * ∫ x in A2, (TauCeti.W1p.value v x - k) ^ p ∂μ
        ≤ D1 / R ^ p *
            ((M - k) ^ p * ((2 : ℝ) ^ (Module.finrank ℝ E) * μ.real (Metric.ball x₀ R))) := by
          gcongr
      _ = D1 * (2 : ℝ) ^ (Module.finrank ℝ E) * (M - k) ^ p / R ^ p *
            μ.real (Metric.ball x₀ R) := by ring
  -- Bound the inhomogeneous `D2` term via the gap hypothesis and Haar ball scaling.
  have hD2_pow : D2 * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps) ≤ (M - k) ^ p := by
    have hpow := Real.rpow_le_rpow (by positivity) hgap hp0.le
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD2,
      ← Real.rpow_mul h2R.le, one_div_mul_cancel hp0.ne', div_mul_cancel₀ _ hp0.ne',
      Real.rpow_one] at hpow
  have hexp_pos : 0 < 1 - p / (Module.finrank ℝ E : ℝ) + eps := by
    have : p / (Module.finrank ℝ E : ℝ) < 1 := (div_lt_one hn_real).2 hpn
    linarith
  have hV2R_rpow : (μ.real (Metric.ball x₀ (2 * R))) ^
      (1 - p / (Module.finrank ℝ E : ℝ) + eps) =
      (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps) *
        ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
          (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ))) /
        R ^ p * μ.real (Metric.ball x₀ R) := by
    have h2R_sub : (2 * R) ^ ((Module.finrank ℝ E : ℝ) - p) =
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) * R ^ (Module.finrank ℝ E) / R ^ p := by
      rw [Real.mul_rpow zero_le_two hR.le, Real.rpow_sub hR, Real.rpow_natCast]
      ring
    have h1 : ((2 * R) ^ (Module.finrank ℝ E)) ^
        (1 - p / (Module.finrank ℝ E : ℝ) + eps) =
        (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
          R ^ (Module.finrank ℝ E) / R ^ p := by
      rw [← Real.rpow_natCast (2 * R), ← Real.rpow_mul h2R.le,
        show (Module.finrank ℝ E : ℝ) * (1 - p / (Module.finrank ℝ E : ℝ) + eps) =
          (Module.finrank ℝ E : ℝ) * eps + ((Module.finrank ℝ E : ℝ) - p) by
          field_simp; ring,
        Real.rpow_add h2R, h2R_sub]
      ring
    have h2 : (μ.real (Metric.ball (0 : E) 1)) ^
        (1 - p / (Module.finrank ℝ E : ℝ) + eps) =
        (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ)) *
          μ.real (Metric.ball (0 : E) 1) := by
      rw [show (1 : ℝ) - p / (Module.finrank ℝ E : ℝ) + eps =
          (eps - p / (Module.finrank ℝ E : ℝ)) + 1 by ring,
        Real.rpow_add hω, Real.rpow_one]
    rw [hV2R, Real.mul_rpow (pow_nonneg h2R.le _) hω.le, h1, h2, hVR]
    ring
  have hterm2 : D2 * (μ.real A2) ^ (1 - p / (Module.finrank ℝ E : ℝ) + eps) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
        (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ)) *
        (M - k) ^ p / R ^ p * μ.real (Metric.ball x₀ R) := by
    calc D2 * (μ.real A2) ^ (1 - p / (Module.finrank ℝ E : ℝ) + eps)
        ≤ D2 * (μ.real (Metric.ball x₀ (2 * R))) ^
            (1 - p / (Module.finrank ℝ E : ℝ) + eps) := by
          gcongr
      _ = D2 * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps) *
            ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
              (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ))) /
            R ^ p * μ.real (Metric.ball x₀ R) := by
          rw [hV2R_rpow]; ring
      _ ≤ (M - k) ^ p *
            ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
              (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ))) /
            R ^ p * μ.real (Metric.ball x₀ R) := by
          gcongr
      _ = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
            (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ)) *
            (M - k) ^ p / R ^ p * μ.real (Metric.ball x₀ R) := by ring
  calc ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
          ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ
      ≤ D1 / R ^ p * ∫ x in A2, (TauCeti.W1p.value v x - k) ^ p ∂μ +
          D2 * (μ.real A2) ^ (1 - p / (Module.finrank ℝ E : ℝ) + eps) := hdg
    _ ≤ D1 * (2 : ℝ) ^ (Module.finrank ℝ E) * (M - k) ^ p / R ^ p *
          μ.real (Metric.ball x₀ R) +
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
          (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ)) *
          (M - k) ^ p / R ^ p * μ.real (Metric.ball x₀ R) := add_le_add hterm1 hterm2
    _ = _ := by ring

/-! ### Level-set measure decay (Giusti Lemma 7.3) -/

/-- **Level-set measure decay for `MemDeGiorgiFreePlus` (Giusti Lemma 7.3).**
In the subcritical regime $1 < p < \dim E$, given any target density $\theta_0 > 0$, there exists
a universal integer $s \ge 1$ depending only on $(E, \mu, p, D_1, \varepsilon, \theta_0)$ such
that whenever $v \in \mathrm{DG}_{\mathrm{free}}^+(\Omega; p, D_1, D_2, \varepsilon, R_0)$ is
bounded above by $M$ on $B_{2R}(x_0)$, satisfies $\mu(B_R(x_0) \cap \{v \le k_0\}) \ge
\tfrac{1}{2} \mu(B_R(x_0))$, and satisfies the gap condition
$2^s D_2^{1/p} (2R)^{n \varepsilon / p} \le M - k_0$, the superlevel set at
$k_s = M - (M - k_0)/2^s$ has relative measure at most $\theta_0$ in $B_R(x_0)$. -/
theorem exists_levelSet_decay_of_memDeGiorgiFreePlus
    {p D1 eps θ₀ : ℝ} (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD1 : 0 < D1) (heps : 0 < eps) (hθ₀ : 0 < θ₀)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ {Ω : Opens E} {D2 R0 : ℝ}, 0 ≤ D2 → 0 < R0 →
      ∀ {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
      MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v →
      ∀ {x₀ : E} {R k₀ M : ℝ}, 0 < R → 2 * R < R0 →
        Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E) →
        k₀ < M →
        (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)), TauCeti.W1p.value v x ≤ M) →
        (1 / 2) * μ.real (Metric.ball x₀ R) ≤
          μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀}) →
        (2 : ℝ) ^ s * D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k₀ →
        μ.real (Metric.ball x₀ R ∩ {y | M - (M - k₀) / (2 : ℝ) ^ s < TauCeti.W1p.value v y}) ≤
          θ₀ * μ.real (Metric.ball x₀ R) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp_sub
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]; field_simp; ring
  have hω : 0 < μ.real (Metric.ball (0 : E) 1) := measureReal_unitBall_pos
  set C_E : ℝ := D1 * (2 : ℝ) ^ (Module.finrank ℝ E) +
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - p) *
      (μ.real (Metric.ball (0 : E) 1)) ^ (eps - p / (Module.finrank ℝ E : ℝ))
  have hCE : 0 < C_E := by
    dsimp only [C_E]
    positivity
  set K₀ : ℝ := 4 * (2 : ℝ) ^ (Module.finrank ℝ E + 1) * C_E ^ (1 / p)
  have hK₀ : 0 < K₀ := by positivity
  set s : ℕ := max 1 (Nat.ceil ((K₀ / θ₀) ^ q))
  have hs1 : 1 ≤ s := le_max_left 1 _
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  refine ⟨s, hs1, fun {Ω D2 R0} hD2 hR0 {v} hv {x₀ R k₀ M} hR h2R0 hsub hkM hleM hhalf hgap => ?_⟩
  have hRΩ : Metric.ball x₀ R ⊆ (Ω : Set E) :=
    (Metric.ball_subset_ball (by linarith : R ≤ 2 * R)).trans
      (Metric.ball_subset_closedBall.trans hsub)
  have hVR_pos : 0 < μ.real (Metric.ball x₀ R) := measureReal_ball_pos x₀ hR
  have hVR_eq : μ.real (Metric.ball x₀ R) =
      R ^ (Module.finrank ℝ E) * μ.real (Metric.ball (0 : E) 1) :=
    measureReal_ball_eq_pow_mul x₀ hR
  have hMk0 : 0 < M - k₀ := sub_pos.2 hkM
  have hm_val : Measurable (TauCeti.W1p.value v : E → ℝ) :=
    (Lp.stronglyMeasurable (TauCeti.W1p.value v)).measurable
  let k : ℕ → ℝ := fun j => M - (M - k₀) / (2 : ℝ) ^ j
  set A_s : Set E := Metric.ball x₀ R ∩ {y | k s < TauCeti.W1p.value v y}
  let S : ℕ → Set E := fun j =>
    Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y ∧ TauCeti.W1p.value v y < k (j + 1)}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j =>
    Metric.isOpen_ball.measurableSet.inter
      ((measurableSet_lt measurable_const hm_val).inter (measurableSet_lt hm_val measurable_const))
  -- Step 1: For each `j < s`, relate `μ.real A_s` to the strip measure `μ.real (S j)`.
  have hstep_j : ∀ j ∈ Finset.range s,
      (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q ≤
        K₀ ^ q * (μ.real (S j) / μ.real (Metric.ball x₀ R)) := by
    intro j hj
    have hjs : j < s := Finset.mem_range.1 hj
    have hkj_diff : k (j + 1) - k j = (M - k j) / 2 := by
      dsimp only [k]; rw [pow_succ]; ring
    have hMkj : M - k j = (M - k₀) / (2 : ℝ) ^ j := by dsimp only [k]; ring
    have hMkj_pos : 0 < M - k j := by rw [hMkj]; positivity
    have hkj_lt : k j < k (j + 1) := by linarith
    have hk0_le : k₀ ≤ k j := by
      dsimp only [k]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      have : (M - k₀) / (2 : ℝ) ^ j ≤ M - k₀ := div_le_self hMk0.le h1
      linarith
    have hkj1_le : k (j + 1) ≤ k s := by
      dsimp only [k]
      have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hjs)
      have := div_le_div_of_nonneg_left hMk0.le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)) hpow
      linarith
    have hgap_j : D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k j := by
      have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ one_le_two hjs.le
      rw [hMkj, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
      calc D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) * (2 : ℝ) ^ j
          = (2 : ℝ) ^ j * D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) := by ring
        _ ≤ (2 : ℝ) ^ s * D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) := by
            gcongr
        _ ≤ M - k₀ := hgap
    -- De Giorgi isoperimetric inequality on `B_R(x₀)` between `k j` and `k (j + 1)`.
    have hiso := TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_ball_subset
      hR.le hRΩ v hkj_lt
    -- Rewrite the restricted measures and integral in terms of `A_s`, `B_R ∩ {v ≤ k₀}`, and `S j`.
    have hA_le : μ.real A_s ≤
        (μ.restrict (Metric.ball x₀ R)).real {y | k (j + 1) ≤ TauCeti.W1p.value v y} := by
      rw [measureReal_restrict_apply (measurableSet_le measurable_const hm_val), inter_comm]
      exact measureReal_mono (fun y hy => ⟨hy.1, hkj1_le.trans hy.2.le⟩)
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
    have hB_le : (1 / 2) * μ.real (Metric.ball x₀ R) ≤
        (μ.restrict (Metric.ball x₀ R)).real {y | TauCeti.W1p.value v y ≤ k j} := by
      rw [measureReal_restrict_apply (measurableSet_le hm_val measurable_const), inter_comm]
      exact hhalf.trans (measureReal_mono (fun y hy => ⟨hy.1, hy.2.trans hk0_le⟩)
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)))
    have hstrip_eq :
        ∫ x in {y | k j < TauCeti.W1p.value v y ∧ TauCeti.W1p.value v y < k (j + 1)},
            ‖TauCeti.W1p.gradient v x‖ ∂(μ.restrict (Metric.ball x₀ R)) =
          ∫ x in S j, ‖TauCeti.W1p.gradient v x‖ ∂μ := by
      have hS_set : MeasurableSet
          {y | k j < TauCeti.W1p.value v y ∧ TauCeti.W1p.value v y < k (j + 1)} :=
        (measurableSet_lt measurable_const hm_val).inter (measurableSet_lt hm_val measurable_const)
      rw [Measure.restrict_restrict hS_set, inter_comm]
    -- Apply Hölder's inequality on `S j` with conjugate exponents `p` and `q`.
    have hholder : ∫ x in S j, ‖TauCeti.W1p.gradient v x‖ ∂μ ≤
        (∫ x in Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ) ^ (1 / p) *
          (μ.real (S j)) ^ (1 / q) := by
      have : IsFiniteMeasure (μ.restrict (S j)) :=
        isFiniteMeasure_restrict.2
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
      have hmem_g : MemLp (fun x => ‖TauCeti.W1p.gradient v x‖) (ENNReal.ofReal p)
          (μ.restrict (S j)) :=
        ((Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
          (Measure.restrict_mono (inter_subset_left.trans hRΩ) le_rfl)).norm
      have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict (S j)) hpq
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ => zero_le_one)
        hmem_g (memLp_const (1 : ℝ))
      simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul,
        measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hhol
      have hgrad_int : IntegrableOn (fun x => ‖TauCeti.W1p.gradient v x‖ ^ p)
          (Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y}) μ := by
        have hmem : MemLp (TauCeti.W1p.gradient v) (ENNReal.ofReal p)
            (μ.restrict (Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y})) :=
          (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
            (Measure.restrict_mono (inter_subset_left.trans hRΩ) le_rfl)
        simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using
          hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      have hsub_S : S j ⊆ Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y} :=
        fun y hy => ⟨hy.1, hy.2.1⟩
      have hmono : ∫ x in S j, ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
          ∫ x in Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ :=
        setIntegral_mono_set hgrad_int
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsub_S.eventuallySubset
      exact hhol.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          hmono (by positivity : (0 : ℝ) ≤ 1 / p))
        (Real.rpow_nonneg measureReal_nonneg _))
    -- Insert the `MemDeGiorgiFreePlus` gradient energy bound.
    have henergy := gradient_energy_le_of_memDeGiorgiFreePlus hp1 hpn hD1 hD2 heps hv hR h2R0
      hsub (by linarith : k j < M) hleM hgap_j
    have henergy_rpow :
        (∫ x in Metric.ball x₀ R ∩ {y | k j < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ) ^ (1 / p) ≤
          C_E ^ (1 / p) * (M - k j) / R * (μ.real (Metric.ball x₀ R)) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) henergy
        (by positivity : (0 : ℝ) ≤ 1 / p)
      have h2 : (C_E * (M - k j) ^ p / R ^ p * μ.real (Metric.ball x₀ R)) ^ (1 / p) =
          C_E ^ (1 / p) * (M - k j) / R * (μ.real (Metric.ball x₀ R)) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hVR_pos.le,
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hCE.le (by positivity),
          ← Real.rpow_mul hMkj_pos.le, ← Real.rpow_mul hR.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
      exact h1.trans_eq h2
    -- Combine the isoperimetric inequality, Hölder, and the energy bound, canceling `(M - k j)`,
    -- `R`, and `μ.real (B_R(x₀))`.
    have hcoeff : μ.real (Metric.ball (0 : E) 1) * (2 * R) ^ (Module.finrank ℝ E + 1) =
        (2 : ℝ) ^ (Module.finrank ℝ E + 1) * R * μ.real (Metric.ball x₀ R) := by
      rw [hVR_eq, mul_pow, pow_succ R]; ring
    have hcomb : (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) * μ.real A_s ≤
        (2 : ℝ) ^ (Module.finrank ℝ E + 1) * C_E ^ (1 / p) *
          (M - k j) * μ.real (Metric.ball x₀ R) *
          (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q) := by
      calc (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) * μ.real A_s
          = (k (j + 1) - k j) * μ.real A_s * ((1 / 2) * μ.real (Metric.ball x₀ R)) := by
            rw [hkj_diff]; ring
        _ ≤ (k (j + 1) - k j) *
              (μ.restrict (Metric.ball x₀ R)).real {y | k (j + 1) ≤ TauCeti.W1p.value v y} *
              (μ.restrict (Metric.ball x₀ R)).real {y | TauCeti.W1p.value v y ≤ k j} := by
            gcongr
        _ ≤ μ.real (Metric.ball (0 : E) 1) * (2 * R) ^ (Module.finrank ℝ E + 1) *
              ∫ x in S j, ‖TauCeti.W1p.gradient v x‖ ∂μ := by
            rw [← hstrip_eq]; exact hiso
        _ ≤ (2 : ℝ) ^ (Module.finrank ℝ E + 1) * R * μ.real (Metric.ball x₀ R) *
              (C_E ^ (1 / p) * (M - k j) / R * (μ.real (Metric.ball x₀ R)) ^ (1 / p) *
                (μ.real (S j)) ^ (1 / q)) := by
            rw [hcoeff]
            gcongr
            exact hholder.trans (mul_le_mul_of_nonneg_right henergy_rpow
              (Real.rpow_nonneg measureReal_nonneg _))
        _ = (2 : ℝ) ^ (Module.finrank ℝ E + 1) * C_E ^ (1 / p) *
              (M - k j) * μ.real (Metric.ball x₀ R) *
              (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q) := by
            field_simp
    have hAs_le : μ.real A_s ≤
        K₀ * (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q) := by
      have hfac : 0 < (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) := by positivity
      have hcomb' : (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) * μ.real A_s ≤
          (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) *
            (K₀ * (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q)) := by
        calc (1 / 4) * (M - k j) * μ.real (Metric.ball x₀ R) * μ.real A_s
            ≤ (2 : ℝ) ^ (Module.finrank ℝ E + 1) * C_E ^ (1 / p) *
                (M - k j) * μ.real (Metric.ball x₀ R) *
                (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q) := hcomb
          _ = _ := by dsimp only [K₀]; ring
      exact le_of_mul_le_mul_left hcomb' hfac
    have hratio : μ.real A_s / μ.real (Metric.ball x₀ R) ≤
        K₀ * (μ.real (S j) / μ.real (Metric.ball x₀ R)) ^ (1 / q) := by
      have hVR_exp : (μ.real (Metric.ball x₀ R)) ^ (1 / p) / μ.real (Metric.ball x₀ R) =
          ((μ.real (Metric.ball x₀ R)) ^ (1 / q))⁻¹ := by
        have hsum : (1 : ℝ) / p + 1 / q = 1 := by dsimp only [q]; field_simp; ring
        rw [div_eq_iff hVR_pos.ne', ← Real.rpow_neg hVR_pos.le, ← Real.rpow_add_one hVR_pos.ne']
        congr 1; linarith
      calc μ.real A_s / μ.real (Metric.ball x₀ R)
          ≤ K₀ * ((μ.real (Metric.ball x₀ R)) ^ (1 / p) / μ.real (Metric.ball x₀ R)) *
              (μ.real (S j)) ^ (1 / q) := by
            rw [div_le_iff₀ hVR_pos]
            calc μ.real A_s
                ≤ K₀ * (μ.real (Metric.ball x₀ R)) ^ (1 / p) * (μ.real (S j)) ^ (1 / q) := hAs_le
              _ = K₀ * ((μ.real (Metric.ball x₀ R)) ^ (1 / p) / μ.real (Metric.ball x₀ R)) *
                    (μ.real (S j)) ^ (1 / q) * μ.real (Metric.ball x₀ R) := by field_simp
        _ = K₀ * (μ.real (S j) / μ.real (Metric.ball x₀ R)) ^ (1 / q) := by
            rw [hVR_exp, Real.div_rpow measureReal_nonneg hVR_pos.le, div_eq_mul_inv]; ring
    have hpow := Real.rpow_le_rpow (div_nonneg measureReal_nonneg hVR_pos.le) hratio hq0.le
    rwa [Real.mul_rpow hK₀.le (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  -- Step 2: Sum over the `s` pairwise disjoint strips `S 0, ..., S (s - 1) ⊆ B_R(x₀)`.
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range s) : Set ℕ) S := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hk_le : k (i + 1) ≤ k j := by
        dsimp only [k]
        have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
        have := div_le_div_of_nonneg_left hMk0.le
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1)) hpow
        linarith
      linarith [hxi.2.2, hxj.2.1]
    · have hk_le : k (j + 1) ≤ k i := by
        dsimp only [k]
        have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
        have := div_le_div_of_nonneg_left hMk0.le
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)) hpow
        linarith
      linarith [hxj.2.2, hxi.2.1]
  have hsum_strips : ∑ j ∈ Finset.range s, μ.real (S j) ≤ μ.real (Metric.ball x₀ R) := by
    have hfin_j : ∀ j ∈ Finset.range s, μ (S j) ≠ ⊤ := fun j _ =>
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    have hunion : μ (⋃ j ∈ Finset.range s, S j) = ∑ j ∈ Finset.range s, μ (S j) :=
      measure_biUnion_finset hdisj (fun j _ => hS_meas j)
    have hsub_ball : (⋃ j ∈ Finset.range s, S j) ⊆ Metric.ball x₀ R :=
      iUnion₂_subset fun _ _ => inter_subset_left
    calc ∑ j ∈ Finset.range s, μ.real (S j)
        = (∑ j ∈ Finset.range s, μ (S j)).toReal := (ENNReal.toReal_sum hfin_j).symm
      _ = μ.real (⋃ j ∈ Finset.range s, S j) := by rw [← hunion, measureReal_def]
      _ ≤ μ.real (Metric.ball x₀ R) := measureReal_mono hsub_ball measure_ball_lt_top.ne
  have hsum_le : (s : ℝ) * (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q ≤ K₀ ^ q := by
    calc (s : ℝ) * (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q
        = ∑ _ ∈ Finset.range s, (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range s, K₀ ^ q * (μ.real (S j) / μ.real (Metric.ball x₀ R)) :=
          Finset.sum_le_sum hstep_j
      _ = K₀ ^ q * ((∑ j ∈ Finset.range s, μ.real (S j)) / μ.real (Metric.ball x₀ R)) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ K₀ ^ q * (μ.real (Metric.ball x₀ R) / μ.real (Metric.ball x₀ R)) := by gcongr
      _ = K₀ ^ q := by rw [div_self hVR_pos.ne', mul_one]
  -- Step 3: Conclude by our choice `s ≥ (K₀ / θ₀) ^ q`.
  have hs_ge : (K₀ / θ₀) ^ q ≤ (s : ℝ) :=
    (Nat.le_ceil ((K₀ / θ₀) ^ q)).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hpow_le : (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q ≤ θ₀ ^ q := by
    have hsum_div : (μ.real A_s / μ.real (Metric.ball x₀ R)) ^ q ≤ K₀ ^ q / (s : ℝ) :=
      (le_div_iff₀' hs_pos).2 hsum_le
    refine hsum_div.trans ?_
    rw [div_le_iff₀ hs_pos]
    calc K₀ ^ q = θ₀ ^ q * (K₀ / θ₀) ^ q := by
          rw [Real.div_rpow hK₀.le hθ₀.le]; field_simp
      _ ≤ θ₀ ^ q * (s : ℝ) := by gcongr
  have hfinal : μ.real A_s / μ.real (Metric.ball x₀ R) ≤ θ₀ := by
    have := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / q)
    rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul hθ₀.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at this
  exact (div_le_iff₀ hVR_pos).1 hfinal

/-! ### One-step oscillation decay -/

omit [FiniteDimensional ℝ E] in
/-- One-sided upper reduction step: combining `exists_levelSet_decay_of_memDeGiorgiFreePlus`
and `exists_density_threshold_of_memDeGiorgiFreePlus` on a `MemDeGiorgiFreePlus` function whose
sublevel set `{v ≤ (m + M) / 2}` occupies at least half of `B_R(x₀)`. -/
private theorem upper_bound_step_of_memDeGiorgiFreePlus
    {Ω : Opens E} {p D2 eps R0 θ₀ : ℝ} {s : ℕ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD2 : 0 ≤ D2) (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hdens : ∀ {x₀ : E} {R k₀ M : ℝ}, 0 < R → R < R0 → Metric.closedBall x₀ R ⊆ (Ω : Set E) →
      k₀ < M →
      (∀ᵐ x ∂μ.restrict (Metric.ball x₀ R), TauCeti.W1p.value v x ≤ M) →
      2 * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k₀ →
      μ.real (Metric.ball x₀ R ∩ {y | k₀ < TauCeti.W1p.value v y}) ≤
        θ₀ * μ.real (Metric.ball x₀ R) →
      ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)), TauCeti.W1p.value v x ≤ (k₀ + M) / 2)
    (hdecay : ∀ {x₀ : E} {R k₀ M : ℝ}, 0 < R → 2 * R < R0 →
      Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E) → k₀ < M →
      (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)), TauCeti.W1p.value v x ≤ M) →
      (1 / 2) * μ.real (Metric.ball x₀ R) ≤
        μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀}) →
      (2 : ℝ) ^ s * D2 ^ (1 / p) * (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k₀ →
      μ.real (Metric.ball x₀ R ∩ {y | M - (M - k₀) / (2 : ℝ) ^ s < TauCeti.W1p.value v y}) ≤
        θ₀ * μ.real (Metric.ball x₀ R))
    {x₀ : E} {R m M : ℝ} (hR : 0 < R) (h2R0 : 2 * R < R0)
    (hsub : Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E)) (hmM : m < M)
    (hleM : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)), TauCeti.W1p.value v x ≤ M)
    (hhalf : (1 / 2) * μ.real (Metric.ball x₀ R) ≤
      μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ (m + M) / 2}))
    (hgap : (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
        D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - m) :
    ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)),
      TauCeti.W1p.value v x ≤ M - (1 / (2 : ℝ) ^ (s + 2)) * (M - m) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.2 (finrank_pos_of_one_lt_lt hp1 hpn)
  have hγ : 0 < (Module.finrank ℝ E : ℝ) * eps / p := by positivity
  set k₀ : ℝ := (m + M) / 2
  set k_s : ℝ := M - (M - k₀) / (2 : ℝ) ^ s
  have hk₀M : k₀ < M := by dsimp only [k₀]; linarith
  have hMk₀ : M - k₀ = (M - m) / 2 := by dsimp only [k₀]; ring
  have hksM : k_s < M := by
    dsimp only [k_s]
    have : 0 < (M - k₀) / (2 : ℝ) ^ s := div_pos (sub_pos.2 hk₀M) (by positivity)
    linarith
  have hgap1 : (2 : ℝ) ^ s * D2 ^ (1 / p) *
      (2 * R) ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k₀ := by
    rw [hMk₀, Real.mul_rpow zero_le_two hR.le]
    have hpow : (2 : ℝ) ^ (s + 1) ≤ (2 : ℝ) ^ (s + 2) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hD2R : 0 ≤ D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) := by positivity
    calc (2 : ℝ) ^ s * D2 ^ (1 / p) *
            ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
              R ^ ((Module.finrank ℝ E : ℝ) * eps / p))
        = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
            (D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p)) / 2 := by
          rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
            (D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p)) / 2 := by gcongr
      _ ≤ (M - m) / 2 := by linarith
  have hmeas := hdecay hR h2R0 hsub hk₀M hleM hhalf hgap1
  have hgap2 : 2 * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k_s := by
    have hMks : M - k_s = (M - m) / (2 : ℝ) ^ (s + 1) := by
      dsimp only [k_s]; rw [hMk₀, pow_succ]; ring
    rw [hMks, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + 1))]
    have h2γ : (1 : ℝ) ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) :=
      Real.one_le_rpow one_le_two hγ.le
    calc 2 * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) * (2 : ℝ) ^ (s + 1)
        = (2 : ℝ) ^ (s + 2) * 1 *
            (D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p)) := by
          rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
            (D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p)) := by gcongr
      _ ≤ M - m := by linarith
  have hleM_R : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ R), TauCeti.W1p.value v x ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by linarith)) hleM
  have hsub_R : Metric.closedBall x₀ R ⊆ (Ω : Set E) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
  have hres := hdens hR (by linarith) hsub_R hksM hleM_R hgap2 hmeas
  have htarget : (k_s + M) / 2 = M - (1 / (2 : ℝ) ^ (s + 2)) * (M - m) := by
    dsimp only [k_s]; rw [hMk₀, pow_succ, pow_succ]; ring
  rwa [htarget] at hres

/-- **One-step oscillation decay for `MemDeGiorgiFree`.**
In the subcritical regime $1 < p < \dim E$, there exist universal constants $\delta \in (0, 1)$
and $C_\chi > 0$ depending only on $(E, \mu, p, D_1, \varepsilon)$ such that whenever
$v \in \mathrm{DG}_{\mathrm{free}}(\Omega; p, D_1, D_2, \varepsilon, R_0)$ satisfies
$v \in [m, M]$ almost everywhere on $B_{2R}(x_0)$, there exist $m' \le M'$ with $v \in [m', M']$
almost everywhere on $B_{R/2}(x_0)$ and
$M' - m' \le (1 - \delta)(M - m) + C_\chi D_2^{1/p} R^{n \varepsilon / p}$. -/
theorem exists_oscillation_step_of_memDeGiorgiFree
    {p D1 eps : ℝ} (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD1 : 0 < D1) (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ (δ C_χ : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C_χ ∧
      ∀ {Ω : Opens E} {D2 R0 : ℝ}, 0 ≤ D2 → 0 < R0 →
        ∀ {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
        MemDeGiorgiFree μ Ω p D1 D2 eps R0 v →
        ∀ {x₀ : E} {R m M : ℝ}, 0 < R → 2 * R < R0 →
          Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E) → m ≤ M →
          (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)),
            TauCeti.W1p.value v x ∈ Set.Icc m M) →
          ∃ m' M' : ℝ, m' ≤ M' ∧
            (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)),
              TauCeti.W1p.value v x ∈ Set.Icc m' M') ∧
            M' - m' ≤ (1 - δ) * (M - m) +
              C_χ * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨θ₀, hθ₀, hdens⟩ :=
    exists_density_threshold_of_memDeGiorgiFreePlus (μ := μ) hp1 hpn hD1 heps
  obtain ⟨s, hs1, hdecay⟩ :=
    exists_levelSet_decay_of_memDeGiorgiFreePlus (μ := μ) hp1 hpn hD1 heps hθ₀
  set δ : ℝ := 1 / (2 : ℝ) ^ (s + 2)
  set C_χ : ℝ := (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    calc (1 : ℝ) < 2 := one_lt_two
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (s + 2) := pow_le_pow_right₀ one_le_two (by omega)
  have hCχ : 0 < C_χ := by dsimp only [C_χ]; positivity
  refine ⟨δ, C_χ, hδ0, hδ1, hCχ,
    fun {Ω D2 R0} hD2 hR0 {v} hv {x₀ R m M} hR h2R0 hsub hmM hIcc => ?_⟩
  have hR2_le : R / 2 ≤ 2 * R := by linarith
  have hIcc_half : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)),
      TauCeti.W1p.value v x ∈ Set.Icc m M :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hR2_le) hIcc
  rcases le_or_gt (M - m)
      (C_χ * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p)) with hsmall | hbig
  · refine ⟨m, M, hmM, hIcc_half, ?_⟩
    have h1 : δ * (M - m) ≤ M - m := mul_le_of_le_one_left (sub_nonneg.2 hmM) hδ1.le
    linarith
  · have hC_nonneg : 0 ≤ C_χ * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) := by
      positivity
    have hmM_lt : m < M := by linarith
    have hgap : (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * eps / p) *
        D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - m := hbig.le
    set k₀ : ℝ := (m + M) / 2
    have hunion : Metric.ball x₀ R ⊆
        (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀}) ∪
        (Metric.ball x₀ R ∩ {y | k₀ ≤ TauCeti.W1p.value v y}) := fun y hy => by
      rcases le_total (TauCeti.W1p.value v y) k₀ with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hsum_ball : μ.real (Metric.ball x₀ R) ≤
        μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀}) +
        μ.real (Metric.ball x₀ R ∩ {y | k₀ ≤ TauCeti.W1p.value v y}) := by
      have hfin1 : μ (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀}) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
      have hfin2 : μ (Metric.ball x₀ R ∩ {y | k₀ ≤ TauCeti.W1p.value v y}) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
      exact (measureReal_mono hunion (measure_union_ne_top hfin1 hfin2)).trans
        (measureReal_union_le _ _)
    obtain ⟨hv_plus, hv_minus⟩ := memDeGiorgiFree_iff.1 hv
    rcases le_or_gt ((1 / 2) * μ.real (Metric.ball x₀ R))
        (μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y ≤ k₀})) with hcase1 | hcase2
    · -- Case 1: `{v ≤ k₀} ∩ B_R` has at least half the measure; shrink the upper bound `M`.
      have hupper := upper_bound_step_of_memDeGiorgiFreePlus hp1 hpn hD2 heps
        (fun {x₀' R' k' M'} => hdens hD2 hR0 hv_plus)
        (fun {x₀' R' k' M'} => hdecay hD2 hR0 hv_plus)
        hR h2R0 hsub hmM_lt (hIcc.mono fun _ hx => hx.2) hcase1 hgap
      refine ⟨m, M - δ * (M - m), by nlinarith, ?_, ?_⟩
      · filter_upwards [hIcc_half, hupper] with x hx1 hx2
        exact ⟨hx1.1, hx2⟩
      · linarith
    · -- Case 2: `{v ≥ k₀} ∩ B_R` has at least half the measure; apply to `-v` to raise `m`.
      have hhalf2 : (1 / 2) * μ.real (Metric.ball x₀ R) ≤
          μ.real (Metric.ball x₀ R ∩ {y | k₀ ≤ TauCeti.W1p.value v y}) := by linarith
      have hv_neg : MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 (-v) :=
        memDeGiorgiFreeMinus_iff_neg.1 hv_minus
      have h2RΩ : Metric.ball x₀ (2 * R) ⊆ (Ω : Set E) :=
        Metric.ball_subset_closedBall.trans hsub
      have hRΩ : Metric.ball x₀ R ⊆ (Ω : Set E) :=
        (Metric.ball_subset_ball (by linarith)).trans h2RΩ
      have hR2Ω : Metric.ball x₀ (R / 2) ⊆ (Ω : Set E) :=
        (Metric.ball_subset_ball hR2_le).trans h2RΩ
      have hval_2R := ae_restrict_of_ae_restrict_of_subset h2RΩ (TauCeti.W1p.value_neg_ae v)
      have hval_R := ae_restrict_of_ae_restrict_of_subset hRΩ (TauCeti.W1p.value_neg_ae v)
      have hval_R2 := ae_restrict_of_ae_restrict_of_subset hR2Ω (TauCeti.W1p.value_neg_ae v)
      have hle_neg : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)),
          TauCeti.W1p.value (-v) x ≤ -m := by
        filter_upwards [hval_2R, hIcc] with x hx hI
        rw [hx, Pi.neg_apply]; linarith [hI.1]
      have hset_neg :
          (Metric.ball x₀ R ∩ {y | k₀ ≤ TauCeti.W1p.value v y} : Set E) =ᵐ[μ]
            (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value (-v) y ≤ (-M + -m) / 2} : Set E) := by
        filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hval_R] with x hx
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        · change TauCeti.W1p.value (-v) x ≤ (-M + -m) / 2
          change k₀ ≤ TauCeti.W1p.value v x at h2
          rw [hx h1, Pi.neg_apply]; dsimp only [k₀] at h2; linarith
        · change k₀ ≤ TauCeti.W1p.value v x
          change TauCeti.W1p.value (-v) x ≤ (-M + -m) / 2 at h2
          rw [hx h1, Pi.neg_apply] at h2; dsimp only [k₀]; linarith
      have hhalf_neg : (1 / 2) * μ.real (Metric.ball x₀ R) ≤
          μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value (-v) y ≤ (-M + -m) / 2}) := by
        rwa [measureReal_congr hset_neg] at hhalf2
      have hupper_neg := upper_bound_step_of_memDeGiorgiFreePlus hp1 hpn hD2 heps
        (fun {x₀' R' k' M'} => hdens hD2 hR0 hv_neg)
        (fun {x₀' R' k' M'} => hdecay hD2 hR0 hv_neg)
        hR h2R0 hsub (by linarith : -M < -m) hle_neg hhalf_neg
        (by simpa only [sub_neg_eq_add, show -m + M = M - m by ring] using hgap)
      refine ⟨m + δ * (M - m), M, by nlinarith, ?_, ?_⟩
      · filter_upwards [hIcc_half, hupper_neg, hval_R2] with x hx1 hx2 hnv
        rw [hnv, Pi.neg_apply] at hx2
        exact ⟨by linarith, hx1.2⟩
      · linarith

/-! ### Main Theorem: Interior Hölder Continuity (Giusti Theorem 7.6) -/

omit [FiniteDimensional ℝ E] in
/-- Elementary $4$-adic oscillation decay along dyadic scales $r_k = (2\varrho) / 4^k$:
if $\eta \in (0, 1)$, $0 < \beta \le \gamma$, and $\eta < 4^{-\beta}$, then every nonnegative
recursively contracting sequence with inhomogeneous term $A (4^{-\gamma})^k$ satisfies
$\omega_k \le C_{\mathrm{it}} (4^{-\beta})^k$ with
$C_{\mathrm{it}} = \max(\omega_0, A / (4^{-\beta} - \eta))$. -/
private theorem exists_oscillation_fourAdic
    {Ω : Opens E} {p D2 eps R0 δ C_χ β_real : ℝ}
    (hp1 : 1 < p) (hD2 : 0 ≤ D2)
    (hδ1 : δ < 1) (hCχ : 0 < C_χ)
    (hβγ : β_real ≤ (Module.finrank ℝ E : ℝ) * eps / p)
    (hη_lt : 1 - δ < (4 : ℝ) ^ (-β_real))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hstep : ∀ {x₀ : E} {R m M : ℝ}, 0 < R → 2 * R < R0 →
      Metric.closedBall x₀ (2 * R) ⊆ (Ω : Set E) → m ≤ M →
      (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (2 * R)), TauCeti.W1p.value v x ∈ Set.Icc m M) →
      ∃ m' M' : ℝ, m' ≤ M' ∧
        (∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)), TauCeti.W1p.value v x ∈ Set.Icc m' M') ∧
        M' - m' ≤ (1 - δ) * (M - m) +
          C_χ * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p))
    {x₀ : E} {ρ M₀ : ℝ} (hρ : 0 < ρ) (h2ρR0 : 2 * ρ < R0)
    (hsub : Metric.closedBall x₀ (2 * ρ) ⊆ (Ω : Set E)) (hM₀ : 0 ≤ M₀)
    (hbdd : ∀ᵐ y ∂μ.restrict (Metric.ball x₀ (2 * ρ)), TauCeti.W1p.value v y ∈ Set.Icc (-M₀) M₀)
    (k : ℕ) :
    ∃ m_k M_k : ℝ, m_k ≤ M_k ∧
      (∀ᵐ y ∂μ.restrict (Metric.ball x₀ (2 * ρ / (4 : ℝ) ^ k)),
        TauCeti.W1p.value v y ∈ Set.Icc m_k M_k) ∧
      M_k - m_k ≤
        max (2 * M₀)
          (C_χ * D2 ^ (1 / p) * ρ ^ ((Module.finrank ℝ E : ℝ) * eps / p) /
            ((4 : ℝ) ^ (-β_real) - (1 - δ))) *
          ((4 : ℝ) ^ (-β_real)) ^ k := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) * eps / p
  set η : ℝ := 1 - δ
  set A : ℝ := C_χ * D2 ^ (1 / p) * ρ ^ γ
  set C_it : ℝ := max (2 * M₀) (A / ((4 : ℝ) ^ (-β_real) - η))
  have hη0 : 0 < η := sub_pos.2 hδ1
  have hgap_pos : 0 < (4 : ℝ) ^ (-β_real) - η := sub_pos.2 hη_lt
  have hCit_A : A ≤ ((4 : ℝ) ^ (-β_real) - η) * C_it := by
    have h1 : A / ((4 : ℝ) ^ (-β_real) - η) ≤ C_it := le_max_right _ _
    exact (div_le_iff₀ hgap_pos).1 h1 |>.trans_eq (mul_comm _ _)
  induction k with
  | zero =>
    refine ⟨-M₀, M₀, by linarith, by simpa using hbdd, ?_⟩
    rw [pow_zero, mul_one]
    have : 2 * M₀ ≤ C_it := le_max_left _ _
    linarith
  | succ k ih =>
    obtain ⟨m_k, M_k, hmM_k, hIcc_k, hosc_k⟩ := ih
    set R_k : ℝ := ρ / (4 : ℝ) ^ k
    have hRk_pos : 0 < R_k := by dsimp only [R_k]; positivity
    have h4k_ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2Rk_eq : 2 * R_k = 2 * ρ / (4 : ℝ) ^ k := by dsimp only [R_k]; ring
    have hRk_half_eq : R_k / 2 = 2 * ρ / (4 : ℝ) ^ (k + 1) := by
      dsimp only [R_k]; rw [pow_succ]; ring
    have h2Rk_le : 2 * R_k ≤ 2 * ρ := by
      rw [h2Rk_eq]; exact div_le_self (by linarith) h4k_ge
    obtain ⟨m', M', hmM', hIcc', hosc'⟩ := hstep hRk_pos (h2Rk_le.trans_lt h2ρR0)
      ((Metric.closedBall_subset_closedBall h2Rk_le).trans hsub) hmM_k
      (by rwa [h2Rk_eq])
    refine ⟨m', M', hmM', by rwa [← hRk_half_eq], ?_⟩
    have hRk_rpow : R_k ^ γ = ρ ^ γ * ((4 : ℝ) ^ (-γ)) ^ k := by
      dsimp only [R_k]
      rw [Real.div_rpow hρ.le (by positivity), div_eq_mul_inv, ← Real.rpow_natCast (4 : ℝ) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_natCast ((4 : ℝ) ^ (-γ)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 2; ring
    have h4_le : ((4 : ℝ) ^ (-γ)) ^ k ≤ ((4 : ℝ) ^ (-β_real)) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by linarith)) k
    have hA_nonneg : 0 ≤ A := by
      have hp0 : 0 < p := zero_lt_one.trans hp1
      dsimp only [A]; positivity
    calc M' - m'
        ≤ η * (M_k - m_k) + A * ((4 : ℝ) ^ (-γ)) ^ k := by
          have : C_χ * D2 ^ (1 / p) * R_k ^ γ = A * ((4 : ℝ) ^ (-γ)) ^ k := by
            rw [hRk_rpow]; dsimp only [A]; ring
          linarith
      _ ≤ η * (C_it * ((4 : ℝ) ^ (-β_real)) ^ k) + A * ((4 : ℝ) ^ (-β_real)) ^ k := by
          gcongr
      _ = (η * C_it + A) * ((4 : ℝ) ^ (-β_real)) ^ k := by ring
      _ ≤ (η * C_it + ((4 : ℝ) ^ (-β_real) - η) * C_it) * ((4 : ℝ) ^ (-β_real)) ^ k := by
          gcongr
      _ = C_it * ((4 : ℝ) ^ (-β_real)) ^ (k + 1) := by rw [pow_succ]; ring

/-- **Interior Hölder continuity for De Giorgi classes (Giusti Theorem 7.6).**
In the subcritical regime $1 < p < \dim E$, there exists a universal Hölder exponent
$\beta_0 \in (0, 1)$, depending only on $(E, \mu, p, D_1, \varepsilon)$ (and independent of
$\Omega, D_2, R_0, v, M, K$), such that for every open set $\Omega \subseteq E$, every
$D_2 \ge 0$, every $R_0 > 0$, every essentially bounded function
$v \in \mathrm{DG}_{\mathrm{free}}(\Omega; p, D_1, D_2, \varepsilon, R_0)$, and every compact
subset $K \subseteq \Omega$, the precise representative of `TauCeti.W1p.value v` is
$\beta_0$-Hölder continuous on $K$. -/
theorem exists_holderOnWith_preciseRepresentative_of_memDeGiorgiFree
    {p D1 eps : ℝ} (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD1 : 0 < D1) (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ β₀ < 1 ∧
      ∀ {Ω : Opens E} {D2 R0 : ℝ}, 0 ≤ D2 → 0 < R0 →
        ∀ {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
        MemDeGiorgiFree μ Ω p D1 D2 eps R0 v →
        ∀ {K : Set E}, IsCompact K → K ⊆ (Ω : Set E) →
          (∃ M : ℝ, ∀ᵐ x ∂μ.restrict (Ω : Set E), |TauCeti.W1p.value v x| ≤ M) →
          ∃ C : ℝ≥0,
            HolderOnWith C β₀
              (TauCeti.MeasureTheory.preciseRepresentative μ (TauCeti.W1p.value v)) K := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.2 (finrank_pos_of_one_lt_lt hp1 hpn)
  obtain ⟨δ, C_χ, hδ0, hδ1, hCχ, hstep⟩ :=
    exists_oscillation_step_of_memDeGiorgiFree (μ := μ) hp1 hpn hD1 heps
  set γ : ℝ := (Module.finrank ℝ E : ℝ) * eps / p
  set η : ℝ := 1 - δ
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hη0 : 0 < η := sub_pos.2 hδ1
  have hη1 : η < 1 := by dsimp only [η]; linarith
  have hlogη : 0 < Real.log η⁻¹ := Real.log_pos (one_lt_inv₀ hη0 |>.2 hη1)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set β_real : ℝ := min (γ / 2) (min (1 / 2) (Real.log η⁻¹ / (2 * Real.log 4)))
  have hβ0 : 0 < β_real := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hβ1 : β_real < 1 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hβγ : β_real ≤ γ := (min_le_left _ _).trans (by linarith)
  have hη_lt : η < (4 : ℝ) ^ (-β_real) := by
    have hβ_log : β_real < Real.log η⁻¹ / Real.log 4 := by
      calc β_real ≤ Real.log η⁻¹ / (2 * Real.log 4) :=
            (min_le_right _ _).trans (min_le_right _ _)
        _ < Real.log η⁻¹ / Real.log 4 := by
            rw [div_lt_div_iff₀ (by positivity) hlog4]; nlinarith
    have hmul : β_real * Real.log 4 < Real.log η⁻¹ := (lt_div_iff₀ hlog4).1 hβ_log
    rw [Real.log_inv] at hmul
    have hlog_lt : Real.log η < -β_real * Real.log 4 := by linarith
    rw [← Real.exp_log hη0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact Real.exp_lt_exp.2 hlog_lt
  set β₀ : ℝ≥0 := ⟨β_real, hβ0.le⟩
  refine ⟨β₀, NNReal.coe_pos.1 hβ0, NNReal.coe_lt_coe.1 hβ1,
    fun {Ω D2 R0} hD2 hR0 {v} hv {K} hK hKΩ ⟨M, hM⟩ => ?_⟩
  obtain ⟨d, hd, hdK⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set ρ : ℝ := min (d / 2) (R0 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have h2ρR0 : 2 * ρ < R0 := by
    have : ρ ≤ R0 / 4 := min_le_right _ _
    linarith
  have h2ρd : 2 * ρ ≤ d := by
    have : ρ ≤ d / 2 := min_le_left _ _
    linarith
  have hball_sub : ∀ x ∈ K, Metric.closedBall x (2 * ρ) ⊆ (Ω : Set E) := fun x hx =>
    (Metric.closedBall_subset_closedBall h2ρd).trans
      ((Metric.closedBall_subset_cthickening hx d).trans hdK)
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hM₀_ae : ∀ᵐ y ∂μ.restrict (Ω : Set E), |TauCeti.W1p.value v y| ≤ M₀ :=
    hM.mono fun _ hy => hy.trans (le_max_left M 0)
  set C_it : ℝ := max (2 * M₀)
    (C_χ * D2 ^ (1 / p) * ρ ^ γ / ((4 : ℝ) ^ (-β_real) - η))
  have hCit_nn : 0 ≤ C_it := le_trans (by positivity) (le_max_left _ _)
  set C_osc : ℝ := C_it * (2 / ρ) ^ β_real
  have hCosc_nn : 0 ≤ C_osc := by positivity
  set C_nn : ℝ≥0 := ⟨C_osc, hCosc_nn⟩
  set M_nn : ℝ≥0 := ⟨M₀, hM₀⟩
  set ρ_nn : ℝ≥0 := ⟨2 * ρ, by positivity⟩
  have hρ_nn : 0 < ρ_nn := NNReal.coe_pos.1 (mul_pos two_pos hρ)
  refine ⟨max (2 * C_nn) (2 * M_nn / ρ_nn ^ (β₀ : ℝ)),
    TauCeti.MeasureTheory.holderOnWith_preciseRepresentative (μ := μ)
      (f := TauCeti.W1p.value v) (s := K) (C := C_nn) (M := M_nn) (α := β₀) (ρ := ρ_nn)
      (NNReal.coe_pos.1 hβ0) hρ_nn ?_ ?_ ?_⟩
  · -- Local integrability of `TauCeti.W1p.value v` at every point of `K`.
    intro x hx
    have hsub_x : Metric.ball x (2 * ρ) ⊆ (Ω : Set E) :=
      Metric.ball_subset_closedBall.trans (hball_sub x hx)
    have : IsFiniteMeasure (μ.restrict (Metric.ball x (2 * ρ))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨Metric.ball x (2 * ρ), Metric.ball_mem_nhds x (by positivity),
      ((Lp.memLp (TauCeti.W1p.value v)).mono_measure
        (Measure.restrict_mono hsub_x le_rfl)).integrable Fact.out⟩
  · -- Power-law oscillation bound on `ball x r` for all `x ∈ K` and `0 < r ≤ 2 * ρ`.
    intro x hx r hr hrρ
    have hr2ρ : r ≤ 2 * ρ := hrρ
    have hsub_x : Metric.closedBall x (2 * ρ) ⊆ (Ω : Set E) := hball_sub x hx
    have hbdd_x : ∀ᵐ y ∂μ.restrict (Metric.ball x (2 * ρ)),
        TauCeti.W1p.value v y ∈ Set.Icc (-M₀) M₀ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_closedBall.trans hsub_x) hM₀_ae] with y hy
      exact abs_le.1 hy
    set q_r : ℝ := 2 * ρ / r
    have hqr1 : 1 ≤ q_r := (one_le_div hr).2 hr2ρ
    have hlogqr : 0 ≤ Real.log q_r := Real.log_nonneg hqr1
    set k : ℕ := Nat.floor (Real.log q_r / Real.log 4)
    have hk_le : (k : ℝ) ≤ Real.log q_r / Real.log 4 := Nat.floor_le (div_nonneg hlogqr hlog4.le)
    have hk_lt : Real.log q_r / Real.log 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4k_le : (4 : ℝ) ^ k ≤ q_r := by
      rw [← Real.rpow_natCast (4 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        ← Real.exp_log (zero_lt_one.trans_le hqr1)]
      exact Real.exp_le_exp.2 (by rw [mul_comm]; exact (le_div_iff₀ hlog4).1 hk_le)
    have hqr_lt : q_r < (4 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast (4 : ℝ) (k + 1), Nat.cast_add, Nat.cast_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        ← Real.exp_log (zero_lt_one.trans_le hqr1)]
      exact Real.exp_lt_exp.2 (by rw [mul_comm]; exact (div_lt_iff₀ hlog4).1 hk_lt)
    have hr_le_rk : r ≤ 2 * ρ / (4 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
      have := (le_div_iff₀ hr).1 h4k_le
      linarith
    have hrk1_lt_r : 2 * ρ / (4 : ℝ) ^ (k + 1) < r := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))]
      have := (div_lt_iff₀ hr).1 hqr_lt
      linarith
    obtain ⟨m_k, M_k, _, hIcc_k, hosc_k⟩ := exists_oscillation_fourAdic hp1 hD2 hδ1
      hCχ hβγ hη_lt (fun {x₀' R' m' M'} => hstep hD2 hR0 hv) hρ h2ρR0 hsub_x hM₀ hbdd_x k
    have h4_inv : (1 : ℝ) / (4 : ℝ) ^ k ≤ (2 / ρ) * r := by
      have h1 : 2 * ρ / ((4 : ℝ) ^ k * 4) < r := by rwa [pow_succ] at hrk1_lt_r
      have h2 : 2 * ρ < r * ((4 : ℝ) ^ k * 4) := (div_lt_iff₀ (by positivity)).1 h1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)]
      have h3 : (1 : ℝ) * ρ ≤ 2 * r * (4 : ℝ) ^ k := by linarith
      calc (1 : ℝ) = ρ / ρ := (div_self hρ.ne').symm
        _ ≤ (2 * r * (4 : ℝ) ^ k) / ρ := by gcongr; linarith
        _ = 2 / ρ * r * (4 : ℝ) ^ k := by ring
    have hpow_bound : ((4 : ℝ) ^ (-β_real)) ^ k ≤ (2 / ρ) ^ β_real * r ^ β_real := by
      have heq : ((4 : ℝ) ^ (-β_real)) ^ k = ((1 : ℝ) / (4 : ℝ) ^ k) ^ β_real := by
        rw [one_div, ← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_natCast ((4 : ℝ) ^ (-β_real)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
      rw [heq, ← Real.mul_rpow (by positivity) hr.le]
      exact Real.rpow_le_rpow (by positivity) h4_inv hβ0.le
    refine ⟨(m_k + M_k) / 2, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hr_le_rk) hIcc_k] with y hy
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hdist_le : |TauCeti.W1p.value v y - (m_k + M_k) / 2| ≤ M_k - m_k := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hC_bound : M_k - m_k ≤ (C_nn : ℝ) * r ^ (β₀ : ℝ) := by
      calc M_k - m_k
          ≤ C_it * ((4 : ℝ) ^ (-β_real)) ^ k := hosc_k
        _ ≤ C_it * ((2 / ρ) ^ β_real * r ^ β_real) := by gcongr
        _ = C_osc * r ^ β_real := by dsimp only [C_osc]; ring
        _ = (C_nn : ℝ) * r ^ (β₀ : ℝ) := rfl
    exact hdist_le.trans hC_bound
  · -- Essential boundedness on `ball x (2 * ρ)` for every `x ∈ K`.
    intro x hx
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_closedBall.trans (hball_sub x hx)) hM₀_ae] with y hy
    change ‖TauCeti.W1p.value v y‖ ≤ M₀
    simpa only [Real.norm_eq_abs] using hy

end HolderRegularity

end MeasureTheory
