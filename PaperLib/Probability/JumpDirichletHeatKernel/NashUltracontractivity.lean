module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import PaperLib.Probability.MarkovProcess.LocalPoincare

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Kernel.Invariance

/-!
# Nash Inequalities and Carlen–Kusuoka–Stroock Ultracontractivity

Nash $L^1$-to-$L^2$ interpolation inequalities of spectral dimension $\nu > 0$, autonomous
power-decay differential inequalities, the forward and converse Carlen–Kusuoka–Stroock
ultracontractivity theorems on arbitrary measure spaces, exact $L^2$ energy dissipation and linear
Duhamel bounds for rate-$1$ Poisson-continuized reversible Markov semigroups, and nontrivial
two-state separation witnesses on `Bool`.

## Main declarations

* `ProbabilityTheory.SatisfiesNashInequality`, `ProbabilityTheory.nashL1ToL2Factor`,
  `ProbabilityTheory.nashUltracontractiveFactor`, `ProbabilityTheory.converseNashConst`,
  `ProbabilityTheory.sq_nashL1ToL2Factor_half`, `ProbabilityTheory.power_ode_pos_backward`,
  `ProbabilityTheory.power_ode_decay_le_of_pos`, `ProbabilityTheory.power_ode_decay_le`.
* `ProbabilityTheory.integral_sq_le_sq_nashL1ToL2Factor`,
  `ProbabilityTheory.sqrt_integral_sq_le_nashL1ToL2Factor`,
  `ProbabilityTheory.abs_integral_mul_le_nashUltracontractiveFactor`,
  `ProbabilityTheory.abs_transition_density_le_nashUltracontractiveFactor`,
  `ProbabilityTheory.satisfiesNashInequality_of_ultracontractive`.
* `ProbabilityTheory.integral_poissonSemigroup_mul_eq`,
  `ProbabilityTheory.hasDerivAt_integral_sq_poissonSemigroup`,
  `ProbabilityTheory.antitoneOn_jumpDirichletForm_poissonSemigroup`,
  `ProbabilityTheory.integral_sq_sub_integral_mul_poissonSemigroup_le`,
  `ProbabilityTheory.satisfiesNashInequality_boolFlipKernel_zeroMean`,
  `ProbabilityTheory.not_satisfiesNashInequality_boolFlipKernel_univ`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory
section NashInequalityAndPrefactors
variable {E : Type*} [MeasurableSpace E]

/-- Nash inequality of spectral dimension $\nu$ and constant $C_{\mathrm{N}}$ on $C_{\mathrm{set}}$:
$\bigl(\int u^2\,\mathrm{d}\mu\bigr)^{1 + 2 / \nu} \le C_{\mathrm{N}}\,\mathcal{E}(u, u)\,
\bigl(\int |u|\,\mathrm{d}\mu\bigr)^{4 / \nu}$ for every $u \in C_{\mathrm{set}}$. -/
def SatisfiesNashInequality (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (C_set : Set (E → ℝ)) (ν C_N : ℝ) : Prop :=
  ∀ u ∈ C_set, (∫ x, u x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ u u * (∫ x, |u x| ∂μ) ^ (4 / ν)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesNashInequality`. -/
lemma satisfiesNashInequality_def (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (C_set : Set (E → ℝ)) (ν C_N : ℝ) :
    SatisfiesNashInequality μ ℰ C_set ν C_N =
      (∀ u ∈ C_set,
        (∫ x, u x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ u u * (∫ x, |u x| ∂μ) ^ (4 / ν)) := rfl

/-- Equivalence characterization of `ProbabilityTheory.SatisfiesNashInequality`. -/
@[simp, grind =] lemma satisfiesNashInequality_iff {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C_N : ℝ} :
    SatisfiesNashInequality μ ℰ C_set ν C_N ↔
      ∀ u ∈ C_set,
        (∫ x, u x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ u u * (∫ x, |u x| ∂μ) ^ (4 / ν) := Iff.rfl

/-- Evaluates a `ProbabilityTheory.SatisfiesNashInequality` bound on $u \in C_{\mathrm{set}}$. -/
lemma SatisfiesNashInequality.apply {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C_N : ℝ} (hN : SatisfiesNashInequality μ ℰ C_set ν C_N)
    {u : E → ℝ} (hu : u ∈ C_set) :
    (∫ x, u x ^ 2 ∂μ) ^ (1 + 2 / ν) ≤ C_N * ℰ u u * (∫ x, |u x| ∂μ) ^ (4 / ν) := hN u hu

/-- Monotonicity of `ProbabilityTheory.SatisfiesNashInequality` in $C_{\mathrm{N}}$ when
$\mathcal{E}(u, u) \ge 0$ on $C_{\mathrm{set}}$. -/
theorem SatisfiesNashInequality.mono_const {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C₁ C₂ : ℝ} (hN : SatisfiesNashInequality μ ℰ C_set ν C₁)
    (hC : C₁ ≤ C₂) (hℰ : ∀ u ∈ C_set, 0 ≤ ℰ u u) : SatisfiesNashInequality μ ℰ C_set ν C₂ :=
  fun u hu ↦ (hN u hu).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (hℰ u hu))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)

/-- Anti-monotonicity of `ProbabilityTheory.SatisfiesNashInequality` in $C_{\mathrm{set}}$. -/
theorem SatisfiesNashInequality.anti_set {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C₁ C₂ : Set (E → ℝ)} {ν C_N : ℝ} (hN : SatisfiesNashInequality μ ℰ C₂ ν C_N)
    (hsub : C₁ ⊆ C₂) : SatisfiesNashInequality μ ℰ C₁ ν C_N := fun u hu ↦ hN u (hsub hu)

/-- Nash $L^1 \to L^2$ prefactor
$M_{1 \to 2}(\nu, C_{\mathrm{N}}, t) = \bigl(\frac{\nu C_{\mathrm{N}}}{4 t}\bigr)^{\nu / 4}$. -/
noncomputable def nashL1ToL2Factor (ν C_N t : ℝ) : ℝ := (ν * C_N / (4 * t)) ^ (ν / 4)

/-- Evaluation formula for `ProbabilityTheory.nashL1ToL2Factor`. -/
@[simp, grind =] lemma nashL1ToL2Factor_apply (ν C_N t : ℝ) :
    nashL1ToL2Factor ν C_N t = (ν * C_N / (4 * t)) ^ (ν / 4) := rfl

/-- Strict positivity of `ProbabilityTheory.nashL1ToL2Factor` for $\nu, C_{\mathrm{N}}, t > 0$. -/
theorem nashL1ToL2Factor_pos {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) :
    0 < nashL1ToL2Factor ν C_N t := by
  rw [nashL1ToL2Factor_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `ProbabilityTheory.nashL1ToL2Factor` for $\nu, C_{\mathrm{N}}, t \ge 0$. -/
theorem nashL1ToL2Factor_nonneg {ν C_N t : ℝ} (hν : 0 ≤ ν) (hCN : 0 ≤ C_N) (ht : 0 ≤ t) :
    0 ≤ nashL1ToL2Factor ν C_N t := by
  rw [nashL1ToL2Factor_apply]; exact Real.rpow_nonneg (by positivity) _

/-- Nash $L^1 \to L^\infty$ ultracontractive prefactor
$M_{1 \to \infty}(\nu, C_{\mathrm{N}}, t) = \bigl(\frac{\nu C_{\mathrm{N}}}{2 t}\bigr)^{\nu / 2}$.
-/
noncomputable def nashUltracontractiveFactor (ν C_N t : ℝ) : ℝ := (ν * C_N / (2 * t)) ^ (ν / 2)

/-- Evaluation formula for `ProbabilityTheory.nashUltracontractiveFactor`. -/
@[simp, grind =] lemma nashUltracontractiveFactor_apply (ν C_N t : ℝ) :
    nashUltracontractiveFactor ν C_N t = (ν * C_N / (2 * t)) ^ (ν / 2) := rfl

/-- Strict positivity of `ProbabilityTheory.nashUltracontractiveFactor` for
$\nu, C_{\mathrm{N}}, t > 0$. -/
theorem nashUltracontractiveFactor_pos {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) :
    0 < nashUltracontractiveFactor ν C_N t := by
  rw [nashUltracontractiveFactor_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `ProbabilityTheory.nashUltracontractiveFactor` for
$\nu, C_{\mathrm{N}}, t \ge 0$. -/
theorem nashUltracontractiveFactor_nonneg {ν C_N t : ℝ}
    (hν : 0 ≤ ν) (hCN : 0 ≤ C_N) (ht : 0 ≤ t) : 0 ≤ nashUltracontractiveFactor ν C_N t := by
  rw [nashUltracontractiveFactor_apply]; exact Real.rpow_nonneg (by positivity) _

/-- Half-time squaring identity
$M_{1 \to 2}(\nu, C_{\mathrm{N}}, t / 2)^2 = M_{1 \to \infty}(\nu, C_{\mathrm{N}}, t)$ for
$\nu > 0$, $C_{\mathrm{N}} > 0$, and $t > 0$. -/
theorem sq_nashL1ToL2Factor_half {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t) :
    nashL1ToL2Factor ν C_N (t / 2) ^ 2 = nashUltracontractiveFactor ν C_N t := by
  have hbase : 0 ≤ ν * C_N / (2 * t) := div_nonneg (mul_nonneg hν.le hCN.le) (by positivity)
  rw [nashL1ToL2Factor_apply, nashUltracontractiveFactor_apply,
    show 4 * (t / 2) = 2 * t by ring, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  congr 1; push_cast; ring

/-- Explicit Nash constant $C_{\mathrm{N}}^{\mathrm{conv}}(\nu, M) =
(1 + 2 / \nu)\,(1 + \nu / 2)^{2 / \nu}\,M^{2 / \nu}$ in the converse Carlen–Kusuoka–Stroock
theorem. -/
noncomputable def converseNashConst (ν M : ℝ) : ℝ :=
  (1 + 2 / ν) * (1 + ν / 2) ^ (2 / ν) * M ^ (2 / ν)

/-- Evaluation formula for `ProbabilityTheory.converseNashConst`. -/
@[simp, grind =] lemma converseNashConst_apply (ν M : ℝ) :
    converseNashConst ν M = (1 + 2 / ν) * (1 + ν / 2) ^ (2 / ν) * M ^ (2 / ν) := rfl

/-- Strict positivity of `ProbabilityTheory.converseNashConst` for $\nu > 0$ and $M > 0$. -/
theorem converseNashConst_pos {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) :
    0 < converseNashConst ν M := by rw [converseNashConst_apply]; positivity

/-- Nonnegativity of `ProbabilityTheory.converseNashConst` for $\nu > 0$ and $M \ge 0$. -/
theorem converseNashConst_nonneg {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    0 ≤ converseNashConst ν M := by
  rw [converseNashConst_apply]
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg hM _)
end NashInequalityAndPrefactors
section PowerDecayODE
private lemma power_ode_monotone_aux {T θ κ a b : ℝ} (hθ : 0 < θ)
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T))
    (hderiv : ∀ s ∈ Ioo 0 T, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ))
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hpos : ∀ r ∈ Icc a b, 0 < ψ r) :
    ψ a ^ (-θ) - θ * κ * a ≤ ψ b ^ (-θ) - θ * κ * b := by
  let H : ℝ → ℝ := fun r ↦ ψ r ^ (-θ) - θ * κ * r
  have hsub : Icc a b ⊆ Icc 0 T := fun r hr ↦ ⟨ha0.trans hr.1, hr.2.trans hbT⟩
  have hH_cont : ContinuousOn H (Icc a b) :=
    (ContinuousOn.rpow_const (hcont.mono hsub) fun r hr ↦ Or.inl (hpos r hr).ne').sub
      (continuousOn_const.mul continuousOn_id)
  have hH_hasDeriv : ∀ r ∈ Ioo a b, ∃ dH, HasDerivAt H dH r ∧ 0 ≤ dH := by
    intro r hr; have hr_pos : 0 < ψ r := hpos r ⟨hr.1.le, hr.2.le⟩
    obtain ⟨d, hd, hd_le⟩ := hderiv r ⟨ha0.trans_lt hr.1, hr.2.trans_le hbT⟩ hr_pos
    have hd_lin : HasDerivAt (fun y : ℝ ↦ θ * κ * y) (θ * κ) r := by
      simpa using (hasDerivAt_id' r).const_mul (θ * κ)
    refine ⟨d * (-θ) * ψ r ^ (-θ - 1) - θ * κ, (hd.rpow_const (Or.inl hr_pos.ne')).sub hd_lin, ?_⟩
    have hpow : ψ r ^ (-θ - 1) * ψ r ^ (1 + θ) = 1 := by
      rw [← Real.rpow_add hr_pos, show -θ - 1 + (1 + θ) = 0 by ring, Real.rpow_zero]
    have h2 : (κ * ψ r ^ (1 + θ)) * (θ * ψ r ^ (-θ - 1)) ≤ (-d) * (θ * ψ r ^ (-θ - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hθ.le (Real.rpow_nonneg hr_pos.le _))
    linarith [show (κ * ψ r ^ (1 + θ)) * (θ * ψ r ^ (-θ - 1)) = θ * κ by
      calc (κ * ψ r ^ (1 + θ)) * (θ * ψ r ^ (-θ - 1))
        _ = θ * κ * (ψ r ^ (-θ - 1) * ψ r ^ (1 + θ)) := by ring
        _ = θ * κ := by rw [hpow, mul_one]]
  have hH_diff : DifferentiableOn ℝ H (interior (Icc a b)) := by
    rw [interior_Icc]; intro r hr; obtain ⟨dH, hdH, _⟩ := hH_hasDeriv r hr
    exact hdH.differentiableAt.differentiableWithinAt
  have hH_deriv : ∀ r ∈ interior (Icc a b), 0 ≤ deriv H r := by
    rw [interior_Icc]; intro r hr; obtain ⟨dH, hdH, hdH_nn⟩ := hH_hasDeriv r hr; rwa [hdH.deriv]
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hH_cont hH_diff hH_deriv
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Backward strict positivity propagation: if $\psi$ is continuous and nonnegative on $[0, T]$
with $\psi'(s) \le -\kappa\,\psi(s)^{1 + \theta}$ ($\theta, \kappa > 0$) wherever $\psi(s) > 0$ on
$(0, T)$, then $\psi(t) > 0$ for $t \in [0, T]$ forces $\psi(s) > 0$ for all $s \in [0, t]$. -/
theorem power_ode_pos_backward {T θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T)) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s)
    (hderiv : ∀ s ∈ Ioo 0 T, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ))
    {t : ℝ} (htT : t ≤ T) (hψt : 0 < ψ t) : ∀ s ∈ Icc 0 t, 0 < ψ s := by
  intro s hs
  rcases eq_or_lt_of_le (hnn s ⟨hs.1, hs.2.trans htT⟩) with h0 | hpos
  · exfalso
    let Z : Set ℝ := Icc 0 t ∩ ψ ⁻¹' {0}
    have hZ_bdd : BddAbove Z := ⟨t, fun r hr ↦ hr.1.2⟩
    have hs0_mem : sSup Z ∈ Z := ((hcont.mono (Icc_subset_Icc_right htT)
      ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem ⟨s, hs, h0.symm⟩
      hZ_bdd
    let s₀ := sSup Z; have hs0_Icc : s₀ ∈ Icc 0 t := hs0_mem.1
    have hψ_s0 : ψ s₀ = 0 := hs0_mem.2
    have hs0_lt_t : s₀ < t := hs0_Icc.2.lt_of_ne fun heq ↦ by linarith [heq ▸ hψ_s0]
    have hpos_gt : ∀ r ∈ Ioc s₀ t, 0 < ψ r := fun r hr ↦ by
      rcases eq_or_lt_of_le (hnn r ⟨hs0_Icc.1.trans hr.1.le, hr.2.trans htT⟩) with hr0 | hrpos
      · exact absurd (le_csSup hZ_bdd ⟨⟨hs0_Icc.1.trans hr.1.le, hr.2⟩, hr0.symm⟩) (not_le.mpr hr.1)
      · exact hrpos
    let M : ℝ := ψ t ^ (-θ) + 1; have hM_pos : 0 < M := by positivity
    let η : ℝ := M ^ (-1 / θ)
    have hcont_at := Metric.continuousWithinAt_iff.mp
      ((hcont.mono (Icc_subset_Icc_right htT)) s₀ hs0_Icc)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_at η (Real.rpow_pos_of_pos hM_pos _)
    let δ : ℝ := min (δ₀ / 2) ((t - s₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hs0_lt_t))
    have hs0δ_lt_t : s₀ + δ < t := by linarith [min_le_right (δ₀ / 2) ((t - s₀) / 2)]
    have hs0δ_Icc : s₀ + δ ∈ Icc 0 t := ⟨by linarith [hs0_Icc.1], hs0δ_lt_t.le⟩
    have hψ_lt_η : ψ (s₀ + δ) < η := by
      have hd : dist (s₀ + δ) s₀ < δ₀ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
      have hdist := hδ₀ hs0δ_Icc hd
      rwa [Real.dist_eq, hψ_s0, sub_zero,
        abs_of_nonneg (hnn _ ⟨hs0δ_Icc.1, hs0δ_Icc.2.trans htT⟩)] at hdist
    have hmono := power_ode_monotone_aux hθ hcont hderiv hs0δ_Icc.1 hs0δ_lt_t.le htT
      fun r hr ↦ hpos_gt r ⟨by linarith [hr.1], hr.2⟩
    have hle_M : ψ (s₀ + δ) ^ (-θ) < M := by
      dsimp only [M]
      linarith [mul_le_mul_of_nonneg_left hs0δ_lt_t.le (by positivity : 0 ≤ θ * κ)]
    have hlt := Real.rpow_lt_rpow_of_neg (hpos_gt (s₀ + δ) ⟨by linarith, hs0δ_lt_t.le⟩)
      hψ_lt_η (neg_lt_zero.mpr hθ)
    rw [show η ^ (-θ) = M by dsimp only [η]; rw [← Real.rpow_mul hM_pos.le,
      show -1 / θ * -θ = 1 by field_simp [hθ.ne'], Real.rpow_one]] at hlt
    linarith
  · exact hpos

/-- Non-singular power-decay comparison bound: if $\psi$ is continuous and nonnegative on $[0, T]$
with $\psi'(s) \le -\kappa\,\psi(s)^{1 + \theta}$ ($\theta, \kappa > 0$) wherever $\psi(s) > 0$ on
$(0, T)$, then $\psi(t) \le (\psi(0)^{-\theta} + \theta \kappa t)^{-1 / \theta}$ when $\psi(t) > 0$.
-/
theorem power_ode_decay_le_of_pos {T θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T)) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s)
    (hderiv : ∀ s ∈ Ioo 0 T, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hψt : 0 < ψ t) :
    ψ t ≤ (ψ 0 ^ (-θ) + θ * κ * t) ^ (-1 / θ) := by
  have hpos := power_ode_pos_backward hθ hκ hcont hnn hderiv htT hψt
  have hmono := power_ode_monotone_aux hθ hcont hderiv le_rfl ht0 htT hpos
  have hbase_pos : 0 < ψ 0 ^ (-θ) + θ * κ * t :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hpos 0 ⟨le_rfl, ht0⟩) _) (by positivity)
  have hrpow := Real.rpow_le_rpow_of_nonpos hbase_pos
    (show ψ 0 ^ (-θ) + θ * κ * t ≤ ψ t ^ (-θ) by linarith)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le)
  rwa [← Real.rpow_mul hψt.le, show -θ * (-1 / θ) = 1 by field_simp [hθ.ne'],
    Real.rpow_one] at hrpow

/-- Initial-data-free power-decay bound $\psi(t) \le (\theta \kappa t)^{-1 / \theta}$ for all
$t \in (0, T]$ when $\psi$ is continuous and nonnegative on $[0, T]$ with
$\psi'(s) \le -\kappa\,\psi(s)^{1 + \theta}$ ($\theta, \kappa > 0$) wherever $\psi(s) > 0$. -/
theorem power_ode_decay_le {T θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T)) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s)
    (hderiv : ∀ s ∈ Ioo 0 T, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) : ψ t ≤ (θ * κ * t) ^ (-1 / θ) := by
  rcases eq_or_lt_of_le (hnn t ⟨ht0.le, htT⟩) with h0 | hψt
  · rw [← h0]; positivity
  · have hns := power_ode_decay_le_of_pos hθ hκ hcont hnn hderiv ht0.le htT hψt
    have hψ0_nn : 0 ≤ ψ 0 ^ (-θ) := Real.rpow_nonneg (hnn 0 ⟨le_rfl, ht0.le.trans htT⟩) _
    exact hns.trans <| Real.rpow_le_rpow_of_nonpos (by positivity : 0 < θ * κ * t)
      (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le)

/-- Non-singular power-decay bound when $\psi$ has derivative $\psi'$ everywhere on $(0, T)$. -/
theorem power_ode_decay_le_of_pos_of_hasDerivAt {T θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ψ ψ' : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T)) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt ψ (ψ' s) s)
    (hle : ∀ s ∈ Ioo 0 T, ψ' s ≤ -κ * ψ s ^ (1 + θ))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hψt : 0 < ψ t) :
    ψ t ≤ (ψ 0 ^ (-θ) + θ * κ * t) ^ (-1 / θ) :=
  power_ode_decay_le_of_pos hθ hκ hcont hnn (fun s hs _ ↦ ⟨ψ' s, hd s hs, hle s hs⟩) ht0 htT hψt

/-- Initial-data-free power-decay bound when $\psi$ has derivative $\psi'$ everywhere on $(0, T)$.
-/
theorem power_ode_decay_le_of_hasDerivAt {T θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ψ ψ' : ℝ → ℝ} (hcont : ContinuousOn ψ (Icc 0 T)) (hnn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt ψ (ψ' s) s)
    (hle : ∀ s ∈ Ioo 0 T, ψ' s ≤ -κ * ψ s ^ (1 + θ))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) : ψ t ≤ (θ * κ * t) ^ (-1 / θ) :=
  power_ode_decay_le hθ hκ hcont hnn (fun s hs _ ↦ ⟨ψ' s, hd s hs, hle s hs⟩) ht0 htT
end PowerDecayODE
section CarlenKusuokaStroock
variable {E : Type*} [MeasurableSpace E]
private lemma abs_integral_mul_le_sqrt_mul_sqrt {μ : Measure E} {u v : E → ℝ}
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have h_mem : ∀ {f : E → ℝ}, Integrable (fun x ↦ f x ^ 2) μ → MemLp (fun x ↦ |f x|) 2 μ :=
    fun {f} hf2 ↦ (memLp_two_iff_integrable_sq <|
      (show (fun x ↦ |f x|) = fun x ↦ Real.sqrt (f x ^ 2) from
        funext fun x ↦ (Real.sqrt_sq_eq_abs (f x)).symm) ▸
      Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hf2)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (h_mem hu2) (h_mem hv2)
  simp only [sq_abs] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg (u x))] at h1
  exact (abs_integral_le_integral_abs.trans_eq (by simp_rw [abs_mul])).trans h1

/-- Forward Carlen–Kusuoka–Stroock $L^1 \to L^2$ squared norm decay under a Nash inequality of
dimension $\nu > 0$ and constant $C_{\mathrm{N}} > 0$ on $C_{\mathrm{set}}$. -/
theorem integral_sq_le_sq_nashL1ToL2Factor {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C_N : ℝ} {P : ℝ → (E → ℝ) → E → ℝ}
    (hν : 0 < ν) (hCN : 0 < C_N) (hNash : SatisfiesNashInequality μ ℰ C_set ν C_N)
    (hpres : ∀ s, 0 ≤ s → ∀ g ∈ C_set, P s g ∈ C_set) (hl1_int : ∀ g ∈ C_set, Integrable g μ)
    (hl1_contr : ∀ s, 0 ≤ s → ∀ g ∈ C_set, ∫ x, |P s g x| ∂μ ≤ ∫ x, |g x| ∂μ)
    (hcont : ∀ g ∈ C_set, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Ici 0))
    (hdiss : ∀ g ∈ C_set, ∀ s, 0 < s →
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ C_set) {t : ℝ} (ht : 0 < t) :
    ∫ x, P t f x ^ 2 ∂μ ≤ nashL1ToL2Factor ν C_N t ^ 2 * (∫ x, |f x| ∂μ) ^ 2 := by
  let I₁ : ℝ := ∫ x, |f x| ∂μ
  rcases eq_or_lt_of_le (integral_nonneg (μ := μ) fun x ↦ abs_nonneg (f x)) with hI₁0 | hI₁_pos
  · have hPtf_abs_int : Integrable (fun x ↦ |P t f x|) μ := (hl1_int _ (hpres t ht.le f hf)).norm
    have hPtf_l1_eq : ∫ x, |P t f x| ∂μ = 0 :=
      le_antisymm ((hl1_contr t ht.le f hf).trans_eq hI₁0.symm)
        (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae_abs := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hPtf_abs_int).mp
      hPtf_l1_eq
    have hae_sq : (fun x ↦ P t f x ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hae_abs] with x hx; simp [abs_eq_zero.mp hx]
    change ∫ x, P t f x ^ 2 ∂μ ≤ nashL1ToL2Factor ν C_N t ^ 2 * I₁ ^ 2
    rw [integral_eq_zero_of_ae hae_sq, show I₁ = 0 from hI₁0.symm]; simp
  · let ψ : ℝ → ℝ := fun s ↦ ∫ x, P s f x ^ 2 ∂μ
    let θ : ℝ := 2 / ν; let κ : ℝ := 2 / (C_N * I₁ ^ (4 / ν))
    have hθ_pos : 0 < θ := by positivity
    have hI₁_rpow_pos : 0 < I₁ ^ (4 / ν) := Real.rpow_pos_of_pos hI₁_pos _
    have hκ_pos : 0 < κ := div_pos two_pos (mul_pos hCN hI₁_rpow_pos)
    have hψ_deriv : ∀ s ∈ Ioo 0 t, 0 < ψ s → ∃ d, HasDerivAt ψ d s ∧ d ≤ -κ * ψ s ^ (1 + θ) := by
      intro s hs hψs; obtain ⟨d, hd, hd_le⟩ := hdiss f hf s hs.1
      refine ⟨d, hd, hd_le.trans ?_⟩
      have hPsf_l1_nn : 0 ≤ ∫ x, |P s f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      have hPsf_rpow : (∫ x, |P s f x| ∂μ) ^ (4 / ν) ≤ I₁ ^ (4 / ν) :=
        Real.rpow_le_rpow hPsf_l1_nn (hl1_contr s hs.1.le f hf) (by positivity)
      have hN_s := hNash (P s f) (hpres s hs.1.le f hf)
      have hℰ_pos : 0 < C_N * ℰ (P s f) (P s f) := by
        by_contra hnp; push Not at hnp
        have hrhs_np := mul_nonpos_of_nonpos_of_nonneg hnp (Real.rpow_nonneg hPsf_l1_nn (4 / ν))
        linarith [Real.rpow_pos_of_pos hψs (1 + 2 / ν)]
      have hstep : ψ s ^ (1 + θ) ≤ (C_N * I₁ ^ (4 / ν)) * ℰ (P s f) (P s f) :=
        hN_s.trans <| (mul_le_mul_of_nonneg_left hPsf_rpow hℰ_pos.le).trans_eq (by ring)
      have hdiv : ψ s ^ (1 + θ) / (C_N * I₁ ^ (4 / ν)) ≤ ℰ (P s f) (P s f) :=
        (div_le_iff₀ (mul_pos hCN hI₁_rpow_pos)).mpr (by linarith)
      dsimp only [κ]
      linarith [show 2 * (ψ s ^ (1 + θ) / (C_N * I₁ ^ (4 / ν))) =
        (2 / (C_N * I₁ ^ (4 / ν))) * ψ s ^ (1 + θ) by ring]
    have hode := power_ode_decay_le hθ_pos hκ_pos ((hcont f hf).mono Icc_subset_Ici_self)
      (fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hψ_deriv ht le_rfl
    change ψ t ≤ nashL1ToL2Factor ν C_N t ^ 2 * I₁ ^ 2
    refine hode.trans_eq ?_
    have h1 : -1 / θ = -(ν / 2) := by dsimp only [θ]; field_simp [hν.ne']
    have hbase_eq : θ * κ * t = (4 * t / (ν * C_N)) * I₁ ^ (-(4 / ν)) := by
      dsimp only [θ, κ]; rw [Real.rpow_neg hI₁_pos.le]
      field_simp [hν.ne', hCN.ne', hI₁_rpow_pos.ne']; ring
    have h4t_pos : 0 < 4 * t / (ν * C_N) := by positivity
    have hexp_I1 : -(4 / ν) * -(ν / 2) = ((2 : ℕ) : ℝ) := by push_cast; field_simp [hν.ne']; ring
    rw [h1, hbase_eq, Real.mul_rpow h4t_pos.le (Real.rpow_nonneg hI₁_pos.le _),
      ← Real.rpow_mul hI₁_pos.le, hexp_I1, Real.rpow_natCast, Real.rpow_neg h4t_pos.le,
      ← Real.inv_rpow h4t_pos.le, inv_div, nashL1ToL2Factor_apply,
      ← Real.rpow_natCast (x := (ν * C_N / (4 * t)) ^ (ν / 4)), ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring

/-- Forward Carlen–Kusuoka–Stroock Theorem, Part (a) ($L^1 \to L^2$ ultracontractivity):
$\bigl(\int_E (P_t f)^2\,\mathrm{d}\mu\bigr)^{1/2} \le M_{1 \to 2}(\nu, C_{\mathrm{N}}, t)\,
\int_E |f|\,\mathrm{d}\mu$ for every $f \in C_{\mathrm{set}}$ and $t > 0$. -/
theorem sqrt_integral_sq_le_nashL1ToL2Factor {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C_N : ℝ} {P : ℝ → (E → ℝ) → E → ℝ}
    (hν : 0 < ν) (hCN : 0 < C_N) (hNash : SatisfiesNashInequality μ ℰ C_set ν C_N)
    (hpres : ∀ s, 0 ≤ s → ∀ g ∈ C_set, P s g ∈ C_set) (hl1_int : ∀ g ∈ C_set, Integrable g μ)
    (hl1_contr : ∀ s, 0 ≤ s → ∀ g ∈ C_set, ∫ x, |P s g x| ∂μ ≤ ∫ x, |g x| ∂μ)
    (hcont : ∀ g ∈ C_set, ContinuousOn (fun s ↦ ∫ x, P s g x ^ 2 ∂μ) (Ici 0))
    (hdiss : ∀ g ∈ C_set, ∀ s, 0 < s →
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r g x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s g) (P s g))
    {f : E → ℝ} (hf : f ∈ C_set) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (∫ x, P t f x ^ 2 ∂μ) ≤ nashL1ToL2Factor ν C_N t * ∫ x, |f x| ∂μ := by
  have hsq := integral_sq_le_sq_nashL1ToL2Factor hν hCN hNash hpres hl1_int hl1_contr hcont hdiss
    hf ht
  rw [← mul_pow] at hsq
  exact (Real.sqrt_le_sqrt hsq).trans_eq <| Real.sqrt_sq <|
    mul_nonneg (nashL1ToL2Factor_nonneg hν.le hCN.le ht.le) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Forward Carlen–Kusuoka–Stroock Theorem, Part (b) ($L^1 \to L^\infty$ bilinear duality bound):
$\bigl|\int_E (P_t f)\,g\,\mathrm{d}\mu\bigr| \le M_{1 \to \infty}(\nu, C_{\mathrm{N}}, t)\,
\bigl(\int_E |f|\,\mathrm{d}\mu\bigr)\bigl(\int_E |g|\,\mathrm{d}\mu\bigr)$ for $f, g \in
C_{\mathrm{set}}$ and $t > 0$. -/
theorem abs_integral_mul_le_nashUltracontractiveFactor {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ}
    {C_set : Set (E → ℝ)} {ν C_N : ℝ} {P : ℝ → (E → ℝ) → E → ℝ}
    (hν : 0 < ν) (hCN : 0 < C_N) (hNash : SatisfiesNashInequality μ ℰ C_set ν C_N)
    (hpres : ∀ s, 0 ≤ s → ∀ h ∈ C_set, P s h ∈ C_set)
    (hsemi : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ h ∈ C_set, P (r + s) h = P r (P s h))
    (hsymm : ∀ s, 0 ≤ s → ∀ u ∈ C_set, ∀ v ∈ C_set,
      ∫ x, P s u x * v x ∂μ = ∫ x, u x * P s v x ∂μ)
    (hl1_int : ∀ h ∈ C_set, Integrable h μ)
    (hl2_int : ∀ h ∈ C_set, Integrable (fun x ↦ h x ^ 2) μ)
    (hl1_contr : ∀ s, 0 ≤ s → ∀ h ∈ C_set, ∫ x, |P s h x| ∂μ ≤ ∫ x, |h x| ∂μ)
    (hcont : ∀ h ∈ C_set, ContinuousOn (fun s ↦ ∫ x, P s h x ^ 2 ∂μ) (Ici 0))
    (hdiss : ∀ h ∈ C_set, ∀ s, 0 < s →
      ∃ d, HasDerivAt (fun r ↦ ∫ x, P r h x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s h) (P s h))
    {f g : E → ℝ} (hf : f ∈ C_set) (hg : g ∈ C_set) {t : ℝ} (ht : 0 < t) :
    |∫ x, P t f x * g x ∂μ| ≤
      nashUltracontractiveFactor ν C_N t * (∫ x, |f x| ∂μ) * (∫ x, |g x| ∂μ) := by
  have hth : 0 < t / 2 := half_pos ht
  have hPf : P (t / 2) f ∈ C_set := hpres (t / 2) hth.le f hf
  have hPg : P (t / 2) g ∈ C_set := hpres (t / 2) hth.le g hg
  have hPt_eq : P t f = P (t / 2) (P (t / 2) f) := by
    conv_lhs => rw [← add_halves t]
    exact hsemi (t / 2) (t / 2) hth.le hth.le f hf
  rw [hPt_eq, hsymm (t / 2) hth.le (P (t / 2) f) hPf g hg]
  calc |∫ x, P (t / 2) f x * P (t / 2) g x ∂μ|
      ≤ Real.sqrt (∫ x, P (t / 2) f x ^ 2 ∂μ) * Real.sqrt (∫ x, P (t / 2) g x ^ 2 ∂μ) :=
        abs_integral_mul_le_sqrt_mul_sqrt (hl2_int _ hPf) (hl2_int _ hPg)
    _ ≤ (nashL1ToL2Factor ν C_N (t / 2) * ∫ x, |f x| ∂μ) *
          (nashL1ToL2Factor ν C_N (t / 2) * ∫ x, |g x| ∂μ) :=
        mul_le_mul
          (sqrt_integral_sq_le_nashL1ToL2Factor hν hCN hNash hpres hl1_int hl1_contr hcont hdiss hf
            hth)
          (sqrt_integral_sq_le_nashL1ToL2Factor hν hCN hNash hpres hl1_int hl1_contr hcont hdiss hg
            hth)
          (Real.sqrt_nonneg _)
          (mul_nonneg (nashL1ToL2Factor_nonneg hν.le hCN.le hth.le)
            (integral_nonneg fun _ ↦ abs_nonneg _))
    _ = nashL1ToL2Factor ν C_N (t / 2) ^ 2 * (∫ x, |f x| ∂μ) * (∫ x, |g x| ∂μ) := by ring
    _ = nashUltracontractiveFactor ν C_N t * (∫ x, |f x| ∂μ) * (∫ x, |g x| ∂μ) := by
        rw [sq_nashL1ToL2Factor_half hν hCN ht]

/-- Forward Carlen–Kusuoka–Stroock Theorem, Part (c) (pointwise transition-density bound from
half-time Chapman–Kolmogorov factorization). -/
theorem abs_transition_density_le_nashUltracontractiveFactor {μ : Measure E}
    {p_t p_half : E → E → ℝ} {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t)
    {x y : E} (hck : p_t x y = ∫ z, p_half x z * p_half y z ∂μ)
    (hx_int : Integrable (fun z ↦ p_half x z ^ 2) μ)
    (hy_int : Integrable (fun z ↦ p_half y z ^ 2) μ)
    (hx_le : Real.sqrt (∫ z, p_half x z ^ 2 ∂μ) ≤ nashL1ToL2Factor ν C_N (t / 2))
    (hy_le : Real.sqrt (∫ z, p_half y z ^ 2 ∂μ) ≤ nashL1ToL2Factor ν C_N (t / 2)) :
    |p_t x y| ≤ nashUltracontractiveFactor ν C_N t := by
  rw [hck]
  calc |∫ z, p_half x z * p_half y z ∂μ|
      ≤ Real.sqrt (∫ z, p_half x z ^ 2 ∂μ) * Real.sqrt (∫ z, p_half y z ^ 2 ∂μ) :=
        abs_integral_mul_le_sqrt_mul_sqrt hx_int hy_int
    _ ≤ nashL1ToL2Factor ν C_N (t / 2) * nashL1ToL2Factor ν C_N (t / 2) :=
        mul_le_mul hx_le hy_le (Real.sqrt_nonneg _)
          (nashL1ToL2Factor_nonneg hν.le hCN.le (half_pos ht).le)
    _ = nashL1ToL2Factor ν C_N (t / 2) ^ 2 := (sq _).symm
    _ = nashUltracontractiveFactor ν C_N t := sq_nashL1ToL2Factor_half hν hCN ht

/-- On-diagonal specialization of the Chapman–Kolmogorov transition-density bound. -/
theorem diag_transition_density_le_nashUltracontractiveFactor {μ : Measure E}
    {p_t p_half : E → E → ℝ} {ν C_N t : ℝ} (hν : 0 < ν) (hCN : 0 < C_N) (ht : 0 < t)
    {x : E} (hck : p_t x x = ∫ z, p_half x z ^ 2 ∂μ)
    (hx_int : Integrable (fun z ↦ p_half x z ^ 2) μ)
    (hx_le : Real.sqrt (∫ z, p_half x z ^ 2 ∂μ) ≤ nashL1ToL2Factor ν C_N (t / 2)) :
    p_t x x ≤ nashUltracontractiveFactor ν C_N t :=
  (le_abs_self _).trans <| abs_transition_density_le_nashUltracontractiveFactor hν hCN ht
    (hck.trans (integral_congr_ae (ae_of_all _ fun _ ↦ sq _))) hx_int hx_int hx_le hx_le

/-- Converse Carlen–Kusuoka–Stroock Theorem: ultracontractive quadratic decay
$\int u\,(P_t u)\,\mathrm{d}\mu \le M\,t^{-\nu / 2}(\int |u|\,\mathrm{d}\mu)^2$ ($\nu, M > 0$) and
linear short-time energy control $\int u^2\,\mathrm{d}\mu - \int u\,(P_t u)\,\mathrm{d}\mu \le
t\,\mathcal{E}(u, u)$ imply `ProbabilityTheory.SatisfiesNashInequality` with constant
`ProbabilityTheory.converseNashConst` $\nu$ $M$. -/
theorem satisfiesNashInequality_of_ultracontractive {μ : Measure E}
    {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {C_set : Set (E → ℝ)} {P : ℝ → (E → ℝ) → E → ℝ}
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) (hℰ : ∀ u ∈ C_set, 0 ≤ ℰ u u)
    (hultra : ∀ u ∈ C_set, ∀ t, 0 < t →
      ∫ x, u x * P t u x ∂μ ≤ M * t ^ (-ν / 2) * (∫ x, |u x| ∂μ) ^ 2)
    (henergy : ∀ u ∈ C_set, ∀ t, 0 < t →
      (∫ x, u x ^ 2 ∂μ) - (∫ x, u x * P t u x ∂μ) ≤ t * ℰ u u) :
    SatisfiesNashInequality μ ℰ C_set ν (converseNashConst ν M) := by
  intro u hu
  let I₂ : ℝ := ∫ x, u x ^ 2 ∂μ; let I₁ : ℝ := ∫ x, |u x| ∂μ; let E_u : ℝ := ℰ u u
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hEu_nn : 0 ≤ E_u := hℰ u hu
  have hsum : ∀ t, 0 < t → I₂ ≤ t * E_u + M * I₁ ^ 2 * t ^ (-ν / 2) := fun t ht ↦ by
    linarith [hultra u hu t ht, henergy u hu t ht]
  rcases eq_or_lt_of_le hI₂_nn with hI₂0 | hI₂_pos
  · change I₂ ^ (1 + 2 / ν) ≤ converseNashConst ν M * E_u * I₁ ^ (4 / ν)
    rw [← hI₂0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (converseNashConst_pos hν hM).le hEu_nn)
      (Real.rpow_nonneg hI₁_nn _)
  · have hI₁_pos : 0 < I₁ := by
      rcases eq_or_lt_of_le hI₁_nn with hI₁0 | hpos
      · exfalso
        let t₀ : ℝ := I₂ / (2 * (E_u + 1))
        have hb := hsum t₀ (div_pos hI₂_pos (by positivity))
        rw [← hI₁0, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] at hb
        have hlt : t₀ * E_u < I₂ := by
          dsimp only [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · exact hpos
    have hEu_pos : 0 < E_u := by
      rcases eq_or_lt_of_le hEu_nn with hEu0 | hpos
      · exfalso
        let B : ℝ := 2 * M * I₁ ^ 2 / I₂; have hB_pos : 0 < B := by positivity
        let t₁ : ℝ := B ^ (2 / ν)
        have hb := hsum t₁ (Real.rpow_pos_of_pos hB_pos _)
        rw [← hEu0, mul_zero, zero_add, show t₁ ^ (-ν / 2) = B⁻¹ by
          dsimp only [t₁]; rw [← Real.rpow_mul hB_pos.le,
            show (2 / ν) * (-ν / 2) = -1 by field_simp [hν.ne'], Real.rpow_neg_one]] at hb
        linarith [show M * I₁ ^ 2 * B⁻¹ = I₂ / 2 by
          dsimp only [B]; field_simp [hM.ne', hI₁_pos.ne', hI₂_pos.ne']]
      · exact hpos
    let A : ℝ := ν * M * I₁ ^ 2 / (2 * E_u); have hA_pos : 0 < A := by positivity
    let t_star : ℝ := A ^ (2 / (ν + 2))
    have ht_star_pos : 0 < t_star := Real.rpow_pos_of_pos hA_pos _
    have hbal : M * I₁ ^ 2 * t_star ^ (-ν / 2) = (2 / ν) * t_star * E_u := by
      have hpow : t_star ^ (-ν / 2) = t_star * A⁻¹ := by
        dsimp only [t_star]
        rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_neg_one A, ← Real.rpow_add hA_pos]
        congr 1; have hν2 : ν + 2 ≠ 0 := by positivity
        field_simp [hν2]; ring
      rw [hpow]; dsimp only [A]; field_simp [hν.ne', hM.ne', hI₁_pos.ne', hEu_pos.ne']
    have hb_star : I₂ ≤ (1 + 2 / ν) * t_star * E_u := by
      have hb := hsum t_star ht_star_pos; rw [hbal] at hb; linarith
    have hrpow := Real.rpow_le_rpow hI₂_nn hb_star (by positivity : 0 ≤ 1 + 2 / ν)
    change I₂ ^ (1 + 2 / ν) ≤ converseNashConst ν M * E_u * I₁ ^ (4 / ν)
    refine hrpow.trans_eq ?_
    have hc1_pos : 0 < 1 + 2 / ν := by positivity
    rw [Real.mul_rpow (mul_nonneg hc1_pos.le ht_star_pos.le) hEu_pos.le,
      Real.mul_rpow hc1_pos.le ht_star_pos.le]
    have ht_pow : t_star ^ (1 + 2 / ν) = A ^ (2 / ν) := by
      dsimp only [t_star]; rw [← Real.rpow_mul hA_pos.le]; congr 1
      have hν2 : ν + 2 ≠ 0 := by positivity
      field_simp [hν.ne', hν2]
    have hA_pow : A ^ (2 / ν) = (ν / 2) ^ (2 / ν) * M ^ (2 / ν) * I₁ ^ (4 / ν) *
        E_u ^ (-(2 / ν)) := by
      have hA_eq : A = (ν / 2) * M * I₁ ^ 2 * E_u⁻¹ := by
        dsimp only [A]; field_simp [hEu_pos.ne']
      rw [hA_eq, Real.mul_rpow (by positivity) (inv_nonneg.mpr hEu_pos.le),
        Real.mul_rpow (by positivity) (sq_nonneg I₁), Real.mul_rpow (by positivity) hM.le,
        ← Real.rpow_natCast I₁ 2, ← Real.rpow_mul hI₁_pos.le,
        show ((2 : ℕ) : ℝ) * (2 / ν) = 4 / ν by push_cast; ring,
        Real.inv_rpow hEu_pos.le, ← Real.rpow_neg hEu_pos.le]
    have hEu_comb : E_u ^ (-(2 / ν)) * E_u ^ (1 + 2 / ν) = E_u := by
      rw [← Real.rpow_add hEu_pos, show -(2 / ν) + (1 + 2 / ν) = 1 by ring, Real.rpow_one]
    have hconst_comb : (1 + 2 / ν) ^ (1 + 2 / ν) * (ν / 2) ^ (2 / ν) =
        (1 + 2 / ν) * (1 + ν / 2) ^ (2 / ν) := by
      rw [Real.rpow_add hc1_pos, Real.rpow_one, mul_assoc,
        ← Real.mul_rpow hc1_pos.le (by positivity),
        show (1 + 2 / ν) * (ν / 2) = 1 + ν / 2 by field_simp [hν.ne']; ring]
    rw [ht_pow, hA_pow, converseNashConst_apply]
    linear_combination M ^ (2 / ν) * I₁ ^ (4 / ν) * E_u * hconst_comb +
      (1 + 2 / ν) ^ (1 + 2 / ν) * (ν / 2) ^ (2 / ν) * M ^ (2 / ν) * I₁ ^ (4 / ν) * hEu_comb
end CarlenKusuokaStroock
section PoissonDissipationAndWitnesses
section GeneralPoissonDissipation
variable {E : Type*} [MeasurableSpace E]

/-- $L^2(\mu)$-symmetry of `ProbabilityTheory.markovStepOp` for a $\mu$-reversible Markov transition
kernel $\kappa$ on a finite measure space $(E, \mu)$. -/
theorem integral_markovStepOp_mul_eq (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] (hrev : κ.IsReversible μ) {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    ∫ x, markovStepOp κ f x * g x ∂μ = ∫ x, f x * markovStepOp κ g x ∂μ := by
  have hg1 := jumpDirichletForm_compProd_eq_integral_sub_stepOp μ κ hrev hf hg
  have hg2 := jumpDirichletForm_compProd_eq_integral_sub_stepOp μ κ hrev hg hf
  have hcomm := jumpDirichletForm_comm (μ.compProd κ) f g
  have h1 : ∫ x, f x * (g x - markovStepOp κ g x) ∂μ =
      (∫ x, f x * g x ∂μ) - ∫ x, f x * markovStepOp κ g x ∂μ := by
    have hpt : (fun x ↦ f x * (g x - markovStepOp κ g x)) =
        fun x ↦ (f * g) x - (f * markovStepOp κ g) x := by ext x; simp only [Pi.mul_apply]; ring
    rw [hpt, integral_sub (hf.mul hg).integrable_finite
      (hf.mul (isBoundedMeasurable_markovStepOp κ hg)).integrable_finite]
    rfl
  have h2 : ∫ x, g x * (f x - markovStepOp κ f x) ∂μ =
      (∫ x, f x * g x ∂μ) - ∫ x, markovStepOp κ f x * g x ∂μ := by
    have hpt : (fun x ↦ g x * (f x - markovStepOp κ f x)) =
        fun x ↦ (f * g) x - (markovStepOp κ f * g) x := by ext x; simp only [Pi.mul_apply]; ring
    rw [hpt, integral_sub (hf.mul hg).integrable_finite
      ((isBoundedMeasurable_markovStepOp κ hf).mul hg).integrable_finite]
    rfl
  linarith

private lemma exists_local_bound_poissonSemigroup (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (t₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : ℝ, s ∈ Metric.ball t₀ 1 → ∀ x : E, |poissonSemigroup κ s f x| ≤ B) ∧
      (∀ s : ℝ, s ∈ Metric.ball t₀ 1 → ∀ x : E,
        |markovDiffGenerator κ (poissonSemigroup κ s f) x| ≤ 2 * B) := by
  obtain ⟨M, hM⟩ := hf.exists_abs_le; let M' : ℝ := max M 0
  have hM0 : 0 ≤ M' := le_max_right M 0
  have hfM : ∀ x, |f x| ≤ M' := fun x ↦ (hM x).trans (le_max_left M 0)
  let B : ℝ := M' * Real.exp (2 * (|t₀| + 1)); have hB_nn : 0 ≤ B := by positivity
  have hu_bdd : ∀ s ∈ Metric.ball t₀ 1, ∀ x : E, |poissonSemigroup κ s f x| ≤ B := by
    intro s hs x; rw [Metric.mem_ball, Real.dist_eq] at hs
    have htr : |s| ≤ |s - t₀| + |t₀| := by simpa using abs_add_le (s - t₀) t₀
    have hexp : Real.exp (|s| - s) ≤ Real.exp (2 * (|t₀| + 1)) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs s])
    exact (abs_poissonSemigroup_le_exp κ s hfM x).trans (mul_le_mul_of_nonneg_left hexp hM0)
  refine ⟨B, hB_nn, hu_bdd, fun s hs x ↦ ?_⟩
  rw [markovDiffGenerator_apply]
  exact (abs_sub _ _).trans (by linarith [abs_markovStepOp_le κ (hu_bdd s hs) x, hu_bdd s hs x])

private lemma hasDerivAt_integral_ball {μ : Measure E} [IsFiniteMeasure μ]
    {F F' : ℝ → E → ℝ} {t₀ C : ℝ}
    (hF_bm : ∀ s, IsBoundedMeasurable (F s)) (hF'_bm : IsBoundedMeasurable (F' t₀))
    (hbound : ∀ x, ∀ s ∈ Metric.ball t₀ 1, |F' s x| ≤ C)
    (hdiff : ∀ x, ∀ s ∈ Metric.ball t₀ 1, HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x, F s x ∂μ) (∫ x, F' t₀ x ∂μ) t₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ (hF_bm s).measurable.aestronglyMeasurable)
    (hF_bm t₀).integrable_finite hF'_bm.measurable.aestronglyMeasurable
    (ae_of_all _ fun x s hs ↦ (Real.norm_eq_abs _).trans_le (hbound x s hs))
    (integrable_const C) (ae_of_all _ hdiff)).2

private lemma integral_diffGenerator_symm (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] (hrev : κ.IsReversible μ) {u v : E → ℝ}
    (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    ∫ x, markovDiffGenerator κ u x * v x ∂μ = ∫ x, u x * markovDiffGenerator κ v x ∂μ := by
  have hg1 := jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev hu hv
  have hg2 := jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev hv hu
  have hcomm := jumpDirichletForm_comm (μ.compProd κ) u v
  have hc : ∫ x, v x * markovDiffGenerator κ u x ∂μ = ∫ x, markovDiffGenerator κ u x * v x ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  linarith

/-- $L^2(\mu)$-symmetry of `ProbabilityTheory.poissonSemigroup` for any $\mu$-reversible Markov
kernel $\kappa$ on a finite measure space $(E, \mu)$ and all $t \in \mathbb{R}$. -/
theorem integral_poissonSemigroup_mul_eq (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] (hrev : κ.IsReversible μ) (t : ℝ) {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    ∫ x, poissonSemigroup κ t f x * g x ∂μ = ∫ x, f x * poissonSemigroup κ t g x ∂μ := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ x, poissonSemigroup κ s f x * poissonSemigroup κ (t - s) g x ∂μ
  have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ 0 r := fun r ↦ by
    obtain ⟨B₁, hB₁, hu1, hLu1⟩ := exists_local_bound_poissonSemigroup κ hf r
    obtain ⟨B₂, _, hu2, hLu2⟩ := exists_local_bound_poissonSemigroup κ hg (t - r)
    have hsub_ball : ∀ s ∈ Metric.ball r 1, t - s ∈ Metric.ball (t - r) 1 := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
      rwa [show t - s - (t - r) = -(s - r) by ring, abs_neg]
    have huf_bm : ∀ s, IsBoundedMeasurable (poissonSemigroup κ s f) :=
      fun s ↦ isBoundedMeasurable_poissonSemigroup κ s hf
    have hug_bm : ∀ s, IsBoundedMeasurable (poissonSemigroup κ (t - s) g) :=
      fun s ↦ isBoundedMeasurable_poissonSemigroup κ (t - s) hg
    have hd := hasDerivAt_integral_ball (μ := μ)
      (F := fun s x ↦ poissonSemigroup κ s f x * poissonSemigroup κ (t - s) g x)
      (F' := fun s x ↦
        (markovDiffGenerator κ (poissonSemigroup κ s f) * poissonSemigroup κ (t - s) g) x -
          (poissonSemigroup κ s f * markovDiffGenerator κ (poissonSemigroup κ (t - s) g)) x)
      (t₀ := r) (C := 2 * B₁ * B₂ + 2 * B₁ * B₂)
      (fun s ↦ (huf_bm s).mul (hug_bm s))
      (((isBoundedMeasurable_markovDiffGenerator κ (huf_bm r)).mul (hug_bm r)).sub
        ((huf_bm r).mul (isBoundedMeasurable_markovDiffGenerator κ (hug_bm r))))
      (fun x s hs ↦ by
        have hts := hsub_ball s hs
        have hm1 : |markovDiffGenerator κ (poissonSemigroup κ s f) x *
            poissonSemigroup κ (t - s) g x| ≤ 2 * B₁ * B₂ := by
          rw [abs_mul]
          linarith [mul_le_mul (hLu1 s hs x) (hu2 (t - s) hts x) (abs_nonneg _) (by positivity)]
        have hm2 : |poissonSemigroup κ s f x *
            markovDiffGenerator κ (poissonSemigroup κ (t - s) g) x| ≤ 2 * B₁ * B₂ := by
          rw [abs_mul]
          linarith [mul_le_mul (hu1 s hs x) (hLu2 (t - s) hts x) (abs_nonneg _) hB₁]
        exact (abs_sub _ _).trans (add_le_add hm1 hm2))
      (fun x s _ ↦ ((hasDerivAt_poissonSemigroup_comm κ hf s x).mul
        (hasDerivAt_poissonSemigroup_sub κ hg t s x)).congr_deriv (by simp [Pi.mul_apply]; ring))
    refine hd.congr_deriv ?_
    rw [integral_sub
      ((isBoundedMeasurable_markovDiffGenerator κ (huf_bm r)).mul (hug_bm r)).integrable_finite
      ((huf_bm r).mul (isBoundedMeasurable_markovDiffGenerator κ (hug_bm r))).integrable_finite]
    exact sub_eq_zero.mpr (integral_diffGenerator_symm μ κ hrev (huf_bm r) (hug_bm r))
  have hd : Differentiable ℝ Φ := fun r ↦ (hΦ_deriv r).differentiableAt
  have hm := monotone_of_deriv_nonneg hd fun r ↦ by rw [(hΦ_deriv r).deriv]
  have ha := antitone_of_deriv_nonpos hd fun r ↦ by rw [(hΦ_deriv r).deriv]
  have h0t : Φ t = Φ 0 := by
    rcases le_total t 0 with h | h
    · exact le_antisymm (hm h) (ha h)
    · exact le_antisymm (ha h) (hm h)
  dsimp only [Φ] at h0t; rw [sub_self, sub_zero] at h0t
  have hl : (fun x ↦ poissonSemigroup κ t f x * poissonSemigroup κ 0 g x) =
      fun x ↦ poissonSemigroup κ t f x * g x :=
    funext fun x ↦ by rw [poissonSemigroup_zero_time κ hg.measurable x]
  have hr : (fun x ↦ poissonSemigroup κ 0 f x * poissonSemigroup κ t g x) =
      fun x ↦ f x * poissonSemigroup κ t g x :=
    funext fun x ↦ by rw [poissonSemigroup_zero_time κ hf.measurable x]
  rwa [hl, hr] at h0t

/-- Exact $L^2(\mu)$ energy dissipation identity for the rate-$1$ Poisson-continuized semigroup of a
$\mu$-reversible Markov kernel $\kappa$ on a finite measure space:
$\frac{\mathrm{d}}{\mathrm{d}s}\bigl(\int_E (\mathcal{P}_s f)^2\,\mathrm{d}\mu\bigr)\big|_{s=t}
= -2\,\mathcal{E}_{\mu \otimes_s \kappa}(\mathcal{P}_t f, \mathcal{P}_t f)$. -/
theorem hasDerivAt_integral_sq_poissonSemigroup (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (hrev : κ.IsReversible μ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, poissonSemigroup κ s f x ^ 2 ∂μ)
      (-2 * jumpDirichletForm (μ.compProd κ) (poissonSemigroup κ t f) (poissonSemigroup κ t f))
      t := by
  obtain ⟨B, hB_nn, hu_bdd, hLu_bdd⟩ := exists_local_bound_poissonSemigroup κ hf t
  have hPt_bm : ∀ s, IsBoundedMeasurable (poissonSemigroup κ s f) :=
    fun s ↦ isBoundedMeasurable_poissonSemigroup κ s hf
  have hd_int := hasDerivAt_integral_ball (μ := μ)
    (F := fun s x ↦ poissonSemigroup κ s f x ^ 2)
    (F' := fun s x ↦
      2 * (poissonSemigroup κ s f x * markovDiffGenerator κ (poissonSemigroup κ s f) x))
    (t₀ := t) (C := 4 * B ^ 2) (fun s ↦ (hPt_bm s).pow 2)
    (((hPt_bm t).mul (isBoundedMeasurable_markovDiffGenerator κ (hPt_bm t))).const_mul 2)
    (fun x s hs ↦ by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith [mul_le_mul (hu_bdd s hs x) (hLu_bdd s hs x) (abs_nonneg _) hB_nn,
        show 2 * (B * (2 * B)) = 4 * B ^ 2 by ring])
    (fun x s _ ↦ by
      have hdu := hasDerivAt_poissonSemigroup_comm κ hf s x
      have hprod := hdu.mul hdu
      rw [show ((fun r ↦ poissonSemigroup κ r f x) * fun r ↦ poissonSemigroup κ r f x) =
        fun r ↦ poissonSemigroup κ r f x ^ 2 by ext r; rw [Pi.mul_apply, sq]] at hprod
      exact hprod.congr_deriv (by ring))
  refine hd_int.congr_deriv ?_
  rw [integral_const_mul,
    jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev (hPt_bm t) (hPt_bm t)]
  ring

private lemma hasDerivAt_integral_mul_poissonSemigroup (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (hrev : κ.IsReversible μ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ x, f x * poissonSemigroup κ r f x ∂μ)
      (-jumpDirichletForm (μ.compProd κ)
        (poissonSemigroup κ (s / 2) f) (poissonSemigroup κ (s / 2) f)) s := by
  obtain ⟨B, _, _, hLu_bdd⟩ := exists_local_bound_poissonSemigroup κ hf s
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le; let Mf' : ℝ := max Mf 0
  have hfM : ∀ x, |f x| ≤ Mf' := fun x ↦ (hMf x).trans (le_max_left _ _)
  have hPr_bm : ∀ r, IsBoundedMeasurable (poissonSemigroup κ r f) :=
    fun r ↦ isBoundedMeasurable_poissonSemigroup κ r hf
  have hd_int := hasDerivAt_integral_ball (μ := μ)
    (F := fun r x ↦ f x * poissonSemigroup κ r f x)
    (F' := fun r x ↦ f x * markovDiffGenerator κ (poissonSemigroup κ r f) x)
    (t₀ := s) (C := Mf' * (2 * B)) (fun r ↦ hf.mul (hPr_bm r))
    (hf.mul (isBoundedMeasurable_markovDiffGenerator κ (hPr_bm s)))
    (fun x r hr ↦ by
      rw [abs_mul]; exact mul_le_mul (hfM x) (hLu_bdd r hr x) (abs_nonneg _) (le_max_right _ _))
    (fun x r _ ↦ (hasDerivAt_poissonSemigroup_comm κ hf r x).const_mul (f x))
  refine hd_int.congr_deriv ?_
  have hPs_eq : poissonSemigroup κ s f =
      poissonSemigroup κ (s / 2) (poissonSemigroup κ (s / 2) f) := by
    ext x; rw [← poissonSemigroup_add κ (s / 2) (s / 2) hf x, add_halves]
  have hcomm_gen : markovDiffGenerator κ (poissonSemigroup κ s f) =
      poissonSemigroup κ (s / 2) (markovDiffGenerator κ (poissonSemigroup κ (s / 2) f)) := by
    rw [hPs_eq]; ext x; exact markovDiffGenerator_comm_poissonSemigroup κ (s / 2) (hPr_bm (s / 2)) x
  have huh_bm := hPr_bm (s / 2)
  have hsymm := integral_poissonSemigroup_mul_eq μ κ hrev (s / 2)
    (isBoundedMeasurable_markovDiffGenerator κ huh_bm) hf
  have hcomm_mul : (fun x ↦ f x * poissonSemigroup κ (s / 2)
      (markovDiffGenerator κ (poissonSemigroup κ (s / 2) f)) x) =
      fun x ↦ poissonSemigroup κ (s / 2)
        (markovDiffGenerator κ (poissonSemigroup κ (s / 2) f)) x * f x := by ext x; ring
  have hcomm_mul2 : (fun x ↦ markovDiffGenerator κ (poissonSemigroup κ (s / 2) f) x *
      poissonSemigroup κ (s / 2) f x) =
      fun x ↦ poissonSemigroup κ (s / 2) f x *
        markovDiffGenerator κ (poissonSemigroup κ (s / 2) f) x := by ext x; ring
  rw [hcomm_gen, hcomm_mul, hsymm, hcomm_mul2,
    jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev huh_bm huh_bm]
  ring

private lemma hasDerivAt_jumpDirichletForm_poissonSemigroup (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (hrev : κ.IsReversible μ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (r : ℝ) :
    HasDerivAt
      (fun s ↦ jumpDirichletForm (μ.compProd κ) (poissonSemigroup κ s f) (poissonSemigroup κ s f))
      (-2 * ∫ x, (markovDiffGenerator κ (poissonSemigroup κ r f) x) ^ 2 ∂μ) r := by
  have hfn_eq : (fun s ↦ jumpDirichletForm (μ.compProd κ)
      (poissonSemigroup κ s f) (poissonSemigroup κ s f)) =
      fun s ↦ -∫ x, poissonSemigroup κ s f x *
        markovDiffGenerator κ (poissonSemigroup κ s f) x ∂μ := by
    ext s; have hus := isBoundedMeasurable_poissonSemigroup κ s hf
    exact jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev hus hus
  rw [hfn_eq]
  have hLf := isBoundedMeasurable_markovDiffGenerator κ hf
  obtain ⟨B₀, hB₀_nn, hu0_bdd, hLu0_bdd⟩ := exists_local_bound_poissonSemigroup κ hf r
  obtain ⟨B₁, _, _, hLu1_bdd⟩ := exists_local_bound_poissonSemigroup κ hLf r
  have hus_bm : ∀ s, IsBoundedMeasurable (poissonSemigroup κ s f) :=
    fun s ↦ isBoundedMeasurable_poissonSemigroup κ s hf
  have hLus_bm : ∀ s, IsBoundedMeasurable (poissonSemigroup κ s (markovDiffGenerator κ f)) :=
    fun s ↦ isBoundedMeasurable_poissonSemigroup κ s hLf
  have hd_int := (hasDerivAt_integral_ball (μ := μ)
    (F := fun s x ↦ poissonSemigroup κ s f x * markovDiffGenerator κ (poissonSemigroup κ s f) x)
    (F' := fun s x ↦ (markovDiffGenerator κ (poissonSemigroup κ s f) x) ^ 2 +
      poissonSemigroup κ s f x *
        markovDiffGenerator κ (poissonSemigroup κ s (markovDiffGenerator κ f)) x)
    (t₀ := r) (C := 4 * B₀ ^ 2 + 2 * B₀ * B₁)
    (fun s ↦ (hus_bm s).mul (isBoundedMeasurable_markovDiffGenerator κ (hus_bm s)))
    (((isBoundedMeasurable_markovDiffGenerator κ (hus_bm r)).pow 2).add
      ((hus_bm r).mul (isBoundedMeasurable_markovDiffGenerator κ (hLus_bm r))))
    (fun x s hs ↦ by
      have h1 : |(markovDiffGenerator κ (poissonSemigroup κ s f) x) ^ 2| ≤ 4 * B₀ ^ 2 := by
        rw [abs_pow]
        linarith [pow_le_pow_left₀ (abs_nonneg _) (hLu0_bdd s hs x) 2,
          show (2 * B₀) ^ 2 = 4 * B₀ ^ 2 by ring]
      have h2 : |poissonSemigroup κ s f x *
          markovDiffGenerator κ (poissonSemigroup κ s (markovDiffGenerator κ f)) x| ≤
          2 * B₀ * B₁ := by
        rw [abs_mul]
        linarith [mul_le_mul (hu0_bdd s hs x) (hLu1_bdd s hs x) (abs_nonneg _) hB₀_nn]
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    (fun x s _ ↦ by
      have hd1 := hasDerivAt_poissonSemigroup_comm κ hf s x
      have hgen_eq : (fun u ↦ markovDiffGenerator κ (poissonSemigroup κ u f) x) =
          fun u ↦ poissonSemigroup κ u (markovDiffGenerator κ f) x :=
        funext fun u ↦ markovDiffGenerator_comm_poissonSemigroup κ u hf x
      have hd2 : HasDerivAt (fun u ↦ markovDiffGenerator κ (poissonSemigroup κ u f) x)
          (markovDiffGenerator κ (poissonSemigroup κ s (markovDiffGenerator κ f)) x) s := by
        rw [hgen_eq]; exact hasDerivAt_poissonSemigroup_comm κ hLf s x
      exact (hd1.mul hd2).congr_deriv (by ring))).neg
  refine hd_int.congr_deriv ?_
  have hi1 : Integrable (fun x ↦ (markovDiffGenerator κ (poissonSemigroup κ r f) x) ^ 2) μ :=
    ((isBoundedMeasurable_markovDiffGenerator κ (hus_bm r)).pow 2).integrable_finite
  have hi2 : Integrable (fun x ↦ poissonSemigroup κ r f x *
      markovDiffGenerator κ (poissonSemigroup κ r (markovDiffGenerator κ f)) x) μ :=
    ((hus_bm r).mul (isBoundedMeasurable_markovDiffGenerator κ (hLus_bm r))).integrable_finite
  rw [integral_add hi1 hi2]
  have hsymm := integral_diffGenerator_symm μ κ hrev (hus_bm r) (hLus_bm r)
  have hceq : poissonSemigroup κ r (markovDiffGenerator κ f) =
      markovDiffGenerator κ (poissonSemigroup κ r f) :=
    funext fun x ↦ (markovDiffGenerator_comm_poissonSemigroup κ r hf x).symm
  have hsq_int : ∫ x, markovDiffGenerator κ (poissonSemigroup κ r f) x *
      poissonSemigroup κ r (markovDiffGenerator κ f) x ∂μ =
      ∫ x, (markovDiffGenerator κ (poissonSemigroup κ r f) x) ^ 2 ∂μ := by
    rw [hceq]; exact integral_congr_ae (ae_of_all _ fun x ↦ (sq _).symm)
  linarith

/-- Monotonicity (antitonicity) of the jump Dirichlet energy
$r \mapsto \mathcal{E}_{\mu \otimes_s \kappa}(\mathcal{P}_r f, \mathcal{P}_r f)$ along the rate-$1$
Poisson-continuized semigroup of a $\mu$-reversible Markov kernel $\kappa$ on $[0, \infty)$. -/
theorem antitoneOn_jumpDirichletForm_poissonSemigroup (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (hrev : κ.IsReversible μ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    AntitoneOn
      (fun r ↦ jumpDirichletForm (μ.compProd κ) (poissonSemigroup κ r f) (poissonSemigroup κ r f))
      (Ici 0) := by
  refine (antitone_of_deriv_nonpos
    (fun r ↦ (hasDerivAt_jumpDirichletForm_poissonSemigroup μ κ hrev hf r).differentiableAt)
    fun r ↦ ?_).antitoneOn _
  rw [(hasDerivAt_jumpDirichletForm_poissonSemigroup μ κ hrev hf r).deriv]
  linarith [integral_nonneg (μ := μ) fun x ↦
    sq_nonneg (markovDiffGenerator κ (poissonSemigroup κ r f) x)]

/-- Linear short-time Duhamel energy bound for the rate-$1$ Poisson-continuized semigroup of a
$\mu$-reversible Markov kernel $\kappa$ on a finite measure space: for every bounded measurable
observable $f : E \to \mathbb{R}$ and every $t \ge 0$,
$\int_E f^2\,\mathrm{d}\mu - \int_E f\,(\mathcal{P}_t f)\,\mathrm{d}\mu \le
t\,\mathcal{E}_{\mu \otimes_s \kappa}(f, f)$. -/
theorem integral_sq_sub_integral_mul_poissonSemigroup_le (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (hrev : κ.IsReversible μ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x * poissonSemigroup κ t f x ∂μ) ≤
      t * jumpDirichletForm (μ.compProd κ) f f := by
  let g : ℝ → ℝ := fun s ↦ (∫ x, f x ^ 2 ∂μ) - ∫ x, f x * poissonSemigroup κ s f x ∂μ
  have hg_hasDeriv : ∀ s : ℝ,
      HasDerivAt g (jumpDirichletForm (μ.compProd κ)
        (poissonSemigroup κ (s / 2) f) (poissonSemigroup κ (s / 2) f)) s := fun s ↦
    ((hasDerivAt_const s (∫ x, f x ^ 2 ∂μ)).sub
      (hasDerivAt_integral_mul_poissonSemigroup μ κ hrev hf s)).congr_deriv (by ring)
  have hP0 : poissonSemigroup κ 0 f = f :=
    funext fun x ↦ poissonSemigroup_zero_time κ hf.measurable x
  have hg_deriv_le : ∀ s ∈ interior (Icc 0 t),
      deriv g s ≤ jumpDirichletForm (μ.compProd κ) f f := by
    rw [interior_Icc]; intro s hs; rw [(hg_hasDeriv s).deriv]
    have hsh : 0 ≤ s / 2 := div_nonneg hs.1.le zero_le_two
    have hant := antitoneOn_jumpDirichletForm_poissonSemigroup μ κ hrev hf
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show s / 2 ∈ Ici 0 from hsh) hsh
    dsimp only at hant; rwa [hP0] at hant
  have hmvt := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
    (fun s _ ↦ (hg_hasDeriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_hasDeriv s).differentiableAt.differentiableWithinAt) hg_deriv_le
    0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [hP0, sub_eq_zero]
    exact integral_congr_ae (ae_of_all _ fun x ↦ sq (f x))
  rw [hg0, sub_zero, sub_zero] at hmvt
  exact hmvt.trans_eq (mul_comm _ _)
end GeneralPoissonDissipation
section TwoStateWitnesses
private lemma integral_bool_unif (f : Bool → ℝ) :
    ∫ b, f b ∂((1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)) =
      (1 / 2 : ℝ) * (f false + f true) := by
  have hint_f : Integrable f (Measure.dirac false) := integrable_dirac (by simp [eNorm_lt_top])
  have hint_t : Integrable f (Measure.dirac true) := integrable_dirac (by simp [eNorm_lt_top])
  rw [integral_smul_measure, integral_add_measure hint_f hint_t,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul]

private lemma isProbabilityMeasure_bool_unif :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)) := by
  refine ⟨?_⟩
  rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_div, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma jumpDirichletForm_boolFlipKernel_one_unif (u : Bool → ℝ) :
    jumpDirichletForm
      (((1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)).compProd (boolFlipKernel 1))
      u u = (1 / 2 : ℝ) * (u false - u true) ^ 2 := by
  let μ := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bool_unif
  have : IsMarkovKernel (boolFlipKernel 1) := isMarkovKernel_boolFlipKernel zero_le_one le_rfl
  rw [jumpDirichletForm_compProd_eq_integral_carreDuChamp μ (boolFlipKernel 1)
    (isBoundedMeasurable_of_bool u) (isBoundedMeasurable_of_bool u), integral_bool_unif,
    markovCarreDuChamp_boolFlipKernel zero_le_one le_rfl u false,
    markovCarreDuChamp_boolFlipKernel zero_le_one le_rfl u true]
  simp only [Bool.not_false, Bool.not_true]; ring

/-- Positive nontrivial witness on `Bool`: under the uniform probability measure
$\mu = \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$ and pure-flip Markov kernel
`ProbabilityTheory.boolFlipKernel` $1$, the jump Dirichlet form satisfies the Nash inequality of
every dimension $\nu > 0$ with constant $C_{\mathrm{N}} = 1$ on the zero-mean subspace. -/
theorem satisfiesNashInequality_boolFlipKernel_zeroMean {ν : ℝ} (hν : 0 < ν) :
    let μ := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
    SatisfiesNashInequality μ (jumpDirichletForm (μ.compProd (boolFlipKernel 1)))
      {u : Bool → ℝ | ∫ b, u b ∂μ = 0} ν 1 := by
  intro μ u hu
  rw [Set.mem_ofPred_eq, integral_bool_unif] at hu
  have hut : u true = -u false := by linarith
  let a : ℝ := u false
  have hI2 : ∫ b, u b ^ 2 ∂μ = a ^ 2 := by rw [integral_bool_unif, hut]; dsimp only [a]; ring
  have hI1 : ∫ b, |u b| ∂μ = |a| := by rw [integral_bool_unif, hut, abs_neg]; dsimp only [a]; ring
  have hE : jumpDirichletForm (μ.compProd (boolFlipKernel 1)) u u = 2 * a ^ 2 := by
    rw [jumpDirichletForm_boolFlipKernel_one_unif, hut]; dsimp only [a]; ring
  rw [hI2, hI1, hE, one_mul]
  have hlhs : (a ^ 2) ^ (1 + 2 / ν) = a ^ 2 * |a| ^ (4 / ν) := by
    rw [Real.rpow_add' (sq_nonneg a) (by positivity), Real.rpow_one, ← sq_abs a,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a), Real.rpow_natCast, sq_abs]
    congr 2; push_cast; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a])
    (Real.rpow_nonneg (abs_nonneg a) _)

/-- Negative nontrivial witness on `Bool`: under the uniform probability measure
$\mu = \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$ and pure-flip Markov kernel
`ProbabilityTheory.boolFlipKernel` $1$, the Nash inequality fails on `Set.univ` for all
$\nu, C_{\mathrm{N}} \in \mathbb{R}$ (violated by the constant observable $1$). -/
theorem not_satisfiesNashInequality_boolFlipKernel_univ (ν C_N : ℝ) :
    let μ := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
    ¬ SatisfiesNashInequality μ (jumpDirichletForm (μ.compProd (boolFlipKernel 1)))
        Set.univ ν C_N := by
  intro μ hN
  have h1 := hN (fun _ ↦ 1) (mem_univ _)
  have hI2 : ∫ b, ((1 : ℝ) ^ 2) ∂μ = 1 := by rw [integral_bool_unif]; norm_num
  have hE : jumpDirichletForm (μ.compProd (boolFlipKernel 1)) (fun _ ↦ 1) (fun _ ↦ 1) = 0 :=
    jumpDirichletForm_const_left _ 1 _
  rw [hI2, hE, Real.one_rpow, mul_zero, zero_mul] at h1
  linarith
end TwoStateWitnesses
end PoissonDissipationAndWitnesses
end ProbabilityTheory
