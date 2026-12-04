module

public import PaperLib.Probability.SingularSPDE.TorusBesov
public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise

import PaperLib.Probability.SingularSPDE.KpzColeHopf.KpzConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Push

/-!
# Subcritical BPHZ Renormalization for Dynamical $\Phi^4_3$ and 1D KPZ on the Torus

Formalizes convergence-in-probability and renormalized-limit predicates on $\mathbb{T}^d$, the two
canonical subcritical BPHZ renormalization and well-posedness megatheorems on the torus
(dynamical $\Phi^4_3$ on $\mathbb{T}^3$ and 1D KPZ on $\mathbb{T}^1$ with Cole–Hopf equivalence to
the mild multiplicative stochastic heat equation), their standard `@[megatheorem_corollary]`
consequences (mollifier invariance, sub-exponent continuity, Cole–Hopf uniform exponential
convergence, strict infimum positivity, and the Cole–Hopf logarithmic identity), and (Lean with
standard axioms)
base-case and hypothesis-sharpness witnesses.

## Main declarations

* Under standard Lean axioms, convergence in probability and renormalized-limit predicates:
  `ProbabilityTheory.eq_of_torusBesovDist_eq_zero`,
  `ProbabilityTheory.TendstoInProbTorusBesov`,
  `ProbabilityTheory.ae_eq_of_tendstoInProbTorusBesov`,
  `ProbabilityTheory.TendstoInProbUniformTorus`,
  `ProbabilityTheory.ae_eq_of_tendstoInProbUniformTorus`,
  `ProbabilityTheory.clampIccTorusField`, `ProbabilityTheory.torusLogField`,
  `ProbabilityTheory.sInf_range_pos_of_pos`, `ProbabilityTheory.tendstoInProbUniformTorus_exp`,
  `ProbabilityTheory.IsSmoothTorusInitApprox`, `ProbabilityTheory.IsPhiFourRenormalizedLimit`,
  `ProbabilityTheory.IsSmoothTorusUniformApprox`, `ProbabilityTheory.IsKpzRenormalizedLimit`.
* Proved megatheorem 1 ($\Phi^4_3$ on $\mathbb{T}^3$) and `@[megatheorem_corollary]` consequences:
  `ProbabilityTheory.bhz_phiFourThree_renormalized_wellPosedness`,
  `ProbabilityTheory.phiFourThree_mollifier_invariance`,
  `ProbabilityTheory.phiFourThree_mollifier_diff_tendstoInProb`,
  `ProbabilityTheory.phiFourThree_subexponent_continuity`.
* Base-case and sharpness witnesses (under standard Lean axioms) for $\Phi^4_3$:
  `ProbabilityTheory.phiFour_baseCase_zero`, `ProbabilityTheory.phiFour_baseCase_const_one`,
  `ProbabilityTheory.phiFour_sharpness_mass_counterterm_required`,
  `ProbabilityTheory.phiFour_sharpness_spatiallyEven_mollifier`,
  `ProbabilityTheory.not_isPhiFourRenormalizedLimit_const_one_of_zero`.
* Theorem (under standard Lean axioms) (1D KPZ on $\mathbb{T}^1$ & Cole–Hopf) and verified
  consequences:
  `ProbabilityTheory.bhz_kpzOneDim_coleHopf_wellPosedness`,
  `ProbabilityTheory.kpzOneDim_mollifier_invariance`,
  `ProbabilityTheory.kpzOneDim_mollifier_diff_tendstoInProb`,
  `ProbabilityTheory.kpzOneDim_coleHopf_exp_tendstoInProb`,
  `ProbabilityTheory.kpzOneDim_she_inf_pos_ae`,
  `ProbabilityTheory.kpzOneDim_coleHopf_log_identity`.
* Base-case and sharpness witnesses (under standard Lean axioms) for 1D KPZ:
  `ProbabilityTheory.kpz_baseCase_linear_drift_coleHopf`,
  `ProbabilityTheory.kpz_baseCase_stationary_const_coleHopf`,
  `ProbabilityTheory.kpz_sharpness_continuous_init_required`,
  `ProbabilityTheory.kpz_sharpness_counterterm_required`.

## Source correspondence

* `\label{thm:w2m013-phi43-bphz}`, `\label{cor:w2m013-phi43-mollifier-invariance}`:
  Hairer (2014), *Invent. Math.* 198(2), 269–504; Mourrat–Weber (2017), *Comm. Pure Appl. Math.*
  70(4); Bruned–Hairer–Zambotti (2019), *Invent. Math.* 215, 1039–1156.
* `\label{thm:w2m013-kpz1d-bphz}`, `\label{cor:w2m013-cole-hopf-mollifier-invariance}`:
  Hairer (2013), *Ann. of Math.* 178(2), 559–664; Bruned–Hairer–Zambotti (2019),
  *Invent. Math.* 215.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, convergence in probability and Besov/uniform uniqueness -/

section ConvergenceInProbStandardAxioms

/-- Definiteness of `torusBesovDist` on `MemTorusBesovHolder`: if $u - v \in \mathcal{C}^\beta$
and $d_{\mathcal{C}^\beta}(u, v) = 0$, then $u = v$ in $\mathcal{S}'(\mathbb{T}^d)$. -/
theorem eq_of_torusBesovDist_eq_zero {d : ℕ} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {β : ℝ} {u v : TorusDistribution d}
    (hm : MemTorusBesovHolder χ ϱ β (u - v)) (hd : torusBesovDist χ ϱ β u v = 0) : u = v := by
  have hblk : ∀ (j : ℤ), -1 ≤ j → torusLPBlock χ ϱ j (u - v) = 0 := fun j hj ↦ by
    ext x; have hle := hm.norm_torusLPBlock_le hj x
    rw [← torusBesovDist_def, hd, zero_mul] at hle; exact norm_le_zero_iff.mp hle
  ext k
  have hzero : ∀ n : ℕ,
      (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * (u - v).val k = 0 := fun n ↦ by
    rw [← mFourierCoeff_torusLPBlock hLP ((n : ℤ) - 1) (u - v) k, hblk ((n : ℤ) - 1) (by omega)]
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hsum := (Complex.hasSum_ofReal.mpr (hasSum_lpSymbol_shifted hLP (torusFreqVec k))).mul_right
    ((u - v).val k)
  rw [Complex.ofReal_one, one_mul] at hsum
  have h0 : (u - v).val k = 0 := by rw [← hsum.tsum_eq]; simp_rw [hzero]; simp
  exact sub_eq_zero.mp (by simpa using h0)

/-- Convergence in probability in $C([0, T], \mathcal{C}^\beta(\mathbb{T}^d))$ as
$\varepsilon \to 0^+$, guarded against the totalized `Real.sSup` default via explicit
`MemTorusBesovHolder` membership on the difference. -/
def TendstoInProbTorusBesov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (β T : ℝ)
    (uEps : ℝ → Ω → ℝ → TorusDistribution d) (u : Ω → ℝ → TorusDistribution d) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
    ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u om t) ∨
      δ ≤ torusBesovDist χ ϱ β (uEps ε om t) (u om t)}) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional characterization of `TendstoInProbTorusBesov`. -/
@[simp, grind =] lemma tendstoInProbTorusBesov_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (β T : ℝ)
    (uEps : ℝ → Ω → ℝ → TorusDistribution d) (u : Ω → ℝ → TorusDistribution d) :
    TendstoInProbTorusBesov μ χ ϱ β T uEps u ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
        ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u om t) ∨
          δ ≤ torusBesovDist χ ϱ β (uEps ε om t) (u om t)}) (𝓝[>] (0 : ℝ)) (𝓝 0) := Iff.rfl

/-- Constant families converge trivially in `TendstoInProbTorusBesov`. -/
theorem tendstoInProbTorusBesov_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (β T : ℝ)
    (u : Ω → ℝ → TorusDistribution d) :
    TendstoInProbTorusBesov μ χ ϱ β T (fun _ ↦ u) u := fun δ hδ ↦ by
  have hemp : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (u om t - u om t) ∨
        δ ≤ torusBesovDist χ ϱ β (u om t) (u om t)} = ∅ := by
    ext om; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_or,
      not_not, not_le]
    exact fun t _ ↦ ⟨by rw [sub_self]; exact MemTorusBesovHolder.zero χ ϱ β,
      by rw [torusBesovDist_self]; exact hδ⟩
  simp only [hemp, measure_empty]; exact tendsto_const_nhds

/-- Monotonicity of `TendstoInProbTorusBesov` under lowering the exponent $\beta_1 \le \beta_2$. -/
theorem TendstoInProbTorusBesov.mono_exponent {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β₁ β₂ T : ℝ} (hβ : β₁ ≤ β₂)
    {uEps : ℝ → Ω → ℝ → TorusDistribution d} {u : Ω → ℝ → TorusDistribution d}
    (h : TendstoInProbTorusBesov μ χ ϱ β₂ T uEps u) :
    TendstoInProbTorusBesov μ χ ϱ β₁ T uEps u := fun δ hδ ↦ by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (β₂ - β₁) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h (δ / (2 : ℝ) ^ (β₂ - β₁)) (div_pos hδ hc))
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun ε ↦ measure_mono ?_)
  intro om ⟨t, ht, hbad⟩; refine ⟨t, ht, ?_⟩
  by_contra hgood; push Not at hgood; rcases hgood with ⟨hm₂, hlt₂⟩
  rcases hbad with hnm₁ | hge₁
  · exact hnm₁ (hm₂.mono hβ)
  · have hmul : (2 : ℝ) ^ (β₂ - β₁) * torusBesovDist χ ϱ β₂ (uEps ε om t) (u om t) < δ :=
      (mul_lt_mul_of_pos_left hlt₂ hc).trans_eq (mul_div_cancel₀ δ hc.ne')
    exact not_lt_of_ge hge₁ ((torusBesovNorm_le_of_le hβ hm₂).trans_lt hmul)

/-- Almost-everywhere right-hand congruence of `TendstoInProbTorusBesov`. -/
theorem TendstoInProbTorusBesov.congr_right {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β T : ℝ}
    {uEps : ℝ → Ω → ℝ → TorusDistribution d} {u₁ u₂ : Ω → ℝ → TorusDistribution d}
    (h : TendstoInProbTorusBesov μ χ ϱ β T uEps u₁)
    (heq : ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, u₁ om t = u₂ om t) :
    TendstoInProbTorusBesov μ χ ϱ β T uEps u₂ := fun δ hδ ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun ε ↦ ?_)
  have hsub : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u₂ om t) ∨
        δ ≤ torusBesovDist χ ϱ β (uEps ε om t) (u₂ om t)} ⊆
      {om : Ω | ¬ ∀ t ∈ Icc (0 : ℝ) T, u₁ om t = u₂ om t} ∪
      {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u₁ om t) ∨
        δ ≤ torusBesovDist χ ϱ β (uEps ε om t) (u₁ om t)} := fun om hom ↦ by
    by_cases h12 : ∀ t ∈ Icc (0 : ℝ) T, u₁ om t = u₂ om t
    · right; rcases hom with ⟨t, ht, hbad⟩; exact ⟨t, ht, by rwa [h12 t ht]⟩
    · exact Or.inl h12
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_); rw [ae_iff.mp heq, zero_add]

private lemma mem_union_bad_torusBesov {d : ℕ} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β T δ : ℝ}
    {a b c : ℝ → TorusDistribution d}
    (hbad : ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (a t - b t) ∨ δ ≤ torusBesovDist χ ϱ β (a t) (b t)) :
    (∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (a t - c t) ∨ δ / 2 ≤ torusBesovDist χ ϱ β (a t) (c t)) ∨
    (∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (b t - c t) ∨ δ / 2 ≤ torusBesovDist χ ϱ β (b t) (c t)) := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2⟩
  rcases hbad with ⟨t, ht, hnm | hge⟩
  · have hm : MemTorusBesovHolder χ ϱ β (a t - b t) := by
      rw [show a t - b t = (a t - c t) - (b t - c t) by abel]; exact (h1 t ht).1.sub (h2 t ht).1
    exact hnm hm
  · have htri : torusBesovDist χ ϱ β (a t) (b t) ≤
        torusBesovDist χ ϱ β (a t) (c t) + torusBesovDist χ ϱ β (b t) (c t) := by
      simp only [torusBesovDist_def]
      rw [show a t - b t = (a t - c t) + -(b t - c t) by abel]
      have hle := torusBesovNorm_add_le β (h1 t ht).1 (h2 t ht).1.neg
      rwa [torusBesovNorm_neg] at hle
    linarith [(h1 t ht).2, (h2 t ht).2]

/-- Under standard Lean axioms, uniqueness of limits in probability in $C([0, T],
\mathcal{C}^\beta(\mathbb{T}^d))$. -/
theorem ae_eq_of_tendstoInProbTorusBesov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} (hLP : IsDyadicLPPartition d χ ϱ)
    {β T : ℝ} {uEps : ℝ → Ω → ℝ → TorusDistribution d} {u₁ u₂ : Ω → ℝ → TorusDistribution d}
    (h₁ : TendstoInProbTorusBesov μ χ ϱ β T uEps u₁)
    (h₂ : TendstoInProbTorusBesov μ χ ϱ β T uEps u₂) :
    ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, u₁ om t = u₂ om t := by
  have hzero : ∀ δ : ℝ, 0 < δ → μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (u₁ om t - u₂ om t) ∨
        δ ≤ torusBesovDist χ ϱ β (u₁ om t) (u₂ om t)} = 0 := fun δ hδ ↦ by
    have hlim : Tendsto (fun ε : ℝ ↦
        μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u₁ om t) ∨
          δ / 2 ≤ torusBesovDist χ ϱ β (uEps ε om t) (u₁ om t)} +
        μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ¬ MemTorusBesovHolder χ ϱ β (uEps ε om t - u₂ om t) ∨
          δ / 2 ≤ torusBesovDist χ ϱ β (uEps ε om t) (u₂ om t)}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (h₁ (δ / 2) (half_pos hδ)).add (h₂ (δ / 2) (half_pos hδ))
    refine le_antisymm (ge_of_tendsto' hlim fun ε ↦ (measure_mono fun om hom ↦ ?_).trans
      (measure_union_le _ _)) bot_le
    rcases mem_union_bad_torusBesov (c := uEps ε om) hom with hl | hr
    · left; rcases hl with ⟨t, ht, hnm | hge⟩
      · exact ⟨t, ht, Or.inl fun hm ↦ hnm (by simpa [neg_sub] using hm.neg)⟩
      · exact ⟨t, ht, Or.inr (by rwa [torusBesovDist_comm])⟩
    · right; rcases hr with ⟨t, ht, hnm | hge⟩
      · exact ⟨t, ht, Or.inl fun hm ↦ hnm (by simpa [neg_sub] using hm.neg)⟩
      · exact ⟨t, ht, Or.inr (by rwa [torusBesovDist_comm])⟩
  have hae : ∀ᵐ om ∂μ, ∀ n : ℕ, ¬ ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ β (u₁ om t - u₂ om t) ∨
        ((n : ℝ) + 1)⁻¹ ≤ torusBesovDist χ ϱ β (u₁ om t) (u₂ om t) :=
    ae_all_iff.mpr fun n ↦ by
      rw [ae_iff]; simpa only [not_not] using hzero ((n : ℝ) + 1)⁻¹ (by positivity)
  filter_upwards [hae] with om hom t ht
  have hstep : ∀ n : ℕ, MemTorusBesovHolder χ ϱ β (u₁ om t - u₂ om t) ∧
      torusBesovDist χ ϱ β (u₁ om t) (u₂ om t) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hn := hom n; push Not at hn; exact hn t ht
  have hd0 : torusBesovDist χ ϱ β (u₁ om t) (u₂ om t) = 0 := by
    refine le_antisymm ?_ (torusBesovNorm_nonneg _ _ _ _)
    by_contra hpos; push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (torusBesovDist χ ϱ β (u₁ om t) (u₂ om t))⁻¹
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ torusBesovDist χ ϱ β (u₁ om t) (u₂ om t) :=
      (inv_le_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hpos).mpr (hn.le.trans (by linarith))
    linarith [(hstep n).2]
  exact eq_of_torusBesovDist_eq_zero hLP (hstep 0).1 hd0

/-- Difference of two families converging in probability to the same limit in
$C([0, T], \mathcal{C}^\beta(\mathbb{T}^d))$ converges in probability to $0$. -/
theorem tendstoInProbTorusBesov_diff_of_same_limit {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {β T : ℝ}
    {uEps₁ uEps₂ : ℝ → Ω → ℝ → TorusDistribution d} {u : Ω → ℝ → TorusDistribution d}
    (h₁ : TendstoInProbTorusBesov μ χ ϱ β T uEps₁ u)
    (h₂ : TendstoInProbTorusBesov μ χ ϱ β T uEps₂ u) :
    TendstoInProbTorusBesov μ χ ϱ β T (fun ε om t ↦ uEps₁ ε om t - uEps₂ ε om t) 0 := fun δ hδ ↦ by
  have hsum : Tendsto (fun ε : ℝ ↦
      μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ¬ MemTorusBesovHolder χ ϱ β (uEps₁ ε om t - u om t) ∨
        δ / 2 ≤ torusBesovDist χ ϱ β (uEps₁ ε om t) (u om t)} +
      μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ¬ MemTorusBesovHolder χ ϱ β (uEps₂ ε om t - u om t) ∨
        δ / 2 ≤ torusBesovDist χ ϱ β (uEps₂ ε om t) (u om t)}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h₁ (δ / 2) (half_pos hδ)).add (h₂ (δ / 2) (half_pos hδ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun ε ↦
      (measure_mono fun om hom ↦ mem_union_bad_torusBesov (a := uEps₁ ε om) (b := uEps₂ ε om)
        (c := u om) (by simpa [torusBesovDist_def, sub_zero] using hom)).trans
        (measure_union_le _ _))

/-- Uniform convergence in probability on $[0, T] \times \mathbb{T}^1$ as $\varepsilon \to 0^+$. -/
def TendstoInProbUniformTorus {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ)
    (fEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) (f : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
    ∃ x : UnitAddTorus (Fin 1), δ ≤ |fEps ε om (t, x) - f om (t, x)|}) (𝓝[>] (0 : ℝ)) (𝓝 0)
/-- Definitional characterization of `TendstoInProbUniformTorus`. -/
@[simp, grind =] lemma tendstoInProbUniformTorus_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ) (fEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (f : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) :
    TendstoInProbUniformTorus μ T fEps f ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
        ∃ x : UnitAddTorus (Fin 1), δ ≤ |fEps ε om (t, x) - f om (t, x)|})
        (𝓝[>] (0 : ℝ)) (𝓝 0) := Iff.rfl

/-- Constant families converge trivially in `TendstoInProbUniformTorus`. -/
theorem tendstoInProbUniformTorus_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ)
    (f : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) :
    TendstoInProbUniformTorus μ T (fun _ ↦ f) f := fun δ hδ ↦ by
  have hemp : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      δ ≤ |f om (t, x) - f om (t, x)|} = ∅ := by
    ext om; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
    exact fun _ _ _ ↦ by simpa using hδ
  simp only [hemp, measure_empty]; exact tendsto_const_nhds

/-- Almost-everywhere right-hand congruence of `TendstoInProbUniformTorus`. -/
theorem TendstoInProbUniformTorus.congr_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {fEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    {f₁ f₂ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (h : TendstoInProbUniformTorus μ T fEps f₁)
    (heq : ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), f₁ om (t, x) = f₂ om (t, x)) :
    TendstoInProbUniformTorus μ T fEps f₂ := fun δ hδ ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun ε ↦ ?_)
  have hsub : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      δ ≤ |fEps ε om (t, x) - f₂ om (t, x)|} ⊆
      {om : Ω | ¬ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), f₁ om (t, x) = f₂ om (t, x)} ∪
      {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
        δ ≤ |fEps ε om (t, x) - f₁ om (t, x)|} := fun om hom ↦ by
    by_cases h12 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), f₁ om (t, x) = f₂ om (t, x)
    · right; rcases hom with ⟨t, ht, x, hge⟩; exact ⟨t, ht, x, by rwa [h12 t ht x]⟩
    · exact Or.inl h12
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_); rw [ae_iff.mp heq, zero_add]

/-- Under standard Lean axioms, uniqueness of uniform limits in probability on $[0, T] \times
\mathbb{T}^1$. -/
theorem ae_eq_of_tendstoInProbUniformTorus {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ}
    {fEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ} {f₁ f₂ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (h₁ : TendstoInProbUniformTorus μ T fEps f₁) (h₂ : TendstoInProbUniformTorus μ T fEps f₂) :
    ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), f₁ om (t, x) = f₂ om (t, x) := by
  have hzero : ∀ δ : ℝ, 0 < δ → μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      δ ≤ |f₁ om (t, x) - f₂ om (t, x)|} = 0 := fun δ hδ ↦ by
    have hlim : Tendsto (fun ε : ℝ ↦
        μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
          δ / 2 ≤ |fEps ε om (t, x) - f₁ om (t, x)|} +
        μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
          δ / 2 ≤ |fEps ε om (t, x) - f₂ om (t, x)|}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (h₁ (δ / 2) (half_pos hδ)).add (h₂ (δ / 2) (half_pos hδ))
    refine le_antisymm (ge_of_tendsto' hlim fun ε ↦ (measure_mono fun om hom ↦ ?_).trans
      (measure_union_le _ _)) bot_le
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
    rcases hom with ⟨t, ht, x, hge⟩
    have htri : |f₁ om (t, x) - f₂ om (t, x)| ≤
        |fEps ε om (t, x) - f₁ om (t, x)| + |fEps ε om (t, x) - f₂ om (t, x)| := by
      rw [abs_sub_comm (fEps ε om (t, x)) (f₁ om (t, x))]
      exact abs_sub_le (f₁ om (t, x)) (fEps ε om (t, x)) (f₂ om (t, x))
    linarith [hnot.1 t ht x, hnot.2 t ht x]
  have hae : ∀ᵐ om ∂μ, ∀ n : ℕ, ¬ ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      ((n : ℝ) + 1)⁻¹ ≤ |f₁ om (t, x) - f₂ om (t, x)| :=
    ae_all_iff.mpr fun n ↦ by
      rw [ae_iff]; simpa only [not_not] using hzero ((n : ℝ) + 1)⁻¹ (by positivity)
  filter_upwards [hae] with om hom t ht x
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  by_contra hpos; push Not at hpos
  obtain ⟨n, hn⟩ := exists_nat_gt |f₁ om (t, x) - f₂ om (t, x)|⁻¹
  have hlt : |f₁ om (t, x) - f₂ om (t, x)| < ((n : ℝ) + 1)⁻¹ := by
    have := hom n; push Not at this; exact this t ht x
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ |f₁ om (t, x) - f₂ om (t, x)| :=
    (inv_le_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hpos).mpr (hn.le.trans (by linarith))
  linarith

/-- Difference of two families converging uniformly in probability on $[0, T] \times \mathbb{T}^1$
to the same limit converges uniformly in probability to $0$. -/
theorem tendstoInProbUniformTorus_diff_of_same_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {fEps₁ fEps₂ : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    {f : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (h₁ : TendstoInProbUniformTorus μ T fEps₁ f) (h₂ : TendstoInProbUniformTorus μ T fEps₂ f) :
    TendstoInProbUniformTorus μ T (fun ε om z ↦ fEps₁ ε om z - fEps₂ ε om z) 0 := fun δ hδ ↦ by
  have hsum : Tendsto (fun ε : ℝ ↦
      μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
        δ / 2 ≤ |fEps₁ ε om (t, x) - f om (t, x)|} +
      μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
        δ / 2 ≤ |fEps₂ ε om (t, x) - f om (t, x)|}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h₁ (δ / 2) (half_pos hδ)).add (h₂ (δ / 2) (half_pos hδ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun ε ↦
      (measure_mono fun om hom ↦ ?_).trans (measure_union_le _ _))
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
  rcases hom with ⟨t, ht, x, hge⟩
  dsimp only at hge; rw [Pi.zero_apply, Pi.zero_apply, sub_zero] at hge
  have htri : |fEps₁ ε om (t, x) - fEps₂ ε om (t, x)| ≤
      |fEps₁ ε om (t, x) - f om (t, x)| + |fEps₂ ε om (t, x) - f om (t, x)| := by
    rw [abs_sub_comm (fEps₂ ε om (t, x)) (f om (t, x))]
    exact abs_sub_le (fEps₁ ε om (t, x)) (f om (t, x)) (fEps₂ ε om (t, x))
  linarith [hnot.1 t ht x, hnot.2 t ht x]

/-- Continuous extension of $g \in C([0, T] \times \mathbb{T}^1, \mathbb{R})$ to
$\mathbb{R} \times \mathbb{T}^1$ via clamping $t \mapsto \min(\max t\,0)\,T$. -/
noncomputable def clampIccTorusField {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) (z : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  g (⟨min (max z.1 0) T, le_min (le_max_right z.1 0) hT, min_le_right _ T⟩, z.2)

/-- `clampIccTorusField` agrees with `g` on $[0, T] \times \mathbb{T}^1$. -/
@[simp, grind =] lemma clampIccTorusField_of_mem {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin 1)) : clampIccTorusField hT g (t, x) = g (⟨t, ht⟩, x) := by
  dsimp only [clampIccTorusField]; congr 1; ext
  · exact (min_eq_left (by rw [max_eq_left ht.1]; exact ht.2)).trans (max_eq_left ht.1)
  · rfl

/-- The clamped extension `clampIccTorusField hT g` is continuous on
$\mathbb{R} \times \mathbb{T}^1$. -/
theorem continuous_clampIccTorusField {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) : Continuous (clampIccTorusField hT g) :=
  g.continuous.comp
    ((((continuous_fst.max continuous_const).min continuous_const).subtype_mk _).prodMk
      continuous_snd)

/-- Continuous Cole–Hopf logarithm of a strictly positive profile
$g \in C([0, T] \times \mathbb{T}^1, \mathbb{R})$ (extended by $0$ otherwise). -/
noncomputable def torusLogField {T : ℝ} (g : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) :
    C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := by
  classical
  exact if hg : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), 0 < g z then
    ⟨fun z ↦ Real.log (g z), Real.continuousOn_log.comp_continuous g.continuous fun z ↦ (hg z).ne'⟩
  else 0

/-- Evaluation of `torusLogField` on a strictly positive profile. -/
@[simp, grind =] lemma torusLogField_apply_of_pos {T : ℝ}
    {g : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hg : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), 0 < g z)
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) : torusLogField g z = Real.log (g z) := by
  classical simp [torusLogField, hg]

/-- Strict positivity of $\inf_{[0, T] \times \mathbb{T}^1} w$ for any everywhere strictly
positive continuous profile $w \in C([0, T] \times \mathbb{T}^1, \mathbb{R})$ when $0 \le T$. -/
theorem sInf_range_pos_of_pos {T : ℝ} (hT : 0 ≤ T)
    {w : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hw : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), 0 < w z) : 0 < sInf (range w) := by
  have : Nonempty (Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) := ⟨(⟨0, left_mem_Icc.mpr hT⟩, 0)⟩
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty w.continuous.continuousOn
  exact (hw z₀).trans_le
    (le_csInf (range_nonempty w) (forall_mem_range.mpr fun z ↦ hz₀ (mem_univ z)))

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  have hle : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := fun u v huv ↦ by
    have h1 := Real.add_one_le_exp (u - v)
    rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos v).le
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle a b hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact hle b a hba

/-- **Classical Cole–Hopf uniform convergence transfer (under standard Lean axioms)**: if
$f_\varepsilon \to f$
uniformly on $[0, T] \times \mathbb{T}^1$ in probability and $f$ is pointwise measurable and
a.s. continuous on $[0, T] \times \mathbb{T}^1$, then $\exp(f_\varepsilon) \to \exp(f)$ uniformly
on $[0, T] \times \mathbb{T}^1$ in probability. -/
theorem tendstoInProbUniformTorus_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : ℝ}
    {fEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ} {f : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hf_cont : ∀ᵐ om ∂μ, ContinuousOn (f om) (Icc (0 : ℝ) T ×ˢ univ))
    (hf_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), Measurable fun om ↦ f om (t, x))
    (hlim : TendstoInProbUniformTorus μ T fEps f) :
    TendstoInProbUniformTorus μ T
      (fun ε om z ↦ Real.exp (fEps ε om z)) (fun om z ↦ Real.exp (f om z)) := by
  let K := Icc (0 : ℝ) T × UnitAddTorus (Fin 1)
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  let A : ℕ → Set Ω := fun R ↦ ⋃ q ∈ D, {om : Ω | (R : ℝ) < |f om (q.1.1, q.2)|}
  have hA_meas : ∀ R : ℕ, MeasurableSet (A R) := fun R ↦
    MeasurableSet.biUnion hD_cnt fun q _ ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf_meas q.1.1 q.1.2 q.2))
  have hA_anti : Antitone A := fun R₁ R₂ hR om hom ↦ by
    rcases mem_iUnion₂.mp hom with ⟨q, hq, hgt⟩; rw [mem_ofPred_eq] at hgt
    exact mem_iUnion₂.mpr ⟨q, hq, (Nat.cast_le.mpr hR).trans_lt hgt⟩
  have hA_inter_null : μ (⋂ R : ℕ, A R) = 0 := by
    refine measure_mono_null (fun om hom ↦ ?_) (ae_iff.mp hf_cont); intro hcont
    have hcontK : Continuous fun p : K ↦ f om (p.1.1, p.2) :=
      hcont.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, mem_univ p.2⟩
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
    obtain ⟨R, hR⟩ := exists_nat_gt (max C 0)
    rcases mem_iUnion₂.mp (mem_iInter.mp hom R) with ⟨q, _, hgt⟩
    rw [mem_ofPred_eq] at hgt; have hq := hC q (mem_univ q); rw [Real.norm_eq_abs] at hq
    linarith [le_max_left C 0]
  have hA_tend : Tendsto (fun R : ℕ ↦ μ (A R)) atTop (𝓝 0) := by
    rw [← hA_inter_null]
    exact tendsto_measure_iInter_atTop (fun R ↦ (hA_meas R).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
  intro δ hδ; rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR_lt⟩ := (hA_tend.eventually (gt_mem_nhds hη2)).exists
  let γ : ℝ := min 1 (δ / Real.exp ((R : ℝ) + 1))
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos hδ (Real.exp_pos _))
  filter_upwards [(hlim γ hγ).eventually (gt_mem_nhds hη2)] with ε hε_lt
  have hsub : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      δ ≤ |Real.exp (fEps ε om (t, x)) - Real.exp (f om (t, x))|} ⊆
      {om : Ω | ¬ ContinuousOn (f om) (Icc (0 : ℝ) T ×ˢ univ)} ∪
      (A R ∪ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
        γ ≤ |fEps ε om (t, x) - f om (t, x)|}) := fun om hom ↦ by
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_le] at hnot
    rcases hnot with ⟨hcont, hnotA, hsmall⟩; rcases hom with ⟨t, ht, x, hge⟩
    have hbound : |f om (t, x)| ≤ (R : ℝ) := by
      by_contra hgt; push Not at hgt
      have hcontK : Continuous fun p : K ↦ |f om (p.1.1, p.2)| :=
        (hcont.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
          fun p ↦ ⟨p.1.2, mem_univ p.2⟩).abs
      obtain ⟨q, hq_open, hqD⟩ :=
        hD_dense.inter_open_nonempty _ (isOpen_lt continuous_const hcontK) ⟨(⟨t, ht⟩, x), hgt⟩
      exact hnotA (mem_iUnion₂.mpr ⟨q, hqD, hq_open⟩)
    have hdiff := hsmall t ht x
    have hf_le : f om (t, x) ≤ (R : ℝ) := (le_abs_self _).trans hbound
    have hfe_le : fEps ε om (t, x) ≤ (R : ℝ) + 1 := by
      have h1 : fEps ε om (t, x) - f om (t, x) < 1 :=
        (le_abs_self _).trans_lt (hdiff.trans_le (min_le_left _ _))
      linarith
    have hexp_le := (abs_exp_sub_exp_le (fEps ε om (t, x)) (f om (t, x))).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (max_le hfe_le (by linarith)))
        (abs_nonneg _))
    have hlt_δ : Real.exp ((R : ℝ) + 1) * |fEps ε om (t, x) - f om (t, x)| < δ :=
      (mul_lt_mul_of_pos_left (hdiff.trans_le (min_le_right _ _)) (Real.exp_pos _)).trans_eq
        (mul_div_cancel₀ δ (Real.exp_pos _).ne')
    linarith
  calc μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
          δ ≤ |Real.exp (fEps ε om (t, x)) - Real.exp (f om (t, x))|}
      ≤ μ {om : Ω | ¬ ContinuousOn (f om) (Icc (0 : ℝ) T ×ˢ univ)} +
          (μ (A R) + μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
            γ ≤ |fEps ε om (t, x) - f om (t, x)|}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ = μ (A R) + μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
          γ ≤ |fEps ε om (t, x) - f om (t, x)|} := by rw [ae_iff.mp hf_cont, zero_add]
    _ ≤ η / 2 + η / 2 := add_le_add hR_lt.le hε_lt.le
    _ = η := ENNReal.add_halves η

end ConvergenceInProbStandardAxioms

/-! ### Renormalized Limit Predicates for $\Phi^4_3$ and 1D KPZ (under standard Lean axioms) -/

section RenormalizedLimitPredicates

/-- Smooth real initial-datum approximation converging to $u_0$ in $\mathcal{C}^\beta(\mathbb{T}^d)$
as $\varepsilon \to 0^+$. -/
def IsSmoothTorusInitApprox {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (u₀ : TorusDistribution d) (u₀Eps : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin d → ℝ ↦ u₀Eps ε (torusQuotient d y)) ∧
  (∀ ε ∈ Ioc (0 : ℝ) 1, MemTorusBesovHolder χ ϱ β (TorusDistribution.ofRealFun (u₀Eps ε) - u₀)) ∧
  Tendsto (fun ε : ℝ ↦
    torusBesovDist χ ϱ β (TorusDistribution.ofRealFun (u₀Eps ε)) u₀) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional characterization of `IsSmoothTorusInitApprox`. -/
@[simp, grind =] lemma isSmoothTorusInitApprox_iff {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (u₀ : TorusDistribution d) (u₀Eps : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsSmoothTorusInitApprox χ ϱ β u₀ u₀Eps ↔
      (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin d → ℝ ↦ u₀Eps ε (torusQuotient d y)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1,
        MemTorusBesovHolder χ ϱ β (TorusDistribution.ofRealFun (u₀Eps ε) - u₀)) ∧
      Tendsto (fun ε : ℝ ↦
        torusBesovDist χ ϱ β (TorusDistribution.ofRealFun (u₀Eps ε)) u₀) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Iff.rfl

/-- Renormalized dynamical $\Phi^4_3$ limit predicate on $[0, T] \times \mathbb{T}^3$ relative to
a Littlewood–Paley partition $(\chi, \varrho)$, mollifier $\rho$, and BPHZ counterterm constants
$(c_0, c_1, c_2)$ (with counterterm $3 c_1 \varepsilon^{-1} - 9 c_2 \log(\varepsilon^{-1}) + c_0$):
smooth initial approximations and smooth mollified white-noise modifications exist, classical
renormalized solutions exist on $[0, T]$ with probability $\to 1$, and every such family converges
in probability to $u$ in $C([0, T], \mathcal{C}^\eta(\mathbb{T}^3))$. -/
def IsPhiFourRenormalizedLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 3) → ℝ) → Ω → ℝ) (χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ) (η T : ℝ)
    (u₀ : TorusDistribution 3) (ρ : ℝ × (Fin 3 → ℝ) → ℝ) (c₀ c₁ c₂ : ℝ)
    (u : Ω → ℝ → TorusDistribution 3) : Prop :=
  (∃ u₀Eps : ℝ → UnitAddTorus (Fin 3) → ℝ, IsSmoothTorusInitApprox χ ϱ η u₀ u₀Eps) ∧
  (∀ ε ∈ Ioc (0 : ℝ) 1,
    ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 3) → ℝ, IsSmoothMollifiedWhiteNoiseFor 3 μ W ρ ε ξEps) ∧
  ∀ (u₀Eps : ℝ → UnitAddTorus (Fin 3) → ℝ) (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ),
    IsSmoothTorusInitApprox χ ϱ η u₀ u₀Eps →
    (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 3 μ W ρ ε (ξEps ε)) →
    (∃ uEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ,
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalPhiFourSolution T
        (phiFourCounterterm 1 c₁ c₂ ε + c₀) (ξEps ε om) (u₀Eps ε) (uEps ε om)})
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∀ uEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ,
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalPhiFourSolution T
        (phiFourCounterterm 1 c₁ c₂ ε + c₀) (ξEps ε om) (u₀Eps ε) (uEps ε om)})
        (𝓝[>] (0 : ℝ)) (𝓝 0) →
      TendstoInProbTorusBesov μ χ ϱ η T
        (fun ε om t ↦ TorusDistribution.ofRealFun fun x ↦ uEps ε om (t, x)) u

/-- Definitional characterization of `IsPhiFourRenormalizedLimit`. -/
@[simp, grind =] lemma isPhiFourRenormalizedLimit_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : (ℝ × UnitAddTorus (Fin 3) → ℝ) → Ω → ℝ)
    (χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ) (η T : ℝ) (u₀ : TorusDistribution 3)
    (ρ : ℝ × (Fin 3 → ℝ) → ℝ) (c₀ c₁ c₂ : ℝ) (u : Ω → ℝ → TorusDistribution 3) :
    IsPhiFourRenormalizedLimit μ W χ ϱ η T u₀ ρ c₀ c₁ c₂ u ↔
      (∃ u₀Eps : ℝ → UnitAddTorus (Fin 3) → ℝ, IsSmoothTorusInitApprox χ ϱ η u₀ u₀Eps) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 3) → ℝ,
        IsSmoothMollifiedWhiteNoiseFor 3 μ W ρ ε ξEps) ∧
      ∀ (u₀Eps : ℝ → UnitAddTorus (Fin 3) → ℝ) (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ),
        IsSmoothTorusInitApprox χ ϱ η u₀ u₀Eps →
        (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 3 μ W ρ ε (ξEps ε)) →
        (∃ uEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ,
          Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalPhiFourSolution T
            (phiFourCounterterm 1 c₁ c₂ ε + c₀) (ξEps ε om) (u₀Eps ε) (uEps ε om)})
            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        ∀ uEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ,
          Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalPhiFourSolution T
            (phiFourCounterterm 1 c₁ c₂ ε + c₀) (ξEps ε om) (u₀Eps ε) (uEps ε om)})
            (𝓝[>] (0 : ℝ)) (𝓝 0) →
          TendstoInProbTorusBesov μ χ ϱ η T
            (fun ε om t ↦ TorusDistribution.ofRealFun fun x ↦ uEps ε om (t, x)) u := Iff.rfl

/-- Under standard Lean axioms, uniqueness of `IsPhiFourRenormalizedLimit` for a fixed mollifier
$\rho$ and
counterterm constants $(c_0, c_1, c_2)$. -/
theorem IsPhiFourRenormalizedLimit.ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 3) → ℝ) → Ω → ℝ} {χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hLP : IsDyadicLPPartition 3 χ ϱ) {η T : ℝ} {u₀ : TorusDistribution 3}
    {ρ : ℝ × (Fin 3 → ℝ) → ℝ} {c₀ c₁ c₂ : ℝ} {u₁ u₂ : Ω → ℝ → TorusDistribution 3}
    (h₁ : IsPhiFourRenormalizedLimit μ W χ ϱ η T u₀ ρ c₀ c₁ c₂ u₁)
    (h₂ : IsPhiFourRenormalizedLimit μ W χ ϱ η T u₀ ρ c₀ c₁ c₂ u₂) :
    ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, u₁ om t = u₂ om t := by
  classical
  obtain ⟨u₀Eps, hu₀⟩ := h₁.1
  let ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 3) → ℝ := fun ε ↦
    if h : ε ∈ Ioc (0 : ℝ) 1 then (h₁.2.1 ε h).choose else 0
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 3 μ W ρ ε (ξEps ε) := fun ε hε ↦ by
    simpa only [ξEps, hε, ↓reduceDIte] using (h₁.2.1 ε hε).choose_spec
  obtain ⟨uEps, hsol⟩ := (h₁.2.2 u₀Eps ξEps hu₀ hξ).1
  exact ae_eq_of_tendstoInProbTorusBesov hLP
    ((h₁.2.2 u₀Eps ξEps hu₀ hξ).2 uEps hsol) ((h₂.2.2 u₀Eps ξEps hu₀ hξ).2 uEps hsol)

/-- Smooth uniform initial-datum approximation $h_0^\varepsilon \to h_0$ on $\mathbb{T}^1$ as
$\varepsilon \to 0^+$. -/
def IsSmoothTorusUniformApprox (h₀ : UnitAddTorus (Fin 1) → ℝ)
    (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h₀Eps ε (torusQuotient 1 y)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1), |h₀Eps ε x - h₀ x| < δ

/-- Definitional characterization of `IsSmoothTorusUniformApprox`. -/
@[simp, grind =] lemma isSmoothTorusUniformApprox_iff (h₀ : UnitAddTorus (Fin 1) → ℝ)
    (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ) :
    IsSmoothTorusUniformApprox h₀ h₀Eps ↔
      (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h₀Eps ε (torusQuotient 1 y)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
        |h₀Eps ε x - h₀ x| < δ := Iff.rfl

/-- Renormalized 1D KPZ limit predicate on $[0, T] \times \mathbb{T}^1$ relative to a mollifier
$\rho$ and BPHZ counterterm constants $(c_0, c_1)$: smooth uniform initial approximations and smooth
mollified white-noise modifications exist, classical renormalized 1D KPZ solutions exist on $[0, T]$
with probability $\to 1$, and every such family converges uniformly in probability on
$[0, T] \times \mathbb{T}^1$ to $h$. -/
def IsKpzRenormalizedLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (T : ℝ) (h₀ : UnitAddTorus (Fin 1) → ℝ)
    (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (c₀ c₁ : ℝ) (h : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) : Prop :=
  (∃ h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ, IsSmoothTorusUniformApprox h₀ h₀Eps) ∧
  (∀ ε ∈ Ioc (0 : ℝ) 1,
    ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps) ∧
  ∀ (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ) (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ),
    IsSmoothTorusUniformApprox h₀ h₀Eps →
    (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε)) →
    (∃ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
        (kpzCounterterm c₀ c₁ ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)}) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∀ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
        (kpzCounterterm c₀ c₁ ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)}) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      TendstoInProbUniformTorus μ T hEps h

/-- Definitional characterization of `IsKpzRenormalizedLimit`. -/
@[simp, grind =] lemma isKpzRenormalizedLimit_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (T : ℝ) (h₀ : UnitAddTorus (Fin 1) → ℝ)
    (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (c₀ c₁ : ℝ) (h : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) :
    IsKpzRenormalizedLimit μ W T h₀ ρ c₀ c₁ h ↔
      (∃ h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ, IsSmoothTorusUniformApprox h₀ h₀Eps) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
        IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps) ∧
      ∀ (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ) (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ),
        IsSmoothTorusUniformApprox h₀ h₀Eps →
        (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε)) →
        (∃ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
          Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
            (kpzCounterterm c₀ c₁ ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)})
            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        ∀ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
          Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
            (kpzCounterterm c₀ c₁ ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)})
            (𝓝[>] (0 : ℝ)) (𝓝 0) →
          TendstoInProbUniformTorus μ T hEps h := Iff.rfl

/-- Under standard Lean axioms, uniqueness of `IsKpzRenormalizedLimit` for a fixed mollifier
$\rho$ and counterterm
constants $(c_0, c_1)$. -/
theorem IsKpzRenormalizedLimit.ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} {T : ℝ} {h₀ : UnitAddTorus (Fin 1) → ℝ}
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {c₀ c₁ : ℝ} {h₁ h₂ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hh₁ : IsKpzRenormalizedLimit μ W T h₀ ρ c₀ c₁ h₁)
    (hh₂ : IsKpzRenormalizedLimit μ W T h₀ ρ c₀ c₁ h₂) :
    ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1), h₁ om (t, x) = h₂ om (t, x) := by
  classical
  obtain ⟨h₀Eps, hh₀⟩ := hh₁.1
  let ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun ε ↦
    if h : ε ∈ Ioc (0 : ℝ) 1 then (hh₁.2.1 ε h).choose else 0
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε) := fun ε hε ↦ by
    simpa only [ξEps, hε, ↓reduceDIte] using (hh₁.2.1 ε hε).choose_spec
  obtain ⟨hEps, hsol⟩ := (hh₁.2.2 h₀Eps ξEps hh₀ hξ).1
  exact ae_eq_of_tendstoInProbUniformTorus
    ((hh₁.2.2 h₀Eps ξEps hh₀ hξ).2 hEps hsol) ((hh₂.2.2 h₀Eps ξEps hh₀ hξ).2 hEps hsol)

end RenormalizedLimitPredicates

/-! ### Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section StandardAxiomsWitnesses

private lemma ofRealFun_zero_eq {d : ℕ} :
    TorusDistribution.ofRealFun (fun _ : UnitAddTorus (Fin d) ↦ (0 : ℝ)) = 0 := by
  ext k; simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Base case (under standard Lean axioms) (a) for $\Phi^4_3$: with zero noise and zero initial
datum, $u \equiv 0$
solves `IsClassicalPhiFourSolution` for every counterterm $c \in \mathbb{R}$, has continuous real
trajectory $0$ in $\mathcal{C}^\eta(\mathbb{T}^3)$, and converges trivially to $0$. -/
theorem phiFour_baseCase_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ) (η T c : ℝ) :
    IsClassicalPhiFourSolution T c 0 0 0 ∧
    IsContOnTorusBesov χ ϱ η (Icc (0 : ℝ) T) (0 : ℝ → TorusDistribution 3) ∧
    TendstoInProbTorusBesov μ χ ϱ η T
      (fun _ _ _ ↦ TorusDistribution.ofRealFun (0 : UnitAddTorus (Fin 3) → ℝ)) 0 := by
  refine ⟨isClassicalPhiFourSolution_zero T c,
    ⟨fun _ _ ↦ MemTorusBesovHolder.zero χ ϱ η, fun _ _ ↦ by simpa using tendsto_const_nhds⟩, ?_⟩
  have h0 : TorusDistribution.ofRealFun (0 : UnitAddTorus (Fin 3) → ℝ) = 0 := ofRealFun_zero_eq
  simpa [h0] using tendstoInProbTorusBesov_const μ χ ϱ η T (0 : Ω → ℝ → TorusDistribution 3)

/-- Base case (under standard Lean axioms) (b) for $\Phi^4_3$: with zero noise, unit mass
  counterterm
$c = 1$, and
constant initial datum $u_0 \equiv 1$, the stationary field $u \equiv 1$ solves
`IsClassicalPhiFourSolution` and converges trivially in $C([0, T], \mathcal{C}^\eta(\mathbb{T}^3))$
to `TorusDistribution.ofRealConst 1`. -/
theorem phiFour_baseCase_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ} (hLP : IsDyadicLPPartition 3 χ ϱ) (η T : ℝ) :
    IsClassicalPhiFourSolution T 1 0 (fun _ ↦ 1) (fun _ ↦ 1) ∧
    IsRealTorusDistribution (TorusDistribution.ofRealConst (d := 3) 1) ∧
    IsContOnTorusBesov χ ϱ η (Icc (0 : ℝ) T) (fun _ ↦ TorusDistribution.ofRealConst 1) ∧
    TendstoInProbTorusBesov μ χ ϱ η T
      (fun _ _ _ ↦ TorusDistribution.ofRealFun fun _ : UnitAddTorus (Fin 3) ↦ (1 : ℝ))
      (fun _ _ ↦ TorusDistribution.ofRealConst 1) := by
  refine ⟨isClassicalPhiFourSolution_const_one T, isRealTorusDistribution_ofRealConst 1,
    ⟨fun _ _ ↦ memTorusBesovHolder_ofRealConst hLP η 1,
      fun _ _ ↦ by simpa using tendsto_const_nhds⟩, ?_⟩
  rw [← TorusDistribution.ofRealConst_eq_ofRealFun 1]
  exact tendstoInProbTorusBesov_const μ χ ϱ η T (fun _ _ ↦ TorusDistribution.ofRealConst 1)

/-- Sharpness (under standard Lean axioms) counterexample (a) for $\Phi^4_3$: dropping the mass
counterterm $c = 1$
causes $u \equiv 1$ to fail `IsClassicalPhiFourSolution` on every positive horizon $T > 0$. -/
theorem phiFour_sharpness_mass_counterterm_required {T : ℝ} (hT : 0 < T) :
    IsClassicalPhiFourSolution T 1 0 (fun _ ↦ 1) (fun _ ↦ 1) ∧
    ¬ IsClassicalPhiFourSolution T 0 0 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨isClassicalPhiFourSolution_const_one T, not_isClassicalPhiFourSolution_const_one_zero_mass hT⟩

/-- Sharpness (under standard Lean axioms) counterexample (b) for $\Phi^4_3$: `IsParabolicMollifier`
excludes $0$, and
`IsSpatiallyEvenMollifier` is strictly stronger than `IsParabolicMollifier` on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem phiFour_sharpness_spatiallyEven_mollifier :
    ¬ IsParabolicMollifier 3 0 ∧
    ∃ ρ : ℝ × (Fin 3 → ℝ) → ℝ, IsParabolicMollifier 3 ρ ∧ ¬ IsSpatiallyEvenMollifier 3 ρ :=
  ⟨not_isParabolicMollifier_zero 3,
    exists_isParabolicMollifier_not_isSpatiallyEvenMollifier (by omega : 1 ≤ 3)⟩

/-- Under standard Lean axioms, non-tautology witness for `IsPhiFourRenormalizedLimit`: under zero
noise and zero
initial datum, the nonzero constant trajectory $u \equiv 1$ fails `IsPhiFourRenormalizedLimit`. -/
theorem not_isPhiFourRenormalizedLimit_const_one_of_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {χ ϱ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hLP : IsDyadicLPPartition 3 χ ϱ) (η : ℝ) {T : ℝ} (hT : 0 ≤ T) (ρ : ℝ × (Fin 3 → ℝ) → ℝ) :
    ¬ IsPhiFourRenormalizedLimit μ 0 χ ϱ η T 0 ρ 0 0 0
        (fun _ _ ↦ TorusDistribution.ofRealConst 1) := by
  intro hlim
  have hu₀ : IsSmoothTorusInitApprox χ ϱ η 0 (fun _ _ ↦ 0) :=
    ⟨fun _ _ ↦ contDiff_const,
      fun _ _ ↦ by rw [ofRealFun_zero_eq, sub_self]; exact MemTorusBesovHolder.zero χ ϱ η,
      by simp only [ofRealFun_zero_eq, torusBesovDist_self]; exact tendsto_const_nhds⟩
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsSmoothMollifiedWhiteNoiseFor 3 μ 0 ρ ε (0 : Ω → ℝ × UnitAddTorus (Fin 3) → ℝ) :=
    fun _ _ ↦ ⟨.of_forall fun _ ↦ contDiff_const, fun _ ↦ measurable_const,
      fun _ ↦ EventuallyEq.rfl⟩
  have hsol : Tendsto (fun ε : ℝ ↦ μ {om : Ω |
      ¬ IsClassicalPhiFourSolution T (phiFourCounterterm 1 0 0 ε + 0) 0 0 0})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he : ∀ ε : ℝ, {om : Ω |
        ¬ IsClassicalPhiFourSolution T (phiFourCounterterm 1 0 0 ε + 0) 0 0 0} = ∅ := fun ε ↦ by
      ext _; simp [isClassicalPhiFourSolution_zero]
    simp_rw [he, measure_empty]; exact tendsto_const_nhds
  have htend := (hlim.2.2 (fun _ _ ↦ 0) (fun _ ↦ 0) hu₀ hξ).2 (fun _ _ _ ↦ 0) hsol
  have hd_pos : 0 < torusBesovDist χ ϱ η 0 (TorusDistribution.ofRealConst (d := 3) 1) := by
    by_contra hle; push Not at hle
    have hd0 : torusBesovDist χ ϱ η 0 (TorusDistribution.ofRealConst (d := 3) 1) = 0 :=
      le_antisymm hle (torusBesovNorm_nonneg _ _ _ _)
    have hm : MemTorusBesovHolder χ ϱ η (0 - TorusDistribution.ofRealConst (d := 3) 1) :=
      (MemTorusBesovHolder.zero χ ϱ η).sub (memTorusBesovHolder_ofRealConst hLP η 1)
    have h01 := eq_of_torusBesovDist_eq_zero hLP hm hd0
    have hv := congr_arg (fun w : TorusDistribution 3 ↦ w.val 0) h01
    simp at hv
  have hbad : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T,
      ¬ MemTorusBesovHolder χ ϱ η
          (TorusDistribution.ofRealFun (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) -
            TorusDistribution.ofRealConst 1) ∨
        torusBesovDist χ ϱ η 0 (TorusDistribution.ofRealConst (d := 3) 1) ≤
          torusBesovDist χ ϱ η
            (TorusDistribution.ofRealFun (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)))
            (TorusDistribution.ofRealConst 1)} = univ := by
    ext om; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨0, left_mem_Icc.mpr hT, Or.inr (by rw [ofRealFun_zero_eq])⟩
  have h1 := htend _ hd_pos
  simp only [hbad, measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1)

/-- Base case (under standard Lean axioms) (a) for 1D KPZ: with zero noise and constant initial
  datum
$h_0 \equiv a$,
$h(t, x) = a - c t$ solves `IsClassicalKpzSolution`, $w = \exp(h)$ is strictly positive and solves
`IsClassicalLinearHeatSolution`, and constant approximation converges uniformly in probability. -/
theorem kpz_baseCase_linear_drift_coleHopf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T c a : ℝ) :
    let h : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ a - c * z.1
    IsClassicalKpzSolution T c 0 (fun _ ↦ a) h ∧
    IsClassicalLinearHeatSolution T c 0 (fun _ ↦ Real.exp a) (fun z ↦ Real.exp (h z)) ∧
    (∀ z : ℝ × UnitAddTorus (Fin 1), 0 < Real.exp (h z) ∧ Real.log (Real.exp (h z)) = h z) ∧
    TendstoInProbUniformTorus μ T (fun _ _ ↦ h) (fun _ ↦ h) :=
  ⟨isClassicalKpzSolution_linear_drift T c a,
    exp_isClassicalHeat_of_isClassicalKpzSolution (isClassicalKpzSolution_linear_drift T c a),
    fun z ↦ ⟨Real.exp_pos (a - c * z.1), Real.log_exp (a - c * z.1)⟩,
    tendstoInProbUniformTorus_const μ T _⟩

/-- Base case (under standard Lean axioms) (b) for 1D KPZ: for any constant initial height $h_0
\equiv a$ with zero
noise and zero counterterm ($c = 0$), the stationary field $h(t, x) \equiv a$ and its Cole–Hopf
exponential $w(t, x) \equiv e^a$ satisfy classical KPZ, the periodic heat flow identity, strict
infimum positivity $0 < \inf w$ on $[0, T] \times \mathbb{T}^1$, `torusLogField w = h`, and
uniform Cole–Hopf exponential convergence in probability via `tendstoInProbUniformTorus_exp`. -/
theorem kpz_baseCase_stationary_const_coleHopf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T) (a : ℝ) :
    let w : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const _ (Real.exp a)
    IsClassicalKpzSolution T 0 0 (fun _ ↦ a) (fun _ ↦ a) ∧
    (∀ t x, torusHeatFlow1D (fun _ ↦ Real.exp a) t x = Real.exp a) ∧
    0 < sInf (Set.range w) ∧
    (∀ z, torusLogField w z = a ∧ Real.exp (torusLogField w z) = w z) ∧
    TendstoInProbUniformTorus μ T (fun _ _ _ ↦ Real.exp a) (fun _ _ ↦ Real.exp a) := by
  have hkpz : IsClassicalKpzSolution T 0 0 (fun _ ↦ a) (fun _ ↦ a) := by
    simpa only [zero_mul, sub_zero] using isClassicalKpzSolution_linear_drift T 0 a
  have hpos : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      0 < ContinuousMap.const (Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) (Real.exp a) z :=
    fun _ ↦ Real.exp_pos a
  refine ⟨hkpz, fun t x ↦ torusHeatFlow1D_const (Real.exp a) t x,
    sInf_range_pos_of_pos hT.le hpos, fun z ↦ ?_, ?_⟩
  · rw [torusLogField_apply_of_pos hpos z]
    exact ⟨Real.log_exp a, Real.exp_log (Real.exp_pos a)⟩
  · exact tendstoInProbUniformTorus_exp (Eventually.of_forall fun _ ↦ continuousOn_const)
      (fun _ _ _ ↦ measurable_const) (tendstoInProbUniformTorus_const μ T (fun _ _ ↦ a))

/-- Sharpness (under standard Lean axioms) counterexample (a) for 1D KPZ: `kpzZeroSpikeFun`
represents $0$ as a
periodic distribution (hence belongs to $\mathcal{C}^\beta(\mathbb{T}^1)$ for every
$\beta \in \mathbb{R}$), yet is discontinuous and admits no classical KPZ solution on any
$T > 0$, showing `Continuous h₀` cannot be weakened to distributional Besov regularity. -/
theorem kpz_sharpness_continuous_init_required {T : ℝ} (hT : 0 < T) (c β : ℝ)
    (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    TorusDistribution.ofRealFun kpzZeroSpikeFun = 0 ∧
    MemTorusBesovHolder (canonicalLPChi 1) (canonicalLPRho 1) β
      (TorusDistribution.ofRealFun kpzZeroSpikeFun) ∧
    ¬ Continuous kpzZeroSpikeFun ∧
    ¬ ∃ h : ℝ × UnitAddTorus (Fin 1) → ℝ, IsClassicalKpzSolution T c ξ kpzZeroSpikeFun h :=
  ⟨torusDistribution_ofRealFun_kpzZeroSpikeFun, memTorusBesovHolder_kpzZeroSpikeFun β,
    not_continuous_kpzZeroSpikeFun, not_exists_isClassicalKpzSolution_kpzZeroSpikeFun hT ξ⟩

/-- Sharpness (under standard Lean axioms) counterexample (b) for 1D KPZ: with counterterm $c = 1$,
$h \equiv 0$ fails
`IsClassicalKpzSolution` on every positive horizon $T > 0$. -/
theorem kpz_sharpness_counterterm_required {T : ℝ} (hT : 0 < T) :
    IsClassicalKpzSolution T 0 0 0 0 ∧ ¬ IsClassicalKpzSolution T 1 0 0 0 :=
  ⟨by simpa [Pi.zero_def] using isClassicalKpzSolution_linear_drift T 0 0,
    not_isClassicalKpzSolution_zero hT⟩

/-- Under standard Lean axioms, non-tautology witness for `IsKpzRenormalizedLimit`: under zero
noise and zero initial
height, the nonzero constant field $h \equiv 1$ fails `IsKpzRenormalizedLimit`. -/
theorem not_isKpzRenormalizedLimit_const_one_of_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T) (ρ : ℝ × (Fin 1 → ℝ) → ℝ) :
    ¬ IsKpzRenormalizedLimit μ 0 T 0 ρ 0 0 (fun _ _ ↦ 1) := by
  intro hlim
  have hh₀ : IsSmoothTorusUniformApprox 0 (fun _ _ ↦ 0) :=
    ⟨fun _ _ ↦ contDiff_const, fun δ hδ ↦ Eventually.of_forall fun _ _ ↦ by simpa using hδ⟩
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsSmoothMollifiedWhiteNoiseFor 1 μ 0 ρ ε (0 : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) :=
    fun _ _ ↦ ⟨.of_forall fun _ ↦ contDiff_const, fun _ ↦ measurable_const,
      fun _ ↦ EventuallyEq.rfl⟩
  have hsol : Tendsto (fun ε : ℝ ↦ μ {om : Ω |
      ¬ IsClassicalKpzSolution T (kpzCounterterm 0 0 ε) 0 0 0}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he : ∀ ε : ℝ,
        {om : Ω | ¬ IsClassicalKpzSolution T (kpzCounterterm 0 0 ε) 0 0 0} = ∅ := fun ε ↦ by
      have hk0 : kpzCounterterm 0 0 ε = 0 := by simp [kpzCounterterm_def]
      ext _; simp [hk0, show IsClassicalKpzSolution T 0 0 0 0 from by
        simpa [Pi.zero_def] using isClassicalKpzSolution_linear_drift T 0 0]
    simp_rw [he, measure_empty]; exact tendsto_const_nhds
  have htend := (hlim.2.2 (fun _ _ ↦ 0) (fun _ ↦ 0) hh₀ hξ).2 (fun _ _ _ ↦ 0) hsol
  have hbad : {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1|} = univ := by
    ext om; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨0, left_mem_Icc.mpr hT, 0, by norm_num⟩
  have h1 := htend (1 / 2) (by norm_num)
  simp only [hbad, measure_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1)

end StandardAxiomsWitnesses

/-! ### Megatheorem 1 — Renormalized Well-Posedness of Dynamical $\Phi^4_3$ -/

section PhiFourMegatheorem

end PhiFourMegatheorem

/-! ### Megatheorem 2 — 1D KPZ BPHZ Renormalization and Cole–Hopf Equivalence -/

section KpzMegatheorem

/-- **BPHZ Renormalization and Cole–Hopf Well-Posedness for 1D KPZ on $\mathbb{T}^1$**
(Hairer 2013, *Ann. of Math.* 178(2), 559–664; Bruned–Hairer–Zambotti 2019, *Invent. Math.*
215, 1039–1156): there exist deterministic BPHZ counterterm functionals $c_0, c_1$ depending only
on the mollifier $\rho$ such that for every periodic space-time white noise $W$ on
$\mathbb{R} \times \mathbb{T}^1$, horizon $T > 0$, and continuous initial height profile
$h_0 \in C(\mathbb{T}^1, \mathbb{R})$, there exists a unique mild Itô–Walsh multiplicative SHE
solution $w$ with $w(0, \cdot) = \exp(h_0)$ which is almost surely strictly positive on
$[0, T] \times \mathbb{T}^1$, and for every spatially-even parabolic mollifier $\rho$, classical
renormalized 1D KPZ solutions with counterterm $c_0(\rho)\varepsilon^{-1} + c_1(\rho)$ converge
uniformly in probability on $[0, T] \times \mathbb{T}^1$ to the Cole–Hopf height $h = \log w$. -/
theorem bhz_kpzOneDim_coleHopf_wellPosedness.{u} :
    ∃ c₀ c₁ : (ℝ × (Fin 1 → ℝ) → ℝ) → ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
        (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ), IsTorusSpaceTimeWhiteNoise 1 μ W →
        ∀ (T : ℝ) (hT : 0 < T) (h₀ : UnitAddTorus (Fin 1) → ℝ), Continuous h₀ →
          ∃ w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
            IsUniqueMildTorusMultiplicativeSheSolution μ T W (fun x ↦ Real.exp (h₀ x)) w ∧
            (∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), 0 < w om z) ∧
            ∀ ρ : ℝ × (Fin 1 → ℝ) → ℝ, IsSpatiallyEvenMollifier 1 ρ →
              IsKpzRenormalizedLimit μ W T h₀ ρ (c₀ ρ) (c₁ ρ)
                (fun om z ↦ Real.log (clampIccTorusField hT.le (w om) z)) := by
  refine ⟨KpzColeHopf.kpzC0, KpzColeHopf.kpzC1, fun {Ω} _ μ W hW T hT h₀ hcont ↦ ?_⟩
  let w := KpzColeHopf.mildTorusSheSol hW hT (Real.continuous_exp.comp hcont)
  refine ⟨w,
    KpzColeHopf.isUniqueMildTorusMultiplicativeSheSolution_mildTorusSheSol hW hT
      (Real.continuous_exp.comp hcont),
    KpzColeHopf.mildTorusSheSol_exp_pos_ae hW hT hcont,
    fun ρ hρ ↦ ?_⟩
  exact KpzColeHopf.kpz_coleHopf_limit_raw hW hT hcont hρ
    (fun om z ↦ Real.log (clampIccTorusField hT.le (w om) z))
    (fun om t ht x ↦ by rw [clampIccTorusField_of_mem hT.le (w om) ht x])

/-- **Mollifier invariance for 1D KPZ on $\mathbb{T}^1$**: any two spatially-even parabolic
mollifiers $\rho_1, \rho_2$ produce $\mu$-a.e. identical limiting KPZ height fields on
$[0, T] \times \mathbb{T}^1$. -/
theorem kpzOneDim_mollifier_invariance.{u} :
    ∃ c₀ c₁ : (ℝ × (Fin 1 → ℝ) → ℝ) → ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
        (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ), IsTorusSpaceTimeWhiteNoise 1 μ W →
        ∀ (T : ℝ), 0 < T → ∀ (h₀ : UnitAddTorus (Fin 1) → ℝ), Continuous h₀ →
          ∀ (ρ₁ ρ₂ : ℝ × (Fin 1 → ℝ) → ℝ),
            IsSpatiallyEvenMollifier 1 ρ₁ → IsSpatiallyEvenMollifier 1 ρ₂ →
            ∀ h₁ h₂ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
              IsKpzRenormalizedLimit μ W T h₀ ρ₁ (c₀ ρ₁) (c₁ ρ₁) h₁ →
              IsKpzRenormalizedLimit μ W T h₀ ρ₂ (c₀ ρ₂) (c₁ ρ₂) h₂ →
              ∀ᵐ om ∂μ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1),
                h₁ om (t, x) = h₂ om (t, x) := by
  obtain ⟨c₀, c₁, hall⟩ := bhz_kpzOneDim_coleHopf_wellPosedness.{u}
  refine ⟨c₀, c₁, fun μ W hW T hT h₀ hcont ρ₁ ρ₂ hρ₁ hρ₂ h₁ h₂ hh₁ hh₂ ↦ ?_⟩
  obtain ⟨w, _, _, hlim⟩ := hall μ W hW T hT h₀ hcont
  filter_upwards [hh₁.ae_eq (hlim ρ₁ hρ₁), hh₂.ae_eq (hlim ρ₂ hρ₂)] with om e1 e2 t ht x
  exact (e1 t ht x).trans (e2 t ht x).symm

/-- **Mollifier-difference uniform convergence for 1D KPZ**: the difference of classical
renormalized 1D KPZ solutions driven by any two spatially-even parabolic mollifiers $\rho_1, \rho_2$
converges uniformly in probability to $0$ on $[0, T] \times \mathbb{T}^1$. -/
theorem kpzOneDim_mollifier_diff_tendstoInProb.{u} :
    ∃ c₀ c₁ : (ℝ × (Fin 1 → ℝ) → ℝ) → ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
        (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ), IsTorusSpaceTimeWhiteNoise 1 μ W →
        ∀ (T : ℝ), 0 < T → ∀ (h₀ : UnitAddTorus (Fin 1) → ℝ), Continuous h₀ →
          ∀ (ρ₁ ρ₂ : ℝ × (Fin 1 → ℝ) → ℝ),
            IsSpatiallyEvenMollifier 1 ρ₁ → IsSpatiallyEvenMollifier 1 ρ₂ →
            ∀ (h₀Eps₁ h₀Eps₂ : ℝ → UnitAddTorus (Fin 1) → ℝ)
              (ξEps₁ ξEps₂ hEps₁ hEps₂ : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ),
              IsSmoothTorusUniformApprox h₀ h₀Eps₁ → IsSmoothTorusUniformApprox h₀ h₀Eps₂ →
              (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ₁ ε (ξEps₁ ε)) →
              (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ₂ ε (ξEps₂ ε)) →
              Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
                (kpzCounterterm (c₀ ρ₁) (c₁ ρ₁) ε) (ξEps₁ ε om) (h₀Eps₁ ε) (hEps₁ ε om)})
                (𝓝[>] (0 : ℝ)) (𝓝 0) →
              Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
                (kpzCounterterm (c₀ ρ₂) (c₁ ρ₂) ε) (ξEps₂ ε om) (h₀Eps₂ ε) (hEps₂ ε om)})
                (𝓝[>] (0 : ℝ)) (𝓝 0) →
              TendstoInProbUniformTorus μ T (fun ε om z ↦ hEps₁ ε om z - hEps₂ ε om z) 0 := by
  obtain ⟨c₀, c₁, hall⟩ := bhz_kpzOneDim_coleHopf_wellPosedness.{u}
  refine ⟨c₀, c₁, fun μ W hW T hT h₀ hcont ρ₁ ρ₂ hρ₁ hρ₂
    h₀Eps₁ h₀Eps₂ ξEps₁ ξEps₂ hEps₁ hEps₂ hh₀₁ hh₀₂ hξ₁ hξ₂ hs₁ hs₂ ↦ ?_⟩
  obtain ⟨w, _, _, hlim⟩ := hall μ W hW T hT h₀ hcont
  exact tendstoInProbUniformTorus_diff_of_same_limit
    (((hlim ρ₁ hρ₁).2.2 h₀Eps₁ ξEps₁ hh₀₁ hξ₁).2 hEps₁ hs₁)
    (((hlim ρ₂ hρ₂).2.2 h₀Eps₂ ξEps₂ hh₀₂ hξ₂).2 hEps₂ hs₂)

/-- **Uniform Cole–Hopf exponential convergence for 1D KPZ**: along any spatially-even parabolic
mollifier $\rho$, the exponentials $\exp(h_\varepsilon)$ of classical renormalized KPZ solutions
solve the linear multiplicative heat equation (`IsClassicalLinearHeatSolution`) and converge
uniformly in probability on $[0, T] \times \mathbb{T}^1$ to the unique mild torus SHE solution $w$.
-/
theorem kpzOneDim_coleHopf_exp_tendstoInProb.{u} :
    ∃ c₀ c₁ : (ℝ × (Fin 1 → ℝ) → ℝ) → ℝ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
        (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ), IsTorusSpaceTimeWhiteNoise 1 μ W →
        ∀ (T : ℝ) (hT : 0 < T) (h₀ : UnitAddTorus (Fin 1) → ℝ), Continuous h₀ →
          ∃ w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
            IsUniqueMildTorusMultiplicativeSheSolution μ T W (fun x ↦ Real.exp (h₀ x)) w ∧
            ∀ (ρ : ℝ × (Fin 1 → ℝ) → ℝ), IsSpatiallyEvenMollifier 1 ρ →
              ∀ (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ)
                (ξEps hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ),
                IsSmoothTorusUniformApprox h₀ h₀Eps →
                (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε)) →
                (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ om ∂μ,
                  IsClassicalKpzSolution T (kpzCounterterm (c₀ ρ) (c₁ ρ) ε)
                    (ξEps ε om) (h₀Eps ε) (hEps ε om)) →
                (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ om ∂μ,
                  IsClassicalLinearHeatSolution T (kpzCounterterm (c₀ ρ) (c₁ ρ) ε)
                    (ξEps ε om) (fun x ↦ Real.exp (h₀Eps ε x))
                    (fun z ↦ Real.exp (hEps ε om z))) ∧
                TendstoInProbUniformTorus μ T (fun ε om z ↦ Real.exp (hEps ε om z))
                  (fun om z ↦ clampIccTorusField hT.le (w om) z) := by
  obtain ⟨c₀, c₁, hall⟩ := bhz_kpzOneDim_coleHopf_wellPosedness.{u}
  refine ⟨c₀, c₁, fun {Ω} _ μ W hW T hT h₀ hcont ↦ ?_⟩
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  obtain ⟨w, hshe, hpos, hlim⟩ := hall μ W hW T hT h₀ hcont
  refine ⟨w, hshe, fun ρ hρ h₀Eps ξEps hEps hh₀ hξ hsol ↦ ⟨fun ε hε ↦ (hsol ε hε).mono fun _ h ↦
    exp_isClassicalHeat_of_isClassicalKpzSolution h, ?_⟩⟩
  have hsol_prob : Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
      (kpzCounterterm (c₀ ρ) (c₁ ρ) ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)})
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε; exact (ae_iff.mp (hsol ε hε)).symm
  have hh_lim := ((hlim ρ hρ).2.2 h₀Eps ξEps hh₀ hξ).2 hEps hsol_prob
  have hf_cont : ∀ᵐ om ∂μ, ContinuousOn
      (fun z ↦ Real.log (clampIccTorusField hT.le (w om) z)) (Icc (0 : ℝ) T ×ˢ univ) :=
    hpos.mono fun om hom ↦ (Real.continuousOn_log.comp_continuous
      (continuous_clampIccTorusField hT.le (w om)) fun z ↦ (hom _).ne').continuousOn
  obtain ⟨ℱ, _, _, hmild, _⟩ := hshe
  have hf_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 1),
      Measurable fun om ↦ Real.log (clampIccTorusField hT.le (w om) (t, x)) := fun t ht x ↦ by
    have heq : (fun om ↦ Real.log (clampIccTorusField hT.le (w om) (t, x))) =
        fun om ↦ Real.log (w om (⟨t, ht⟩, x)) :=
      funext fun om ↦ by rw [clampIccTorusField_of_mem hT.le (w om) ht x]
    rw [heq]; exact Real.measurable_log.comp ((hmild.1 ⟨t, ht⟩ x).mono (ℱ.le t) le_rfl)
  refine (tendstoInProbUniformTorus_exp hf_cont hf_meas hh_lim).congr_right ?_
  filter_upwards [hpos] with om hom t ht x
  rw [clampIccTorusField_of_mem hT.le (w om) ht x, Real.exp_log (hom (⟨t, ht⟩, x))]

/-- **Almost-sure strict infimum positivity for the periodic 1D multiplicative SHE**: for any
continuous $h_0 : \mathbb{T}^1 \to \mathbb{R}$ and $T > 0$, the unique mild torus SHE solution $w$
with $w(0, \cdot) = \exp(h_0)$ satisfies $\inf_{[0, T] \times \mathbb{T}^1} w > 0$ almost surely. -/
theorem kpzOneDim_she_inf_pos_ae.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {h₀ : UnitAddTorus (Fin 1) → ℝ} (hcont : Continuous h₀) :
    ∃ w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
      IsUniqueMildTorusMultiplicativeSheSolution μ T W (fun x ↦ Real.exp (h₀ x)) w ∧
      ∀ᵐ om ∂μ, 0 < sInf (range (w om)) := by
  obtain ⟨_, _, hall⟩ := bhz_kpzOneDim_coleHopf_wellPosedness.{u}
  obtain ⟨w, hshe, hpos, _⟩ := hall μ W hW T hT h₀ hcont
  exact ⟨w, hshe, hpos.mono fun _ hom ↦ sInf_range_pos_of_pos hT.le hom⟩

/-- **Almost-sure Cole–Hopf logarithmic identity on $[0, T] \times \mathbb{T}^1$**: the continuous
KPZ height field $h = \log w \in C([0, T] \times \mathbb{T}^1, \mathbb{R})$ satisfies
$\exp(h(\omega, z)) = w(\omega, z)$ and $h(\omega, z) = \log(w(\omega, z))$ everywhere on
$[0, T] \times \mathbb{T}^1$ almost surely. -/
theorem kpzOneDim_coleHopf_log_identity.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {h₀ : UnitAddTorus (Fin 1) → ℝ} (hcont : Continuous h₀) :
    ∃ (w h : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)),
      IsUniqueMildTorusMultiplicativeSheSolution μ T W (fun x ↦ Real.exp (h₀ x)) w ∧
      ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        0 < w om z ∧ Real.exp (h om z) = w om z ∧ h om z = Real.log (w om z) := by
  obtain ⟨_, _, hall⟩ := bhz_kpzOneDim_coleHopf_wellPosedness.{u}
  obtain ⟨w, hshe, hpos, _⟩ := hall μ W hW T hT h₀ hcont
  refine ⟨w, fun om ↦ torusLogField (w om), hshe, ?_⟩
  filter_upwards [hpos] with om hom z
  have hlog := torusLogField_apply_of_pos hom z
  exact ⟨hom z, by rw [hlog, Real.exp_log (hom z)], hlog⟩

end KpzMegatheorem

end ProbabilityTheory
