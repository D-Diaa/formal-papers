module

public import PaperLib.Optimization.WassersteinDRO.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Wasserstein Variation Regularization: Lipschitz and Smooth Gradient Bounds

Exact `1`-Wasserstein Lipschitz variation regularization on normed Borel spaces and quantitative
`p`-Wasserstein (`1 < p < ∞`) gradient-norm variation regularization on separable real Hilbert
spaces:

1. **Exact `1`-Wasserstein variation regularization** (Mohajerin Esfahani–Kuhn, *Mathematical
   Programming* 171(1):115–166, 2018, Theorem 6.3): for a Borel probability measure `P` with finite
   first moment on a real normed space `E`, radius `0 ≤ ε`, and `L`-Lipschitz objective `f : E → ℝ`,
   the worst-case expectation over `ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε`
   never exceeds `∫ ξ, f ξ ∂P + ε * L`, and equals `∫ ξ, f ξ ∂P + ε * L` whenever `f` attains
   asymptotic slope `L` along an unbounded sequence (or unit ray).
2. **`p`-Wasserstein gradient-norm variation regularization** (Gao–Chen–Kleywegt, *Operations
   Research*, 2022, Lemma 1): on a separable real Hilbert Borel space `H` with conjugate exponents
   `1 < p` and `1 / p + 1 / q = 1`, any everywhere differentiable `f : H → ℝ` whose gradient is
   `(p - 1)`-Hölder continuous with constant `L ≥ 0` satisfies the two-sided Taylor–Hölder bound
   `|f y - f x - ⟪∇f x, y - x⟫_ℝ| ≤ (L / p) * ‖y - x‖ ^ p` and the quantitative variation
   regularization sandwich
   `|sup_{Q ∈ B_p(P, ε)} ∫ f dQ - (∫ f dP + ε * ‖∇f‖_{L^q(P)})| ≤ (L / p) * ε ^ p`, together with
   its quadratic `2`-Wasserstein specialization for `L`-Lipschitz gradients.
3. **Sharpness and counterexample witnesses**: exact evaluations on `ℝ` around `Measure.dirac 0`
   for `f = abs` (`p = 1`, value `ε`), `f x = x ^ 2 / 2` (`p = 2`, value `(1 / 2) * ε ^ 2`
   saturating the `(L / p) * ε ^ p` remainder when `∇f = 0` `P`-a.e.), and `f x = min |x| 1`
   exhibiting a strict gap when the asymptotic Lipschitz slope vanishes.

Every result in this module is proved under standard Lean axioms.

## Main declarations

- `Optimization.integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one`,
  `Optimization.abs_integral_sub_le_lipschitz_of_mem_wassersteinAmbiguityBall_one`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_one_le_add_lipschitz`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz_of_ray`.
- `Optimization.abs_sub_sub_inner_gradient_le`,
  `Optimization.integrable_norm_gradient_rpow_of_hasFiniteMoment`,
  `Optimization.abs_sSup_integral_wassersteinAmbiguityBall_sub_le_rpow`,
  `Optimization.abs_sSup_integral_wassersteinAmbiguityBall_two_sub_le_sq`.
- `Optimization.sSup_integral_wassersteinAmbiguityBall_one_abs_dirac_zero`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_two_half_sq_dirac_zero`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_one_min_abs_one_lt`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Optimization

/-! ### 1. Exact `1`-Wasserstein Lipschitz variation regularization -/

private lemma lipschitzWith_norm_sub_const {E : Type*} [NormedAddCommGroup E] (ξ₀ : E) :
    LipschitzWith 1 (fun ξ : E ↦ ‖ξ - ξ₀‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - ξ₀) (y - ξ₀)

section WassersteinOneVariation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma hasFiniteMoment_of_mem_wassersteinAmbiguityBall {p : ℝ≥0∞} {S : Set E}
    {P Q : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment p P) {ε : ℝ}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S P ε) :
    TauCeti.HasFiniteMoment p Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have hne : TauCeti.wassersteinEDist p P Q ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ.2.2
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hP).2 hne

/-- Pointwise `1`-Wasserstein Lipschitz expectation bound: for every `Q` in the `1`-Wasserstein
ambiguity ball of radius `ε ≥ 0` centered at `P`, an `L`-Lipschitz function `f : E → ℝ` satisfies
`∫ ξ, f ξ ∂Q ≤ ∫ ξ, f ξ ∂P + ε * (L : ℝ)`. -/
theorem integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one
    {P Q : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε)
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    ∫ ξ, f ξ ∂Q ≤ ∫ ξ, f ξ ∂P + ε * (L : ℝ) := by
  have : IsProbabilityMeasure Q := hQ.1
  have hQ_mom : TauCeti.HasFiniteMoment 1 Q :=
    hasFiniteMoment_of_mem_wassersteinAmbiguityBall hP hQ
  have hfP : Integrable f P := hP.integrable_of_lipschitzWith hf
  have hfQ : Integrable f Q := hQ_mom.integrable_of_lipschitzWith hf
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / ((L : ℝ) + 1)
  have hδ' : 0 < δ' := div_pos hδ (by positivity)
  have hlt : TauCeti.wassersteinEDist 1 Q P < ENNReal.ofReal (ε + δ') :=
    hQ.2.2.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hae_edist : AEStronglyMeasurable (fun z : E × E ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  have hlin0 : ∫⁻ z, edist z.1 z.2 ∂π < ENNReal.ofReal (ε + δ') := by
    simpa [eLpNorm_one_eq_lintegral_eNorm hae_edist, eNorm_eq_self] using hπ_lt
  have hlin : ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π < ENNReal.ofReal (ε + δ') := by
    simpa only [eDist_eq_eNorm_sub] using hlin0
  have hint_norm : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π :=
    ⟨((continuous_fst.sub continuous_snd).norm).measurable.aestronglyMeasurable,
      by simpa [HasFiniteIntegral] using hlin.trans_le le_top⟩
  have hint_norm_le : ∫ z, ‖z.1 - z.2‖ ∂π ≤ ε + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z : E × E ↦ norm_nonneg (z.1 - z.2))
      hint_norm.aestronglyMeasurable]
    have hle_lint : (∫⁻ z, ENNReal.ofReal ‖z.1 - z.2‖ ∂π) ≤ ENNReal.ofReal (ε + δ') := by
      simpa only [ofReal_norm] using hlin.le
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle_lint
  have hint_fst : Integrable (fun z : E × E ↦ f z.1) π := hπ.integrable_comp_fst hfQ
  have hint_snd : Integrable (fun z : E × E ↦ f z.2) π := hπ.integrable_comp_snd hfP
  have hpt : ∀ z : E × E, f z.1 - f z.2 ≤ (L : ℝ) * ‖z.1 - z.2‖ := fun z ↦ by
    have hd := hf.dist_le_mul z.1 z.2
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hmono : ∫ z, (f z.1 - f z.2) ∂π ≤ ∫ z, (L : ℝ) * ‖z.1 - z.2‖ ∂π :=
    integral_mono (hint_fst.sub hint_snd) (hint_norm.const_mul (L : ℝ)) hpt
  rw [integral_sub hint_fst hint_snd, hπ.integral_comp_fst hfQ.aestronglyMeasurable,
    hπ.integral_comp_snd hfP.aestronglyMeasurable, integral_const_mul] at hmono
  have hmul : (L : ℝ) * ∫ z, ‖z.1 - z.2‖ ∂π ≤ (L : ℝ) * (ε + δ') :=
    mul_le_mul_of_nonneg_left hint_norm_le L.coe_nonneg
  have hLδ : (L : ℝ) * δ' ≤ δ := by
    have hle1 : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [L.coe_nonneg])
    calc
      (L : ℝ) * δ' = ((L : ℝ) / ((L : ℝ) + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith

/-- Two-sided `1`-Wasserstein Lipschitz expectation perturbation bound across
`ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε`. -/
theorem abs_integral_sub_le_lipschitz_of_mem_wassersteinAmbiguityBall_one
    {P Q : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε)
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    |∫ ξ, f ξ ∂Q - ∫ ξ, f ξ ∂P| ≤ ε * (L : ℝ) := by
  have hpos := integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one hP hε hQ hf
  have hf_neg : LipschitzWith L (fun ξ ↦ -f ξ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le_mul x y
  have hneg := integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one hP hε hQ hf_neg
  simp only [integral_neg] at hneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **`1`-Wasserstein Lipschitz variation regularization upper bound** (Mohajerin Esfahani–Kuhn
2018, Theorem 6.3(i)): for any `L`-Lipschitz function `f : E → ℝ`, radius `0 ≤ ε`, and probability
measure `P` with finite first moment,
`sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' wassersteinAmbiguityBall 1 Set.univ P ε) ≤ ∫ ξ, f ξ ∂P + ε * L`. -/
theorem sSup_integral_wassersteinAmbiguityBall_one_le_add_lipschitz
    {P : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε) ≤
      ∫ ξ, f ξ ∂P + ε * (L : ℝ) := by
  have hP_mem : P ∈ ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 Set.univ P ε (by simp)
  refine csSup_le (Set.Nonempty.image _ ⟨P, hP_mem⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one hP hε hQ hf

private lemma twoPointPerturb_mem_wassersteinAmbiguityBall_one
    {P : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    (ξ₀ u : E) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcost : α * (‖u - ξ₀‖ + ∫ ξ, ‖ξ - ξ₀‖ ∂P) ≤ ε) :
    ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • Measure.dirac u ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε := by
  let Q : Measure E := ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • Measure.dirac u
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]⟩
  let π₂ : Measure (E × E) := P.map fun x ↦ (x, u)
  have hπ₂ : TauCeti.IsCoupling π₂ P (Measure.dirac u) :=
    ⟨(Measure.fst_map_prodMk measurable_id' measurable_const).trans Measure.map_id,
      (Measure.snd_map_prodMk measurable_id' measurable_const).trans
        (by rw [Measure.map_const, measure_univ, one_smul])⟩
  let π : Measure (E × E) :=
    ENNReal.ofReal (1 - α) • P.diagonalCoupling + ENNReal.ofReal α • π₂
  have hP_sum : ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • P = P := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  have hπ : TauCeti.IsCoupling π P Q := by
    simpa only [π, Q, hP_sum] using
      (P.isCoupling_diagonalCoupling.smul (ENNReal.ofReal (1 - α))).add
        (hπ₂.smul (ENNReal.ofReal α))
  have hdiag : ∫⁻ z, edist z.1 z.2 ∂P.diagonalCoupling = 0 := by
    rw [← P.measurePreserving_diagonal.map_eq,
      lintegral_map measurable_edist (measurable_id'.prodMk measurable_id')]
    simp
  have hint_norm : Integrable (fun ξ : E ↦ ‖ξ - ξ₀‖) P :=
    hP.integrable_of_lipschitzWith (lipschitzWith_norm_sub_const ξ₀)
  have hπ₂_lint : ∫⁻ z, edist z.1 z.2 ∂π₂ ≤
      ENNReal.ofReal (‖u - ξ₀‖ + ∫ ξ, ‖ξ - ξ₀‖ ∂P) := by
    rw [lintegral_map measurable_edist (measurable_id'.prodMk measurable_const)]
    have htri : ∀ ξ : E, edist ξ u ≤ ENNReal.ofReal (‖u - ξ₀‖ + ‖ξ - ξ₀‖) := fun ξ ↦ by
      rw [eDist_eq_eNorm_sub, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖ξ - u‖ = ‖(ξ - ξ₀) - (u - ξ₀)‖ := by congr 1; abel
      rw [h1, add_comm]
      exact norm_sub_le (ξ - ξ₀) (u - ξ₀)
    refine (lintegral_mono htri).trans_eq ?_
    have hint_sum : Integrable (fun ξ : E ↦ ‖u - ξ₀‖ + ‖ξ - ξ₀‖) P :=
      (integrable_const _).add hint_norm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      (.of_forall fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)),
      integral_add (integrable_const _) hint_norm, integral_const, probReal_univ, one_smul]
  have hW : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist,
      TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist P Q]
    calc
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2) P Q
          ≤ ∫⁻ z, edist z.1 z.2 ∂π := TauCeti.transportCost_le_lintegral hπ _
      _ = ENNReal.ofReal α * ∫⁻ z, edist z.1 z.2 ∂π₂ := by
            simp [π, lintegral_add_measure, lintegral_smul_measure, hdiag]
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal (‖u - ξ₀‖ + ∫ ξ, ‖ξ - ξ₀‖ ∂P) := by gcongr
      _ = ENNReal.ofReal (α * (‖u - ξ₀‖ + ∫ ξ, ‖ξ - ξ₀‖ ∂P)) := (ENNReal.ofReal_mul hα0).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hcost
  exact ⟨hQ_prob, by simp, hW⟩

/-- **Exact `1`-Wasserstein Lipschitz variation regularization** (Mohajerin Esfahani–Kuhn 2018,
Theorem 6.3): if `f : E → ℝ` is `L`-Lipschitz and attains asymptotic slope `L` along an unbounded
sequence `u : ℕ → E` relative to a basepoint `ξ₀ : E`, then for every probability measure `P` with
finite first moment and every radius `0 ≤ ε`,
`sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' wassersteinAmbiguityBall 1 Set.univ P ε) = ∫ ξ, f ξ ∂P + ε * L`. -/
theorem sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz
    {P : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f)
    {ξ₀ : E} {u : ℕ → E} (hu_pos : ∀ k, 0 < ‖u k - ξ₀‖)
    (hu_norm : Filter.Tendsto (fun k ↦ ‖u k - ξ₀‖) Filter.atTop Filter.atTop)
    (hu_slope : Filter.Tendsto (fun k ↦ (f (u k) - f ξ₀) / ‖u k - ξ₀‖)
      Filter.atTop (nhds (L : ℝ))) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε) =
      ∫ ξ, f ξ ∂P + ε * (L : ℝ) := by
  let B := ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε
  have hle := sSup_integral_wassersteinAmbiguityBall_one_le_add_lipschitz hP hε hf
  have hbdd : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' B) := ⟨∫ ξ, f ξ ∂P + ε * (L : ℝ), by
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_add_lipschitz_of_mem_wassersteinAmbiguityBall_one hP hε hQ hf⟩
  refine le_antisymm hle ?_
  have hP_mem : P ∈ B :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 Set.univ P ε (by simp)
  have hP_le : ∫ ξ, f ξ ∂P ≤ sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' B) :=
    le_csSup hbdd ⟨P, hP_mem, rfl⟩
  rcases hε.eq_or_lt with rfl | hε_pos
  · simpa using hP_le
  have hint_norm : Integrable (fun ξ : E ↦ ‖ξ - ξ₀‖) P :=
    hP.integrable_of_lipschitzWith (lipschitzWith_norm_sub_const ξ₀)
  let M : ℝ := ∫ ξ, ‖ξ - ξ₀‖ ∂P
  have hM_nonneg : 0 ≤ M := integral_nonneg fun ξ ↦ norm_nonneg (ξ - ξ₀)
  let r : ℕ → ℝ := fun k ↦ ‖u k - ξ₀‖
  let D : ℕ → ℝ := fun k ↦ r k + M
  have hD_pos : ∀ k, 0 < D k := fun k ↦ add_pos_of_pos_of_nonneg (hu_pos k) hM_nonneg
  have hD_atTop : Tendsto D atTop atTop := hu_norm.atTop_add tendsto_const_nhds
  let α : ℕ → ℝ := fun k ↦ ε / D k
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos hε_pos (hD_pos k)
  have hα_tendsto_zero : Tendsto α atTop (𝓝 0) := by
    simpa [α, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hD_atTop).const_mul ε
  have hαr_tendsto : Tendsto (fun k ↦ α k * r k) atTop (𝓝 ε) := by
    have hMr : Tendsto (fun k ↦ M * (r k)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hu_norm).const_mul M
    have hden : Tendsto (fun k ↦ 1 + M * (r k)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hMr
    have hdiv : Tendsto (fun k ↦ ε * (1 + M * (r k)⁻¹)⁻¹) atTop (𝓝 ε) := by
      simpa using (hden.inv₀ one_ne_zero).const_mul ε
    refine hdiv.congr fun k ↦ ?_
    have hrk : r k ≠ 0 := (hu_pos k).ne'
    have hDk : D k ≠ 0 := (hD_pos k).ne'
    have hden_ne : 1 + M * (r k)⁻¹ ≠ 0 := by
      have : 0 < 1 + M * (r k)⁻¹ :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hM_nonneg (inv_nonneg.mpr (hu_pos k).le))
      exact this.ne'
    dsimp [α, D]
    field_simp [hrk, hDk, hden_ne]
  let Q : ℕ → Measure E := fun k ↦
    ENNReal.ofReal (1 - α k) • P + ENNReal.ofReal (α k) • Measure.dirac (u k)
  have hfP : Integrable f P := hP.integrable_of_lipschitzWith hf
  have hev_le : ∀ᶠ k in atTop,
      ∫ ξ, f ξ ∂P + α k * (f ξ₀ - ∫ ξ, f ξ ∂P) +
        (α k * r k) * ((f (u k) - f ξ₀) / r k) ≤ sSup ((fun Q' ↦ ∫ ξ, f ξ ∂Q') '' B) := by
    filter_upwards [hD_atTop.eventually_ge_atTop ε] with k hk
    have hα1 : α k ≤ 1 := (div_le_one (hD_pos k)).mpr hk
    have hα0 : 0 ≤ α k := (hα_pos k).le
    have hcost : α k * (‖u k - ξ₀‖ + ∫ ξ, ‖ξ - ξ₀‖ ∂P) ≤ ε := by
      dsimp [α, D, r, M]
      rw [div_mul_cancel₀ ε (hD_pos k).ne']
    have hmem : Q k ∈ B :=
      twoPointPerturb_mem_wassersteinAmbiguityBall_one hP ξ₀ (u k) hα0 hα1 hcost
    have hint1 : Integrable f (ENNReal.ofReal (1 - α k) • P) :=
      hfP.smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable f (ENNReal.ofReal (α k) • Measure.dirac (u k)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint_eq : ∫ ξ, f ξ ∂(Q k) =
        ∫ ξ, f ξ ∂P + α k * (f ξ₀ - ∫ ξ, f ξ ∂P) +
          (α k * r k) * ((f (u k) - f ξ₀) / r k) := by
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0]
      simp only [smul_eq_mul]
      have hrk : r k ≠ 0 := (hu_pos k).ne'
      field_simp [hrk]
      ring
    rw [← hint_eq]
    exact le_csSup hbdd ⟨Q k, hmem, rfl⟩
  have hlim : Tendsto
      (fun k ↦ ∫ ξ, f ξ ∂P + α k * (f ξ₀ - ∫ ξ, f ξ ∂P) +
        (α k * r k) * ((f (u k) - f ξ₀) / r k))
      atTop (𝓝 (∫ ξ, f ξ ∂P + ε * (L : ℝ))) := by
    have h1 : Tendsto (fun k ↦ α k * (f ξ₀ - ∫ ξ, f ξ ∂P)) atTop (𝓝 0) := by
      simpa using hα_tendsto_zero.mul_const (f ξ₀ - ∫ ξ, f ξ ∂P)
    have h2 : Tendsto (fun k ↦ (α k * r k) * ((f (u k) - f ξ₀) / r k))
        atTop (𝓝 (ε * (L : ℝ))) := hαr_tendsto.mul hu_slope
    simpa using (tendsto_const_nhds.add h1).add h2
  exact le_of_tendsto hlim hev_le

/-- Recession-ray specialization of `sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz`
(Mohajerin Esfahani–Kuhn 2018, Corollary 6.4): if `v : E` is a unit vector along which the ray
difference quotient `(f (ξ₀ + t • v) - f ξ₀) / t` converges to `L` as `t → ∞`, then the
`1`-Wasserstein worst-case expectation equals `∫ ξ, f ξ ∂P + ε * L`. -/
theorem sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz_of_ray [NormedSpace ℝ E]
    {P : Measure E} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f)
    {ξ₀ v : E} (hv : ‖v‖ = 1)
    (hray : Filter.Tendsto (fun t : ℝ ↦ (f (ξ₀ + t • v) - f ξ₀) / t)
      Filter.atTop (nhds (L : ℝ))) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P ε) =
      ∫ ξ, f ξ ∂P + ε * (L : ℝ) := by
  let u : ℕ → E := fun k ↦ ξ₀ + ((k : ℝ) + 1) • v
  have hnorm : ∀ k : ℕ, ‖u k - ξ₀‖ = (k : ℝ) + 1 := fun k ↦ by
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    simp [u, norm_smul, Real.norm_of_nonneg hk, hv]
  have ht_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz hP hε hf
    (u := u) (ξ₀ := ξ₀) (fun k ↦ by rw [hnorm k]; positivity)
    (by simpa only [hnorm] using ht_atTop) ?_
  simpa only [u, hnorm, Function.comp_def] using hray.comp ht_atTop

end WassersteinOneVariation

/-! ### 2. `p`-Wasserstein (`1 < p < ∞`) gradient-norm variation regularization -/

private lemma conj_exponent_identities {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    1 < q ∧ p + q = p * q ∧ (p - 1) * q = p ∧ (q - 1) * p = q ∧ p.HolderConjugate q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_inv_lt : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
  have hq_pos : 0 < q := one_div_pos.mp (by linarith)
  have hpq_mul : p + q = p * q := by
    have h := hpq
    field_simp [hp_pos.ne', hq_pos.ne'] at h
    linarith
  have hq1 : 1 < q := by
    by_contra hle; push Not at hle
    linarith [mul_le_mul_of_nonneg_left hle hp_pos.le]
  exact ⟨hq1, hpq_mul, by linarith, by linarith,
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩⟩

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have haq : 0 ≤ a ^ q := Real.rpow_nonneg ha q
  have hbq : 0 ≤ b ^ q := Real.rpow_nonneg hb q
  rcases le_total a b with hab | hba
  · calc
      (a + b) ^ q ≤ (2 * b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq
      _ = (2 : ℝ) ^ q * b ^ q := Real.mul_rpow zero_le_two hb
      _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left haq) (Real.rpow_nonneg zero_le_two q)
  · calc
      (a + b) ^ q ≤ (2 * a) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq
      _ = (2 : ℝ) ^ q * a ^ q := Real.mul_rpow zero_le_two ha
      _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbq) (Real.rpow_nonneg zero_le_two q)

private lemma continuous_norm_rpow_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 < q) :
    Continuous (fun v : E ↦ (‖v‖ ^ (q - 2)) • v) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [continuous_iff_continuousAt]
  intro v₀
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    rw [Metric.continuousAt_iff]
    intro δ hδ
    refine ⟨δ ^ (1 / (q - 1)), Real.rpow_pos_of_pos hδ _, fun v hv ↦ ?_⟩
    simp only [smul_zero, dist_zero_right] at hv ⊢
    by_cases hv0 : v = 0
    · simp [hv0, hδ]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hnorm : ‖(‖v‖ ^ (q - 2)) • v‖ = ‖v‖ ^ (q - 1) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hvn.le _),
          ← Real.rpow_add_one hvn.ne']
        congr 1; ring
      rw [hnorm]
      exact (Real.rpow_lt_rpow hvn.le hv hq1).trans_eq <| by
        rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  · have hvn : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    exact (continuousAt_id.norm.rpow_const (Or.inl hvn)).smul continuousAt_id

section TaylorHolderGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuous_gradient_of_holder {p L : ℝ} (hp : 1 < p) (hL : 0 ≤ L) {f : H → ℝ}
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1)) :
    Continuous (gradient f) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [Metric.continuous_iff]
  intro x δ hδ
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have h0 := hgrad x y
    rw [zero_mul, norm_le_zero_iff] at h0
    simpa [dist_eq_norm, h0] using hδ
  · refine ⟨(δ / L) ^ (1 / (p - 1)), Real.rpow_pos_of_pos (div_pos hδ hL_pos) _, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hpow : ‖y - x‖ ^ (p - 1) < δ / L :=
      (Real.rpow_lt_rpow (norm_nonneg _) hy hp1).trans_eq <| by
        rw [← Real.rpow_mul (div_nonneg hδ.le hL_pos.le), one_div_mul_cancel hp1.ne',
          Real.rpow_one]
    exact (hgrad x y).trans_lt
      ((mul_lt_mul_of_pos_left hpow hL_pos).trans_eq (mul_div_cancel₀ δ hL_pos.ne'))

/-- **Taylor–Hölder remainder bound on a real Hilbert space**: if `1 < p` and `f : H → ℝ` is
everywhere differentiable with `(p - 1)`-Hölder continuous gradient
`‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1)`, then
`|f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (L / p) * ‖y - x‖ ^ p` for all `x, y : H`. -/
theorem abs_sub_sub_inner_gradient_le {p L : ℝ} (hp : 1 < p) {f : H → ℝ}
    (hf : Differentiable ℝ f)
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1))
    (x y : H) :
    |f y - f x - inner ℝ (gradient f x) (y - x)| ≤ (L / p) * ‖y - x‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  by_cases hxy : y = x
  · subst hxy
    simp [Real.zero_rpow hp_pos.ne']
  have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hgrad x y)) (Real.rpow_pos_of_pos hnorm_pos (p - 1))
  have hcont_grad : Continuous (gradient f) := continuous_gradient_of_holder hp hL hgrad
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - t * inner ℝ (gradient f x) (y - x)
  let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x)
  have hcont_ψ' : Continuous ψ' :=
    ((hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).inner continuous_const
  have hint_ψ' : IntervalIntegrable ψ' volume 0 1 := hcont_ψ'.intervalIntegrable 0 1
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        (inner ℝ (gradient f (x + t • (y - x))) (y - x)) t := by
      simpa only [Function.comp_def, inner_gradient_left] using
        (hf (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradient f x) (y - x))
        (inner ℝ (gradient f x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradient f x) (y - x))
    simpa only [ψ, ψ', inner_sub_left] using hcomp.fun_sub hlin
  have hftc : (∫ t in (0 : ℝ)..1, ψ' t) = f y - f x - inner ℝ (gradient f x) (y - x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ψ']
    simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  have hbound_pt : ∀ t ∈ Icc (0 : ℝ) 1, |ψ' t| ≤ L * ‖y - x‖ ^ p * t ^ (p - 1) := fun t ht ↦ by
    have hcs := abs_real_inner_le_norm (gradient f (x + t • (y - x)) - gradient f x) (y - x)
    have hhg := hgrad x (x + t • (y - x))
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
      Real.mul_rpow ht.1 hnorm_pos.le] at hhg
    have hprod : L * (t ^ (p - 1) * ‖y - x‖ ^ (p - 1)) * ‖y - x‖ =
        L * ‖y - x‖ ^ p * t ^ (p - 1) := by
      have hp_eq : ‖y - x‖ ^ (p - 1) * ‖y - x‖ = ‖y - x‖ ^ p := by
        rw [← Real.rpow_add_one hnorm_pos.ne', sub_add_cancel]
      calc
        L * (t ^ (p - 1) * ‖y - x‖ ^ (p - 1)) * ‖y - x‖
            = L * (‖y - x‖ ^ (p - 1) * ‖y - x‖) * t ^ (p - 1) := by ring
        _ = L * ‖y - x‖ ^ p * t ^ (p - 1) := by rw [hp_eq]
    exact hcs.trans ((mul_le_mul_of_nonneg_right hhg hnorm_pos.le).trans_eq hprod)
  have hint_maj : IntervalIntegrable (fun t : ℝ ↦ L * ‖y - x‖ ^ p * t ^ (p - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hmaj_eq : (∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ p * t ^ (p - 1)) =
      (L / p) * ‖y - x‖ ^ p := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hp_pos.ne']
    ring
  rw [← hftc, abs_le]
  refine ⟨?_, ?_⟩
  · have hmono : (∫ t in (0 : ℝ)..1, -ψ' t) ≤
        ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ p * t ^ (p - 1) :=
      intervalIntegral.integral_mono_on zero_le_one hint_ψ'.neg hint_maj fun t ht ↦
        (neg_le_abs _).trans (hbound_pt t ht)
    rw [intervalIntegral.integral_neg, hmaj_eq] at hmono
    linarith
  · have hmono := intervalIntegral.integral_mono_on zero_le_one hint_ψ' hint_maj fun t ht ↦
      (le_abs_self _).trans (hbound_pt t ht)
    rwa [hmaj_eq] at hmono

end TaylorHolderGradient

section GradientMomentIntegrability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- Under `1 < p`, `1 / p + 1 / q = 1`, `0 ≤ L`, and `(p - 1)`-Hölder continuity of `gradient f`,
finite `p`-moment of a finite Borel measure `P` implies `P`-integrability of
`x ↦ ‖gradient f x‖ ^ q`. -/
theorem integrable_norm_gradient_rpow_of_hasFiniteMoment {p q L : ℝ} (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1) (hL : 0 ≤ L) {f : H → ℝ}
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1))
    {P : Measure H} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal p) P) :
    Integrable (fun x ↦ ‖gradient f x‖ ^ q) P := by
  obtain ⟨hq, -, hp1q, -, -⟩ := conj_exponent_identities hp hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hcont : Continuous (fun x : H ↦ ‖gradient f x‖ ^ q) :=
    (continuous_gradient_of_holder hp hL hgrad).norm.rpow_const fun _ ↦ Or.inr hq_pos.le
  have hint_norm_p : Integrable (fun x : H ↦ ‖x‖ ^ p) P := by
    simpa only [dist_zero_right] using integrable_dist_rpow_of_hasFiniteMoment hP hp_pos.le
      (by rw [ENNReal.toReal_ofReal hp_pos.le]) (0 : H)
  let C₀ : ℝ := (2 : ℝ) ^ q * ‖gradient f 0‖ ^ q
  let C₁ : ℝ := (2 : ℝ) ^ q * L ^ q
  have hint_maj : Integrable (fun x : H ↦ C₀ + C₁ * ‖x‖ ^ p) P :=
    (integrable_const C₀).add (hint_norm_p.const_mul C₁)
  refine hint_maj.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have hle_norm : ‖gradient f x‖ ≤ ‖gradient f 0‖ + L * ‖x‖ ^ (p - 1) := by
    have htri : ‖gradient f x‖ ≤ ‖gradient f 0‖ + ‖gradient f x - gradient f 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (gradient f 0) (gradient f x - gradient f 0)
    have hg0 := hgrad 0 x; rw [sub_zero] at hg0; linarith
  have hb_nonneg : 0 ≤ L * ‖x‖ ^ (p - 1) := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg x) _)
  calc
    ‖gradient f x‖ ^ q
        ≤ (‖gradient f 0‖ + L * ‖x‖ ^ (p - 1)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hle_norm hq_pos.le
    _ ≤ (2 : ℝ) ^ q * (‖gradient f 0‖ ^ q + (L * ‖x‖ ^ (p - 1)) ^ q) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) hb_nonneg hq_pos.le
    _ = C₀ + C₁ * ‖x‖ ^ p := by
          rw [Real.mul_rpow hL (Real.rpow_nonneg (norm_nonneg x) _),
            ← Real.rpow_mul (norm_nonneg x), hp1q]
          dsimp [C₀, C₁]; ring

private lemma integrable_of_holder_gradient_of_hasFiniteMoment {p L : ℝ} (hp : 1 < p)
    {f : H → ℝ} (hf : Differentiable ℝ f)
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1))
    {Q : Measure H} [IsFiniteMeasure Q] (hQ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) Q) :
    Integrable f Q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hint1 : Integrable (fun x : H ↦ ‖x‖) Q := by
    simpa only [dist_zero_right, Real.rpow_one] using
      integrable_dist_rpow_of_hasFiniteMoment hQ zero_le_one
        (by rw [ENNReal.toReal_ofReal hp_pos.le]; exact hp.le) (0 : H)
  have hintp : Integrable (fun x : H ↦ ‖x‖ ^ p) Q := by
    simpa only [dist_zero_right] using integrable_dist_rpow_of_hasFiniteMoment hQ hp_pos.le
      (by rw [ENNReal.toReal_ofReal hp_pos.le]) (0 : H)
  have hint_maj : Integrable
      (fun x : H ↦ |f 0| + ‖gradient f 0‖ * ‖x‖ + (L / p) * ‖x‖ ^ p) Q :=
    ((integrable_const |f 0|).add (hint1.const_mul ‖gradient f 0‖)).add
      (hintp.const_mul (L / p))
  refine hint_maj.mono' hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have htaylor := abs_sub_sub_inner_gradient_le hp hf hgrad 0 x
  rw [sub_zero] at htaylor
  have hcs := abs_real_inner_le_norm (gradient f 0) x
  have h1 := abs_add_le (f 0 + inner ℝ (gradient f 0) x) (f x - f 0 - inner ℝ (gradient f 0) x)
  have h2 := abs_add_le (f 0) (inner ℝ (gradient f 0) x)
  have heq : f 0 + inner ℝ (gradient f 0) x + (f x - f 0 - inner ℝ (gradient f 0) x) = f x := by
    ring
  rw [heq] at h1
  linarith

end GradientMomentIntegrability

section WassersteinPVariation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma integral_le_variation_upper_of_mem_ball
    {p q L : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (hL : 0 ≤ L)
    {f : H → ℝ} (hf : Differentiable ℝ f)
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1))
    {P Q : Measure H} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal p) P)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal p) Set.univ P ε) :
    ∫ y, f y ∂Q ≤ ∫ x, f x ∂P + ε * (∫ x, ‖gradient f x‖ ^ q ∂P) ^ (1 / q) + (L / p) * ε ^ p := by
  have : IsProbabilityMeasure Q := hQ.1
  obtain ⟨hq, -, hp1q, hq1p, hpq_conj⟩ := conj_exponent_identities hp hpq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hQ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) Q :=
    hasFiniteMoment_of_mem_wassersteinAmbiguityBall hP hQ
  have hfP : Integrable f P := integrable_of_holder_gradient_of_hasFiniteMoment hp hf hgrad hP
  have hfQ : Integrable f Q := integrable_of_holder_gradient_of_hasFiniteMoment hp hf hgrad hQ_mom
  have hgradP : Integrable (fun x ↦ ‖gradient f x‖ ^ q) P :=
    integrable_norm_gradient_rpow_of_hasFiniteMoment hp hpq hL hgrad hP
  let Iq : ℝ := ∫ x, ‖gradient f x‖ ^ q ∂P
  have hIq_nonneg : 0 ≤ Iq := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) q
  let G : ℝ := Iq ^ (1 / q)
  have hG_nonneg : 0 ≤ G := Real.rpow_nonneg hIq_nonneg _
  rcases hε.eq_or_lt with rfl | hε_pos
  · have hW0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) Q P = 0 :=
      le_antisymm (by simpa using hQ.2.2) zero_le
    have hQP : Q = P := TauCeti.eq_of_wassersteinEDist_eq_zero hp0 Q P hW0
    subst hQP
    simp [Real.zero_rpow hp_pos.ne']
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    hp0 ENNReal.ofReal_ne_top P Q ⟨P.prod Q, TauCeti.isCoupling_prod P Q⟩
  have hW_comm : TauCeti.wassersteinEDist (ENNReal.ofReal p) P Q ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hQ.2.2
  have hlint_le : ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ p) ∂π ≤ ENNReal.ofReal (ε ^ p) := by
    have hm : AEMeasurable (fun z : H × H ↦ edist z.1 z.2) π := measurable_edist.aemeasurable
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π) (p := ENNReal.ofReal p)
      hp0 ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal hp_pos.le] at heq
    have hcongr : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ p) ∂π) =
        ∫⁻ z, edist z.1 z.2 ^ p ∂π := lintegral_congr fun z ↦ by
      rw [edist_comm, edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hcongr, ← heq, hπ_eq, ← ENNReal.ofReal_rpow_of_nonneg hε_pos.le hp_pos.le]
    exact ENNReal.rpow_le_rpow hW_comm hp_pos.le
  have hint_disp : Integrable (fun z : H × H ↦ ‖z.2 - z.1‖ ^ p) π := by
    refine ⟨(((continuous_snd.sub continuous_fst).norm).rpow_const
      fun _ ↦ Or.inr hp_pos.le).measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr fun z ↦ ?_).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hint_disp_le : ∫ z, ‖z.2 - z.1‖ ^ p ∂π ≤ ε ^ p := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_disp
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hε_pos.le p)).mp (hof.trans_le hlint_le)
  have hint_fst : Integrable (fun z : H × H ↦ f z.1) π := hπ.integrable_comp_fst hfP
  have hint_snd : Integrable (fun z : H × H ↦ f z.2) π := hπ.integrable_comp_snd hfQ
  rcases hG_nonneg.eq_or_lt with hG0 | hG_pos
  · have hIq0 : Iq = 0 := by
      have h0 : Iq ^ (1 / q * q) = (0 : ℝ) ^ q := by
        rw [Real.rpow_mul hIq_nonneg]
        exact congrArg (fun t : ℝ ↦ t ^ q) hG0.symm
      rwa [one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.zero_rpow hq_pos.ne'] at h0
    have hae_P : ∀ᵐ x ∂P, ‖gradient f x‖ ^ q = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hgradP).mp hIq0
    have hae_fst : ∀ᵐ z ∂π, ‖gradient f z.1‖ = 0 := by
      filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hae_P] with z hz
      exact (Real.rpow_eq_zero (norm_nonneg _) hq_pos.ne').mp hz
    have hae_bound : ∀ᵐ z ∂π, f z.2 - f z.1 ≤ (L / p) * ‖z.2 - z.1‖ ^ p := by
      filter_upwards [hae_fst] with z hz
      have ht := (le_abs_self _).trans (abs_sub_sub_inner_gradient_le hp hf hgrad z.1 z.2)
      have hin : inner ℝ (gradient f z.1) (z.2 - z.1) ≤ 0 :=
        (real_inner_le_norm _ _).trans (by simp [hz])
      linarith
    have hmono : ∫ z, (f z.2 - f z.1) ∂π ≤ ∫ z, (L / p) * ‖z.2 - z.1‖ ^ p ∂π :=
      integral_mono_ae (hint_snd.sub hint_fst) (hint_disp.const_mul (L / p)) hae_bound
    rw [integral_sub hint_snd hint_fst, hπ.integral_comp_snd hfQ.aestronglyMeasurable,
      hπ.integral_comp_fst hfP.aestronglyMeasurable, integral_const_mul] at hmono
    have hmul : (L / p) * ∫ z, ‖z.2 - z.1‖ ^ p ∂π ≤ (L / p) * ε ^ p :=
      mul_le_mul_of_nonneg_left hint_disp_le (div_nonneg hL hp_pos.le)
    change ∫ y, f y ∂Q ≤ ∫ x, f x ∂P + ε * G + (L / p) * ε ^ p
    rw [← hG0, mul_zero, add_zero]
    linarith
  · have hGq : G ^ q = Iq := by
      dsimp [G]
      rw [← Real.rpow_mul hIq_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    let s : ℝ := ε ^ (1 / q) / G ^ (1 / p)
    have hs_pos : 0 < s :=
      div_pos (Real.rpow_pos_of_pos hε_pos _) (Real.rpow_pos_of_pos hG_pos _)
    have hsq : s ^ q = ε / G ^ (q - 1) := by
      dsimp [s]
      rw [Real.div_rpow (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hG_pos.le _),
        ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hG_pos.le,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      congr 2; field_simp [hp_pos.ne']; linarith [hq1p]
    have hsp : (s⁻¹) ^ p = G / ε ^ (p - 1) := by
      rw [inv_div, Real.div_rpow (Real.rpow_nonneg hG_pos.le _) (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul hε_pos.le,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      congr 2; field_simp [hq_pos.ne']; linarith [hp1q]
    have hpt : ∀ z : H × H, f z.2 - f z.1 ≤
        (s ^ q / q) * ‖gradient f z.1‖ ^ q +
          ((s⁻¹) ^ p / p + L / p) * ‖z.2 - z.1‖ ^ p := fun z ↦ by
      have ht := (le_abs_self _).trans (abs_sub_sub_inner_gradient_le hp hf hgrad z.1 z.2)
      have hcs := real_inner_le_norm (gradient f z.1) (z.2 - z.1)
      let a : ℝ := s * ‖gradient f z.1‖
      let b : ℝ := s⁻¹ * ‖z.2 - z.1‖
      have ha : 0 ≤ a := mul_nonneg hs_pos.le (norm_nonneg _)
      have hb : 0 ≤ b := mul_nonneg (inv_nonneg.mpr hs_pos.le) (norm_nonneg _)
      have hab : a * b = ‖gradient f z.1‖ * ‖z.2 - z.1‖ := by
        dsimp [a, b]
        calc
          (s * ‖gradient f z.1‖) * (s⁻¹ * ‖z.2 - z.1‖)
              = (s * s⁻¹) * ‖gradient f z.1‖ * ‖z.2 - z.1‖ := by ring
          _ = ‖gradient f z.1‖ * ‖z.2 - z.1‖ := by rw [mul_inv_cancel₀ hs_pos.ne', one_mul]
      have hyoung := Real.young_inequality_of_nonneg ha hb hpq_conj.symm
      rw [hab, Real.mul_rpow hs_pos.le (norm_nonneg _),
        Real.mul_rpow (inv_nonneg.mpr hs_pos.le) (norm_nonneg _)] at hyoung
      have hyoung' : ‖gradient f z.1‖ * ‖z.2 - z.1‖ ≤
          (s ^ q / q) * ‖gradient f z.1‖ ^ q + ((s⁻¹) ^ p / p) * ‖z.2 - z.1‖ ^ p := by
        convert hyoung using 1; ring
      linarith
    have hint_gfst : Integrable (fun z : H × H ↦ ‖gradient f z.1‖ ^ q) π :=
      hπ.integrable_comp_fst hgradP
    have hmono : ∫ z, (f z.2 - f z.1) ∂π ≤
        ∫ z, ((s ^ q / q) * ‖gradient f z.1‖ ^ q +
          ((s⁻¹) ^ p / p + L / p) * ‖z.2 - z.1‖ ^ p) ∂π :=
      integral_mono (hint_snd.sub hint_fst)
        ((hint_gfst.const_mul (s ^ q / q)).add (hint_disp.const_mul ((s⁻¹) ^ p / p + L / p))) hpt
    rw [integral_sub hint_snd hint_fst, hπ.integral_comp_snd hfQ.aestronglyMeasurable,
      hπ.integral_comp_fst hfP.aestronglyMeasurable,
      integral_add (hint_gfst.const_mul _) (hint_disp.const_mul _),
      integral_const_mul, integral_const_mul,
      hπ.integral_comp_fst hgradP.aestronglyMeasurable] at hmono
    have hterm1 : (s ^ q / q) * Iq = (1 / q) * (ε * G) := by
      rw [hsq, ← hGq]
      have hGpow : G ^ q / G ^ (q - 1) = G := by
        rw [← Real.rpow_sub hG_pos, show q - (q - 1) = 1 by ring, Real.rpow_one]
      calc
        (ε / G ^ (q - 1) / q) * G ^ q = (1 / q) * (ε * (G ^ q / G ^ (q - 1))) := by ring
        _ = (1 / q) * (ε * G) := by rw [hGpow]
    have hterm2_coeff : 0 ≤ (s⁻¹) ^ p / p + L / p :=
      add_nonneg (div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hs_pos.le) p) hp_pos.le)
        (div_nonneg hL hp_pos.le)
    have hterm2_le : ((s⁻¹) ^ p / p + L / p) * ∫ z, ‖z.2 - z.1‖ ^ p ∂π ≤
        ((s⁻¹) ^ p / p + L / p) * ε ^ p :=
      mul_le_mul_of_nonneg_left hint_disp_le hterm2_coeff
    have hterm2_eq : ((s⁻¹) ^ p / p) * ε ^ p = (1 / p) * (ε * G) := by
      rw [hsp]
      have hεpow : ε ^ p / ε ^ (p - 1) = ε := by
        rw [← Real.rpow_sub hε_pos, show p - (p - 1) = 1 by ring, Real.rpow_one]
      calc
        (G / ε ^ (p - 1) / p) * ε ^ p = (1 / p) * ((ε ^ p / ε ^ (p - 1)) * G) := by ring
        _ = (1 / p) * (ε * G) := by rw [hεpow]
    have hsum_pq : (1 / q) * (ε * G) + (1 / p) * (ε * G) = ε * G := by
      calc
        (1 / q) * (ε * G) + (1 / p) * (ε * G) = (1 / p + 1 / q) * (ε * G) := by ring
        _ = ε * G := by rw [hpq, one_mul]
    change ∫ y, f y ∂Q ≤ ∫ x, f x ∂P + ε * G + (L / p) * ε ^ p
    linarith

/-- **`p`-Wasserstein (`1 < p < ∞`) gradient-norm variation regularization** (Gao–Chen–Kleywegt
2022, Lemma 1): for conjugate exponents `1 < p` and `1 / p + 1 / q = 1`, any everywhere
differentiable `f : H → ℝ` with `(p - 1)`-Hölder continuous gradient (`L ≥ 0`), any probability
measure `P` with finite `p`-moment on a real separable Hilbert Borel space `H`, and every radius
`0 ≤ ε`,
`|sSup ((fun Q ↦ ∫ x, f x ∂Q) '' wassersteinAmbiguityBall (ENNReal.ofReal p) Set.univ P ε) -
  (∫ x, f x ∂P + ε * (∫ x, ‖gradient f x‖ ^ q ∂P) ^ (1 / q))| ≤ (L / p) * ε ^ p`. -/
theorem abs_sSup_integral_wassersteinAmbiguityBall_sub_le_rpow
    {p q L : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (hL : 0 ≤ L)
    {f : H → ℝ} (hf : Differentiable ℝ f)
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ (p - 1))
    {P : Measure H} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal p) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    |sSup ((fun Q ↦ ∫ x, f x ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal p) Set.univ P ε) -
      (∫ x, f x ∂P + ε * (∫ x, ‖gradient f x‖ ^ q ∂P) ^ (1 / q))| ≤ (L / p) * ε ^ p := by
  obtain ⟨hq, -, -, hq1p, -⟩ := conj_exponent_identities hp hpq
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  let B := ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal p) Set.univ P ε
  let Iq : ℝ := ∫ x, ‖gradient f x‖ ^ q ∂P
  have hIq_nonneg : 0 ≤ Iq := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) q
  let G : ℝ := Iq ^ (1 / q)
  have hG_nonneg : 0 ≤ G := Real.rpow_nonneg hIq_nonneg _
  have hP_mem : P ∈ B :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall _ Set.univ P ε (by simp)
  have hbdd : BddAbove ((fun Q ↦ ∫ x, f x ∂Q) '' B) :=
    ⟨∫ x, f x ∂P + ε * G + (L / p) * ε ^ p, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact integral_le_variation_upper_of_mem_ball hp hpq hL hf hgrad hP hε hQ⟩
  have hupper : sSup ((fun Q ↦ ∫ x, f x ∂Q) '' B) ≤
      ∫ x, f x ∂P + ε * G + (L / p) * ε ^ p := by
    refine csSup_le (Set.Nonempty.image _ ⟨P, hP_mem⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_variation_upper_of_mem_ball hp hpq hL hf hgrad hP hε hQ
  have hlower : ∫ x, f x ∂P + ε * G - (L / p) * ε ^ p ≤
      sSup ((fun Q ↦ ∫ x, f x ∂Q) '' B) := by
    have hP_le : ∫ x, f x ∂P ≤ sSup ((fun Q ↦ ∫ x, f x ∂Q) '' B) :=
      le_csSup hbdd ⟨P, hP_mem, rfl⟩
    have herr_nonneg : 0 ≤ (L / p) * ε ^ p :=
      mul_nonneg (div_nonneg hL hp_pos.le) (Real.rpow_nonneg hε p)
    rcases hε.eq_or_lt with rfl | hε_pos
    · simp only [zero_mul, add_zero, Real.zero_rpow hp_pos.ne', mul_zero, sub_zero]
      exact hP_le
    rcases hG_nonneg.eq_or_lt with hG0 | hG_pos
    · rw [← hG0, mul_zero, add_zero]; linarith
    have hGq : G ^ q = Iq := by
      dsimp [G]; rw [← Real.rpow_mul hIq_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    let c : ℝ := ε / G ^ (q - 1)
    have hc_pos : 0 < c := div_pos hε_pos (Real.rpow_pos_of_pos hG_pos _)
    let T : H → H := fun x ↦ x + c • ((‖gradient f x‖ ^ (q - 2)) • gradient f x)
    have hT_cont : Continuous T :=
      continuous_id.add <| continuous_const.smul <|
        (continuous_norm_rpow_smul_self hq).comp (continuous_gradient_of_holder hp hL hgrad)
    have hT_meas : Measurable T := hT_cont.measurable
    have hT_norm_p : ∀ x : H, ‖T x - x‖ ^ p = c ^ p * ‖gradient f x‖ ^ q := fun x ↦ by
      have hnorm : ‖T x - x‖ = c * ‖gradient f x‖ ^ (q - 1) := by
        dsimp [T]; rw [add_sub_cancel_left]
        by_cases hg0 : gradient f x = 0
        · simp [hg0, Real.zero_rpow hq1_pos.ne']
        · have hgn : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg0
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
            Real.norm_of_nonneg (Real.rpow_nonneg hgn.le _), ← Real.rpow_add_one hgn.ne']
          congr 2; ring
      rw [hnorm, Real.mul_rpow hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), hq1p]
    have hT_inner : ∀ x : H, inner ℝ (gradient f x) (T x - x) = c * ‖gradient f x‖ ^ q := fun x ↦ by
      dsimp [T]; rw [add_sub_cancel_left]
      by_cases hg0 : gradient f x = 0
      · simp [hg0, Real.zero_rpow hq_pos.ne']
      · have hgn : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg0
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← Real.rpow_two, ← Real.rpow_add hgn]
        congr 2; ring
    have hc_Gq : c * Iq = ε * G := by
      dsimp [c]; rw [← hGq]
      have hsub : G ^ q / G ^ (q - 1) = G := by
        rw [← Real.rpow_sub hG_pos, show q - (q - 1) = 1 by ring, Real.rpow_one]
      calc
        (ε / G ^ (q - 1)) * G ^ q = ε * (G ^ q / G ^ (q - 1)) := by ring
        _ = ε * G := by rw [hsub]
    have hcp_Gq : c ^ p * Iq = ε ^ p := by
      dsimp [c]
      rw [← hGq, Real.div_rpow hε_pos.le (Real.rpow_nonneg hG_pos.le _),
        ← Real.rpow_mul hG_pos.le, hq1p, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hG_pos q).ne']
    have hgradP : Integrable (fun x ↦ ‖gradient f x‖ ^ q) P :=
      integrable_norm_gradient_rpow_of_hasFiniteMoment hp hpq hL hgrad hP
    let Q_T : Measure H := P.map T
    have hQ_T_mem : Q_T ∈ B := by
      have hprob_T : IsProbabilityMeasure Q_T :=
        ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine ⟨hprob_T, by simp, ?_⟩
      let π_T : Measure (H × H) := P.map fun x ↦ (T x, x)
      have hπ_T : TauCeti.IsCoupling π_T Q_T P :=
        ⟨Measure.fst_map_prodMk hT_meas measurable_id',
          (Measure.snd_map_prodMk hT_meas measurable_id').trans Measure.map_id⟩
      have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hrpow_le : TauCeti.wassersteinEDist (ENNReal.ofReal p) Q_T P ^ p ≤
          (ENNReal.ofReal ε) ^ p := by
        have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral
          (p := ENNReal.ofReal p) measurable_edist hp0 ENNReal.ofReal_ne_top hπ_T
        rw [ENNReal.toReal_ofReal hp_pos.le] at h1
        refine h1.trans ?_
        rw [lintegral_map (measurable_edist.pow_const p) (hT_meas.prodMk measurable_id')]
        have hcongr : (∫⁻ x, edist (T x) x ^ p ∂P) =
            ∫⁻ x, ENNReal.ofReal (c ^ p * ‖gradient f x‖ ^ q) ∂P := lintegral_congr fun x ↦ by
          rw [edist_dist, dist_eq_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, hT_norm_p x]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hgradP.const_mul (c ^ p))
          (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg hc_pos.le p)
            (Real.rpow_nonneg (norm_nonneg _) q)),
          integral_const_mul, show ∫ x, ‖gradient f x‖ ^ q ∂P = Iq from rfl, hcp_Gq,
          ENNReal.ofReal_rpow_of_nonneg hε_pos.le hp_pos.le]
      calc
        TauCeti.wassersteinEDist (ENNReal.ofReal p) Q_T P
            = (TauCeti.wassersteinEDist (ENNReal.ofReal p) Q_T P ^ p) ^ p⁻¹ := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
        _ ≤ ((ENNReal.ofReal ε) ^ p) ^ p⁻¹ :=
              ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hp_pos.le)
        _ = ENNReal.ofReal ε := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
    have hQ_T_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) Q_T :=
      hasFiniteMoment_of_mem_wassersteinAmbiguityBall hP hQ_T_mem
    have hfQ_T : Integrable f Q_T :=
      integrable_of_holder_gradient_of_hasFiniteMoment hp hf hgrad hQ_T_mom
    have hfT : Integrable (fun x ↦ f (T x)) P :=
      (integrable_map_measure hf.continuous.aestronglyMeasurable hT_meas.aemeasurable).mp hfQ_T
    have hfP : Integrable f P :=
      integrable_of_holder_gradient_of_hasFiniteMoment hp hf hgrad hP
    have hpt_low : ∀ x : H,
        f x + (c - (L / p) * c ^ p) * ‖gradient f x‖ ^ q ≤ f (T x) := fun x ↦ by
      have ht := (neg_le_abs _).trans (abs_sub_sub_inner_gradient_le hp hf hgrad x (T x))
      rw [hT_inner x, hT_norm_p x] at ht
      linarith
    have hmono : ∫ x, (f x + (c - (L / p) * c ^ p) * ‖gradient f x‖ ^ q) ∂P ≤
        ∫ x, f (T x) ∂P :=
      integral_mono (hfP.add (hgradP.const_mul (c - (L / p) * c ^ p))) hfT hpt_low
    rw [integral_add hfP (hgradP.const_mul _), integral_const_mul,
      show ∫ x, ‖gradient f x‖ ^ q ∂P = Iq from rfl] at hmono
    have hmap_eq : ∫ y, f y ∂Q_T = ∫ x, f (T x) ∂P :=
      integral_map hT_meas.aemeasurable hf.continuous.aestronglyMeasurable
    have hlhs : ∫ x, f x ∂P + (c - (L / p) * c ^ p) * Iq =
        ∫ x, f x ∂P + ε * G - (L / p) * ε ^ p := by
      calc
        ∫ x, f x ∂P + (c - (L / p) * c ^ p) * Iq
            = ∫ x, f x ∂P + c * Iq - (L / p) * (c ^ p * Iq) := by ring
        _ = ∫ x, f x ∂P + ε * G - (L / p) * ε ^ p := by rw [hc_Gq, hcp_Gq]
    have hsup_ge : ∫ y, f y ∂Q_T ≤ sSup ((fun Q ↦ ∫ x, f x ∂Q) '' B) :=
      le_csSup hbdd ⟨Q_T, hQ_T_mem, rfl⟩
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Quadratic `2`-Wasserstein (`p = 2`, `q = 2`) specialization of
`abs_sSup_integral_wassersteinAmbiguityBall_sub_le_rpow` for everywhere differentiable functions
with `L`-Lipschitz gradients (`L ≥ 0`). -/
theorem abs_sSup_integral_wassersteinAmbiguityBall_two_sub_le_sq
    {L : ℝ} (hL : 0 ≤ L) {f : H → ℝ} (hf : Differentiable ℝ f)
    (hgrad : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖)
    {P : Measure H} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    |sSup ((fun Q ↦ ∫ x, f x ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P ε) -
      (∫ x, f x ∂P + ε * Real.sqrt (∫ x, ‖gradient f x‖ ^ 2 ∂P))| ≤ (L / 2) * ε ^ 2 := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hgrad' : ∀ x y : H, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ ^ ((2 : ℝ) - 1) := by
    intro x y
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact hgrad x y
  have hmain := abs_sSup_integral_wassersteinAmbiguityBall_sub_le_rpow
    (p := 2) (q := 2) one_lt_two (by norm_num) hL hf hgrad' (hp2.symm ▸ hP) hε
  rw [hp2, Real.rpow_two, ← Real.sqrt_eq_rpow] at hmain
  simpa only [Real.rpow_two] using hmain

end WassersteinPVariation

/-! ### 3. Concrete sharpness and counterexample witnesses -/

section Witnesses

/-- **Exact `1`-Wasserstein variation witness (`f = abs`, `P = δ_0`)**: for every `0 ≤ ε`,
`sSup_{Q ∈ B_1(δ_0, ε)} ∫ |ξ| dQ = ε`. -/
theorem sSup_integral_wassersteinAmbiguityBall_one_abs_dirac_zero {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun Q ↦ ∫ ξ : ℝ, |ξ| ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) ε) = ε := by
  have hP : TauCeti.HasFiniteMoment 1 (Measure.dirac (0 : ℝ)) :=
    TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)
  have hf : LipschitzWith 1 (fun ξ : ℝ ↦ |ξ|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hray : Tendsto (fun t : ℝ ↦ (|(0 : ℝ) + t • (1 : ℝ)| - |(0 : ℝ)|) / t)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [abs_of_pos ht, div_self ht.ne']
  have heq := sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz_of_ray
    hP hε hf (ξ₀ := (0 : ℝ)) (v := (1 : ℝ)) (by simp) hray
  simpa [integral_dirac] using heq

/-- **Exact `2`-Wasserstein variation witness (`f x = x ^ 2 / 2`, `P = δ_0`)**: for every `0 ≤ ε`,
`sSup_{Q ∈ B_2(δ_0, ε)} ∫ (x ^ 2 / 2) dQ = (1 / 2) * ε ^ 2`, showing that the `(L / p) * ε ^ p`
remainder in `abs_sSup_integral_wassersteinAmbiguityBall_sub_le_rpow` is attained with equality
when `gradient f = 0` `P`-almost everywhere (`L = 1`, `p = 2`). -/
theorem sSup_integral_wassersteinAmbiguityBall_two_half_sq_dirac_zero {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun Q ↦ ∫ x : ℝ, (x ^ 2 / 2) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (Measure.dirac (0 : ℝ)) ε) =
    (1 / 2) * ε ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hderiv : ∀ x : ℝ, HasDerivAt f x x := fun x ↦ by
    simpa [f] using (hasDerivAt_pow 2 x).div_const 2
  have hf_diff : Differentiable ℝ f := fun x ↦ (hderiv x).differentiableAt
  have hgrad_eq : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    rw [gradient_eq_deriv', (hderiv x).deriv]
  have hgrad_lip : ∀ x y : ℝ, ‖gradient f y - gradient f x‖ ≤ 1 * ‖y - x‖ := fun x y ↦ by
    simp [hgrad_eq]
  have hP : TauCeti.HasFiniteMoment 2 (Measure.dirac (0 : ℝ)) :=
    TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ)
  have hupper_abs := abs_sSup_integral_wassersteinAmbiguityBall_two_sub_le_sq
    zero_le_one hf_diff hgrad_lip hP hε
  simp only [f, integral_dirac, hgrad_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.sqrt_zero, mul_zero, add_zero, sub_zero]
    at hupper_abs
  have hle : sSup ((fun Q ↦ ∫ x : ℝ, (x ^ 2 / 2) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (Measure.dirac (0 : ℝ)) ε) ≤
      (1 / 2) * ε ^ 2 := (le_abs_self _).trans hupper_abs
  have hbdd : BddAbove ((fun Q ↦ ∫ x : ℝ, (x ^ 2 / 2) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (Measure.dirac (0 : ℝ)) ε) := by
    refine ⟨(1 / 2) * ε ^ 2, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have hgrad' : ∀ x y : ℝ, ‖gradient f y - gradient f x‖ ≤ 1 * ‖y - x‖ ^ ((2 : ℝ) - 1) := by
      intro x y; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; exact hgrad_lip x y
    have hpt := integral_le_variation_upper_of_mem_ball
      (p := 2) (q := 2) one_lt_two (by norm_num) zero_le_one hf_diff hgrad'
      (hp2.symm ▸ hP) hε (hp2.symm ▸ hQ)
    simp only [f, integral_dirac, hgrad_eq, norm_zero, Real.rpow_two, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hpt
    have h0 : (0 : ℝ) ^ (1 / (2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [h0] at hpt
    linarith
  have hmem_ε : Measure.dirac ε ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (Measure.dirac (0 : ℝ)) ε := by
    refine ⟨inferInstance, by simp, ?_⟩
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg hε]
  have hge : (1 / 2) * ε ^ 2 ≤ sSup ((fun Q ↦ ∫ x : ℝ, (x ^ 2 / 2) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (Measure.dirac (0 : ℝ)) ε) := by
    have h1 := le_csSup hbdd ⟨Measure.dirac ε, hmem_ε, rfl⟩
    dsimp only at h1
    rw [integral_dirac] at h1
    linarith
  exact le_antisymm hle hge

/-- **Strict-gap counterexample witness without asymptotic slope attainment**: the `1`-Lipschitz
bounded function `f x = min |x| 1` on `ℝ` around `P = δ_0` at radius `ε = 2` satisfies
`sSup_{Q ∈ B_1(δ_0, 2)} ∫ min |ξ| 1 dQ ≤ 1 < ∫ min |ξ| 1 dδ_0 + 2 * 1 = 2`, showing that the
asymptotic slope hypothesis in `sSup_integral_wassersteinAmbiguityBall_one_eq_add_lipschitz` is
indispensable. -/
theorem sSup_integral_wassersteinAmbiguityBall_one_min_abs_one_lt :
    LipschitzWith 1 (fun ξ : ℝ ↦ min |ξ| 1) ∧
    sSup ((fun Q ↦ ∫ ξ : ℝ, min |ξ| 1 ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 2) ≤ 1 ∧
    sSup ((fun Q ↦ ∫ ξ : ℝ, min |ξ| 1 ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 2) <
      ∫ ξ : ℝ, min |ξ| 1 ∂(Measure.dirac (0 : ℝ)) + 2 * ((1 : ℝ≥0) : ℝ) := by
  have hlip_abs : LipschitzWith 1 (fun ξ : ℝ ↦ |ξ|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hlip : LipschitzWith 1 (fun ξ : ℝ ↦ min |ξ| 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hlip_abs.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1 ⊢
    rw [abs_le] at h1 ⊢
    refine ⟨?_, ?_⟩ <;> cases le_total |x| 1 <;> cases le_total |y| 1 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hP_mem : Measure.dirac (0 : ℝ) ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 2 :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 Set.univ _ 2 (by simp)
  have hP_mom : TauCeti.HasFiniteMoment 1 (Measure.dirac (0 : ℝ)) :=
    TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)
  have hle1 : sSup ((fun Q ↦ ∫ ξ : ℝ, min |ξ| 1 ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 2) ≤ 1 := by
    refine csSup_le (Set.Nonempty.image _ ⟨Measure.dirac 0, hP_mem⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ.1
    have hQ_mom := hasFiniteMoment_of_mem_wassersteinAmbiguityBall hP_mom hQ
    have hint : Integrable (fun ξ : ℝ ↦ min |ξ| 1) Q := hQ_mom.integrable_of_lipschitzWith hlip
    calc
      ∫ ξ : ℝ, min |ξ| 1 ∂Q ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono hint (integrable_const 1) fun ξ ↦ min_le_right _ _
      _ = 1 := by simp
  refine ⟨hlip, hle1, hle1.trans_lt ?_⟩
  simp

end Witnesses

end Optimization
