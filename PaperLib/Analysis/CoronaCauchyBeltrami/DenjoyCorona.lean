module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyProof
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real Denjoy Domains, Plemelj–Cauchy Decompositions, and Garnett–Jones Denjoy Corona

This module develops compact real Denjoy boundary sets $E \subset \mathbb{R} \subset \mathbb{C}$ of
strictly positive length (`Complex.IsRealDenjoyCompact`), Riemann's removable singularity theorem at
infinity (`Complex.existsUnique_tendsto_cocompact_of_isBoundedHolomorphicOn_compl`) and
$F(\infty) = \lim_{z \to \infty} F(z)$ (`Complex.limitAtInfty`), punctured-plane Liouville rigidity
(`Complex.eq_const_of_isBoundedHolomorphicOn_compl_singleton`), bounded Cauchy jump decompositions
$F = c + \mathcal{C}_E \varphi$ (`Complex.HasBoundedCauchyDecomposition`), a proof in Lean with
standard axioms of the
Plemelj–Cauchy bounded jump decomposition theorem (`Complex.denjoyBoundedCauchyDecomposition`),
(under standard Lean axioms) corona base cases and hypothesis-sharpness counterexamples, and the
Garnett–Jones Denjoy
corona megatheorem (`Complex.garnettJones_denjoy_corona`) with its Banach-algebra, unit-ideal,
Gelfand density, and slit-plane corollaries.

## Main declarations

- `Complex.IsRealDenjoyCompact`, `Complex.isRealDenjoyCompact_iff`,
  `Complex.isRealDenjoyCompact_ofReal_Icc`, `Complex.not_isRealDenjoyCompact_singleton`,
  `Complex.not_isRealDenjoyCompact_imag_Icc`: compact subsets with $0 < \mathcal{H}^1(E) < \infty$.
- `Complex.existsUnique_tendsto_cocompact_of_isBoundedHolomorphicOn_compl`, `Complex.limitAtInfty`,
  `Complex.tendsto_cocompact_limitAtInfty`, `Complex.norm_limitAtInfty_le_supNorm`,
  `Complex.eq_const_of_isBoundedHolomorphicOn_compl_singleton`: removable singularity at $\infty$
  and punctured-plane Liouville rigidity.
- `Complex.HasBoundedCauchyDecomposition`, `Complex.HasBoundedCauchyDecomposition.eq_limitAtInfty`,
  `Complex.HasBoundedCauchyDecomposition.const_unique`, `Complex.DenjoyBoundedCauchyDecomposition`,
  `Complex.denjoyBoundedCauchyDecomposition`,
  `Complex.exists_hasBoundedCauchyDecomposition_of_isRealDenjoyCompact`,
  `Complex.exists_offCurveCauchyIntegral_of_tendsto_zero`: proved under standard Lean axioms,
  bounded Cauchy decompositions.
- `Complex.hasCoronaBezoutSolutionOn_denjoy_fin_one`,
  `Complex.hasCoronaBezoutSolutionOn_denjoy_nontrivial_pair_ofReal_Icc`,
  `Complex.not_hasCoronaBezoutSolutionOn_denjoy_ofReal_Icc_no_lower_bound`,
  `Complex.not_hasCoronaBezoutSolutionOn_denjoy_fin_zero`: base cases under standard Lean axioms
  and sharpness.
- `Complex.GarnettJonesDenjoyCorona`, `Complex.garnettJones_denjoy_corona`,
  `Complex.garnettJonesDenjoyCorona`, `Complex.garnettJones_denjoy_corona_rescaled`,
  `Complex.garnettJones_denjoy_corona_HInftyBanachAlg`,
  `Complex.ideal_span_eq_top_iff_exists_pos_lower_bound_denjoy`,
  `Complex.denseRange_evalCharacter_denjoy`, `Complex.garnettJones_corona_compl_ofReal_Icc`:
  Garnett–Jones Denjoy corona megatheorem and standard corollaries.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Complex

section RealDenjoyDomainsAndInfinityLimit

/-- A subset $E \subseteq \mathbb{C}$ is a *compact real Denjoy boundary set* if $E$ is compact,
$E \subseteq \mathbb{R} \subseteq \mathbb{C}$, and $E$ has strictly positive $1$-dimensional
Hausdorff measure $\mathcal{H}^1(E) > 0$. -/
def IsRealDenjoyCompact (E : Set ℂ) : Prop :=
  IsCompact E ∧ E ⊆ Complex.ofReal '' Set.univ ∧ 0 < (μH[1] : Measure ℂ) E

/-- Explicit propositional formula for `Complex.IsRealDenjoyCompact`. -/
theorem isRealDenjoyCompact_def (E : Set ℂ) :
    IsRealDenjoyCompact E =
      (IsCompact E ∧ E ⊆ Complex.ofReal '' Set.univ ∧ 0 < (μH[1] : Measure ℂ) E) := rfl

/-- Definitional characterization of `Complex.IsRealDenjoyCompact`. -/
@[simp, grind =]
theorem isRealDenjoyCompact_iff {E : Set ℂ} :
    IsRealDenjoyCompact E ↔
      IsCompact E ∧ E ⊆ Complex.ofReal '' Set.univ ∧ 0 < (μH[1] : Measure ℂ) E := Iff.rfl

/-- Compactness projection for `Complex.IsRealDenjoyCompact`. -/
theorem IsRealDenjoyCompact.isCompact {E : Set ℂ} (hE : IsRealDenjoyCompact E) :
    IsCompact E := hE.1

/-- Real-axis inclusion projection for `Complex.IsRealDenjoyCompact`. -/
theorem IsRealDenjoyCompact.subset_ofReal {E : Set ℂ} (hE : IsRealDenjoyCompact E) :
    E ⊆ Complex.ofReal '' Set.univ := hE.2.1

/-- Strictly positive $1$-dimensional Hausdorff length projection for
`Complex.IsRealDenjoyCompact`. -/
theorem IsRealDenjoyCompact.measure_pos {E : Set ℂ} (hE : IsRealDenjoyCompact E) :
    0 < (μH[1] : Measure ℂ) E := hE.2.2

/-- Every compact real Denjoy boundary set has finite $1$-dimensional Hausdorff measure
$\mathcal{H}^1(E) < \infty$. -/
theorem IsRealDenjoyCompact.measure_lt_top {E : Set ℂ} (hE : IsRealDenjoyCompact E) :
    (μH[1] : Measure ℂ) E < ⊤ := by
  rcases hE.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hsub_icc : E ⊆ Complex.ofReal '' Set.Icc (-|R|) |R| := by
    intro z hz
    rcases hE.subset_ofReal hz with ⟨x, _, rfl⟩
    have hx : |x| ≤ |R| := by
      have h1 := Metric.mem_closedBall.mp (hR hz)
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self R)
    exact ⟨x, abs_le.mp hx, rfl⟩
  calc (μH[1] : Measure ℂ) E
      ≤ (μH[1] : Measure ℂ) (Complex.ofReal '' Set.Icc (-|R|) |R|) := measure_mono hsub_icc
    _ = curveArcLengthMeasure (Complex.ofReal '' Set.Icc (-|R|) |R|) Set.univ :=
        (curveArcLengthMeasure_univ _).symm
    _ = ENNReal.ofReal (|R| - -|R|) := curveArcLengthMeasure_ofReal_Icc (-|R|) |R|
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Positive non-vacuity witness: every non-degenerate closed real interval $[a, b] \subseteq
\mathbb{C}$ ($a < b$) is a compact real Denjoy boundary set. -/
theorem isRealDenjoyCompact_ofReal_Icc {a b : ℝ} (hab : a < b) :
    IsRealDenjoyCompact (Complex.ofReal '' Set.Icc a b) := by
  refine ⟨isCompact_Icc.image Complex.continuous_ofReal, Set.image_mono (Set.subset_univ _), ?_⟩
  have hlen : (μH[1] : Measure ℂ) (Complex.ofReal '' Set.Icc a b) = ENNReal.ofReal (b - a) := by
    rw [← curveArcLengthMeasure_univ, curveArcLengthMeasure_ofReal_Icc]
  rw [hlen]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- Negative non-tautology witness: no singleton $\{z_0\} \subseteq \mathbb{C}$ is a compact real
Denjoy boundary set because $\mathcal{H}^1(\{z_0\}) = 0$. -/
theorem not_isRealDenjoyCompact_singleton (z₀ : ℂ) :
    ¬ IsRealDenjoyCompact ({z₀} : Set ℂ) := by
  rintro ⟨_, _, hpos⟩
  rw [(Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton z₀] at hpos
  exact lt_irrefl 0 hpos

/-- Negative non-tautology witness: the vertical imaginary segment $i[0, 1] \subseteq \mathbb{C}$
is compact and of positive length, yet is not a compact real Denjoy boundary set because it does not
lie in $\mathbb{R}$. -/
theorem not_isRealDenjoyCompact_imag_Icc :
    ¬ IsRealDenjoyCompact ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1) := by
  rintro ⟨_, hsub, _⟩
  have hmem : Complex.I ∈ (fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rcases hsub hmem with ⟨x, _, hx⟩
  simpa using congrArg Complex.im hx

/-- Removable singularity at infinity: if $E \subseteq \mathbb{C}$ is compact and
$F \in H^\infty(\mathbb{C} \setminus E)$, then $F(z)$ converges to a unique finite complex limit as
$z \to \infty$ along `Filter.cocompact ℂ`. -/
theorem existsUnique_tendsto_cocompact_of_isBoundedHolomorphicOn_compl {E : Set ℂ}
    (hE : IsCompact E) {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    ∃! c : ℂ, Tendsto F (cocompact ℂ) (𝓝 c) := by
  rcases hE.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  rcases hF.exists_norm_le with ⟨M, _, hMb⟩
  let r : ℝ := (max R 1 + 1)⁻¹
  have hr : 0 < r := by positivity
  have hmem_compl : ∀ w ∈ Metric.ball (0 : ℂ) r \ {0}, w⁻¹ ∈ Eᶜ := by
    rintro w ⟨hw, hw0⟩ hwE
    rw [mem_ball_zero_iff] at hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h1 : max R 1 + 1 < ‖w‖⁻¹ := by
      have hanti := inv_strictAnti₀ hw_pos hw
      rwa [inv_inv] at hanti
    have h2 : ‖w⁻¹‖ ≤ R := by
      have hm := Metric.mem_closedBall.mp (hR hwE)
      rwa [dist_zero_right] at hm
    rw [norm_inv] at h2
    linarith [le_max_left R 1]
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w : ℂ ↦ F w⁻¹) w := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) {0}] with w hw
    exact (hF.differentiableOn.differentiableAt
      (hE.isClosed.isOpen_compl.mem_nhds (hmem_compl w hw))).comp w (differentiableAt_inv hw.2)
  have hb : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w ↦ ‖F w⁻¹ - F 0⁻¹‖) := by
    refine ⟨M + ‖F 0‖, Filter.eventually_map.mpr ?_⟩
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr) {0}] with w hw
    simpa using (norm_sub_le (F w⁻¹) (F 0)).trans (add_le_add (hMb w⁻¹ (hmem_compl w hw)) le_rfl)
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hF_lim : Tendsto F (cocompact ℂ) (𝓝 (limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ F w⁻¹))) := by
    refine (hlim.comp hinv).congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
      with z _
    simp
  exact ⟨_, hF_lim, fun _ hc' ↦ tendsto_nhds_unique hc' hF_lim⟩

/-- Canonical value at infinity $F(\infty) = \lim_{z \to \infty} F(z)$ of a planar function
$F : \mathbb{C} \to \mathbb{C}$ along `Filter.cocompact ℂ` (taking the filter-limit default if the
limit does not exist). -/
noncomputable def limitAtInfty (F : ℂ → ℂ) : ℂ :=
  limUnder (cocompact ℂ) F

/-- Explicit formula for `Complex.limitAtInfty`. -/
theorem limitAtInfty_def (F : ℂ → ℂ) :
    limitAtInfty F = limUnder (cocompact ℂ) F := rfl

/-- If $F(z) \to c$ along `Filter.cocompact ℂ`, then `Complex.limitAtInfty` equals $c$. -/
theorem limitAtInfty_eq_of_tendsto {F : ℂ → ℂ} {c : ℂ}
    (h : Tendsto F (cocompact ℂ) (𝓝 c)) :
    limitAtInfty F = c :=
  h.limUnder_eq

/-- Evaluation of `Complex.limitAtInfty` on a constant function $z \mapsto c$. -/
@[simp]
theorem limitAtInfty_const (c : ℂ) :
    limitAtInfty (fun _ ↦ c) = c :=
  limitAtInfty_eq_of_tendsto tendsto_const_nhds

/-- For every compact set $E \subseteq \mathbb{C}$ and $F \in H^\infty(\mathbb{C} \setminus E)$,
$F(z)$ converges to `Complex.limitAtInfty F` along `Filter.cocompact ℂ`. -/
theorem tendsto_cocompact_limitAtInfty {E : Set ℂ} (hE : IsCompact E) {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn Eᶜ F) :
    Tendsto F (cocompact ℂ) (𝓝 (limitAtInfty F)) := by
  obtain ⟨c, hc, _⟩ := existsUnique_tendsto_cocompact_of_isBoundedHolomorphicOn_compl hE hF
  rwa [limitAtInfty_eq_of_tendsto hc]

/-- For every compact set $E \subseteq \mathbb{C}$ and $F \in H^\infty(\mathbb{C} \setminus E)$,
the value at infinity satisfies $\|F(\infty)\| \le \|F\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
theorem norm_limitAtInfty_le_supNorm {E : Set ℂ} (hE : IsCompact E) {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn Eᶜ F) :
    ‖limitAtInfty F‖ ≤ BoundedHolomorphicAlg.supNorm Eᶜ F := by
  have hlim : Tendsto (fun z ↦ ‖F z‖) (cocompact ℂ) (𝓝 ‖limitAtInfty F‖) :=
    (tendsto_cocompact_limitAtInfty hE hF).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [hE.compl_mem_cocompact] with z hz
  exact BoundedHolomorphicAlg.norm_apply_le_supNorm hF hz

/-- Punctured-plane removable-singularity and Liouville rigidity: every bounded holomorphic function
$F \in H^\infty(\mathbb{C} \setminus \{z_0\})$ is constant on $\mathbb{C} \setminus \{z_0\}$ and
equal to `Complex.limitAtInfty F`. -/
theorem eq_const_of_isBoundedHolomorphicOn_compl_singleton {z₀ : ℂ} {F : ℂ → ℂ}
    (hF : IsBoundedHolomorphicOn ({z₀} : Set ℂ)ᶜ F) :
    ∀ z ∈ ({z₀} : Set ℂ)ᶜ, F z = limitAtInfty F := by
  rcases hF.exists_norm_le with ⟨M, _, hMb⟩
  have hdiff_sdiff : DifferentiableOn ℂ F (Set.univ \ {z₀}) :=
    hF.differentiableOn.mono fun z hz ↦ hz.2
  have hbdd : BddAbove ((norm ∘ F) '' (Set.univ \ {z₀})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hMb z hz.2
  have hdiff_univ : DifferentiableOn ℂ (Function.update F z₀ (limUnder (𝓝[≠] z₀) F)) Set.univ :=
    Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem hdiff_sdiff hbdd
  have hentire : Differentiable ℂ (Function.update F z₀ (limUnder (𝓝[≠] z₀) F)) :=
    differentiableOn_univ.mp hdiff_univ
  have hlim_infty : Tendsto (Function.update F z₀ (limUnder (𝓝[≠] z₀) F)) (cocompact ℂ)
      (𝓝 (limitAtInfty F)) := by
    refine (tendsto_cocompact_limitAtInfty isCompact_singleton hF).congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({z₀} : Set ℂ)).compl_mem_cocompact] with z hz
    exact (Function.update_of_ne hz _ F).symm
  intro z hz
  have hconst := hentire.apply_eq_of_tendsto_cocompact z hlim_infty
  rwa [Function.update_of_ne hz] at hconst

end RealDenjoyDomainsAndInfinityLimit

section GarnettJonesDenjoyCoronaTheorem

/-- Bounded Cauchy jump decomposition across $E \subseteq \mathbb{C}$: a function
$F : \mathbb{C} \to \mathbb{C}$ admits the representation $F(z) = c + \mathcal{C}_E \varphi(z)$ for
all $z \in \mathbb{C} \setminus E$ with jump density $\varphi \in L^\infty(\sigma_E)$ and additive
constant $c \in \mathbb{C}$ at infinity. -/
def HasBoundedCauchyDecomposition (E : Set ℂ) (F : ℂ → ℂ) (φ : ℂ → ℂ) (c : ℂ) : Prop :=
  MemLp φ ⊤ (curveArcLengthMeasure E) ∧
    ∀ z ∈ Eᶜ, F z = c + offCurveCauchyIntegral E φ z

/-- Explicit propositional formula for `Complex.HasBoundedCauchyDecomposition`. -/
theorem hasBoundedCauchyDecomposition_def (E : Set ℂ) (F : ℂ → ℂ) (φ : ℂ → ℂ) (c : ℂ) :
    HasBoundedCauchyDecomposition E F φ c =
      (MemLp φ ⊤ (curveArcLengthMeasure E) ∧
        ∀ z ∈ Eᶜ, F z = c + offCurveCauchyIntegral E φ z) := rfl

/-- Definitional characterization of `Complex.HasBoundedCauchyDecomposition`. -/
@[simp, grind =]
theorem hasBoundedCauchyDecomposition_iff {E : Set ℂ} {F φ : ℂ → ℂ} {c : ℂ} :
    HasBoundedCauchyDecomposition E F φ c ↔
      MemLp φ ⊤ (curveArcLengthMeasure E) ∧
        ∀ z ∈ Eᶜ, F z = c + offCurveCauchyIntegral E φ z := Iff.rfl

/-- Essential boundedness projection $\varphi \in L^\infty(\sigma_E)$ for
`Complex.HasBoundedCauchyDecomposition`. -/
theorem HasBoundedCauchyDecomposition.memLp {E : Set ℂ} {F φ : ℂ → ℂ} {c : ℂ}
    (hdec : HasBoundedCauchyDecomposition E F φ c) :
    MemLp φ ⊤ (curveArcLengthMeasure E) := hdec.1

/-- Off-curve representation formula $F(z) = c + \mathcal{C}_E \varphi(z)$ on
$\mathbb{C} \setminus E$ for `Complex.HasBoundedCauchyDecomposition`. -/
theorem HasBoundedCauchyDecomposition.eq_add_offCurveCauchyIntegral {E : Set ℂ} {F φ : ℂ → ℂ}
    {c : ℂ} (hdec : HasBoundedCauchyDecomposition E F φ c) {z : ℂ} (hz : z ∈ Eᶜ) :
    F z = c + offCurveCauchyIntegral E φ z := hdec.2 z hz

/-- Positive non-vacuity witness: every constant function $z \mapsto c$ has a bounded Cauchy
decomposition across any set $E \subseteq \mathbb{C}$ with zero jump density $\varphi = 0$. -/
theorem hasBoundedCauchyDecomposition_const (E : Set ℂ) (c : ℂ) :
    HasBoundedCauchyDecomposition E (fun _ ↦ c) 0 c := by
  refine ⟨MemLp.zero, fun z _ ↦ ?_⟩
  rw [offCurveCauchyIntegral_zero, add_zero]

/-- Positive nonzero-density witness: on the unit real segment $[0, 1] \subseteq \mathbb{C}$, the
off-curve Cauchy integral $\mathcal{C}_{[0, 1]}(1)$ has a bounded Cauchy decomposition with constant
jump density $\varphi \equiv 1$ and constant $c = 0$ at infinity. -/
theorem hasBoundedCauchyDecomposition_offCurveCauchyIntegral_one_ofReal_Icc :
    HasBoundedCauchyDecomposition (Complex.ofReal '' Set.Icc (0 : ℝ) 1)
      (offCurveCauchyIntegral (Complex.ofReal '' Set.Icc (0 : ℝ) 1) (fun _ ↦ 1))
      (fun _ ↦ 1) 0 := by
  refine ⟨memLp_top_const 1, fun z _ ↦ ?_⟩
  rw [zero_add]

/-- Decay of the Cauchy term in `Complex.HasBoundedCauchyDecomposition`: if $E$ is a compact real
Denjoy boundary set and $(F, \varphi, c)$ is a bounded Cauchy decomposition across $E$, then
$\lim_{z \to \infty} F(z) = c$ along `Filter.cocompact ℂ`. -/
theorem HasBoundedCauchyDecomposition.tendsto_cocompact {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {F φ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition E F φ c) :
    Tendsto F (cocompact ℂ) (𝓝 c) := by
  have hfin : curveArcLengthMeasure E Set.univ < ⊤ := by
    rw [curveArcLengthMeasure_univ]
    exact hE.measure_lt_top
  have : IsFiniteMeasure (curveArcLengthMeasure E) := ⟨hfin⟩
  have hint : Integrable φ (curveArcLengthMeasure E) := hdec.memLp.integrable le_top
  have hlim : Tendsto (fun z ↦ c + offCurveCauchyIntegral E φ z) (cocompact ℂ) (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_offCurveCauchyIntegral_cocompact
      hE.isCompact.isClosed.measurableSet hE.isCompact.isBounded hint)
  exact hlim.congr' (Filter.eventually_of_mem hE.isCompact.compl_mem_cocompact fun z hz ↦
    (hdec.eq_add_offCurveCauchyIntegral hz).symm)

/-- Negative non-tautology witness: the unbounded identity function $z \mapsto z$ admits no bounded
Cauchy decomposition across $[0, 1] \subseteq \mathbb{C}$. -/
theorem not_hasBoundedCauchyDecomposition_id_ofReal_Icc (φ : ℂ → ℂ) (c : ℂ) :
    ¬ HasBoundedCauchyDecomposition (Complex.ofReal '' Set.Icc (0 : ℝ) 1) (fun z ↦ z) φ c := by
  intro hdec
  have hlim_id : Tendsto (fun z : ℂ ↦ z) (cocompact ℂ) (𝓝 c) :=
    hdec.tendsto_cocompact (isRealDenjoyCompact_ofReal_Icc zero_lt_one)
  have hbdd := Metric.tendsto_nhds.mp hlim_id 1 zero_lt_one
  rcases mem_cocompact.mp hbdd with ⟨K, hKc, hsub⟩
  rcases hKc.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hpos_z : 0 ≤ max R (‖c‖ + 2) + 1 := by
    linarith [le_max_right R (‖c‖ + 2), norm_nonneg c]
  let z₀ : ℂ := ((max R (‖c‖ + 2) + 1 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = max R (‖c‖ + 2) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos_z]
  have hz₀_not : z₀ ∉ K := fun hm ↦ by
    have hm_le := Metric.mem_closedBall.mp (hR hm)
    rw [dist_zero_right, hz₀_norm] at hm_le
    linarith [le_max_left R (‖c‖ + 2)]
  have hlt : dist z₀ c < 1 := hsub hz₀_not
  rw [dist_eq_norm] at hlt
  have htri : ‖z₀‖ ≤ ‖z₀ - c‖ + ‖c‖ := norm_le_norm_sub_add z₀ c
  linarith [le_max_right R (‖c‖ + 2)]

/-- In any `Complex.HasBoundedCauchyDecomposition` across a compact real Denjoy boundary set $E$,
the additive constant $c$ equals `Complex.limitAtInfty F`. -/
theorem HasBoundedCauchyDecomposition.eq_limitAtInfty {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {F φ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition E F φ c) :
    c = limitAtInfty F :=
  (limitAtInfty_eq_of_tendsto (hdec.tendsto_cocompact hE)).symm

/-- Uniqueness of the additive constant at infinity across any two bounded Cauchy decompositions of
$F$ on a compact real Denjoy domain $\mathbb{C} \setminus E$. -/
theorem HasBoundedCauchyDecomposition.const_unique {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {F φ₁ φ₂ : ℂ → ℂ} {c₁ c₂ : ℂ}
    (hd₁ : HasBoundedCauchyDecomposition E F φ₁ c₁)
    (hd₂ : HasBoundedCauchyDecomposition E F φ₂ c₂) :
    c₁ = c₂ :=
  (hd₁.eq_limitAtInfty hE).trans (hd₂.eq_limitAtInfty hE).symm

/-- The Plemelj–Cauchy bounded jump decomposition property on real Denjoy domains: for every
compact real Denjoy boundary set $E \subset \mathbb{R}$ and every
$F \in H^\infty(\mathbb{C} \setminus E)$, there exists a jump density
$\varphi \in L^\infty(\sigma_E)$ such that $(F, \varphi, F(\infty))$ is a bounded Cauchy
decomposition across $E$ and
$\|\varphi\|_{L^\infty(\sigma_E)} \le 2 \|F - F(\infty)\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
def DenjoyBoundedCauchyDecomposition : Prop :=
  ∀ E : Set ℂ, IsRealDenjoyCompact E →
    ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
      ∃ φ : ℂ → ℂ, HasBoundedCauchyDecomposition E F φ (limitAtInfty F) ∧
        eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
          ENNReal.ofReal (2 * BoundedHolomorphicAlg.supNorm Eᶜ (fun z ↦ F z - limitAtInfty F))

/-- Explicit propositional formula for `Complex.DenjoyBoundedCauchyDecomposition`. -/
theorem denjoyBoundedCauchyDecomposition_def :
    DenjoyBoundedCauchyDecomposition =
      (∀ E : Set ℂ, IsRealDenjoyCompact E →
        ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
          ∃ φ : ℂ → ℂ, HasBoundedCauchyDecomposition E F φ (limitAtInfty F) ∧
            eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
              ENNReal.ofReal
                (2 * BoundedHolomorphicAlg.supNorm Eᶜ (fun z ↦ F z - limitAtInfty F))) := rfl

/-- Definitional characterization of `Complex.DenjoyBoundedCauchyDecomposition`. -/
@[simp, grind =]
theorem denjoyBoundedCauchyDecomposition_iff :
    DenjoyBoundedCauchyDecomposition ↔
      ∀ E : Set ℂ, IsRealDenjoyCompact E →
        ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
          ∃ φ : ℂ → ℂ, HasBoundedCauchyDecomposition E F φ (limitAtInfty F) ∧
            eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
              ENNReal.ofReal
                (2 * BoundedHolomorphicAlg.supNorm Eᶜ (fun z ↦ F z - limitAtInfty F)) :=
  Iff.rfl

/-- The Garnett–Jones corona theorem on real Denjoy domains (1985): for every integer $n \ge 1$ and
every $\delta > 0$, there exists a universal corona constant $C \ge 0$ depending only on
$(n, \delta)$ (and independent of $E$) such that for every compact real Denjoy boundary set
$E \subset \mathbb{R}$, every $\delta$-corona $n$-tuple $f = (f_1, \dots, f_n)$ on
$\mathbb{C} \setminus E$ admits a corona Bézout solution on $\mathbb{C} \setminus E$ with bound
$C$. -/
def GarnettJonesDenjoyCorona : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ E : Set ℂ, IsRealDenjoyCompact E →
        ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn Eᶜ δ f →
          HasCoronaBezoutSolutionOn Eᶜ C f

/-- Explicit propositional formula for `Complex.GarnettJonesDenjoyCorona`. -/
theorem garnettJonesDenjoyCorona_def :
    GarnettJonesDenjoyCorona =
      (∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ E : Set ℂ, IsRealDenjoyCompact E →
            ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn Eᶜ δ f →
              HasCoronaBezoutSolutionOn Eᶜ C f) := rfl

/-- Definitional characterization of `Complex.GarnettJonesDenjoyCorona`. -/
@[simp, grind =]
theorem garnettJonesDenjoyCorona_iff :
    GarnettJonesDenjoyCorona ↔
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ E : Set ℂ, IsRealDenjoyCompact E →
            ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn Eᶜ δ f →
              HasCoronaBezoutSolutionOn Eᶜ C f := Iff.rfl

/-- Rescaled Garnett–Jones Denjoy corona solvability: assuming `Complex.GarnettJonesDenjoyCorona`,
for every compact real Denjoy boundary set $E \subset \mathbb{R}$, every $n \ge 1$, every
$\delta > 0$, and every $n$-tuple $f_1, \dots, f_n \in H^\infty(\mathbb{C} \setminus E)$ satisfying
$\max_{1 \le j \le n} \|f_j(z)\| \ge \delta$ on $\mathbb{C} \setminus E$ (without assuming
$\|f_j(z)\| \le 1$), there exist $g_1, \dots, g_n \in H^\infty(\mathbb{C} \setminus E)$ such that
$\sum_{j=1}^n f_j(z) g_j(z) = 1$ for all $z \in \mathbb{C} \setminus E$. -/
theorem garnett_jones_denjoy_rescaled_of_garnettJonesDenjoyCorona
    (hgj : GarnettJonesDenjoyCorona) {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn Eᶜ (f j))
    (hlow : ∀ z ∈ Eᶜ, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ g : Fin n → ℂ → ℂ, (∀ j : Fin n, IsBoundedHolomorphicOn Eᶜ (g j)) ∧
      ∀ z ∈ Eᶜ, ∑ j : Fin n, f j z * g j z = 1 :=
  exists_bezout_of_forall_isCoronaTupleOn hn hδ hhol hlow fun δ' hδ' f' hf' ↦ by
    obtain ⟨C, _, hsol⟩ := hgj n hn δ' hδ'
    exact ⟨C, hsol E hE f' hf'⟩

/-- Pure Cauchy representation for bounded holomorphic functions vanishing at infinity on a real
Denjoy domain: assuming `Complex.DenjoyBoundedCauchyDecomposition`, every
$F \in H^\infty(\mathbb{C} \setminus E)$ with $\lim_{z \to \infty} F(z) = 0$ satisfies
$F(z) = \mathcal{C}_E \varphi(z)$ on $\mathbb{C} \setminus E$ for some
$\varphi \in L^\infty(\sigma_E)$ with
$\|\varphi\|_{L^\infty(\sigma_E)} \le 2 \|F\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
theorem denjoy_zero_infty_cauchy_of_denjoyBoundedCauchyDecomposition
    (hcd : DenjoyBoundedCauchyDecomposition) {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) (h0 : Tendsto F (cocompact ℂ) (𝓝 0)) :
    ∃ φ : ℂ → ℂ, MemLp φ ⊤ (curveArcLengthMeasure E) ∧
      (∀ z ∈ Eᶜ, F z = offCurveCauchyIntegral E φ z) ∧
      eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
        ENNReal.ofReal (2 * BoundedHolomorphicAlg.supNorm Eᶜ F) := by
  have hlim0 : limitAtInfty F = 0 := limitAtInfty_eq_of_tendsto h0
  obtain ⟨φ, hdec, hφ_norm⟩ := hcd E hE F hF
  have hφ_eq := fun z (hz : z ∈ Eᶜ) ↦ hdec.eq_add_offCurveCauchyIntegral hz
  rw [hlim0] at hφ_eq hφ_norm
  refine ⟨φ, hdec.memLp, fun z hz ↦ by simpa using hφ_eq z hz, ?_⟩
  simpa using hφ_norm

end GarnettJonesDenjoyCoronaTheorem

section DenjoyBoundedCauchyDecompositionProof

private noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a₁..a₂, f (x + b₁ * I)) - (∫ x : ℝ in a₁..a₂, f (x + b₂ * I)) +
    I * (∫ y : ℝ in b₁..b₂, f (a₂ + y * I)) - I * (∫ y : ℝ in b₁..b₂, f (a₁ + y * I))

private lemma norm_rect_comb_le (x y z w : ℂ) :
    ‖x - y + I * z - I * w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc ‖x - y + I * z - I * w‖ ≤ ‖x - y + I * z‖ + ‖I * w‖ := norm_sub_le _ _
    _ ≤ (‖x - y‖ + ‖I * z‖) + ‖I * w‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
        simp only [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le x y]

private lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hf : DifferentiableOn ℂ f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂)) :
    rectBoundaryIntegral f a₁ a₂ b₁ b₂ = 0 := by
  simpa only [rectBoundaryIntegral, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((a₁ : ℂ) + (b₁ : ℂ) * I)
      ((a₂ : ℂ) + (b₂ : ℂ) * I) (by simpa [Set.uIcc_of_le ha, Set.uIcc_of_le hb] using hf)

private lemma rectBoundaryIntegral_norm_le {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ Ch Cv : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h1 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f (x + b₁ * I)‖ ≤ Ch)
    (h2 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f (x + b₂ * I)‖ ≤ Ch)
    (h3 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f (a₂ + y * I)‖ ≤ Cv)
    (h4 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f (a₁ + y * I)‖ ≤ Cv) :
    ‖rectBoundaryIntegral f a₁ a₂ b₁ b₂‖ ≤ 2 * (a₂ - a₁) * Ch + 2 * (b₂ - b₁) * Cv := by
  unfold rectBoundaryIntegral
  have hab := abs_of_nonneg (sub_nonneg.mpr ha); have hcd := abs_of_nonneg (sub_nonneg.mpr hb)
  linarith [norm_rect_comb_le (∫ x in a₁..a₂, f (x + b₁ * I)) (∫ x in a₁..a₂, f (x + b₂ * I))
    (∫ y in b₁..b₂, f (a₂ + y * I)) (∫ y in b₁..b₂, f (a₁ + y * I)),
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h1,
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h2,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h3,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h4]

private lemma rectBoundaryIntegral_congr_add {f g h : ℂ → ℂ} {S : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Set.Icc a₁ a₂, (x : ℂ) + (s : ℂ) * I ∈ S)
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Set.Icc b₁ b₂, (s : ℂ) + (y : ℂ) * I ∈ S)
    (heq : ∀ w ∈ S, h w = f w + g w) :
    rectBoundaryIntegral h a₁ a₂ b₁ b₂ =
      rectBoundaryIntegral f a₁ a₂ b₁ b₂ + rectBoundaryIntegral g a₁ a₂ b₁ b₂ := by
  have hch : ∀ s ∈ ({b₁, b₂} : Set ℝ), (∫ x in a₁..a₂, h (x + s * I)) =
      (∫ x in a₁..a₂, f (x + s * I)) + ∫ x in a₁..a₂, g (x + s * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun x : ℝ ↦ F (x + s * I)) volume a₁ a₂ := fun hF ↦
      (hF.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (hbh s hs)).intervalIntegrable_of_Icc ha
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun x hx ↦ heq _ (hbh s hs x (Set.uIcc_of_le ha ▸ hx))
  have hcv : ∀ s ∈ ({a₁, a₂} : Set ℝ), (∫ y in b₁..b₂, h (s + y * I)) =
      (∫ y in b₁..b₂, f (s + y * I)) + ∫ y in b₁..b₂, g (s + y * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun y : ℝ ↦ F (s + y * I)) volume b₁ b₂ := fun hF ↦
      (hF.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (hbv s hs)).intervalIntegrable_of_Icc hb
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun y hy ↦ heq _ (hbv s hs y (Set.uIcc_of_le hb ▸ hy))
  unfold rectBoundaryIntegral
  rw [hch b₁ (Or.inl rfl), hch b₂ (Or.inr rfl), hcv a₂ (Or.inr rfl), hcv a₁ (Or.inl rfl)]; ring

private lemma rectBoundaryIntegral_eq_of_differentiableOn_annulus {f : ℂ → ℂ}
    {A ε B : ℝ} (hA : 0 < A) (hε : 0 < ε) (hAB : A < B) (hεB : ε < B)
    (hbot : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc (-B) (-ε)))
    (htop : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc ε B))
    (hleft : DifferentiableOn ℂ f (Set.Icc (-B) (-A) ×ℂ Set.Icc (-ε) ε))
    (hright : DifferentiableOn ℂ f (Set.Icc A B ×ℂ Set.Icc (-ε) ε)) :
    rectBoundaryIntegral f (-B) B (-B) B = rectBoundaryIntegral f (-A) A (-ε) ε := by
  have hsplit3 : ∀ {φ : ℝ → ℂ} {a b c d : ℝ}, IntervalIntegrable φ volume a b →
      IntervalIntegrable φ volume b c → IntervalIntegrable φ volume c d →
      (∫ t in a..d, φ t) = (∫ t in a..b, φ t) + (∫ t in b..c, φ t) + ∫ t in c..d, φ t :=
    fun h1 h2 h3 ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsh : ∀ {c₁ c₂ s : ℝ}, s ∈ Set.Icc c₁ c₂ →
      ContinuousOn f (Set.Icc (-B) B ×ℂ Set.Icc c₁ c₂) →
      (∫ x in -B..B, f (x + s * I)) = (∫ x in -B..-A, f (x + s * I)) +
        (∫ x in -A..A, f (x + s * I)) + ∫ x in A..B, f (x + s * I) := fun {_ _ s} hs hc ↦ by
    have hcx : ContinuousOn (fun x : ℝ ↦ f (x + s * I)) (Set.Icc (-B) B) :=
      hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hs⟩
    exact hsplit3 ((hcx.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
      (by linarith)) ((hcx.mono (Set.Icc_subset_Icc (by linarith)
        (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  have hv : ∀ {a₁ a₂ b₁ b₂ x : ℝ}, b₁ ≤ b₂ → x ∈ Set.Icc a₁ a₂ →
      ContinuousOn f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂) →
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume b₁ b₂ := fun hb hx hc ↦
    (hc.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable_of_Icc hb
  have hs1 := hsh ⟨by linarith, le_rfl⟩ hbot.continuousOn
  have hs2 := hsh ⟨le_rfl, by linarith⟩ htop.continuousOn
  have hs3 := hsplit3 (hv (by linarith) ⟨by linarith, le_rfl⟩ hbot.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ hright.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ htop.continuousOn)
  have hs4 := hsplit3 (hv (by linarith) ⟨le_rfl, by linarith⟩ hbot.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ hleft.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ htop.continuousOn)
  refine sub_eq_zero.mp (Eq.trans
    (by simp only [rectBoundaryIntegral]; rw [hs1, hs2, hs3, hs4]; ring)
    (show rectBoundaryIntegral f (-B) B (-B) (-ε) + rectBoundaryIntegral f (-B) B ε B +
        rectBoundaryIntegral f (-B) (-A) (-ε) ε + rectBoundaryIntegral f A B (-ε) ε = 0 by
      rw [rectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hbot,
        rectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) htop,
        rectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hleft,
        rectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hright]; ring))

private lemma rectBoundaryIntegral_inv {B : ℝ} (hB : 1 < B) :
    rectBoundaryIntegral (fun w : ℂ ↦ w⁻¹) (-B) B (-B) B = 2 * Real.pi * I := by
  have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) {0}ᶜ :=
    fun _ hw ↦ (differentiableAt_inv hw).differentiableWithinAt
  rw [rectBoundaryIntegral_eq_of_differentiableOn_annulus zero_lt_one zero_lt_one hB hB
    (hinv.mono fun w hw h0 ↦ by have := hw.2.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.2.1; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.1; rw [h0] at this; norm_num at this)]
  have hne : ∀ (s x : ℝ), s ≠ 0 → (x : ℂ) + (s : ℂ) * I ≠ 0 := fun s x hs h0 ↦
    hs (by simpa using congrArg Complex.im h0)
  have hint : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (s : ℂ) * I)⁻¹) volume (-1) 1 := fun s hs ↦
    ((Complex.continuous_ofReal.add continuous_const).inv₀ (hne s · hs)).intervalIntegrable _ _
  have hhoriz : (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹) -
      (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹) = Real.pi * I := by
    rw [← intervalIntegral.integral_sub (hint (-1) (by norm_num)) (hint 1 one_ne_zero),
      show (∫ x in (-1 : ℝ)..1,
          (((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹)) =
          (2 * I) * ∫ x in (-1 : ℝ)..1, (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        rw [inv_sub_inv (hne (-1) x (by norm_num)) (hne 1 x one_ne_zero),
          show ((x : ℂ) + ((-1 : ℝ) : ℂ) * I) * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = 1 + (x : ℂ) ^ 2 by
            push_cast; linear_combination -Complex.I_sq]
        push_cast; field_simp [h3]; ring,
      intervalIntegral.integral_ofReal,
      show (∫ x : ℝ in (-1 : ℝ)..1, (1 + x ^ 2)⁻¹) = Real.pi / 2 by
        have h := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := 1)
        rw [Real.arctan_one, Real.arctan_neg, Real.arctan_one] at h; linarith]
    push_cast; ring
  have hrot : ∀ (s : ℝ), I * (∫ y in (-1 : ℝ)..1, ((s : ℂ) + (y : ℂ) * I)⁻¹) =
      ∫ y in (-1 : ℝ)..1, ((y : ℂ) + ((-s : ℝ) : ℂ) * I)⁻¹ := fun s ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (s : ℂ) + (y : ℂ) * I = ((y : ℂ) + ((-s : ℝ) : ℂ) * I) * I by
        rw [Complex.ofReal_neg]; linear_combination (s : ℂ) * Complex.I_sq,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  unfold rectBoundaryIntegral; rw [hrot 1, hrot (-1), neg_neg]; linear_combination 2 * hhoriz

private lemma mem_compl_of_subset_ofReal_Ioo {E : Set ℂ} {A : ℝ}
    (hEA : E ⊆ Complex.ofReal '' Set.Ioo (-A) A) {w : ℂ} (hw : w.im ≠ 0 ∨ A ≤ |w.re|) :
    w ∈ Eᶜ := fun hwE ↦ by
  rcases hEA hwE with ⟨x, hx, rfl⟩
  exact hw.elim (fun h ↦ h (by simp)) fun h ↦ by
    simp only [Complex.ofReal_re] at h; linarith [abs_lt.mpr hx]

private lemma rectBoundaryIntegral_small_eq_of_tendsto_zero {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {A : ℝ} (hA : 0 < A) (hEA : E ⊆ Complex.ofReal '' Set.Ioo (-A) A)
    {G : ℂ → ℂ} (hG : IsBoundedHolomorphicOn Eᶜ G) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) (hεz : ε < |z.im|) :
    rectBoundaryIntegral (fun w ↦ G w / (w - z)) (-A) A (-ε) ε = -(G z * (2 * Real.pi * I)) := by
  have hH_diff : DifferentiableOn ℂ (dslope G z) Eᶜ :=
    (Complex.differentiableOn_dslope (hE.isCompact.isClosed.isOpen_compl.mem_nhds
      (mem_compl_of_subset_ofReal_Ioo hEA (Or.inl hz)))).mpr hG.differentiableOn
  have hlim_B : Tendsto (fun B : ℝ ↦ rectBoundaryIntegral (dslope G z) (-B) B (-B) B)
      atTop (𝓝 (-(G z * (2 * Real.pi * I)))) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    rcases mem_cocompact.mp (Metric.tendsto_nhds.mp hG0 (δ / 32) (by positivity)) with
      ⟨K, hKc, hKsub⟩
    rcases hKc.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    let B₀ : ℝ := max (max A (max ε 1) + 1)
      (max (max R 0 + 1) (max (2 * ‖z‖ + 2) (32 * ‖G z * z‖ / δ + 1)))
    filter_upwards [Filter.Ioi_mem_atTop B₀] with B hB
    have ⟨hB1, hB2, hB3, hB4⟩ : max A (max ε 1) + 1 < B ∧ max R 0 + 1 < B ∧
        2 * ‖z‖ + 2 < B ∧ 32 * ‖G z * z‖ / δ + 1 < B := by simpa [B₀, max_lt_iff] using hB
    have hB_gt1 : 1 < B := by linarith [le_max_right A (max ε 1), le_max_right ε 1]
    have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
    have hS_sub : ∀ w : ℂ, B ≤ ‖w‖ → w ∈ Eᶜ ∧ w ≠ 0 := fun w hw ↦
      ⟨if him : w.im = 0 then mem_compl_of_subset_ofReal_Ioo hEA (Or.inr <| by
          have : ‖w‖ = |w.re| := by rw [← Complex.re_add_im w, him]; simp
          linarith [le_max_left A (max ε 1)])
        else mem_compl_of_subset_ofReal_Ioo hEA (Or.inl him),
        fun h0 ↦ by rw [h0, norm_zero] at hw; linarith⟩
    have hnorm_side : ∀ w : ℂ, B ≤ ‖w‖ →
        ‖dslope G z w + G z * w⁻¹‖ ≤ δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2 := fun w hw ↦ by
      have hwz_norm : B / 2 ≤ ‖w - z‖ := by linarith [norm_le_norm_sub_add w z]
      have hwz : w - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwz_norm; linarith
      have hGw : ‖G w‖ < δ / 32 := by
        simpa [dist_zero_right] using hKsub fun hm ↦ by
          have hle := Metric.mem_closedBall.mp (hR hm)
          rw [dist_zero_right] at hle; linarith [le_max_left R 0]
      rw [show dslope G z w + G z * w⁻¹ = G w / (w - z) - G z * z / (w * (w - z)) by
        rw [dslope_of_ne _ (sub_ne_zero.mp hwz), slope_def_field]
        field_simp [(hS_sub w hw).2, hwz]; ring]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]; exact (div_le_div₀ (by positivity) hGw.le (by positivity) hwz_norm).trans_eq
          (by field_simp [hB_pos.ne']; ring)
      · rw [norm_div, norm_mul w (w - z)]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul hw hwz_norm (by positivity) (by positivity))).trans_eq
          (by field_simp [hB_pos.ne'])
    have habs_B : ∀ s ∈ ({-B, B} : Set ℝ), |s| = B := fun s hs ↦
      hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hB_pos]) (fun h ↦ by rw [h, abs_of_pos hB_pos])
    have hbh_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ x : ℝ, B ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := fun s hs x ↦ by
      simpa [habs_B s hs] using Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
    have hbv_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ y : ℝ, B ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := fun s hs y ↦ by
      simpa [habs_B s hs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
    rw [dist_eq_norm, sub_neg_eq_add, show rectBoundaryIntegral (dslope G z) (-B) B (-B) B +
        G z * (2 * Real.pi * I) =
        rectBoundaryIntegral (fun w ↦ dslope G z w + G z * w⁻¹) (-B) B (-B) B by
      rw [← rectBoundaryIntegral_inv hB_gt1, show G z * rectBoundaryIntegral (fun w : ℂ ↦ w⁻¹)
        (-B) B (-B) B = rectBoundaryIntegral (fun w : ℂ ↦ G z * w⁻¹) (-B) B (-B) B by
          unfold rectBoundaryIntegral; simp only [intervalIntegral.integral_const_mul]; ring]
      exact (rectBoundaryIntegral_congr_add (S := {w : ℂ | B ≤ ‖w‖}) (by linarith) (by linarith)
        (hH_diff.continuousOn.mono fun w hw ↦ (hS_sub w hw).1)
        (continuousOn_const.mul (continuousOn_inv₀.mono fun w hw ↦ (hS_sub w hw).2))
        (fun s hs x _ ↦ hbh_B s hs x) (fun s hs y _ ↦ hbv_B s hs y) fun _ _ ↦ rfl).symm]
    have hbd := rectBoundaryIntegral_norm_le (f := fun w ↦ dslope G z w + G z * w⁻¹)
      (by linarith : -B ≤ B) (by linarith : -B ≤ B)
      (fun x _ ↦ hnorm_side _ (hbh_B (-B) (Or.inl rfl) x))
      (fun x _ ↦ hnorm_side _ (hbh_B B (Or.inr rfl) x))
      (fun y _ ↦ hnorm_side _ (hbv_B B (Or.inr rfl) y))
      (fun y _ ↦ hnorm_side _ (hbv_B (-B) (Or.inl rfl) y))
    rw [show 2 * (B - -B) * (δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2) +
      2 * (B - -B) * (δ / (16 * B) + 2 * ‖G z * z‖ / B ^ 2) =
      δ / 2 + 16 * ‖G z * z‖ / B by field_simp [hB_pos.ne']; ring] at hbd
    have hrem : 16 * ‖G z * z‖ / B < δ / 2 := by
      rw [div_lt_iff₀ hB_pos]; linarith [(div_lt_iff₀ hδ).mp (by linarith : 32 * ‖G z * z‖ / δ < B)]
    linarith
  have hsmall_dslope : rectBoundaryIntegral (dslope G z) (-A) A (-ε) ε =
      -(G z * (2 * Real.pi * I)) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Filter.Ioi_mem_atTop (max A ε)] with B hB
      exact (rectBoundaryIntegral_eq_of_differentiableOn_annulus hA hε
        ((le_max_left A ε).trans_lt hB) ((le_max_right A ε).trans_lt hB)
        (hH_diff.mono fun w hw ↦ mem_compl_of_subset_ofReal_Ioo hEA (Or.inl (by linarith [hw.2.2])))
        (hH_diff.mono fun w hw ↦ mem_compl_of_subset_ofReal_Ioo hEA (Or.inl (by linarith [hw.2.1])))
        (hH_diff.mono fun w hw ↦
          mem_compl_of_subset_ofReal_Ioo hEA (Or.inr (by linarith [hw.1.2, neg_le_abs w.re])))
        (hH_diff.mono fun w hw ↦
          mem_compl_of_subset_ofReal_Ioo hEA (Or.inr (by linarith [hw.1.1, le_abs_self w.re]))))
        |>.symm)) hlim_B
  let Sb : Set ℂ := {w : ℂ | (|w.im| = ε ∨ |w.re| = A) ∧ |w.im| ≤ ε}
  have hSb_ne : ∀ w ∈ Sb, w - z ≠ 0 := fun w hw h0 ↦ by
    have : w = z := sub_eq_zero.mp h0; subst this; linarith [hw.2]
  have hSb_E : Sb ⊆ Eᶜ := fun w hw ↦ mem_compl_of_subset_ofReal_Ioo hEA <| hw.1.elim
    (fun him ↦ Or.inl fun h0 ↦ by rw [h0, abs_zero] at him; linarith) fun hre ↦ Or.inr hre.ge
  have hsplit := rectBoundaryIntegral_congr_add (S := Sb) (f := fun w ↦ G w / (w - z))
    (g := fun w ↦ -(G z / (w - z))) (h := dslope G z) (a₁ := -A) (a₂ := A) (b₁ := -ε) (b₂ := ε)
    (by linarith) (by linarith)
    ((hG.differentiableOn.continuousOn.mono hSb_E).div (continuousOn_id.sub continuousOn_const)
      hSb_ne) ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) hSb_ne).neg)
    (fun s hs _ _ ↦ by
      rcases hs with rfl | rfl <;>
        exact ⟨Or.inl (by simp [abs_of_pos hε]), by simp [abs_of_pos hε]⟩)
    (fun s hs _ hy ↦ by
      rcases hs with rfl | rfl <;>
        exact ⟨Or.inr (by simp [abs_of_pos hA]), by simpa using abs_le.mpr hy⟩)
    fun w hw ↦ by
      rw [dslope_of_ne _ (sub_ne_zero.mp (hSb_ne w hw)), slope_def_field, sub_div, sub_eq_add_neg]
  rwa [hsplit, rectBoundaryIntegral_eq_zero_of_differentiableOn (f := fun w ↦ -(G z / (w - z)))
    (by linarith) (by linarith)
    (((differentiableOn_const (G z)).div (differentiableOn_id.sub (differentiableOn_const z))
      fun w hw h0 ↦ by
        have : w = z := sub_eq_zero.mp h0; subst this; linarith [abs_le.mpr hw.2]).neg),
    add_zero] at hsmall_dslope

private lemma tendsto_jump_integral_of_im_ne_zero {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {A : ℝ} (hA : 0 < A) (hEA : E ⊆ Complex.ofReal '' Set.Ioo (-A) A)
    {G : ℂ → ℂ} (hG : IsBoundedHolomorphicOn Eᶜ G) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ in Set.Icc (-A) A,
      (G ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) -
        G ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)) / ((x : ℂ) - z))
      atTop (𝓝 (2 * Real.pi * I * G z)) := by
  let M : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ G
  have hM0 : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ G
  have hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M := fun w hw ↦ BoundedHolomorphicAlg.norm_apply_le_supNorm hG hw
  have hzim_pos : 0 < |z.im| := abs_pos.mpr hz
  rw [Metric.tendsto_nhds]; intro δ hδ
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hzim_pos)),
    (by simpa using h1.const_mul (8 * A * M / z.im ^ 2 + 8 * M / |z.im|) :
      Tendsto (fun n : ℕ ↦ (8 * A * M / z.im ^ 2 + 8 * M / |z.im|) * ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 0)).eventually (gt_mem_nhds hδ)] with n hε_half hε_δ
  set ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := by positivity
  have hrect := rectBoundaryIntegral_small_eq_of_tendsto_zero hE hA hEA hG hG0 hz hε_pos
    (by linarith)
  have hxez_ge : ∀ (s x : ℝ), |s| ≤ ε → |z.im| / 2 ≤ ‖(x : ℂ) + (s : ℂ) * I - z‖ := fun s x hs ↦ by
    have h := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I - z)
    rw [show ((x : ℂ) + (s : ℂ) * I - z).im = s - z.im by simp] at h
    have htri := abs_sub_abs_le_abs_sub z.im s; rw [abs_sub_comm] at htri; linarith
  let Ih : ℝ → ℝ → ℂ := fun s t ↦
    ∫ x in -A..A, G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I - z)
  let Iv : ℝ → ℂ := fun s ↦ ∫ y in -ε..ε, G ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - z)
  have hcont : ∀ (s t : ℝ), s ≠ 0 → |t| ≤ ε →
      IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I - z))
        volume (-A) A := fun s t hs ht ↦
    ((hG.differentiableOn.continuousOn.comp
      (Complex.continuous_ofReal.add (continuous_const (y := (s : ℂ) * I))).continuousOn
      fun _ _ ↦ mem_compl_of_subset_ofReal_Ioo hEA (Or.inl (by simpa using hs))).div
      ((Complex.continuous_ofReal.add
        (continuous_const (y := (t : ℂ) * I))).sub continuous_const).continuousOn
      fun x _ h0 ↦ by
        have := hxez_ge t x ht; rw [show (x : ℂ) + (t : ℂ) * I - z = 0 from h0, norm_zero] at this
        linarith).intervalIntegrable_of_Icc (by linarith)
  have hhoriz_diff : ∀ (s : ℝ), s ≠ 0 → |s| = ε → ‖Ih s 0 - Ih s s‖ ≤ 4 * A * M / z.im ^ 2 * ε :=
    fun s hs hse ↦ by
      dsimp only [Ih]
      rw [← intervalIntegral.integral_sub (hcont s 0 hs (by simp [hε_pos.le]))
        (hcont s s hs hse.le)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * ε / z.im ^ 2)
        fun x _ ↦ ?_).trans_eq (by
          rw [show A - -A = 2 * A by ring, abs_of_pos (by positivity)]; ring)
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hxz : |z.im| ≤ ‖(x : ℂ) - z‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
      have h1 : (x : ℂ) - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxz; linarith
      have h2 : (x : ℂ) + (s : ℂ) * I - z ≠ 0 := fun h0 ↦ by
        have := hxez_ge s x hse.le; rw [h0, norm_zero] at this; linarith
      rw [show G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) - z) -
          G ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I - z) =
          G ((x : ℂ) + (s : ℂ) * I) * ((s : ℂ) * I) /
            (((x : ℂ) - z) * ((x : ℂ) + (s : ℂ) * I - z)) by field_simp [h1, h2]; ring,
        norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hse]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (hGM _ (mem_compl_of_subset_ofReal_Ioo hEA (Or.inl (by simpa using hs)))) hε_pos.le)
        (by positivity)
        (mul_le_mul hxz (hxez_ge s x hse.le) (by positivity) (by positivity))).trans_eq ?_
      rw [← sq_abs z.im]; field_simp [hzim_pos.ne']
  have hvert_bd : ∀ (s : ℝ), |s| = A → ‖Iv s‖ ≤ 4 * M / |z.im| * ε := fun s hs ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M / |z.im|)
      fun y hy ↦ ?_).trans_eq (by
        rw [show ε - -ε = 2 * ε by ring, abs_of_pos (mul_pos two_pos hε_pos)]; ring)
    rw [Set.uIoc_of_le (by linarith)] at hy; rw [norm_div]
    exact (div_le_div₀ hM0 (hGM _ (mem_compl_of_subset_ofReal_Ioo hEA (Or.inr (by simp [hs]))))
      (by positivity) (hxez_ge y s (abs_le.mpr ⟨hy.1.le, hy.2⟩))).trans_eq
      (by field_simp [hzim_pos.ne'])
  have h_eq_int : (∫ x in Set.Icc (-A) A,
        (G ((x : ℂ) + (ε : ℂ) * I) - G ((x : ℂ) - (ε : ℂ) * I)) / ((x : ℂ) - z)) =
      Ih ε 0 - Ih (-ε) 0 := by
    dsimp only [Ih]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_sub (hcont ε 0 hε_pos.ne' (by simp [hε_pos.le]))
        (hcont (-ε) 0 (neg_ne_zero.mpr hε_pos.ne') (by simp [hε_pos.le]))]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_div]
  rw [dist_eq_norm, h_eq_int, show (Ih ε 0 - Ih (-ε) 0) - 2 * Real.pi * I * G z =
    (Ih ε 0 - Ih ε ε) - (Ih (-ε) 0 - Ih (-ε) (-ε)) + I * Iv A - I * Iv (-A) by
      unfold rectBoundaryIntegral at hrect; dsimp only [Ih, Iv]; linear_combination -hrect]
  linarith [norm_rect_comb_le (Ih ε 0 - Ih ε ε) (Ih (-ε) 0 - Ih (-ε) (-ε)) (Iv A) (Iv (-A)),
    hhoriz_diff ε hε_pos.ne' (abs_of_pos hε_pos),
    hhoriz_diff (-ε) (neg_ne_zero.mpr hε_pos.ne') (by rw [abs_neg, abs_of_pos hε_pos]),
    hvert_bd A (abs_of_pos hA), hvert_bd (-A) (by rw [abs_neg, abs_of_pos hA]),
    show 4 * A * M / z.im ^ 2 * ε + 4 * A * M / z.im ^ 2 * ε +
      4 * M / |z.im| * ε + 4 * M / |z.im| * ε = (8 * A * M / z.im ^ 2 + 8 * M / |z.im|) * ε by ring]

private lemma mapClusterPt_eq_of_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {a b : β} (hc : MapClusterPt a l f) (ht : Tendsto f l (𝓝 b)) :
    a = b := by
  by_contra hab; obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hab
  rcases (((mapClusterPt_iff_frequently.mp hc) u (hu.mem_nhds hau)).and_eventually
    (ht.eventually (hv.mem_nhds hbv))).exists with ⟨_, hxu, hxv⟩
  exact Set.disjoint_left.mp huv hxu hxv

private lemma mapClusterPt_norm_le {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ} {B : ℝ}
    (hc : MapClusterPt a l f) (hB : ∀ x, ‖f x‖ ≤ B) : ‖a‖ ≤ B := by
  by_contra hlt; push Not at hlt
  rcases ((mapClusterPt_iff_frequently.mp hc) _
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)).exists with ⟨x, hx⟩
  exact not_lt_of_ge (hB x) hx

/-- **standard Lean axioms Plemelj–Cauchy bounded jump decomposition theorem on real Denjoy
domains**:
for every compact real Denjoy boundary set $E \subset \mathbb{R}$ and every
$F \in H^\infty(\mathbb{C} \setminus E)$, there exists a jump density
$\varphi \in L^\infty(\sigma_E)$ such that $(F, \varphi, F(\infty))$ is a bounded Cauchy
decomposition across $E$ and
$\|\varphi\|_{L^\infty(\sigma_E)} \le 2 \|F - F(\infty)\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
theorem denjoyBoundedCauchyDecomposition : DenjoyBoundedCauchyDecomposition := by
  intro E hE F hF
  let c : ℂ := limitAtInfty F; let G : ℂ → ℂ := fun z ↦ F z - c
  have hG : IsBoundedHolomorphicOn Eᶜ G := hF.sub (isBoundedHolomorphicOn_const Eᶜ c)
  have hG0 : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa [G, c] using (tendsto_cocompact_limitAtInfty hE.isCompact hF).sub_const c
  let M : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ G
  have hM0 : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ G
  have hGM : ∀ w ∈ Eᶜ, ‖G w‖ ≤ M := fun w hw ↦ BoundedHolomorphicAlg.norm_apply_le_supNorm hG hw
  rcases hE.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  let A : ℝ := max R 0 + 1; have hA : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
  have hEA : E ⊆ Complex.ofReal '' Set.Ioo (-A) A := fun w hw ↦ by
    rcases hE.subset_ofReal hw with ⟨x, _, rfl⟩
    have hxR : |x| ≤ R := by
      simpa [dist_zero_right, Complex.norm_real] using Metric.mem_closedBall.mp (hR hw)
    exact ⟨x, abs_lt.mp (by dsimp [A]; linarith [le_max_left R 0]), rfl⟩
  let K : Set ℝ := Complex.ofReal ⁻¹' E
  have hK_meas : MeasurableSet K :=
    (hE.isCompact.isClosed.preimage Complex.continuous_ofReal).measurableSet
  have hK_sub : K ⊆ Set.Icc (-A) A := fun x hx ↦ by
    rcases hEA hx with ⟨y, hy, hyx⟩
    obtain rfl := Complex.ofReal_injective hyx; exact ⟨hy.1.le, hy.2.le⟩
  have hK_img : Complex.ofReal '' K = E := Set.ext fun w ↦
    ⟨by rintro ⟨_, hx, rfl⟩; exact hx,
     fun hw ↦ by rcases hE.subset_ofReal hw with ⟨x, _, rfl⟩; exact ⟨x, hw, rfl⟩⟩
  let μA : Measure ℝ := volume.restrict (Set.Icc (-A) A)
  have hμA_fin : IsFiniteMeasure μA := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hinv_I : Tendsto (fun n : ℕ ↦ Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const I
  let g : ℕ → ℝ → ℂ := fun n x ↦
    G ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I) -
      G ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)
  have hmem_im : ∀ (w : ℂ), w.im ≠ 0 → w ∈ Eᶜ := fun w hw hwE ↦ by
    rcases hE.subset_ofReal hwE with ⟨_, _, rfl⟩; exact hw (by simp)
  have hmem_shift : ∀ (n : ℕ) (x : ℝ), (x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I ∈ Eᶜ ∧
      (x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I ∈ Eᶜ := fun n x ↦
    ⟨hmem_im _ (by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
        Complex.ofReal_re]; positivity),
     hmem_im _ (by rw [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_I_im,
        Complex.ofReal_re, neg_ne_zero]; positivity)⟩
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (hG.differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun x ↦ (hmem_shift n x).1).sub
      (hG.differentiableOn.continuousOn.comp_continuous
        (Complex.continuous_ofReal.sub continuous_const) fun x ↦ (hmem_shift n x).2)
  have hg_bound : ∀ n : ℕ, ∀ x : ℝ, ‖g n x‖ ≤ 2 * M := fun n x ↦ by
    linarith [norm_sub_le (G ((x : ℂ) + Complex.ofReal ((n : ℝ) + 1)⁻¹ * I))
      (G ((x : ℂ) - Complex.ofReal ((n : ℝ) + 1)⁻¹ * I)),
      hGM _ (hmem_shift n x).1, hGM _ (hmem_shift n x).2]
  have hg_memLp : ∀ n : ℕ, MemLp (fun x ↦ starRingEnd ℂ (g n x)) 2 μA := fun n ↦
    MemLp.of_bound (Complex.continuous_conj.comp (hg_cont n)).aestronglyMeasurable (2 * M)
      (.of_forall fun x ↦ by simpa [RCLike.norm_conj] using hg_bound n x)
  let u : ℕ → Lp ℂ 2 μA := fun n ↦ (hg_memLp n).toLp (fun x ↦ starRingEnd ℂ (g n x))
  let L : ℕ → WeakDual ℂ (Lp ℂ 2 μA) := fun n ↦
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n))
  have hL_apply : ∀ (n : ℕ) (v : Lp ℂ 2 μA), L n v = ∫ x, g n x * v x ∂μA := fun n v ↦ by
    change InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n) v = _
    rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [(hg_memLp n).coeFn_toLp] with x hx; rw [hx]; simp [mul_comm])
  let R₂ : ℝ := 2 * M * (μA Set.univ).toReal ^ (1 / 2 : ℝ)
  have hmap_le : Filter.map L atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R₂) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (.of_forall fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖InnerProductSpace.toDual ℂ (Lp ℂ 2 μA) (u n)‖ ≤ R₂
      rw [LinearIsometryEquiv.norm_map, Lp.norm_def]
      have heLp : eLpNorm (u n) 2 μA ≤ μA Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * M) := by
        simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := μA) (C := 2 * M)
          (Lp.aestronglyMeasurable (u n)) (by
            filter_upwards [(hg_memLp n).coeFn_toLp] with x hx
            rw [hx]; simpa [RCLike.norm_conj] using hg_bound n x)
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (measure_ne_top μA Set.univ)) ENNReal.ofReal_ne_top) heLp).trans_eq ?_
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
        mul_comm]))
  obtain ⟨Linf, _, hL_clust⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (Lp ℂ 2 μA)) R₂).exists_clusterPt hmap_le
  let uinf : Lp ℂ 2 μA :=
    (InnerProductSpace.toDual ℂ (Lp ℂ 2 μA)).symm (WeakDual.toStrongDual Linf)
  let φ_tilde : ℝ → ℂ := fun x ↦ starRingEnd ℂ (uinf x)
  have hφt_memLp : MemLp φ_tilde 2 μA := (Lp.memLp uinf).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable uinf))
    (.of_forall fun _ ↦ by simp [φ_tilde])
  have hclust_eval : ∀ v : Lp ℂ 2 μA,
      MapClusterPt (∫ x, φ_tilde x * v x ∂μA) atTop (fun n ↦ ∫ x, g n x * v x ∂μA) := fun v ↦ by
    have hinf : Linf v = ∫ x, φ_tilde x * v x ∂μA := by
      change WeakDual.toStrongDual Linf v = _
      rw [← (InnerProductSpace.toDual_symm_apply : inner ℂ uinf v = WeakDual.toStrongDual Linf v),
        L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [φ_tilde, uinf, mul_comm])
    have hm : MapClusterPt (Linf v) atTop (fun n ↦ L n v) := by
      simpa [MapClusterPt, Filter.map_map, Function.comp_def] using
        hL_clust.map (WeakDual.eval_continuous v).continuousAt tendsto_map
    rwa [hinf, (funext fun n ↦ hL_apply n v : (fun n ↦ L n v) = _)] at hm
  let φm : ℝ → ℂ := hφt_memLp.aestronglyMeasurable.mk φ_tilde
  have hφm_sm : StronglyMeasurable φm := hφt_memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hφm_ae : φ_tilde =ᵐ[μA] φm := hφt_memLp.aestronglyMeasurable.ae_eq_mk
  have hCauchy_off_real : ∀ z : ℂ, z.im ≠ 0 →
      ∫ x, φ_tilde x / ((x : ℂ) - z) ∂μA = 2 * Real.pi * I * G z := fun z hz ↦ by
    have hxz : ∀ x : ℝ, |z.im| ≤ ‖(x : ℂ) - z‖ := fun x ↦ by
      simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
    have hv_mem : MemLp (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) 2 μA :=
      MemLp.of_bound ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun x h0 ↦ by
        have := hxz x; rw [show (x : ℂ) - z = 0 from h0, norm_zero] at this
        linarith [abs_pos.mpr hz]).aestronglyMeasurable |z.im|⁻¹
        (.of_forall fun x ↦ by rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hz) (hxz x))
    rw [← mapClusterPt_eq_of_tendsto (hclust_eval (hv_mem.toLp _))
      ((tendsto_jump_integral_of_im_ne_zero hE hA hEA hG hG0 hz).congr fun n ↦ integral_congr_ae
        (by filter_upwards [hv_mem.coeFn_toLp] with x hx; rw [hx, div_eq_mul_inv]))]
    exact integral_congr_ae
      (by filter_upwards [hv_mem.coeFn_toLp] with x hx; rw [hx, div_eq_mul_inv])
  have hφm_ae_le : ∀ᵐ x ∂μA, ‖φm x‖ ≤ 2 * M := by
    have hnull_eps : ∀ k : ℕ, μA {x : ℝ | 2 * M + ((k : ℝ) + 1)⁻¹ ≤ ‖φm x‖} = 0 := fun k ↦ by
      let εk : ℝ := ((k : ℝ) + 1)⁻¹; have hεk : 0 < εk := by positivity
      let S : Set ℝ := {x : ℝ | 2 * M + εk ≤ ‖φm x‖}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_const hφm_sm.norm.measurable
      let w : ℝ → ℂ := S.indicator (fun x ↦ ((‖φm x‖ : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (φm x))
      have hw_norm : ∀ x : ℝ, ‖w x‖ = S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
        by_cases hx : x ∈ S
        · have hpos : 0 < ‖φm x‖ := by have : 2 * M + εk ≤ ‖φm x‖ := hx; linarith
          simp only [w, Set.indicator_of_mem hx, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, RCLike.norm_conj]; exact inv_mul_cancel₀ hpos.ne'
        · simp [w, Set.indicator_of_notMem hx]
      have hw_mem : MemLp w 2 μA := MemLp.of_bound
        ((((Complex.continuous_ofReal.measurable.comp hφm_sm.norm.measurable).inv.mul
          (Complex.continuous_conj.measurable.comp hφm_sm.measurable)).stronglyMeasurable).indicator
          hS_meas).aestronglyMeasurable 1 (.of_forall fun x ↦ by
            rw [hw_norm x]; by_cases hx : x ∈ S <;> simp [hx])
      have hbd : ‖∫ x, φ_tilde x * hw_mem.toLp w x ∂μA‖ ≤ (2 * M) * μA.real S :=
        mapClusterPt_norm_le (hclust_eval (hw_mem.toLp w)) fun n ↦ by
          rw [integral_congr_ae (by filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx] :
            (fun x ↦ g n x * hw_mem.toLp w x) =ᵐ[μA] fun x ↦ g n x * w x)]
          have h1S : Integrable (fun x ↦ (2 * M) * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x) μA :=
            ((integrable_const (1 : ℝ)).indicator hS_meas).const_mul (2 * M)
          have hle : ∀ x, ‖g n x * w x‖ ≤ (2 * M) * S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
            rw [norm_mul, hw_norm x]
            exact mul_le_mul_of_nonneg_right (hg_bound n x)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
          exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
            (h1S.mono' ((hg_cont n).aestronglyMeasurable.mul hw_mem.aestronglyMeasurable).norm
              (.of_forall fun x ↦ by simpa [norm_norm] using hle x))
            h1S (.of_forall hle)).trans_eq <| by
              rw [integral_const_mul, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
      have hprod : (∫ x, φ_tilde x * hw_mem.toLp w x ∂μA) =
          (((∫ x in S, ‖φm x‖ ∂μA : ℝ)) : ℂ) := by
        rw [← integral_indicator hS_meas, ← integral_complex_ofReal]
        refine integral_congr_ae ?_; filter_upwards [hφm_ae, hw_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; by_cases hx : x ∈ S
        · have hpos : 0 < ‖φm x‖ := by have : 2 * M + εk ≤ ‖φm x‖ := hx; linarith
          have hne : ((‖φm x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          simp only [w, Set.indicator_of_mem hx]
          rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hne]
        · simp [w, Set.indicator_of_notMem hx]
      have hlow : (2 * M + εk) * μA.real S ≤ ∫ x in S, ‖φm x‖ ∂μA := by
        simpa [integral_const, smul_eq_mul, mul_comm] using integral_mono_ae (integrable_const _)
          (((hφt_memLp.integrable one_le_two).congr hφm_ae).norm.integrableOn)
          ((ae_restrict_iff' hS_meas).mpr (.of_forall fun _ hx ↦ hx))
      rw [hprod, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
      exact (ENNReal.toReal_eq_zero_iff _).mp
        (by nlinarith [show 0 ≤ μA.real S by simp [Measure.real]] : μA.real S = 0)
        |>.resolve_right (measure_ne_top μA S)
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull_eps)
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); rw [one_div] at hk
    exact Set.mem_iUnion.mpr ⟨k, by change 2 * M + ((k : ℝ) + 1)⁻¹ ≤ ‖φm x‖; linarith⟩
  have hφt_zero_compl : ∀ᵐ x ∂(μA.restrict Kᶜ), φ_tilde x = 0 := by
    let w : ℝ → ℂ := Kᶜ.indicator (fun x ↦ starRingEnd ℂ (φ_tilde x))
    have hw_mem : MemLp w 2 μA := hφt_memLp.norm.mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        hφt_memLp.aestronglyMeasurable).indicator hK_meas.compl)
      (.of_forall fun x ↦ by by_cases hx : x ∈ Kᶜ <;> simp [w, hx])
    have hzero_int : (∫ x, φ_tilde x * hw_mem.toLp w x ∂μA) = 0 :=
      mapClusterPt_eq_of_tendsto (hclust_eval (hw_mem.toLp w)) <| by
        simp_rw [fun n : ℕ ↦ integral_congr_ae
          (by filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx] :
            (fun x ↦ g n x * hw_mem.toLp w x) =ᵐ[μA] fun x ↦ g n x * w x)]
        have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun x ↦ (2 * M) * ‖φ_tilde x‖)
          (fun n ↦ (hg_cont n).aestronglyMeasurable.mul hw_mem.aestronglyMeasurable)
          ((hφt_memLp.integrable one_le_two).norm.const_mul (2 * M))
          (fun n ↦ .of_forall fun x ↦ by
            simp only [Pi.mul_apply, norm_mul]
            exact mul_le_mul (hg_bound n x) (by by_cases hx : x ∈ Kᶜ <;> simp [w, hx])
              (norm_nonneg _) (by positivity))
          (.of_forall fun x ↦ by
            by_cases hx : x ∈ Kᶜ
            · have hc := (hG.differentiableOn.differentiableAt
                (hE.isCompact.isClosed.isOpen_compl.mem_nhds hx)).continuousAt.tendsto
              simpa [g] using ((hc.comp (by simpa using tendsto_const_nhds.add hinv_I)).sub
                (hc.comp (by simpa using tendsto_const_nhds.sub hinv_I))).mul_const (w x)
            · simp [w, hx])
        simpa using hdom
    rw [show (∫ x, φ_tilde x * hw_mem.toLp w x ∂μA) =
        (((∫ x in Kᶜ, ‖φ_tilde x‖ ^ 2 ∂μA : ℝ)) : ℂ) by
      rw [← integral_indicator hK_meas.compl, ← integral_complex_ofReal]
      refine integral_congr_ae ?_; filter_upwards [hw_mem.coeFn_toLp] with x hx
      rw [hx]; by_cases hxK : x ∈ Kᶜ <;>
        simp [w, hxK, Complex.mul_conj, Complex.normSq_eq_norm_sq]] at hzero_int
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hφt_memLp.norm.integrable_sq).integrableOn).mp (Complex.ofReal_eq_zero.mp hzero_int)]
      with x hx; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let φ : ℂ → ℂ := E.indicator (fun w ↦ φm w.re)
  have hφ_sm : StronglyMeasurable φ :=
    (hφm_sm.comp_measurable Complex.continuous_re.measurable).indicator
      hE.isCompact.isClosed.measurableSet
  have hmeas_eq : curveArcLengthMeasure E = Measure.map Complex.ofReal (volume.restrict K) := by
    rw [← hK_img, curveArcLengthMeasure_ofReal_image hK_meas]
  have hvolK_le : volume.restrict K ≤ μA := Measure.restrict_mono hK_sub le_rfl
  have hφ_eLpNorm : eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤ ENNReal.ofReal (2 * M) := by
    rw [eLpNorm_exponent_top hφ_sm.aestronglyMeasurable]; refine eLpNormEssSup_le_of_ae_bound ?_
    rw [hmeas_eq, MeasureTheory.ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable
      (measurableSet_le hφ_sm.norm.measurable measurable_const)]
    filter_upwards [self_mem_ae_restrict hK_meas,
      hφm_ae_le.filter_mono (MeasureTheory.ae_mono hvolK_le)] with x hxK hle
    have hxE : (x : ℂ) ∈ E := hxK; simpa [φ, hxE] using hle
  have hφ_memLp : MemLp φ ⊤ (curveArcLengthMeasure E) :=
    memLp_iff.mpr (hφ_eLpNorm.trans_lt ENNReal.ofReal_lt_top)
  have hCauchy_eq_off_real : ∀ z : ℂ, z.im ≠ 0 → G z = offCurveCauchyIntegral E φ z := fun z hz ↦ by
    have hdiv_meas : AEStronglyMeasurable (fun ζ : ℂ ↦ φ ζ / (ζ - z))
        (Measure.map Complex.ofReal (volume.restrict K)) :=
      (hφ_sm.aestronglyMeasurable.mul
        (measurable_id.sub measurable_const).inv.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    rw [offCurveCauchyIntegral_apply, hmeas_eq,
      MeasureTheory.integral_map Complex.continuous_ofReal.measurable.aemeasurable hdiv_meas,
      show (∫ x in K, φ (x : ℂ) / ((x : ℂ) - z) ∂volume) =
        ∫ x in K, φ_tilde x / ((x : ℂ) - z) ∂volume from integral_congr_ae <| by
          filter_upwards [self_mem_ae_restrict hK_meas,
            hφm_ae.filter_mono (MeasureTheory.ae_mono hvolK_le)] with x hxK hxmk
          have hxE : (x : ℂ) ∈ E := hxK; simp [φ, hxE, hxmk],
      show (∫ x in K, φ_tilde x / ((x : ℂ) - z) ∂volume) = ∫ x, φ_tilde x / ((x : ℂ) - z) ∂μA by
        rw [show volume.restrict K = μA.restrict K by
          rw [Measure.restrict_restrict hK_meas, Set.inter_eq_self_of_subset_left hK_sub]]
        have hsplit := integral_add_compl hK_meas (f := fun x ↦ φ_tilde x / ((x : ℂ) - z)) (μ := μA)
          (((hφt_memLp.integrable one_le_two).norm.const_mul |z.im|⁻¹).mono'
            ((hφt_memLp.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.sub
              measurable_const).inv.aestronglyMeasurable).congr
              (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
            (.of_forall fun x ↦ by
              rw [norm_div, div_eq_mul_inv, mul_comm]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hz)
                (by simpa using Complex.abs_im_le_norm ((x : ℂ) - z))) (norm_nonneg _)))
        have hcompl0 : (∫ x in Kᶜ, φ_tilde x / ((x : ℂ) - z) ∂μA) = 0 :=
          integral_eq_zero_of_ae (by filter_upwards [hφt_zero_compl] with x hx; simp [hx])
        rwa [hcompl0, add_zero] at hsplit, hCauchy_off_real z hz]
    field_simp [show (2 * Real.pi * I : ℂ) ≠ 0 by simp [Real.pi_ne_zero, Complex.I_ne_zero]]
  have hCauchy_eq : ∀ z ∈ Eᶜ, G z = offCurveCauchyIntegral E φ z := fun z hz ↦ by
    have : IsFiniteMeasure (curveArcLengthMeasure E) := ⟨by
      rw [curveArcLengthMeasure_univ]; exact hE.measure_lt_top⟩
    have hnhds := hE.isCompact.isClosed.isOpen_compl.mem_nhds hz
    let seq : ℕ → ℂ := fun k ↦ z + Complex.ofReal ((k : ℝ) + 1)⁻¹ * I
    have hseq : Tendsto seq atTop (𝓝 z) := by simpa [seq] using tendsto_const_nhds.add hinv_I
    have hev_im : ∀ᶠ k : ℕ in atTop, (seq k).im ≠ 0 := by
      by_cases hzim : z.im = 0
      · exact .of_forall fun k ↦ by
          rw [show (seq k).im = ((k : ℝ) + 1)⁻¹ by
            simp only [seq, Complex.add_im, hzim, zero_add, Complex.mul_I_im, Complex.ofReal_re]]
          positivity
      · exact (Complex.continuous_im.continuousAt.tendsto.comp hseq).eventually_ne hzim
    exact tendsto_nhds_unique
      ((hG.differentiableOn.differentiableAt hnhds).continuousAt.tendsto.comp hseq)
      ((((differentiableOn_offCurveCauchyIntegral_compl hE.isCompact.isClosed
        (hφ_memLp.integrable le_top)).differentiableAt hnhds).continuousAt.tendsto.comp hseq).congr'
        (by filter_upwards [hev_im] with k hk; exact (hCauchy_eq_off_real (seq k) hk).symm))
  exact ⟨φ, ⟨hφ_memLp, fun z hz ↦ eq_add_of_sub_eq' (hCauchy_eq z hz)⟩, hφ_eLpNorm⟩

/-- Unconditional (under standard Lean axioms) bounded Cauchy jump decomposition on real Denjoy
domains: for every
compact real Denjoy boundary set $E \subset \mathbb{R}$ and every
$F \in H^\infty(\mathbb{C} \setminus E)$, there exists $\varphi \in L^\infty(\sigma_E)$ such that
$(F, \varphi, F(\infty))$ is a bounded Cauchy decomposition across $E$ and
$\|\varphi\|_{L^\infty(\sigma_E)} \le 2 \|F - F(\infty)\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
theorem exists_hasBoundedCauchyDecomposition_of_isRealDenjoyCompact {E : Set ℂ}
    (hE : IsRealDenjoyCompact E) {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    ∃ φ : ℂ → ℂ, HasBoundedCauchyDecomposition E F φ (limitAtInfty F) ∧
      eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
        ENNReal.ofReal (2 * BoundedHolomorphicAlg.supNorm Eᶜ (fun z ↦ F z - limitAtInfty F)) :=
  denjoyBoundedCauchyDecomposition E hE F hF

/-- Unconditional (under standard Lean axioms) Cauchy representation for bounded holomorphic
functions vanishing at
infinity on a real Denjoy domain: every $F \in H^\infty(\mathbb{C} \setminus E)$ with
$\lim_{z \to \infty} F(z) = 0$ satisfies $F(z) = \mathcal{C}_E \varphi(z)$ on
$\mathbb{C} \setminus E$ for some $\varphi \in L^\infty(\sigma_E)$ with
$\|\varphi\|_{L^\infty(\sigma_E)} \le 2 \|F\|_{H^\infty(\mathbb{C} \setminus E)}$. -/
theorem exists_offCurveCauchyIntegral_of_tendsto_zero {E : Set ℂ}
    (hE : IsRealDenjoyCompact E) {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F)
    (h0 : Tendsto F (cocompact ℂ) (𝓝 0)) :
    ∃ φ : ℂ → ℂ, MemLp φ ⊤ (curveArcLengthMeasure E) ∧
      (∀ z ∈ Eᶜ, F z = offCurveCauchyIntegral E φ z) ∧
      eLpNorm φ ⊤ (curveArcLengthMeasure E) ≤
        ENNReal.ofReal (2 * BoundedHolomorphicAlg.supNorm Eᶜ F) :=
  denjoy_zero_infty_cauchy_of_denjoyBoundedCauchyDecomposition
    denjoyBoundedCauchyDecomposition hE hF h0

end DenjoyBoundedCauchyDecompositionProof

section DenjoyCoronaBaseCasesAndSharpness

private lemma denjoySlitDiskMap_props :
    let Ω : Set ℂ := (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ
    let ψ : ℂ → ℂ := fun z ↦
      (Complex.exp (Complex.log (z / (z - 1)) / 2) - 1) /
        (Complex.exp (Complex.log (z / (z - 1)) / 2) + 1)
    IsBoundedHolomorphicOn Ω ψ ∧ ∀ z ∈ Ω, ‖ψ z‖ < 1 := by
  intro Ω ψ
  have hne1 : ∀ z ∈ Ω, z - 1 ≠ 0 := fun z hz h0 ↦
    hz ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using (sub_eq_zero.mp h0).symm⟩
  have hslit : ∀ z ∈ Ω, z / (z - 1) ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
    rcases hnot with ⟨hre, him⟩; set t : ℝ := (z / (z - 1)).re
    have h1t : (0 : ℝ) < 1 - t := by linarith
    have hz_eq : z = (((-t) / (1 - t) : ℝ) : ℂ) := by
      have hmul : z = (t : ℂ) * (z - 1) :=
        (div_eq_iff (hne1 z hz)).mp (Complex.ext rfl (by simpa using him))
      rw [Complex.ofReal_div]
      exact (eq_div_iff (by exact_mod_cast h1t.ne')).mpr (by push_cast; linear_combination hmul)
    exact hz ⟨(-t) / (1 - t), ⟨div_nonneg (by linarith) h1t.le, (div_le_one h1t).mpr (by linarith)⟩,
      hz_eq.symm⟩
  have hre_pos : ∀ z ∈ Ω, 0 < (Complex.exp (Complex.log (z / (z - 1)) / 2)).re := fun z hz ↦ by
    set w : ℂ := z / (z - 1)
    have hw_arg_lt : w.arg < Real.pi := (Complex.arg_le_pi w).lt_of_ne fun hpi ↦ by
      have ⟨hr, hi⟩ := Complex.arg_eq_pi_iff.mp hpi
      exact (Complex.mem_slitPlane_iff.mp (hslit z hz)).elim (fun h ↦ by linarith) (· hi)
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (by
      rw [show (Complex.log w / 2).im = w.arg / 2 by simp [Complex.log_im]]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩)
  have hlt1 : ∀ z ∈ Ω, ‖ψ z‖ < 1 := fun z hz ↦ by
    set u : ℂ := Complex.exp (Complex.log (z / (z - 1)) / 2)
    have hu : 0 < u.re := hre_pos z hz
    have hden_ne : u + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    have hsq : ‖u - 1‖ ^ 2 < ‖u + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.add_re, Complex.add_im]; nlinarith
    simpa [ψ, u, norm_div] using (div_lt_one (norm_pos_iff.mpr hden_ne)).mpr
      (by nlinarith [norm_nonneg (u - 1), norm_nonneg (u + 1)] : ‖u - 1‖ < ‖u + 1‖)
  refine ⟨⟨fun z hz ↦ ?_, ⟨1, zero_le_one, fun z hz ↦ (hlt1 z hz).le⟩⟩, hlt1⟩
  have hu_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.log (w / (w - 1)) / 2)) z :=
    (((differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
      (hne1 z hz)).clog (Complex.mem_slitPlane_iff.mp (hslit z hz))).div_const 2).cexp
  exact ((hu_diff.sub (differentiableAt_const 1)).div (hu_diff.add (differentiableAt_const 1))
    fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [hre_pos z hz]).differentiableWithinAt

/-- Under standard Lean axioms, universal $n = 1$ base case of the Garnett–Jones Denjoy corona
theorem: for every
$\delta > 0$, every compact real Denjoy boundary set $E \subset \mathbb{R}$, and every
$\delta$-corona $1$-tuple on $\mathbb{C} \setminus E$, there exists a corona Bézout solution with
uniform bound $\delta^{-1}$ independent of $E$. -/
theorem hasCoronaBezoutSolutionOn_denjoy_fin_one {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ δ⁻¹ ∧ ∀ E : Set ℂ, IsRealDenjoyCompact E →
      ∀ f : Fin 1 → ℂ → ℂ, IsCoronaTupleOn Eᶜ δ f → HasCoronaBezoutSolutionOn Eᶜ δ⁻¹ f :=
  ⟨inv_nonneg.mpr hδ.le, fun _ _ _ hf ↦ hasCoronaBezoutSolutionOn_fin_one_inv hf⟩

/-- Under standard Lean axioms, non-constant $n = 2$ base case on the slit plane
$\mathbb{C} \setminus [0, 1]$: using the conformal slit-to-disc map
$\psi(z) = (\exp(\frac{1}{2}\log(z/(z-1))) - 1) / (\exp(\frac{1}{2}\log(z/(z-1))) + 1)$ with
$\|\psi(z)\| < 1$, the pair $(1/2 + \psi/4,\, \psi)$ is a $(1/4)$-corona tuple admitting an
explicit corona Bézout solution with bound $4$. -/
theorem hasCoronaBezoutSolutionOn_denjoy_nontrivial_pair_ofReal_Icc :
    let Ω : Set ℂ := (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ
    let ψ : ℂ → ℂ := fun z ↦
      (Complex.exp (Complex.log (z / (z - 1)) / 2) - 1) /
        (Complex.exp (Complex.log (z / (z - 1)) / 2) + 1)
    let f : Fin 2 → ℂ → ℂ := ![fun z ↦ 1 / 2 + ψ z / 4, ψ]
    IsCoronaTupleOn Ω (1 / 4) f ∧ HasCoronaBezoutSolutionOn Ω 4 f := by
  intro Ω ψ f; obtain ⟨hψ_hol, hψ_lt1⟩ := denjoySlitDiskMap_props
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hnorm_div : ∀ z : ℂ, ‖ψ z / 4‖ = ‖ψ z‖ / 4 := fun z ↦ by rw [norm_div]; norm_num
  have hhol : ∀ j : Fin 2, IsBoundedHolomorphicOn Ω (f j) := fun j ↦ by
    fin_cases j
    · exact ((isBoundedHolomorphicOn_const Ω (1 / 2 : ℂ)).add
        (hψ_hol.mul (isBoundedHolomorphicOn_const Ω (4 : ℂ)⁻¹))).congr fun z _ ↦ by
          change 1 / 2 + ψ z * (4 : ℂ)⁻¹ = 1 / 2 + ψ z / 4; rw [div_eq_mul_inv (ψ z) 4]
    · exact hψ_hol
  have hlow0 : ∀ z ∈ Ω, (1 / 4 : ℝ) ≤ ‖f 0 z‖ := fun z hz ↦ by
    have hsub : ‖(1 / 2 : ℂ)‖ - ‖ψ z / 4‖ ≤ ‖(1 / 2 : ℂ) + ψ z / 4‖ := by
      simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (1 / 2 : ℂ) (-(ψ z / 4))
    change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℂ) + ψ z / 4‖; linarith [hψ_lt1 z hz, hnorm_div z]
  refine ⟨⟨by decide, by norm_num, hhol, fun j z hz ↦ ?_, fun z hz ↦ ⟨0, hlow0 z hz⟩⟩, by
    simpa only [one_div, inv_inv] using
      hasCoronaBezoutSolutionOn_of_exists_uniform_lower_bound (by norm_num : (0 : ℝ) < 1 / 4)
        hhol ⟨0, hlow0⟩⟩
  fin_cases j
  · change ‖(1 / 2 : ℂ) + ψ z / 4‖ ≤ 1
    linarith [norm_add_le (1 / 2 : ℂ) (ψ z / 4), hψ_lt1 z hz, hnorm_div z]
  · exact (hψ_lt1 z hz).le

/-- Hypothesis-sharpness counterexample (dropping the uniform lower bound $\delta > 0$ on a real
Denjoy domain): $f_0(z) = (1 - \psi(z)) / 2$ is bounded holomorphic on $\mathbb{C} \setminus [0,1]$
with $\|f_0(z)\| \le 1$ and $f_0(z) \ne 0$ everywhere on $\mathbb{C} \setminus [0, 1]$, yet admits
no corona Bézout solution for any bound $C$. -/
theorem not_hasCoronaBezoutSolutionOn_denjoy_ofReal_Icc_no_lower_bound :
    let Ω : Set ℂ := (Complex.ofReal '' Set.Icc (0 : ℝ) 1)ᶜ
    let ψ : ℂ → ℂ := fun z ↦
      (Complex.exp (Complex.log (z / (z - 1)) / 2) - 1) /
        (Complex.exp (Complex.log (z / (z - 1)) / 2) + 1)
    let f₀ : ℂ → ℂ := fun z ↦ (1 - ψ z) / 2
    IsBoundedHolomorphicOn Ω f₀ ∧ (∀ z ∈ Ω, ‖f₀ z‖ ≤ 1) ∧ (∀ z ∈ Ω, f₀ z ≠ 0) ∧
      ∀ C : ℝ, ¬ HasCoronaBezoutSolutionOn Ω C (fun _ : Fin 1 ↦ f₀) := by
  intro Ω ψ f₀; obtain ⟨hψ_hol, hψ_lt1⟩ := denjoySlitDiskMap_props
  refine ⟨(((isBoundedHolomorphicOn_one Ω).sub hψ_hol).mul
      (isBoundedHolomorphicOn_const Ω (2 : ℂ)⁻¹)).congr
        fun z _ ↦ by change (1 - ψ z) * (2 : ℂ)⁻¹ = (1 - ψ z) / 2; rw [div_eq_mul_inv],
    fun z hz ↦ by
      have htri : ‖(1 : ℂ) - ψ z‖ ≤ 1 + ‖ψ z‖ := by simpa using norm_sub_le (1 : ℂ) (ψ z)
      rw [show f₀ z = (1 - ψ z) / 2 from rfl, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith [hψ_lt1 z hz],
    fun z hz h0 ↦ by
      have hψ1 : ψ z = 1 := (sub_eq_zero.mp <|
        (div_eq_zero_iff.mp (h0 : (1 - ψ z) / (2 : ℂ) = 0)).resolve_right (by norm_num)).symm
      have hlt : ‖ψ z‖ < 1 := hψ_lt1 z hz; rw [hψ1, norm_one] at hlt; exact lt_irrefl 1 hlt, ?_⟩
  rintro C ⟨hC, g, _, hg_le, hg_sum⟩
  have hC2 : 0 < C + 2 := by linarith
  let x : ℝ := 1 + ((C + 2) ^ 2)⁻¹
  have hx1 : 1 < x := by dsimp [x]; linarith [inv_pos.mpr (pow_pos hC2 2)]
  have hxΩ : (x : ℂ) ∈ Ω := fun ⟨y, hy, hyx⟩ ↦ by linarith [hy.2, Complex.ofReal_injective hyx]
  let r : ℝ := (C + 2) ^ 2 + 1; have hr_pos : 0 < r := by dsimp [r]; positivity
  have hquot : (x : ℂ) / ((x : ℂ) - 1) = (r : ℂ) := by
    have hne : ((C : ℂ) + 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hC2.ne')
    rw [show (x : ℂ) - 1 = (((C : ℂ) + 2) ^ 2)⁻¹ by dsimp [x]; push_cast; ring, div_inv_eq_mul]
    dsimp [x, r]; push_cast; rw [add_mul, one_mul, inv_mul_cancel₀ hne, add_comm]
  let t : ℝ := Real.exp (Real.log r / 2); have ht_pos : 0 < t := Real.exp_pos _
  have ht_gt : C + 2 < t := by
    nlinarith [show t ^ 2 = r by rw [sq, ← Real.exp_add, add_halves, Real.exp_log hr_pos]]
  have hu_eq : Complex.exp (Complex.log ((x : ℂ) / ((x : ℂ) - 1)) / 2) = (t : ℂ) := by
    rw [hquot, ← Complex.ofReal_log hr_pos.le,
      show ((Real.log r : ℂ) / 2) = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp]
  have hf0_eq : f₀ (x : ℂ) = (((t + 1)⁻¹ : ℝ) : ℂ) := by
    have ht1 : ((t : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : t + 1 ≠ 0)
    change (1 - ψ (x : ℂ)) / 2 = _; dsimp [ψ]; rw [hu_eq]; push_cast; field_simp [ht1]; ring
  have hsum : f₀ (x : ℂ) * g 0 (x : ℂ) = 1 := by simpa using hg_sum (x : ℂ) hxΩ
  have h1 : (1 : ℝ) ≤ (t + 1)⁻¹ * C := by
    refine (by rw [hsum, norm_one] : (1 : ℝ) = ‖f₀ (x : ℂ) * g 0 (x : ℂ)‖).trans_le ?_
    rw [norm_mul, hf0_eq, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg_le 0 (x : ℂ) hxΩ) (by positivity)
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < t + 1)] at h1; linarith

/-- Hypothesis-sharpness counterexample (dropping $n > 0$): an empty tuple
`f : Fin 0 → ℂ → ℂ` admits no corona Bézout solution on $\mathbb{C} \setminus E$ for any compact
real Denjoy boundary set $E \subset \mathbb{R}$ and any bound $C$. -/
theorem not_hasCoronaBezoutSolutionOn_denjoy_fin_zero {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    (f : Fin 0 → ℂ → ℂ) (C : ℝ) : ¬ HasCoronaBezoutSolutionOn Eᶜ C f := by
  rintro ⟨_, _, _, _, hg_sum⟩
  exact absurd (hg_sum Complex.I fun hIE ↦ by
    rcases hE.subset_ofReal hIE with ⟨_, _, hx⟩; simpa using congrArg Complex.im hx) (by simp)

end DenjoyCoronaBaseCasesAndSharpness

section GarnettJonesDenjoyCoronaMegatheorem

/-- **Garnett–Jones Denjoy corona theorem** (Garnett–Jones 1985, *Acta Math.* 155, 27–40): for
every $n \ge 1$ and $\delta > 0$, there exists $C \ge 0$ independent of $E$ such that for every
compact real Denjoy set $E \subset \mathbb{R}$ with $\mathcal{H}^1(E) > 0$, every $\delta$-corona
$n$-tuple on $\mathbb{C} \setminus E$ admits a corona Bézout solution with bound $C$. -/
theorem garnettJones_denjoy_corona {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ E : Set ℂ, IsRealDenjoyCompact E →
        ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn Eᶜ δ f →
          HasCoronaBezoutSolutionOn Eᶜ C f := by
  obtain ⟨C, hC0, hreal⟩ := Complex.Denjoy.garnettJones_denjoy_corona_real hn hδ
  refine ⟨C, hC0, fun E hE f hf ↦ ?_⟩
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simpa [h] using hE.measure_pos
  let K : Set ℝ := Complex.re '' E
  have hK_cpt : IsCompact K := hE.isCompact.image Complex.continuous_re
  have hK_ne : K.Nonempty := hE_ne.image Complex.re
  have hE_eq : Complex.ofReal '' K = E := by
    ext z
    constructor
    · rintro ⟨x, ⟨w, hwE, rfl⟩, rfl⟩
      rcases hE.subset_ofReal hwE with ⟨t, _, rfl⟩
      simpa using hwE
    · intro hzE
      rcases hE.subset_ofReal hzE with ⟨t, _, rfl⟩
      exact ⟨t, ⟨(t : ℂ), hzE, by simp⟩, rfl⟩
  rw [← hE_eq] at hf ⊢
  exact hreal K hK_cpt hK_ne f hf

/-- The Garnett–Jones Denjoy corona theorem satisfies `GarnettJonesDenjoyCorona`. -/
theorem garnettJonesDenjoyCorona : GarnettJonesDenjoyCorona :=
  fun _ hn _ hδ ↦ garnettJones_denjoy_corona hn hδ

/-- Rescaled Garnett–Jones Denjoy corona theorem: for every compact real Denjoy set
$E \subset \mathbb{R}$, $n \ge 1$, and $f_1, \dots, f_n \in H^\infty(\mathbb{C} \setminus E)$ with
$\max_j \|f_j(z)\| \ge \delta > 0$, there exist $g_j \in H^\infty(\mathbb{C} \setminus E)$ with
$\sum_{j=1}^n f_j(z) g_j(z) = 1$ on $\mathbb{C} \setminus E$. -/
theorem garnettJones_denjoy_corona_rescaled {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn Eᶜ (f j))
    (hlow : ∀ z ∈ Eᶜ, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ g : Fin n → ℂ → ℂ, (∀ j : Fin n, IsBoundedHolomorphicOn Eᶜ (g j)) ∧
      ∀ z ∈ Eᶜ, ∑ j : Fin n, f j z * g j z = 1 :=
  garnett_jones_denjoy_rescaled_of_garnettJonesDenjoyCorona garnettJonesDenjoyCorona hE hn hδ hhol
    hlow

/-- Banach-algebra corona theorem in `HInftyBanachAlg Eᶜ` on a real Denjoy domain
$\mathbb{C} \setminus E$: every $n$-tuple $F_1, \dots, F_n \in H^\infty_b(\mathbb{C} \setminus E)$
($n \ge 1$) with $\max_j \|F_j(z)\| \ge \delta > 0$ satisfies $\sum_{j=1}^n F_j G_j = 1$. -/
theorem garnettJones_denjoy_corona_HInftyBanachAlg {E : Set ℂ} (hE : IsRealDenjoyCompact E)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (F : Fin n → HInftyBanachAlg Eᶜ)
    (hlow : ∀ z : (Eᶜ : Set ℂ), ∃ j : Fin n, δ ≤ ‖(F j).1 z‖) :
    ∃ G : Fin n → HInftyBanachAlg Eᶜ, ∑ j : Fin n, F j * G j = 1 := by
  obtain ⟨g, hg_hol, hg_sum⟩ := garnettJones_denjoy_corona_rescaled hE hn hδ
    (fun j ↦ isBoundedHolomorphicOn_bcfZeroExtend (F j)) fun z hz ↦ by
      rcases hlow ⟨z, hz⟩ with ⟨j, hj⟩; exact ⟨j, by rwa [bcfZeroExtend_of_mem (F j).1 hz]⟩
  refine ⟨fun j ↦ toHInftyBanachAlg (hg_hol j), Subtype.ext ?_⟩
  ext z; have hsum := hg_sum z.1 z.2
  simp only [bcfZeroExtend_of_mem _ z.2] at hsum; simpa [AddSubmonoidClass.coe_finsetSum] using hsum

/-- Unit-ideal characterization in $H^\infty_b(\mathbb{C} \setminus E)$ for a real Denjoy domain:
$F_1, \dots, F_n \in H^\infty_b(\mathbb{C} \setminus E)$ ($n \ge 1$) generate $\top$ iff
$\max_j \|F_j(z)\| \ge \delta$ uniformly on $\mathbb{C} \setminus E$ for some $\delta > 0$. -/
theorem ideal_span_eq_top_iff_exists_pos_lower_bound_denjoy {E : Set ℂ}
    (hE : IsRealDenjoyCompact E) {n : ℕ} (hn : 0 < n) (F : Fin n → HInftyBanachAlg Eᶜ) :
    Ideal.span (Set.range F) = ⊤ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : (Eᶜ : Set ℂ), ∃ j : Fin n, δ ≤ ‖(F j).1 z‖ := by
  refine ⟨fun htop ↦ ?_, fun ⟨δ, hδ, hlow⟩ ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at htop
    rcases htop with ⟨c, hc⟩
    have hsum : ∑ j : Fin n, F j * c j = 1 := by
      simpa [Finsupp.sum_fintype, mul_comm, smul_eq_mul] using hc
    let M : ℝ := 1 + ∑ j : Fin n, ‖(c j).1‖
    have hM_pos : 0 < M :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun z ↦ ?_⟩; by_contra! hall
    have heval : ∑ j : Fin n, (F j).1 z * (c j).1 z = 1 := by
      simpa [AddSubmonoidClass.coe_finsetSum] using
        congr_arg (fun H : HInftyBanachAlg Eᶜ ↦ H.1 z) hsum
    exact lt_irrefl (1 : ℝ) <| calc
      (1 : ℝ) = ‖∑ j : Fin n, (F j).1 z * (c j).1 z‖ := by rw [heval, norm_one]
        _ ≤ ∑ j : Fin n, ‖(F j).1 z‖ * ‖(c j).1 z‖ := (norm_sum_le _ _).trans_eq (by simp)
        _ ≤ ∑ j : Fin n, M⁻¹ * ‖(c j).1‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hall j).le (BoundedContinuousFunction.norm_coe_le_norm (c j).1 z)
              (norm_nonneg _) (inv_nonneg.mpr hM_pos.le)
        _ = M⁻¹ * ∑ j : Fin n, ‖(c j).1‖ := by rw [← Finset.mul_sum]
        _ < M⁻¹ * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (inv_pos.mpr hM_pos)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  · obtain ⟨G, hG⟩ := garnettJones_denjoy_corona_HInftyBanachAlg hE hn hδ F hlow
    rw [Ideal.eq_top_iff_one, ← hG]
    exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right (G j) _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Density of a real Denjoy domain $\mathbb{C} \setminus E$ in the Gelfand maximal ideal space
$\mathfrak{M}(H^\infty_b(\mathbb{C} \setminus E))$: point evaluation $z \mapsto \delta_z$ has
weak-$*$ dense range in `characterSpace ℂ (HInftyBanachAlg Eᶜ)`. -/
theorem denseRange_evalCharacter_denjoy {E : Set ℂ} (hE : IsRealDenjoyCompact E) :
    DenseRange (evalCharacter (Ω := Eᶜ)) := by
  have : CompleteSpace (HInftyBanachAlg Eᶜ) :=
    (isClosed_HInftyBanachAlg hE.isCompact.isClosed.isOpen_compl).completeSpace_coe
  exact (denseRange_eval_iff_corona_bezout _).mpr fun _ hn F _ hδ hlow ↦
    garnettJones_denjoy_corona_HInftyBanachAlg hE hn hδ F hlow

/-- Specialization of the Garnett–Jones Denjoy corona theorem to the slit plane
$\mathbb{C} \setminus [a, b]$ ($a < b$): for $n \ge 1$ and $\delta > 0$, there exists $C \ge 0$
uniform in $a, b$ such that every $\delta$-corona $n$-tuple has a Bézout solution of bound $C$. -/
theorem garnettJones_corona_compl_ofReal_Icc {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Complex.ofReal '' Set.Icc a b)ᶜ δ f →
        HasCoronaBezoutSolutionOn (Complex.ofReal '' Set.Icc a b)ᶜ C f :=
  let ⟨C, hC0, hGJ⟩ := garnettJones_denjoy_corona hn hδ
  ⟨C, hC0, hGJ _ (isRealDenjoyCompact_ofReal_Icc hab)⟩

end GarnettJonesDenjoyCoronaMegatheorem

end Complex

end
