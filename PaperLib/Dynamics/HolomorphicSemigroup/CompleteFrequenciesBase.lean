module

public import PaperLib.Analysis.Complex.DiskSpace.HardyDuality
public import PaperLib.Dynamics.HolomorphicSemigroup.KoenigsClassification

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complete Exponential Frequencies on Koenigs Domains: Definitions and Hardy Pullback Bridge

This module establishes the foundational definitions and Hardy-space pullback bridge for weak-star
complete exponential frequencies on Koenigs domains, following Bracci, Gallardo-Gutiérrez, and
Yakubovich (*J. Eur. Math. Soc.*, 2024):

1. **Geometric & Frequency Predicates (in Lean with standard axioms)**:
   `Complex.IsHorizontalStrip`, `Complex.ContainsHorizontalStrip`,
   `Complex.HasAtMostTwoComplComponents`, `Complex.koenigsBoundedExpSet`,
   `Complex.DiskHardySpace.ofBoundedHolomorphic`, and `Complex.HasWeakStarCompleteFrequencies`.
2. **Hardy Pullback Density Bridge (in Lean with standard axioms)**:
   `Complex.HasWeakStarCompleteFrequencies.dense_span_exp_diskHardySpace` (`1 ≤ p < ∞`), proved
   via M. Riesz Cauchy duality (`1 < p < ∞`) and the contractive `H^2 ↪ H^1` inclusion (`p = 1`).
3. **Cesàro Logarithmic Half-Strip Base Case (in Lean with standard axioms)**:
   `Complex.dense_span_exp_neg_log_one_sub_diskHardySpace` for `h(z) = -Complex.log (1 - z)`.

The unconditional horizontal-strip completeness theorem, slit-domain sharpness counterexample, and
Bracci–Gallardo-Gutiérrez–Yakubovich pillar live in
`PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesStrip` and
`PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequencies`.

## Main declarations

- `Complex.IsHorizontalStrip`, `Complex.ContainsHorizontalStrip`,
  `Complex.HasAtMostTwoComplComponents`, `Complex.koenigsBoundedExpSet`,
  `Complex.DiskHardySpace.ofBoundedHolomorphic`, `Complex.HasWeakStarCompleteFrequencies`
- `Complex.boundaryLp_ofBoundedHolomorphic_ae_eq`,
  `Complex.tendsto_integral_mul_radial_ofBoundedHolomorphic`,
  `Complex.boundaryPairing_eq_zero_of_setIntegral_eq`,
  `Complex.HasWeakStarCompleteFrequencies.dense_span_exp_diskHardySpace`
- `Complex.dense_span_exp_neg_log_one_sub_diskHardySpace`
-/

public section

noncomputable section

open AddCircle Bornology Filter MeasureTheory Metric PolydiscHardyCore Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal Real

namespace Complex

/-! ### Section 1: Geometric Predicates, Bounded Frequencies, and Bounded Hardy Pullbacks -/

section DefinitionsAndBasicAPI

/-- A planar set `Ω ⊆ ℂ` is an open **horizontal strip** if `Ω = {w : ℂ | a < w.im ∧ w.im < b}`
for some real bounds `a < b`. -/
@[expose] def IsHorizontalStrip (Ω : Set ℂ) : Prop :=
  ∃ a b : ℝ, a < b ∧ Ω = {w : ℂ | a < w.im ∧ w.im < b}

/-- Definitional formula for `Complex.IsHorizontalStrip`. -/
theorem isHorizontalStrip_def (Ω : Set ℂ) :
    IsHorizontalStrip Ω ↔ ∃ a b : ℝ, a < b ∧ Ω = {w : ℂ | a < w.im ∧ w.im < b} := Iff.rfl

/-- Characterization of `Complex.IsHorizontalStrip`. -/
@[simp, grind =]
theorem isHorizontalStrip_iff {Ω : Set ℂ} :
    IsHorizontalStrip Ω ↔ ∃ a b : ℝ, a < b ∧ Ω = {w : ℂ | a < w.im ∧ w.im < b} := Iff.rfl

/-- A planar set `Ω ⊆ ℂ` **contains a horizontal strip** if `{w : ℂ | a < w.im ∧ w.im < b} ⊆ Ω`
for some real bounds `a < b`. -/
@[expose] def ContainsHorizontalStrip (Ω : Set ℂ) : Prop :=
  ∃ a b : ℝ, a < b ∧ {w : ℂ | a < w.im ∧ w.im < b} ⊆ Ω

/-- Definitional formula for `Complex.ContainsHorizontalStrip`. -/
theorem containsHorizontalStrip_def (Ω : Set ℂ) :
    ContainsHorizontalStrip Ω ↔ ∃ a b : ℝ, a < b ∧ {w : ℂ | a < w.im ∧ w.im < b} ⊆ Ω := Iff.rfl

/-- Characterization of `Complex.ContainsHorizontalStrip`. -/
@[simp, grind =]
theorem containsHorizontalStrip_iff {Ω : Set ℂ} :
    ContainsHorizontalStrip Ω ↔ ∃ a b : ℝ, a < b ∧ {w : ℂ | a < w.im ∧ w.im < b} ⊆ Ω := Iff.rfl

/-- Every open horizontal strip contains a horizontal strip (itself). -/
theorem IsHorizontalStrip.containsHorizontalStrip {Ω : Set ℂ} (hΩ : IsHorizontalStrip Ω) :
    ContainsHorizontalStrip Ω := by
  rcases hΩ with ⟨a, b, hab, rfl⟩; exact ⟨a, b, hab, Subset.rfl⟩

private lemma convex_preimage_im {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ {w : ℂ | w.im ∈ S} := hS.linear_preimage Complex.imLm

/-- Every open horizontal strip is a Koenigs domain (`IsKoenigsDomain`). -/
theorem IsHorizontalStrip.isKoenigsDomain {Ω : Set ℂ} (hΩ : IsHorizontalStrip Ω) :
    IsKoenigsDomain Ω := by
  rcases hΩ with ⟨a, b, hab, rfl⟩
  set w₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ) * I
  have hw₀ : w₀ ∈ {w : ℂ | a < w.im ∧ w.im < b} := by
    change a < w₀.im ∧ w₀.im < b
    have him : w₀.im = (a + b) / 2 := by simp [w₀]
    rw [him]; exact ⟨by linarith, by linarith⟩
  have hsc : IsSimplyConnected {w : ℂ | a < w.im ∧ w.im < b} := by
    have : ContractibleSpace {w : ℂ | a < w.im ∧ w.im < b} :=
      (convex_preimage_im (convex_Ioo a b)).contractibleSpace ⟨w₀, hw₀⟩
    exact SimplyConnectedSpace.ofContractible _
  rw [isKoenigsDomain_iff]
  refine ⟨(isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const), ⟨w₀, hw₀⟩, hsc,
    fun huniv ↦ by
      have hmem : (((b + 1 : ℝ) : ℂ) * I) ∈ {w : ℂ | a < w.im ∧ w.im < b} := huniv ▸ mem_univ _
      change a < _ ∧ _ < b at hmem
      have him : ((((b + 1 : ℝ) : ℂ) * I)).im = b + 1 := by simp
      rw [him] at hmem; linarith,
    fun w hw t _ ↦ by simpa using hw⟩

/-- Every open horizontal strip has bounded imaginary projection `koenigsImRange Ω`. -/
theorem IsHorizontalStrip.bdd_koenigsImRange {Ω : Set ℂ} (hΩ : IsHorizontalStrip Ω) :
    BddBelow (koenigsImRange Ω) ∧ BddAbove (koenigsImRange Ω) := by
  rcases hΩ with ⟨a, b, _, rfl⟩
  exact ⟨⟨a, by rintro _ ⟨w, hw, rfl⟩; exact hw.1.le⟩,
    ⟨b, by rintro _ ⟨w, hw, rfl⟩; exact hw.2.le⟩⟩

/-- A planar set `S ⊆ ℂ` has **at most two connected components in its complement** (`ℂ \ S`) if
`Sᶜ` is empty or the union of two connected subsets of `ℂ` (allowing `C₁ = C₂` when `Sᶜ` is
connected). -/
@[expose] def HasAtMostTwoComplComponents (S : Set ℂ) : Prop :=
  Sᶜ = ∅ ∨ ∃ C₁ C₂ : Set ℂ, IsConnected C₁ ∧ IsConnected C₂ ∧ Sᶜ = C₁ ∪ C₂

/-- Definitional formula for `Complex.HasAtMostTwoComplComponents`. -/
theorem hasAtMostTwoComplComponents_def (S : Set ℂ) :
    HasAtMostTwoComplComponents S ↔
      Sᶜ = ∅ ∨ ∃ C₁ C₂ : Set ℂ, IsConnected C₁ ∧ IsConnected C₂ ∧ Sᶜ = C₁ ∪ C₂ := Iff.rfl

/-- Characterization of `Complex.HasAtMostTwoComplComponents`. -/
@[simp, grind =]
theorem hasAtMostTwoComplComponents_iff {S : Set ℂ} :
    HasAtMostTwoComplComponents S ↔
      Sᶜ = ∅ ∨ ∃ C₁ C₂ : Set ℂ, IsConnected C₁ ∧ IsConnected C₂ ∧ Sᶜ = C₁ ∪ C₂ := Iff.rfl

/-- If `Sᶜ` is connected, then `S` has at most two complement components. -/
theorem hasAtMostTwoComplComponents_of_isConnected {S : Set ℂ} (h : IsConnected Sᶜ) :
    HasAtMostTwoComplComponents S :=
  Or.inr ⟨Sᶜ, Sᶜ, h, h, (union_self Sᶜ).symm⟩

private lemma closure_horizontalStrip_eq {a b : ℝ} (hab : a < b) :
    closure {w : ℂ | a < w.im ∧ w.im < b} = {w : ℂ | a ≤ w.im ∧ w.im ≤ b} := by
  apply Subset.antisymm
  · exact closure_minimal (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  · intro w hw
    set m : ℝ := (a + b) / 2
    let seq : ℕ → ℂ := fun n ↦
      (w.re : ℂ) + ((((1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * m) : ℝ) : ℂ) * I
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have him : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * w.im + ((n : ℝ) + 2)⁻¹ * m)
        atTop (𝓝 ((1 - 0) * w.im + 0 * m)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const w.im).add (hinv.mul_const m)
    simp only [sub_zero, one_mul, zero_mul, add_zero] at him
    have htend : Tendsto seq atTop (𝓝 w) := by
      have hc : Tendsto seq atTop (𝓝 ((w.re : ℂ) + (w.im : ℂ) * I)) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto w.im).comp him |>.mul_const I)
      rwa [Complex.re_add_im] at hc
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    simp only [seq, Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add]
    exact ⟨by dsimp [m]; nlinarith [hw.1], by dsimp [m]; nlinarith [hw.2]⟩

/-- The closure of an open horizontal strip `{a < Im w < b}` has complement equal to the union of
the two open half-planes `{b < Im w}` and `{Im w < a}`, hence satisfies
`HasAtMostTwoComplComponents (closure Ω)`. -/
theorem IsHorizontalStrip.hasAtMostTwoComplComponents_closure {Ω : Set ℂ}
    (hΩ : IsHorizontalStrip Ω) :
    HasAtMostTwoComplComponents (closure Ω) := by
  rcases hΩ with ⟨a, b, hab, rfl⟩
  rw [closure_horizontalStrip_eq hab]
  refine Or.inr ⟨{w : ℂ | b < w.im}, {w : ℂ | w.im < a},
    (convex_preimage_im (convex_Ioi b)).isConnected ⟨((b + 1 : ℝ) : ℂ) * I, by simp⟩,
    (convex_preimage_im (convex_Iio a)).isConnected ⟨((a - 1 : ℝ) : ℂ) * I, by simp⟩, ?_⟩
  ext w; simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_union, not_and_or, not_le]; tauto

/-- The set of complex frequencies `lam ∈ ℂ` for which `w ↦ Complex.exp (lam * w)` is bounded on
`Ω`, characterized by `BddAbove ((fun w : ℂ ↦ (lam * w).re) '' Ω)`. -/
@[expose] def koenigsBoundedExpSet (Ω : Set ℂ) : Set ℂ :=
  {lam : ℂ | BddAbove ((fun w : ℂ ↦ (lam * w).re) '' Ω)}

/-- Definitional formula for `Complex.koenigsBoundedExpSet`. -/
theorem koenigsBoundedExpSet_def (Ω : Set ℂ) :
    koenigsBoundedExpSet Ω = {lam : ℂ | BddAbove ((fun w : ℂ ↦ (lam * w).re) '' Ω)} := rfl

/-- Membership characterization for `Complex.koenigsBoundedExpSet`. -/
@[simp, grind =]
theorem mem_koenigsBoundedExpSet_iff {Ω : Set ℂ} {lam : ℂ} :
    lam ∈ koenigsBoundedExpSet Ω ↔ BddAbove ((fun w : ℂ ↦ (lam * w).re) '' Ω) := Iff.rfl

/-- `0` belongs to `koenigsBoundedExpSet Ω` for every `Ω ⊆ ℂ`. -/
theorem zero_mem_koenigsBoundedExpSet (Ω : Set ℂ) :
    (0 : ℂ) ∈ koenigsBoundedExpSet Ω := ⟨0, by rintro _ ⟨w, _, rfl⟩; simp⟩

/-- Every purely imaginary frequency `(t : ℂ) * I` belongs to `koenigsBoundedExpSet Ω` whenever
`koenigsImRange Ω` is bounded below and bounded above. -/
theorem imag_mem_koenigsBoundedExpSet_of_bdd_im {Ω : Set ℂ}
    (hbdd : BddBelow (koenigsImRange Ω) ∧ BddAbove (koenigsImRange Ω)) (t : ℝ) :
    (t : ℂ) * I ∈ koenigsBoundedExpSet Ω := by
  rcases hbdd with ⟨⟨m, hm⟩, ⟨M, hM⟩⟩
  refine ⟨|t| * max |m| |M|, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have habs : |w.im| ≤ max |m| |M| := abs_le.mpr
    ⟨by linarith [hm ⟨w, hw, rfl⟩, le_abs_self (-m), abs_neg m, le_max_left |m| |M|],
      by linarith [hM ⟨w, hw, rfl⟩, le_abs_self M, le_max_right |m| |M|]⟩
  dsimp only; rw [show (((t : ℂ) * I) * w).re = -t * w.im by simp]
  exact (le_abs_self _).trans ((by rw [abs_mul, abs_neg] : |-t * w.im| = |t| * |w.im|).trans_le
    (mul_le_mul_of_nonneg_left habs (abs_nonneg t)))

/-- Equivalence between `lam ∈ koenigsBoundedExpSet Ω` and uniform norm boundedness of
`w ↦ Complex.exp (lam * w)` on `Ω`. -/
theorem mem_koenigsBoundedExpSet_iff_exists_norm_exp_le {Ω : Set ℂ} {lam : ℂ} :
    lam ∈ koenigsBoundedExpSet Ω ↔ ∃ M : ℝ, ∀ w ∈ Ω, ‖Complex.exp (lam * w)‖ ≤ M := by
  refine ⟨fun ⟨B, hB⟩ ↦
    ⟨Real.exp B, fun w hw ↦ Complex.norm_exp _ ▸ Real.exp_le_exp.mpr (hB ⟨w, hw, rfl⟩)⟩, ?_⟩
  rintro ⟨M, hM⟩
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  · have hM_pos : 0 < M := (Real.exp_pos _).trans_le (Complex.norm_exp (lam * w₀) ▸ hM w₀ hw₀)
    exact ⟨Real.log M, by rintro _ ⟨w, hw, rfl⟩; exact
      (Real.le_log_iff_exp_le hM_pos).mpr (Complex.norm_exp (lam * w) ▸ hM w hw)⟩

namespace DiskHardySpace

/-- Every bounded holomorphic function on `Metric.ball (0 : ℂ) 1` satisfies
`SatisfiesHardyBound p` for `1 ≤ p < ∞`. -/
theorem satisfiesHardyBound_of_bdd (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    SatisfiesHardyBound p g := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  rcases hbd with ⟨M, hM⟩
  refine ⟨max M 0 ^ p, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  have hmaps : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar,
      mul_one]; exact hr.2
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ p) :=
    ((hg.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      hmaps).norm).rpow_const fun _ ↦ Or.inr hp0.le
  exact (integral_mono (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _) fun θ ↦
      Real.rpow_le_rpow (norm_nonneg _) ((hM _ (hmaps θ)).trans (le_max_left M 0)) hp0.le
    ).trans_eq (by simp [MeasureTheory.probReal_univ])

/-- Canonical element of `DiskHardySpace p` (`1 ≤ p < ∞`) associated to a bounded holomorphic
function `g` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] noncomputable def ofBoundedHolomorphic (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) : DiskHardySpace p :=
  mkOfDifferentiableOn g hg (satisfiesHardyBound_of_bdd p hg hbd)

/-- Definitional formula for `Complex.DiskHardySpace.ofBoundedHolomorphic`. -/
theorem ofBoundedHolomorphic_def (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ofBoundedHolomorphic p hg hbd =
      mkOfDifferentiableOn g hg (satisfiesHardyBound_of_bdd p hg hbd) := rfl

/-- Evaluation of `ofBoundedHolomorphic` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem ofBoundedHolomorphic_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofBoundedHolomorphic p hg hbd z = g z := mkOfDifferentiableOn_apply_of_mem hg _ hz

/-- Evaluation of `ofBoundedHolomorphic` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem ofBoundedHolomorphic_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    ofBoundedHolomorphic p hg hbd z = 0 := mkOfDifferentiableOn_apply_of_notMem hg _ hz

/-- Congruence of `ofBoundedHolomorphic` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem ofBoundedHolomorphic_congr (p : ℝ) [Fact (1 ≤ p)] {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1))
    (hbd₁ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ M)
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1))
    (hbd₂ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ ≤ M) (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) :
    ofBoundedHolomorphic p hg₁ hbd₁ = ofBoundedHolomorphic p hg₂ hbd₂ :=
  ext fun z hz ↦ by
    rw [ofBoundedHolomorphic_apply_of_mem _ _ _ hz,
      ofBoundedHolomorphic_apply_of_mem _ _ _ hz, heq hz]

/-- Norm bound `‖ofBoundedHolomorphic p hg hbd‖ ≤ max M 0` whenever `‖g z‖ ≤ M` on `ball 0 1`. -/
theorem norm_ofBoundedHolomorphic_le (p : ℝ) [Fact (1 ≤ p)] {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {M : ℝ} (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ‖ofBoundedHolomorphic p hg hbd‖ ≤ max M 0 :=
  norm_le_of_forall_apply_le _ (le_max_right M 0) fun z hz ↦ by
    rw [ofBoundedHolomorphic_apply_of_mem _ _ _ hz]; exact (hM z hz).trans (le_max_left M 0)

end DiskHardySpace

/-- Weak-star completeness of bounded exponential frequencies on a planar domain `Ω ⊆ ℂ`: for every
conformal bijection `h : ball 0 1 → Ω` and every integrable boundary weight
`ψ ∈ L^1(𝕋, unitCircleMeasure)`, if `ψ` annihilates the boundary trace of `z ↦ exp (lam * h z)`
for every `lam ∈ koenigsBoundedExpSet Ω`, then `ψ` annihilates the boundary trace of every bounded
holomorphic function on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def HasWeakStarCompleteFrequencies (Ω : Set ℂ) : Prop :=
  ∀ (h : ℂ → ℂ) (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)), BijOn h (ball (0 : ℂ) 1) Ω →
    ∀ (ψ : AddCircle (1 : ℝ) → ℂ), Integrable ψ unitCircleMeasure →
    (∀ lam ∈ koenigsBoundedExpSet Ω,
      ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam * h z)‖ ≤ M),
        ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
          (Complex.differentiable_exp.comp_differentiableOn
            ((differentiableOn_const lam).mul hh_diff)) hbd) : AddCircle (1 : ℝ) → ℂ) θ
          ∂unitCircleMeasure = 0) →
    ∀ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
      (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M),
      ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0

/-- Definitional formula for `Complex.HasWeakStarCompleteFrequencies`. -/
theorem hasWeakStarCompleteFrequencies_def (Ω : Set ℂ) :
    HasWeakStarCompleteFrequencies Ω ↔
      ∀ (h : ℂ → ℂ) (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)),
        BijOn h (ball (0 : ℂ) 1) Ω →
        ∀ (ψ : AddCircle (1 : ℝ) → ℂ), Integrable ψ unitCircleMeasure →
        (∀ lam ∈ koenigsBoundedExpSet Ω,
          ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam * h z)‖ ≤ M),
            ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
              (Complex.differentiable_exp.comp_differentiableOn
                ((differentiableOn_const lam).mul hh_diff)) hbd) : AddCircle (1 : ℝ) → ℂ) θ
              ∂unitCircleMeasure = 0) →
        ∀ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
          (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M),
          ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
            AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := Iff.rfl

/-- Characterization of `Complex.HasWeakStarCompleteFrequencies`. -/
@[simp, grind =]
theorem hasWeakStarCompleteFrequencies_iff {Ω : Set ℂ} :
    HasWeakStarCompleteFrequencies Ω ↔
      ∀ (h : ℂ → ℂ) (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)),
        BijOn h (ball (0 : ℂ) 1) Ω →
        ∀ (ψ : AddCircle (1 : ℝ) → ℂ), Integrable ψ unitCircleMeasure →
        (∀ lam ∈ koenigsBoundedExpSet Ω,
          ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam * h z)‖ ≤ M),
            ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
              (Complex.differentiable_exp.comp_differentiableOn
                ((differentiableOn_const lam).mul hh_diff)) hbd) : AddCircle (1 : ℝ) → ℂ) θ
              ∂unitCircleMeasure = 0) →
        ∀ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
          (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M),
          ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
            AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := Iff.rfl

end DefinitionsAndBasicAPI

/-! ### Section 2: Boundary Convergence and Hardy Pullback Density Bridge (`1 ≤ p < ∞`) -/

section HardyPullbackBridge

private instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private instance instFactOneLeOne : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

private lemma radialSeq_mem_Ico (n : ℕ) : (1 - ((n : ℝ) + 2)⁻¹) ∈ Ico (0 : ℝ) 1 :=
  ⟨by linarith [inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (n : ℝ) + 2 by linarith)],
    by linarith [inv_pos.mpr (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]⟩

private lemma tendsto_radialSeq_nhdsLT_one :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (radialSeq_mem_Ico n).2⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private lemma mul_circleChar_mem_ball' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleChar,
    mul_one]; exact hr1

/-- Radial slices along `r_n = 1 - (n + 2)⁻¹` of a bounded holomorphic function converge in
measure to its `DiskHardySpace p` boundary trace (`1 ≤ p < ∞`). -/
theorem tendstoInMeasure_radialSlice_ofBoundedHolomorphic (p : ℝ) [Fact (1 ≤ p)]
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    TendstoInMeasure unitCircleMeasure
      (fun n : ℕ ↦ fun θ : AddCircle (1 : ℝ) ↦
        g (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)) atTop
      (DiskHardySpace.boundaryLp p (DiskHardySpace.ofBoundedHolomorphic p hg hbd) :
        AddCircle (1 : ℝ) → ℂ) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  set f := DiskHardySpace.ofBoundedHolomorphic p hg hbd
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp
    ((DiskHardySpace.tendsto_radialSliceLp_boundaryLp p f).comp tendsto_radialSeq_nhdsLT_one)
  have hto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ‖(if hr : (1 - ((n : ℝ) + 2)⁻¹) ∈ Ico (0 : ℝ) 1 then
          DiskHardySpace.radialSliceLp p _ hr.1 hr.2 f else 0) -
        DiskHardySpace.boundaryLp p f‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hn
  rw [ENNReal.ofReal_zero] at hto
  have hlim_norm : Tendsto (fun n : ℕ ↦
      eLpNorm ((DiskHardySpace.radialSliceLp p _ (radialSeq_mem_Ico n).1
        (radialSeq_mem_Ico n).2 f : AddCircle (1 : ℝ) → ℂ) -
        (DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ)) q unitCircleMeasure)
      atTop (𝓝 0) := hto.congr fun n ↦ by
    rw [dite_eq_left (radialSeq_mem_Ico n), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  refine (MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hlim_norm).congr
    (fun n ↦ ?_) Filter.EventuallyEq.rfl
  filter_upwards [DiskHardySpace.radialSliceLp_ae_eq _ (radialSeq_mem_Ico n).1
    (radialSeq_mem_Ico n).2 f] with θ hθ
  rw [hθ, DiskHardySpace.ofBoundedHolomorphic_apply_of_mem p hg hbd
    (mul_circleChar_mem_ball' (radialSeq_mem_Ico n).1 (radialSeq_mem_Ico n).2 θ)]

/-- Independence of `p` (`1 ≤ p < ∞`) for the boundary trace of a bounded holomorphic function:
`boundaryLp p (ofBoundedHolomorphic p hg hbd)` agrees almost everywhere with
`boundaryLp 2 (ofBoundedHolomorphic 2 hg hbd)`. -/
theorem boundaryLp_ofBoundedHolomorphic_ae_eq (p : ℝ) [Fact (1 ≤ p)]
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    (DiskHardySpace.boundaryLp p (DiskHardySpace.ofBoundedHolomorphic p hg hbd) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
    (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
      AddCircle (1 : ℝ) → ℂ) :=
  MeasureTheory.tendstoInMeasure_ae_unique
    (tendstoInMeasure_radialSlice_ofBoundedHolomorphic p hg hbd)
    (tendstoInMeasure_radialSlice_ofBoundedHolomorphic 2 hg hbd)

/-- Almost-everywhere `L^∞` bound on the boundary trace of a bounded holomorphic function. -/
theorem ae_norm_boundaryLp_ofBoundedHolomorphic_le
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {M : ℝ} (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ∀ᵐ θ ∂unitCircleMeasure,
      ‖(DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ≤ max M 0 := by
  obtain ⟨ns, _, hae⟩ :=
    (tendstoInMeasure_radialSlice_ofBoundedHolomorphic 2 hg hbd).exists_seq_tendsto_ae
  filter_upwards [hae] with θ hθ
  exact le_of_tendsto hθ.norm (Eventually.of_forall fun k ↦
    (hM _ (mul_circleChar_mem_ball' (radialSeq_mem_Ico (ns k)).1
      (radialSeq_mem_Ico (ns k)).2 θ)).trans (le_max_left M 0))

private lemma integrable_mul_of_ae_norm_le {a u : AddCircle (1 : ℝ) → ℂ} {B : ℝ}
    (ha : Integrable a unitCircleMeasure) (hu_m : AEStronglyMeasurable u unitCircleMeasure)
    (hu_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) :
    Integrable (fun θ ↦ a θ * u θ) unitCircleMeasure :=
  Integrable.mono' (ha.norm.const_mul (max B 0)) (ha.aestronglyMeasurable.mul hu_m)
    (hu_bd.mono fun θ hθ ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hθ.trans (le_max_left B 0)) (norm_nonneg _))

private lemma norm_integral_sub_mul_le {a b u : AddCircle (1 : ℝ) → ℂ} {B : ℝ}
    (ha : Integrable a unitCircleMeasure) (hb : Integrable b unitCircleMeasure)
    (hu_m : AEStronglyMeasurable u unitCircleMeasure)
    (hu_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖u θ‖ ≤ B) :
    ‖∫ θ, a θ * u θ ∂unitCircleMeasure - ∫ θ, b θ * u θ ∂unitCircleMeasure‖ ≤
      (∫ θ, ‖a θ - b θ‖ ∂unitCircleMeasure) * B := by
  have hint_a := integrable_mul_of_ae_norm_le ha hu_m hu_bd
  have hint_b := integrable_mul_of_ae_norm_le hb hu_m hu_bd
  rw [← integral_sub hint_a hint_b, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hint_a.sub hint_b).norm ((ha.sub hb).norm.mul_const B) ?_)
  filter_upwards [hu_bd] with θ hθ
  change ‖a θ * u θ - b θ * u θ‖ ≤ ‖a θ - b θ‖ * B
  rw [← sub_mul, norm_mul]; exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)

/-- Radial convergence of the `L^1(𝕋)` boundary pairing for bounded holomorphic functions. -/
theorem tendsto_integral_mul_radial_ofBoundedHolomorphic
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Integrable ψ unitCircleMeasure)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    Tendsto (fun r : ℝ ↦ ∫ θ, ψ θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, ψ θ *
        (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg hbd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure)) := by
  rcases hbd with ⟨M, hM⟩
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hM_le_B : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ B := fun z hz ↦ by
    dsimp [B]; linarith [hM z hz, le_max_left M 0]
  set f := DiskHardySpace.ofBoundedHolomorphic 2 hg ⟨M, hM⟩
  set bv := DiskHardySpace.boundaryLp 2 f
  have hbv_le_B : ∀ᵐ θ ∂unitCircleMeasure, ‖(bv : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ B :=
    (ae_norm_boundaryLp_ofBoundedHolomorphic_le hg ⟨M, hM⟩ hM).mono fun _ hθ ↦ by
      dsimp [B]; linarith
  set ψm : AddCircle (1 : ℝ) → ℂ := hψ.1.mk ψ
  have hψm_ae : ψ =ᵐ[unitCircleMeasure] ψm := hψ.1.ae_eq_mk
  have hψm_sm : StronglyMeasurable ψm := hψ.1.stronglyMeasurable_mk
  have hψm_int : Integrable ψm unitCircleMeasure := hψ.congr hψm_ae
  let ψTrunc : ℕ → AddCircle (1 : ℝ) → ℂ := fun K θ ↦ if ‖ψm θ‖ ≤ (K : ℝ) then ψm θ else 0
  have hψTrunc_sm : ∀ K : ℕ, StronglyMeasurable (ψTrunc K) := fun K ↦
    hψm_sm.ite (measurableSet_le hψm_sm.norm.measurable measurable_const) stronglyMeasurable_const
  have hψTrunc_int : ∀ K : ℕ, Integrable (ψTrunc K) unitCircleMeasure := fun K ↦
    Integrable.mono' hψm_int.norm (hψTrunc_sm K).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by dsimp [ψTrunc]; split_ifs <;> simp [norm_nonneg])
  have hψ_diff_tendsto : Tendsto
      (fun K : ℕ ↦ ∫ θ, ‖ψm θ - ψTrunc K θ‖ ∂unitCircleMeasure) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : AddCircle (1 : ℝ), (0 : ℝ) ∂unitCircleMeasure by simp]
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ ‖ψm θ‖)
      (fun K ↦ (hψm_sm.sub (hψTrunc_sm K)).norm.aestronglyMeasurable) hψm_int.norm
      (fun K ↦ Eventually.of_forall fun θ ↦ by dsimp [ψTrunc]; split_ifs <;> simp [norm_nonneg])
      (Eventually.of_forall fun θ ↦ ?_)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ‖ψm θ‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop K₀] with K hK
    simp [ψTrunc, hK₀.le.trans (Nat.cast_le.mpr hK)]
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hψ_diff_tendsto) (ε / (3 * B)) (by positivity)
  have hK_sp := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun θ ↦ norm_nonneg (ψm θ - ψTrunc K θ))] at hK_sp
  have hmid_tendsto : Tendsto (fun r : ℝ ↦
      ‖∫ θ, ψTrunc K θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure -
        ∫ θ, ψTrunc K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hlp := tendsto_iff_norm_sub_tendsto_zero.mp
      (DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 f)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hlp.const_mul (K : ℝ))
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    set sr := DiskHardySpace.radialSliceLp 2 r hr.1 hr.2 f
    have hg_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
      hg.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (mul_circleChar_mem_ball' hr.1 hr.2)
    rw [← integral_sub
      (integrable_mul_of_ae_norm_le (hψTrunc_int K) hg_cont.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ hM_le_B _ (mul_circleChar_mem_ball' hr.1 hr.2 θ)))
      (integrable_mul_of_ae_norm_le (hψTrunc_int K) (Lp.aestronglyMeasurable bv) hbv_le_B)]
    have hae_diff : (fun θ ↦ ψTrunc K θ * g ((r : ℂ) * circleChar θ) -
          ψTrunc K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ) =ᵐ[unitCircleMeasure]
        fun θ ↦ ψTrunc K θ * ((sr - bv : Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) :
          AddCircle (1 : ℝ) → ℂ) θ := by
      filter_upwards [DiskHardySpace.radialSliceLp_ae_eq r hr.1 hr.2 f,
        Lp.coeFn_sub sr bv] with θ h1 h2
      rw [← mul_sub, h2, Pi.sub_apply, h1, DiskHardySpace.ofBoundedHolomorphic_apply_of_mem 2 hg
        ⟨M, hM⟩ (mul_circleChar_mem_ball' hr.1 hr.2 θ)]
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by norm_num
    calc ‖∫ θ, (ψTrunc K θ * g ((r : ℂ) * circleChar θ) -
            ψTrunc K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ) ∂unitCircleMeasure‖
        = ‖∫ θ, ψTrunc K θ * ((sr - bv : Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure‖ := by rw [integral_congr_ae hae_diff]
      _ ≤ ∫ θ, (K : ℝ) * ‖((sr - bv : Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) θ‖ ∂unitCircleMeasure :=
          (norm_integral_le_integral_norm _).trans (integral_mono
            (Integrable.mono' (((Lp.memLp (sr - bv)).integrable hq1).norm.const_mul (K : ℝ))
              (((hψTrunc_sm K).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).norm)
              (Eventually.of_forall fun θ ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                exact mul_le_mul_of_nonneg_right
                  (by dsimp [ψTrunc]; split_ifs with h <;> [exact h; simp]) (norm_nonneg _)))
            (((Lp.memLp (sr - bv)).integrable hq1).norm.const_mul (K : ℝ)) fun θ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right
                (by dsimp [ψTrunc]; split_ifs with h <;> [exact h; simp]) (norm_nonneg _))
      _ = (K : ℝ) * (eLpNorm (sr - bv : Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) 1
            unitCircleMeasure).toReal := by
          rw [integral_const_mul, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ (K : ℝ) * ‖(if hr' : r ∈ Ico (0 : ℝ) 1 then
            DiskHardySpace.radialSliceLp 2 r hr'.1 hr'.2 f else 0) - bv‖ := by
          rw [dite_eq_left hr]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one,
    (Metric.tendsto_nhds.mp hmid_tendsto) (ε / 3) (by positivity)] with r hr hmid
  have h1_eq : ∫ θ, ψ θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure =
      ∫ θ, ψm θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure :=
    integral_congr_ae (hψm_ae.mono fun θ hθ ↦ by change ψ θ * _ = ψm θ * _; rw [hθ])
  have h2_eq : ∫ θ, ψ θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure =
      ∫ θ, ψm θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure :=
    integral_congr_ae (hψm_ae.mono fun θ hθ ↦ by change ψ θ * _ = ψm θ * _; rw [hθ])
  rw [dist_eq_norm, h1_eq, h2_eq]
  set I₁ := ∫ θ, ψm θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure
  set I₂ := ∫ θ, ψTrunc K θ * g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure
  set J₂ := ∫ θ, ψTrunc K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure
  set J₁ := ∫ θ, ψm θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure
  have hg_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
    hg.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball' hr.1 hr.2)
  have hprod_lt : (∫ θ, ‖ψm θ - ψTrunc K θ‖ ∂unitCircleMeasure) * B < ε / 3 :=
    (mul_lt_mul_of_pos_right hK_sp hB_pos).trans_eq (by field_simp [hB_pos.ne'])
  have hb1 : ‖I₁ - I₂‖ < ε / 3 := (norm_integral_sub_mul_le hψm_int (hψTrunc_int K)
    hg_cont.aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ hM_le_B _ (mul_circleChar_mem_ball' hr.1 hr.2 θ))).trans_lt
    hprod_lt
  have hb3 : ‖J₂ - J₁‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact (norm_integral_sub_mul_le hψm_int (hψTrunc_int K) (Lp.aestronglyMeasurable bv)
      hbv_le_B).trans_lt hprod_lt
  have hb2 : ‖I₂ - J₂‖ < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), I₂, J₂] using hmid
  calc ‖I₁ - J₁‖
      = ‖(I₁ - I₂) + (I₂ - J₂) + (J₂ - J₁)‖ := congrArg norm (by ring)
    _ ≤ ‖I₁ - I₂‖ + ‖I₂ - J₂‖ + ‖J₂ - J₁‖ := by
        linarith [norm_add_le ((I₁ - I₂) + (I₂ - J₂)) (J₂ - J₁), norm_add_le (I₁ - I₂) (I₂ - J₂)]
    _ < ε := by linarith

/-- Fubini/dominated-convergence transfer of weak-star annihilation across a parameter integral
`g z = ∫ t in S, G t z` of uniformly dominated bounded holomorphic functions. -/
theorem boundaryPairing_eq_zero_of_setIntegral_eq
    {ψ : AddCircle (1 : ℝ) → ℂ} (hψ : Integrable ψ unitCircleMeasure)
    {S : Set ℝ} (hS : MeasurableSet S)
    {G : ℝ → ℂ → ℂ} {B : ℝ → ℝ} (hB_int : IntegrableOn B S volume)
    (hG_cont : ContinuousOn (fun p : ℝ × ℂ ↦ G p.1 p.2) (S ×ˢ ball (0 : ℂ) 1))
    (hG_diff : ∀ t ∈ S, DifferentiableOn ℂ (G t) (ball (0 : ℂ) 1))
    (hG_bd : ∀ t ∈ S, ∀ z ∈ ball (0 : ℂ) 1, ‖G t z‖ ≤ B t)
    (hG_ann : ∀ t (ht : t ∈ S), ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖G t z‖ ≤ M),
      ∫ θ, ψ θ *
        (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 (hG_diff t ht) hbd) :
          AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    (hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = ∫ t in S, G t z) :
    ∫ θ, ψ θ *
      (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2 hg_diff hg_bd) :
        AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := by
  set μS : Measure ℝ := volume.restrict S
  have hprod_int : ∀ r ∈ Ico (0 : ℝ) 1, Integrable (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ψ p.2 * G p.1 ((r : ℂ) * circleChar p.2)) (μS.prod unitCircleMeasure) := fun r hr ↦ by
    have hc_on : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ G p.1 ((r : ℂ) * circleChar p.2))
        (S ×ˢ univ) :=
      hG_cont.comp
        (continuousOn_id.prodMap (continuous_const.mul continuous_circleChar).continuousOn)
        fun p hp ↦ ⟨hp.1, mul_circleChar_mem_ball' hr.1 hr.2 p.2⟩
    have hprod_eq : μS.prod unitCircleMeasure =
        (volume.prod unitCircleMeasure).restrict (S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hae_S : ∀ᵐ p : ℝ × AddCircle (1 : ℝ) ∂(μS.prod unitCircleMeasure), p.1 ∈ S := by
      rw [hprod_eq]
      exact (ae_restrict_mem (hS.prod MeasurableSet.univ)).mono fun _ hp ↦ hp.1
    exact Integrable.mono' (hB_int.mul_prod hψ.norm)
      (hψ.aestronglyMeasurable.comp_snd.mul
        (hprod_eq ▸ hc_on.aestronglyMeasurable (hS.prod MeasurableSet.univ)))
      (hae_S.mono fun p hp ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hG_bd p.1 hp _ (mul_circleChar_mem_ball' hr.1 hr.2 p.2)) (norm_nonneg _))
  have hrhs_zero : Tendsto
      (fun r : ℝ ↦ ∫ t in S, (∫ θ, ψ θ * G t ((r : ℂ) * circleChar θ) ∂unitCircleMeasure))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ in S, (0 : ℂ) by simp]
    set Cψ : ℝ := ∫ θ, ‖ψ θ‖ ∂unitCircleMeasure
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ Cψ * B t)
      (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
          exact (hprod_int r hr).integral_prod_left.aestronglyMeasurable)
      ?_ (hB_int.const_mul Cψ) ?_
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      filter_upwards [ae_restrict_mem hS] with t ht
      have hg_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ G t ((r : ℂ) * circleChar θ)) :=
        (hG_diff t ht).continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
          (mul_circleChar_mem_ball' hr.1 hr.2)
      calc ‖∫ θ, ψ θ * G t ((r : ℂ) * circleChar θ) ∂unitCircleMeasure‖
          ≤ ∫ θ, ‖ψ θ‖ * B t ∂unitCircleMeasure :=
            (norm_integral_le_integral_norm _).trans (integral_mono
              ((integrable_mul_of_ae_norm_le hψ hg_cont.aestronglyMeasurable
                (Eventually.of_forall fun θ ↦ hG_bd t ht _
                  (mul_circleChar_mem_ball' hr.1 hr.2 θ))).norm)
              (hψ.norm.mul_const (B t)) fun θ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (hG_bd t ht _ (mul_circleChar_mem_ball' hr.1 hr.2 θ)) (norm_nonneg _))
        _ = Cψ * B t := by rw [integral_mul_const, mul_comm]
    · filter_upwards [ae_restrict_mem hS] with t ht
      have hlim := tendsto_integral_mul_radial_ofBoundedHolomorphic hψ (hG_diff t ht)
        ⟨B t, hG_bd t ht⟩
      rwa [hG_ann t ht ⟨B t, hG_bd t ht⟩] at hlim
  refine tendsto_nhds_unique (tendsto_integral_mul_radial_ofBoundedHolomorphic hψ hg_diff hg_bd)
    (hrhs_zero.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hg_r : ∀ θ : AddCircle (1 : ℝ), ψ θ * g ((r : ℂ) * circleChar θ) =
      ∫ t in S, ψ θ * G t ((r : ℂ) * circleChar θ) := fun θ ↦ by
    rw [hg_eq _ (mul_circleChar_mem_ball' hr.1 hr.2 θ), ← integral_const_mul]
  simp_rw [hg_r]
  exact MeasureTheory.integral_integral_swap (hprod_int r hr)

private lemma radialMean_one_le_norm_two (f : DiskHardySpace 2) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : DiskHardySpace.radialMean 1 f r ≤ ‖f‖ := by
  rcases mem_Ico.mp hr with ⟨hr0, hr1⟩
  by_cases hf0 : ‖f‖ = 0
  · rw [norm_eq_zero.mp hf0, norm_zero, DiskHardySpace.radialMean_def]; simp
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖) :=
      (f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (mul_circleChar_mem_ball' hr0 hr1)).norm
    have hint1 : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖) unitCircleMeasure :=
      hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint2 : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ 2) unitCircleMeasure :=
      (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hrm2 : ∫ θ, ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure ≤ ‖f‖ ^ 2 := by
      have h := DiskHardySpace.norm_radDil_rpow (p := 2) r hr0 hr1 f
      have hle := pow_le_pow_left₀ (norm_nonneg _) (DiskHardySpace.norm_radDil_le r hr0 hr1 f) 2
      have h2 : DiskHardySpace.radialMean 2 f r ≤ ‖f‖ ^ 2 := by
        simpa only [Real.rpow_two] using h.symm.trans_le (by simpa only [Real.rpow_two] using hle)
      simpa only [DiskHardySpace.radialMean_def, Real.rpow_two] using h2
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖f ((r : ℂ) * circleChar θ)‖ ≤
          (2 * ‖f‖)⁻¹ * ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 + ‖f‖ / 2 := fun θ ↦ by
      set x : ℝ := ‖f ((r : ℂ) * circleChar θ)‖
      have hsq : 0 ≤ (2 * ‖f‖)⁻¹ * (x - ‖f‖) ^ 2 := by positivity
      have hid : (2 * ‖f‖)⁻¹ * x ^ 2 + ‖f‖ / 2 - x = (2 * ‖f‖)⁻¹ * (x - ‖f‖) ^ 2 := by
        field_simp [hf_pos.ne']; ring
      linarith
    have hstep1 : ∫ θ, ‖f ((r : ℂ) * circleChar θ)‖ ∂unitCircleMeasure ≤
        ∫ θ, ((2 * ‖f‖)⁻¹ * ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 + ‖f‖ / 2) ∂unitCircleMeasure :=
      integral_mono hint1 ((hint2.const_mul (2 * ‖f‖)⁻¹).add (integrable_const (‖f‖ / 2))) hpt
    have hstep2 : ∫ θ, ((2 * ‖f‖)⁻¹ * ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 + ‖f‖ / 2)
          ∂unitCircleMeasure =
        (2 * ‖f‖)⁻¹ * (∫ θ, ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure) + ‖f‖ / 2 := by
      rw [integral_add (hint2.const_mul _) (integrable_const _), integral_const_mul]
      simp [MeasureTheory.probReal_univ]
    have hstep3 : (2 * ‖f‖)⁻¹ * (∫ θ, ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure) +
        ‖f‖ / 2 ≤ ‖f‖ := by
      calc (2 * ‖f‖)⁻¹ * (∫ θ, ‖f ((r : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure) + ‖f‖ / 2
          ≤ (2 * ‖f‖)⁻¹ * ‖f‖ ^ 2 + ‖f‖ / 2 := by gcongr
        _ = ‖f‖ := by field_simp [hf_pos.ne']; ring
    rw [DiskHardySpace.radialMean_def]
    simpa only [Real.rpow_one] using hstep1.trans (hstep2.trans_le hstep3)

private lemma satisfiesHardyBound_one_of_two (f : DiskHardySpace 2) :
    DiskHardySpace.SatisfiesHardyBound 1 f :=
  (DiskHardySpace.satisfiesHardyBound_iff 1 f).mpr ⟨‖f‖, fun _ hr ↦ radialMean_one_le_norm_two f hr⟩

private noncomputable def hardyTwoToOneCLM : DiskHardySpace 2 →L[ℂ] DiskHardySpace 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
        (satisfiesHardyBound_one_of_two f)
      map_add' := fun f g ↦ DiskHardySpace.ext fun z hz ↦ by
        rw [DiskHardySpace.add_apply, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.add_apply]
      map_smul' := fun c f ↦ DiskHardySpace.ext fun z hz ↦ by
        rw [RingHom.id_apply, DiskHardySpace.smul_apply,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.smul_apply] }
    1 (fun f ↦ by
      rw [one_mul]
      refine DiskHardySpace.norm_le_of_forall_radialMean_le _ (norm_nonneg f) fun r hr ↦ ?_
      rw [Real.rpow_one]
      change DiskHardySpace.radialMean 1
        (DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
          (satisfiesHardyBound_one_of_two f)) r ≤ ‖f‖
      have heq : DiskHardySpace.radialMean 1
          (DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn
            (satisfiesHardyBound_one_of_two f)) r = DiskHardySpace.radialMean 1 f r := by
        simp only [DiskHardySpace.radialMean_def]; congr 1; funext θ
        rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
          (mul_circleChar_mem_ball' hr.1 hr.2 θ)]
      exact heq.trans_le (radialMean_one_le_norm_two f hr))

private lemma hardyTwoToOneCLM_apply_of_mem (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : hardyTwoToOneCLM f z = f z :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem f.differentiableOn
    (satisfiesHardyBound_one_of_two f) hz

private lemma dense_span_exp_diskHardySpace_of_one_lt {Ω : Set ℂ}
    (hfreq : HasWeakStarCompleteFrequencies Ω) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_bij : BijOn h (ball (0 : ℂ) 1) Ω) :
    Dense (Submodule.span ℂ
      {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
        ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)} :
      Set (DiskHardySpace p)) := by
  set S : Submodule ℂ (DiskHardySpace p) := Submodule.span ℂ
    {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
      ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)}
  intro f₀; change f₀ ∈ (S.topologicalClosure : Set (DiskHardySpace p))
  by_contra hf₀_not
  let _ : IsClosed (S.topologicalClosure : Set (DiskHardySpace p)) := S.isClosed_topologicalClosure
  set qv : DiskHardySpace p ⧸ S.topologicalClosure := Submodule.Quotient.mk f₀
  have hqv_ne : ‖qv‖ ≠ 0 := by rwa [ne_eq, norm_eq_zero, Submodule.Quotient.mk_eq_zero]
  obtain ⟨L, _, hL_apply⟩ := exists_dual_vector ℂ qv hqv_ne
  let mkQCLM : DiskHardySpace p →L[ℂ] (DiskHardySpace p ⧸ S.topologicalClosure) :=
    LinearMap.mkContinuous S.topologicalClosure.mkQ 1 fun x ↦ by
      rw [one_mul]; exact Submodule.Quotient.norm_mk_le _ x
  let Λ : StrongDual ℂ (DiskHardySpace p) := L.comp mkQCLM
  have hΛ_f₀ : Λ f₀ ≠ 0 := by
    change L qv ≠ 0; rw [hL_apply]; exact Complex.ofReal_ne_zero.mpr hqv_ne
  have hΛ_S : ∀ f ∈ S, Λ f = 0 := fun f hf ↦ by
    change L (Submodule.Quotient.mk f) = 0
    rw [(Submodule.Quotient.mk_eq_zero S.topologicalClosure).mpr
      (Submodule.le_topologicalClosure S hf), map_zero]
  set q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let _ : Fact (1 ≤ q) := ⟨hpq.symm.lt.le⟩
  set gDual : DiskHardySpace q := (DiskHardySpace.cauchyDualEquiv p q hpq).symm Λ
  have hΛ_eq : DiskHardySpace.cauchyPairing p q hpq gDual = Λ := by
    rw [← DiskHardySpace.cauchyDualEquiv_apply]
    exact (DiskHardySpace.cauchyDualEquiv p q hpq).apply_symm_apply Λ
  let ψ : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    (DiskHardySpace.boundaryLp q gDual : AddCircle (1 : ℝ) → ℂ) (-θ)
  have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hmp_neg : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ -θ)
      unitCircleMeasure unitCircleMeasure := by
    rw [unitCircleMeasure_def]
    exact Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1))
  have hψ_int : Integrable ψ unitCircleMeasure :=
    hmp_neg.integrable_comp_of_integrable
      ((Lp.memLp (DiskHardySpace.boundaryLp q gDual)).integrable hq_enn)
  have h_ann : ∀ lam ∈ koenigsBoundedExpSet Ω,
      ∀ hbd : (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (lam * h z)‖ ≤ M),
        ∫ θ, ψ θ * (DiskHardySpace.boundaryLp 2 (DiskHardySpace.ofBoundedHolomorphic 2
          (Complex.differentiable_exp.comp_differentiableOn
            ((differentiableOn_const lam).mul hh_diff)) hbd) : AddCircle (1 : ℝ) → ℂ) θ
          ∂unitCircleMeasure = 0 := fun lam hlam hbd ↦ by
    have hd_exp := Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_const lam).mul hh_diff)
    set fp := DiskHardySpace.ofBoundedHolomorphic p hd_exp hbd
    have h0 : DiskHardySpace.cauchyPairing p q hpq gDual fp = 0 := by
      rw [hΛ_eq]
      exact hΛ_S fp (Submodule.subset_span ⟨lam, hlam, fun z hz ↦
        DiskHardySpace.ofBoundedHolomorphic_apply_of_mem p hd_exp hbd hz⟩)
    rw [DiskHardySpace.cauchyPairing_apply] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [boundaryLp_ofBoundedHolomorphic_ae_eq p hd_exp hbd] with θ hθ
    dsimp only [ψ, fp] at hθ ⊢; rw [← hθ, mul_comm]
  have h_all := hfreq h hh_diff hh_bij ψ hψ_int h_ann
  have hΛ_zero : Λ = 0 := by
    rw [← hΛ_eq]; refine DiskHardySpace.eq_of_eq_on_monomial' fun n ↦ ?_
    simp only [zero_apply]
    have hd_pow : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ n) (ball (0 : ℂ) 1) :=
      differentiableOn_id.pow n
    have hbd_pow : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ n‖ ≤ M :=
      ⟨1, fun z hz ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le⟩
    have hmon_eq : DiskHardySpace.monomial p n =
        DiskHardySpace.ofBoundedHolomorphic p hd_pow hbd_pow :=
      DiskHardySpace.ext fun z hz ↦ by simp [hz]
    rw [hmon_eq, DiskHardySpace.cauchyPairing_apply]
    refine (integral_congr_ae ?_).trans (h_all _ hd_pow hbd_pow)
    filter_upwards [boundaryLp_ofBoundedHolomorphic_ae_eq p hd_pow hbd_pow] with θ hθ
    dsimp only [ψ] at hθ ⊢; rw [hθ, mul_comm]
  exact hΛ_f₀ (by simp [hΛ_zero])

/-- **Hardy-space pullback density from weak-star complete frequencies**: if `Ω ⊆ ℂ` satisfies
`HasWeakStarCompleteFrequencies Ω`, then for every `1 ≤ p < ∞` and every conformal bijection
`h : ball 0 1 → Ω`, the complex linear span of
`{f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω, ∀ z ∈ ball 0 1, f z = exp (lam * h z)}`
is norm-dense in `DiskHardySpace p`. -/
theorem HasWeakStarCompleteFrequencies.dense_span_exp_diskHardySpace {Ω : Set ℂ}
    (hfreq : HasWeakStarCompleteFrequencies Ω) (p : ℝ) [Fact (1 ≤ p)]
    {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_bij : BijOn h (ball (0 : ℂ) 1) Ω) :
    Dense (Submodule.span ℂ
      {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
        ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)} :
      Set (DiskHardySpace p)) := by
  rcases lt_or_eq_of_le (Fact.out : 1 ≤ p) with hp_lt | rfl
  · exact dense_span_exp_diskHardySpace_of_one_lt hfreq hp_lt hh_diff hh_bij
  · have hd2 := dense_span_exp_diskHardySpace_of_one_lt hfreq (p := 2) one_lt_two hh_diff hh_bij
    set S₂ := Submodule.span ℂ {f : DiskHardySpace 2 | ∃ lam ∈ koenigsBoundedExpSet Ω,
      ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)}
    set S₁ := Submodule.span ℂ {f : DiskHardySpace 1 | ∃ lam ∈ koenigsBoundedExpSet Ω,
      ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)}
    have hmap_sub : ∀ f ∈ S₂, hardyTwoToOneCLM f ∈ S₁ := fun f hf ↦
      Submodule.span_induction (p := fun x _ ↦ hardyTwoToOneCLM x ∈ S₁)
        (by rintro g ⟨lam, hlam, hg⟩; exact Submodule.subset_span
              ⟨lam, hlam, fun z hz ↦ by rw [hardyTwoToOneCLM_apply_of_mem g hz, hg z hz]⟩)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact S₁.add_mem hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact S₁.smul_mem c hx) hf
    intro f; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨P₁, hP₁_mem, hP₁_dist⟩ := Metric.mem_closure_iff.mp
      (DiskHardySpace.dense_span_monomial 1 f) (ε / 2) (half_pos hε)
    obtain ⟨P₂, rfl⟩ : ∃ P₂ : DiskHardySpace 2, hardyTwoToOneCLM P₂ = P₁ :=
      Submodule.span_induction (p := fun x _ ↦ ∃ P₂ : DiskHardySpace 2, hardyTwoToOneCLM P₂ = x)
        (by rintro _ ⟨n, rfl⟩; exact ⟨DiskHardySpace.monomial 2 n, DiskHardySpace.ext fun z hz ↦ by
              rw [hardyTwoToOneCLM_apply_of_mem _ hz, DiskHardySpace.monomial_apply_of_mem n hz,
                DiskHardySpace.monomial_apply_of_mem n hz]⟩)
        ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
        (fun c _ _ ⟨a, ha⟩ ↦ ⟨c • a, by rw [map_smul, ha]⟩) hP₁_mem
    obtain ⟨Q₂, hQ₂_mem, hQ₂_dist⟩ := Metric.mem_closure_iff.mp (hd2 P₂) (ε / 2) (half_pos hε)
    refine ⟨hardyTwoToOneCLM Q₂, hmap_sub Q₂ hQ₂_mem,
      (dist_triangle f (hardyTwoToOneCLM P₂) (hardyTwoToOneCLM Q₂)).trans_lt ?_⟩
    have hcontr : dist (hardyTwoToOneCLM P₂) (hardyTwoToOneCLM Q₂) ≤ dist P₂ Q₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (hardyTwoToOneCLM.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
    linarith

end HardyPullbackBridge

/-! ### Section 3: Unconditional Base Case for the Logarithmic Cesàro Half-Strip -/

section CesaroHalfStripBaseCase

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [sub_re, one_re]; linarith [Complex.re_le_norm z]

/-- **Unconditional `H^p` exponential density on the logarithmic Cesàro half-strip**: for
`h(z) = -Complex.log (1 - z)` mapping `Metric.ball (0 : ℂ) 1` conformally onto
`Ω = (fun z ↦ -Complex.log (1 - z)) '' ball (0 : ℂ) 1` and every `1 ≤ p < ∞`, the bounded
exponential pullbacks `exp (lam * h z)` (`lam ∈ koenigsBoundedExpSet Ω`) span a norm-dense
subspace of `DiskHardySpace p`. -/
theorem dense_span_exp_neg_log_one_sub_diskHardySpace (p : ℝ) [Fact (1 ≤ p)] :
    let h : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
    let Ω : Set ℂ := h '' ball (0 : ℂ) 1
    DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ BijOn h (ball (0 : ℂ) 1) Ω ∧
      Dense (Submodule.span ℂ
        {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
          ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)} :
        Set (DiskHardySpace p)) := by
  intro h Ω
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun z hz ↦
    (((Complex.hasDerivAt_log (one_sub_mem_slitPlane_of_mem_ball hz)).differentiableAt.comp z
      ((differentiableAt_const 1).sub differentiableAt_id)).neg).differentiableWithinAt
  have hh_inj : InjOn h (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hexp := congrArg Complex.exp (neg_inj.mp heq)
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz₁)),
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz₂))] at hexp
    linear_combination -hexp
  refine ⟨hh_diff, ⟨mapsTo_image h _, hh_inj, surjOn_image h _⟩, ?_⟩
  set S : Submodule ℂ (DiskHardySpace p) := Submodule.span ℂ
    {f : DiskHardySpace p | ∃ lam ∈ koenigsBoundedExpSet Ω,
      ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (lam * h z)}
  have honeSub_mem : ∀ j : ℕ, ∃ g : DiskHardySpace p, g ∈ S ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = (1 - z) ^ j := fun j ↦ by
    have hexp_eq : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-(j : ℂ) * h z) = (1 - z) ^ j := fun z hz ↦ by
      dsimp [h]
      rw [neg_mul_neg, Complex.exp_nat_mul,
        Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz))]
    have hbd_pow : ∀ z ∈ ball (0 : ℂ) 1, ‖(1 - z) ^ j‖ ≤ (2 : ℝ) ^ j := fun z hz ↦ by
      rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
      calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ ≤ 2 := by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz]
    have hlam : -(j : ℂ) ∈ koenigsBoundedExpSet Ω :=
      mem_koenigsBoundedExpSet_iff_exists_norm_exp_le.mpr
        ⟨(2 : ℝ) ^ j, by rintro _ ⟨z, hz, rfl⟩; rw [hexp_eq z hz]; exact hbd_pow z hz⟩
    have hd_pow : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ j) (ball (0 : ℂ) 1) :=
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow j
    let g := DiskHardySpace.ofBoundedHolomorphic p hd_pow ⟨(2 : ℝ) ^ j, hbd_pow⟩
    refine ⟨g, Submodule.subset_span ⟨-(j : ℂ), hlam, fun z hz ↦ by
        rw [DiskHardySpace.ofBoundedHolomorphic_apply_of_mem p hd_pow _ hz, hexp_eq z hz]⟩,
      fun z hz ↦ DiskHardySpace.ofBoundedHolomorphic_apply_of_mem p hd_pow _ hz⟩
  choose P hP_mem hP_val using honeSub_mem
  have hmon_mem : ∀ n : ℕ, DiskHardySpace.monomial p n ∈ S := fun n ↦ by
    have heq : DiskHardySpace.monomial p n =
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ j * (n.choose j : ℂ)) • P j := by
      apply DiskHardySpace.ext; intro z hz
      have hsum_apply : ∀ u : Finset ℕ,
          (∑ j ∈ u, ((-1 : ℂ) ^ j * (n.choose j : ℂ)) • P j) z =
            ∑ j ∈ u, ((-1 : ℂ) ^ j * (n.choose j : ℂ)) * (1 - z) ^ j := fun u ↦ by
        induction u using Finset.cons_induction with
        | empty => simp
        | cons a u _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, DiskHardySpace.add_apply,
            DiskHardySpace.smul_apply, hP_val a z hz, ih]
      rw [DiskHardySpace.monomial_apply_of_mem n hz, hsum_apply,
        show z = -(1 - z) + 1 by ring, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [heq]; exact S.sum_mem fun j _ ↦ S.smul_mem _ (hP_mem j)
  exact (DiskHardySpace.dense_span_monomial p).mono
    (Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hmon_mem n))

end CesaroHalfStripBaseCase

end Complex
