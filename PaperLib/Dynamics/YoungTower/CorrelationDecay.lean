module

public import PaperLib.Dynamics.YoungTower.GibbsMarkov
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Dynamics.YoungTower.SpectralGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Exponential Decay of Correlations on Gibbs–Markov Young Towers

Proves exponential decay of correlations under standard Lean axioms for countable full-branch
Gibbs–Markov Young towers with aperiodic piece-constant roofs and exponential return-time tails
(Young 1998, Theorem 2; Korepanov–Kosloff–Melbourne 2019, Corollary 2.9) via the spectral-gap
contraction in `PaperLib.Dynamics.YoungTower.SpectralGap`, proves measurability and integrability
lemmas for tower observables, and derives as consequences:

- Exponential decay of correlations for every full-branch Gibbs–Markov map on its base space `Q`
  (obtained by specializing to the trivial roof `Rbar ≡ 1`).
- Unconditional ergodicity `Ergodic fbar νbar` of every full-branch Gibbs–Markov map.

Base cases and hypothesis-sharpness counterexamples under standard Lean axioms live in
`PaperLib.Dynamics.YoungTower.Witnesses`.

## Main declarations

- `Dynamics.IsTowerSymbolicLip.measurable`: Borel measurability (under standard Lean axioms) of
  symbolic-Lipschitz observables on `YoungTower Rbar` over a metric Borel space.
- `Dynamics.IsTowerBounded.integrable`: integrability (under standard Lean axioms) of bounded
  measurable observables on `YoungTower Rbar` with respect to any finite measure.
- `Dynamics.exponential_decay_of_correlations_gibbsMarkovTower`: exponential decay of correlations
  on Gibbs–Markov Young towers with exponential return tails (proved under standard Lean axioms).
- `Dynamics.exponential_decay_of_correlations_gibbsMarkov`: exponential decay of correlations for
  full-branch Gibbs–Markov maps on `Q`.
- `Dynamics.ergodic_of_isFullBranchGibbsMarkov`: ergodicity of every full-branch Gibbs–Markov map
  `(fbar, νbar)`.

## References

- Lai-Sang Young, *Statistical Properties of Dynamical Systems with Some Hyperbolicity*,
  Ann. of Math. (2) 147 (1998), 585–650, Theorem 2, DOI: 10.2307/120960.
- Alexey Korepanov, Zemer Kosloff, and Ian Melbourne, *Explicit coupling argument for
  non-uniformly hyperbolic transformations*, Proc. Roy. Soc. Edinburgh Sect. A 149 (2019),
  101–130, Corollary 2.9, DOI: 10.1017/S0308210518000161.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

/-! ### Measurability and Integrability Helpers for Tower Observables -/

section StandardHelpers

/-- Every symbolic-Lipschitz observable on `YoungTower Rbar` over a Borel metric space `Q`
is Borel measurable (continuous on each level slice `{p | p.level = k}`, and `ℕ` is countable). -/
theorem IsTowerSymbolicLip.measurable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] {Rbar : Q → ℕ} (hRm : Measurable Rbar) {φ : YoungTower Rbar → ℝ}
    (hφ : IsTowerSymbolicLip φ) : Measurable φ := by
  classical
  rcases hφ with ⟨L, hL0, hL⟩
  let g : ℕ → Q → ℝ := fun k x ↦ if hx : k < Rbar x then φ ⟨x, k, hx⟩ else 0
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    let S : Set Q := { x : Q | k < Rbar x }
    have hSm : MeasurableSet S := measurableSet_lt measurable_const hRm
    have hcont : Continuous fun x : S ↦ φ ⟨x.1, k, x.2⟩ := by
      rw [Metric.continuous_iff]
      intro a ε hε
      refine ⟨ε / (L + 1), div_pos hε (by linarith), fun b hb ↦ ?_⟩
      rw [Real.dist_eq]
      have hd : towerSymbolicDist Rbar ⟨b.1, k, b.2⟩ ⟨a.1, k, a.2⟩ ≤ dist b a := by
        rw [towerSymbolicDist_def]
        simp only [↓reduceIte]
        exact min_le_right 1 (dist b.1 a.1)
      have h1 : |φ ⟨b.1, k, b.2⟩ - φ ⟨a.1, k, a.2⟩| ≤ L * dist b a :=
        (hL _ _).trans (mul_le_mul_of_nonneg_left hd hL0)
      have h2 : L * dist b a ≤ (L + 1) * dist b a :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have h3 : (L + 1) * dist b a < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left hb (by linarith)
      have h4 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by linarith)
      linarith
    have hsub_meas : Measurable (fun x : S ↦ φ ⟨x.1, k, x.2⟩) := hcont.measurable
    intro U hU
    have hpre : g k ⁻¹' U =
        ((Subtype.val : S → Q) '' ((fun x : S ↦ φ ⟨x.1, k, x.2⟩) ⁻¹' U)) ∪
          (Sᶜ ∩ { _x : Q | (0 : ℝ) ∈ U }) := by
      ext x
      by_cases hx : k < Rbar x
      · simp only [Set.mem_preimage, g, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, S, Set.mem_ofPred_eq,
          not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, hyU, hyx⟩ ↦ hyx ▸ hyU⟩
      · simp only [Set.mem_preimage, g, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, S, Set.mem_ofPred_eq,
          not_false_eq_true, true_and]
        exact ⟨fun h0 ↦ Or.inr h0,
          fun h ↦ h.elim (fun ⟨_, hy, _, hyx⟩ ↦ False.elim (hx (hyx ▸ hy))) id⟩
    rw [hpre]
    have h1 : MeasurableSet
        ((Subtype.val : S → Q) '' ((fun x : S ↦ φ ⟨x.1, k, x.2⟩) ⁻¹' U)) :=
      (MeasurableEmbedding.subtype_coe hSm).measurableSet_image.mpr (hsub_meas hU)
    have h2 : MeasurableSet (Sᶜ ∩ { _x : Q | (0 : ℝ) ∈ U }) :=
      hSm.compl.inter (MeasurableSet.const _)
    exact h1.union h2
  have hEq : φ = fun p : YoungTower Rbar ↦ g p.level p.baseProj := by
    funext p
    simp only [g, YoungTower.level_lt, ↓reduceDIte]
  rw [hEq]
  intro U hU
  have hpre : (fun p : YoungTower Rbar ↦ g p.level p.baseProj) ⁻¹' U =
      ⋃ k : ℕ, { p : YoungTower Rbar | p.level = k } ∩ YoungTower.baseProj ⁻¹' (g k ⁻¹' U) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨p.level, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ hk ▸ hp⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (YoungTower.measurable_level (measurableSet_singleton k)).inter
      (YoungTower.measurable_baseProj (hg_meas k hU))

/-- Every bounded measurable real-valued observable on `YoungTower Rbar` is integrable with
respect to any finite measure on `YoungTower Rbar`. -/
theorem IsTowerBounded.integrable {Q : Type*} [MeasurableSpace Q] {Rbar : Q → ℕ}
    {μΔ : Measure (YoungTower Rbar)} [IsFiniteMeasure μΔ]
    {φ : YoungTower Rbar → ℝ} (hφm : Measurable φ) (hφb : IsTowerBounded φ) :
    Integrable φ μΔ := by
  rcases hφb with ⟨B, _, hB⟩
  exact Integrable.of_bound hφm.aestronglyMeasurable B
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB p)

end StandardHelpers

/-! ### Tower Exponential Correlation Decay -/

section TowerDecay

/-- **Exponential Decay of Correlations on Gibbs–Markov Young Towers** (Young 1998, *Ann. of
Math.* 147, Theorem 2; Korepanov, Kosloff, and Melbourne 2019, *Proc. Roy. Soc. Edinburgh Sect. A*
149, Corollary 2.9). Let `(fbar, m, νbar, P, β₁)` be a full-branch Gibbs–Markov map on a complete
Borel metric space `Q` with countable nonempty index set `J`, and let `Rbar : Q → ℕ` be a
measurable roof function with `Rbar ≥ 1`, `Rbar ∈ L¹(νbar)`, constant `R_j` on each partition
piece `P j` with `gcd {R_j} = 1`, and exponential tail
`(YoungTower.measure νbar Rbar).real {p | j < Rbar p.baseProj} ≤ C₂ * β₂ ^ j` (`C₂ > 0`,
`0 < β₂ < 1`). Then there exist constants `C₃ > 0` and `β₃ ∈ (0, 1)` depending only on the tower
such that every bounded symbolic-Lipschitz `φ` and bounded measurable `ψ` on `YoungTower Rbar`
satisfy exponential correlation decay with rate `β₃` and prefactor
`C₃ * towerSymbolicNorm φ * towerSupNorm ψ`. -/
theorem exponential_decay_of_correlations_gibbsMarkovTower
    {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable J] [Nonempty J]
    {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}
    (hgm : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    (hconst : ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧
      (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧
      (∀ j, ∀ y ∈ P j, Rbar y = Rj j))
    {C₂ β₂ : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure νbar Rbar).real { p | j < Rbar p.baseProj } ≤ C₂ * β₂ ^ j) :
    ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (φ ψ : YoungTower Rbar → ℝ),
        IsTowerBounded φ → IsTowerSymbolicLip φ →
        Measurable ψ → IsTowerBounded ψ →
        ∀ j : ℕ,
          |∫ p, φ p * ψ ((YoungTower.map fbar hR)^[j] p) ∂(YoungTower.measure νbar Rbar) -
            (∫ p, φ p ∂(YoungTower.measure νbar Rbar)) *
              (∫ p, ψ p ∂(YoungTower.measure νbar Rbar))| ≤
            C₃ * towerSymbolicNorm φ * towerSupNorm ψ * β₃ ^ j :=
  hgm.exponential_decay_of_correlations_tower hRm hR hInt hconst hC₂ hβ₂_pos hβ₂_lt htail

end TowerDecay

/-! ### Standard Corollaries: Base Gibbs–Markov Decay and Unconditional Ergodicity -/

section Corollaries

private lemma measure_unitRoof_eq_map {Q : Type*} [MeasurableSpace Q]
    (νbar : Measure Q) [IsProbabilityMeasure νbar] :
    YoungTower.measure νbar (fun _ : Q ↦ 1) =
      νbar.map (YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl)) := by
  let R1 : Q → ℕ := fun _ ↦ 1
  have hRm : Measurable R1 := measurable_const
  have hR1 : ∀ y : Q, 1 ≤ R1 y := fun _ ↦ le_rfl
  ext S hS
  rw [YoungTower.measure_def, smul_apply, smul_eq_mul,
    show (∫⁻ _y : Q, ((1 : ℕ) : ℝ≥0∞) ∂νbar) = 1 by simp, inv_one, one_mul,
    YoungTower.rawMeasure_apply hRm hS, Measure.map_apply (YoungTower.measurable_baseIncl hR1) hS]
  rw [tsum_eq_single 0]
  · refine congrArg νbar (Set.ext fun y ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨Nat.zero_lt_one, hy⟩⟩
  · intro k hk
    have h_empty : { y : Q | ∃ h : k < R1 y, ⟨y, k, h⟩ ∈ S } = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, R1]
      rintro ⟨h, _⟩
      omega
    rw [h_empty, measure_empty]

private lemma map_unitRoof_iterate {Q : Type*} (fbar : Q → Q) (j : ℕ) (y : Q) :
    (YoungTower.map fbar (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl))^[j]
      (YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) y) =
      YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) (fbar^[j] y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : YoungTower.map fbar (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl)
        (YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) y) =
        YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) (fbar y) :=
      YoungTower.map_of_not_lt fbar (fun _ ↦ le_rfl) (by simp)
    rw [hstep, ih]

/-- **Base full-branch Gibbs–Markov exponential correlation decay**:
Every full-branch Gibbs–Markov map `(fbar, m, νbar, P, β₁)` on a complete Borel metric space `Q`
enjoys exponential decay of correlations between bounded Lipschitz observables `φ` and bounded
Borel measurable observables `ψ`, with constants `C₃ > 0` and `β₃ ∈ (0, 1)` depending only on the
map. -/
theorem exponential_decay_of_correlations_gibbsMarkov
    {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable J] [Nonempty J]
    {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}
    (hgm : IsFullBranchGibbsMarkov fbar m νbar P β₁) :
    ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (φ ψ : Q → ℝ) (Bφ Lφ Bψ : ℝ),
        0 ≤ Bφ → 0 ≤ Lφ → 0 ≤ Bψ →
        (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Lφ * dist x y) →
        Measurable ψ → (∀ x, |ψ x| ≤ Bψ) →
        ∀ j : ℕ,
          |∫ y, φ y * ψ (fbar^[j] y) ∂νbar -
            (∫ y, φ y ∂νbar) * (∫ y, ψ y ∂νbar)| ≤
            C₃ * (Bφ + Lφ) * Bψ * β₃ ^ j := by
  have : IsProbabilityMeasure νbar := hgm.isProbabilityMeasure_inv
  let R1 : Q → ℕ := fun _ ↦ 1
  have hRm : Measurable R1 := measurable_const
  have hR1 : ∀ y : Q, 1 ≤ R1 y := fun _ ↦ le_rfl
  have hInt : Integrable (fun y : Q ↦ (R1 y : ℝ)) νbar := by
    simp [R1]
  have hconst : ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧
      (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧ (∀ j, ∀ y ∈ P j, R1 y = Rj j) := by
    refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun d hd ↦ ?_, fun _ _ _ ↦ rfl⟩
    rcases ‹Nonempty J› with ⟨j₀⟩
    exact Nat.dvd_one.mp (hd j₀)
  have : IsProbabilityMeasure (YoungTower.measure νbar R1) :=
    YoungTower.isProbabilityMeasure_measure hRm hR1 hInt
  have htail : ∀ j : ℕ,
      (YoungTower.measure νbar R1).real { p | j < R1 p.baseProj } ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ j := by
    intro j
    rcases j with _ | j
    · simp only [pow_zero, mul_one]
      exact measureReal_le_one
    · have hemp : { p : YoungTower R1 | j + 1 < R1 p.baseProj } = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, R1]
        omega
      rw [hemp, measureReal_empty]
      positivity
  obtain ⟨C₃, hC₃, β₃, hβ₃, hdec⟩ :=
    exponential_decay_of_correlations_gibbsMarkovTower hgm hRm hR1 hInt hconst
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) htail
  refine ⟨C₃, hC₃, β₃, hβ₃, fun φ ψ Bφ Lφ Bψ hBφ hLφ hBψ hφ_bdd hφ_lip hψ_meas hψ_bdd j ↦ ?_⟩
  let φΔ : YoungTower R1 → ℝ := fun p ↦ φ p.baseProj
  let ψΔ : YoungTower R1 → ℝ := fun p ↦ ψ p.baseProj
  have hφΔ_bdd : IsTowerBounded φΔ := ⟨Bφ, hBφ, fun p ↦ hφ_bdd p.baseProj⟩
  have hψΔ_bdd : IsTowerBounded ψΔ := ⟨Bψ, hBψ, fun p ↦ hψ_bdd p.baseProj⟩
  have hψΔ_meas : Measurable ψΔ := hψ_meas.comp YoungTower.measurable_baseProj
  have hφΔ_lip_le : ∀ p q : YoungTower R1, |φΔ p - φΔ q| ≤ Lφ * towerSymbolicDist R1 p q := by
    intro p q
    have hpl : p.level = 0 := by have := p.level_lt; simp [R1] at this; omega
    have hql : q.level = 0 := by have := q.level_lt; simp [R1] at this; omega
    have hd : towerSymbolicDist R1 p q = dist p.baseProj q.baseProj := by
      rw [towerSymbolicDist_eq_dist_of_le_one hgm.dist_le_one, hpl, hql]
      simp
    rw [hd]
    exact hφ_lip p.baseProj q.baseProj
  have hφΔ_lip : IsTowerSymbolicLip φΔ := ⟨Lφ, hLφ, hφΔ_lip_le⟩
  have hφΔ_meas : Measurable φΔ := hφΔ_lip.measurable hRm
  have hμ_eq : YoungTower.measure νbar R1 = νbar.map (YoungTower.baseIncl hR1) :=
    measure_unitRoof_eq_map νbar
  have hbase_aem : AEMeasurable (YoungTower.baseIncl hR1) νbar :=
    (YoungTower.measurable_baseIncl hR1).aemeasurable
  have hint_φ : ∫ p, φΔ p ∂(YoungTower.measure νbar R1) = ∫ y, φ y ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hφΔ_meas.aestronglyMeasurable]
    rfl
  have hint_ψ : ∫ p, ψΔ p ∂(YoungTower.measure νbar R1) = ∫ y, ψ y ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hψΔ_meas.aestronglyMeasurable]
    rfl
  have hprod_meas : Measurable
      (fun p : YoungTower R1 ↦ φΔ p * ψΔ ((YoungTower.map fbar hR1)^[j] p)) :=
    hφΔ_meas.mul (hψΔ_meas.comp ((YoungTower.measurable_map hgm.measurable_f hRm hR1).iterate j))
  have hint_prod : ∫ p, φΔ p * ψΔ ((YoungTower.map fbar hR1)^[j] p) ∂(YoungTower.measure νbar R1) =
      ∫ y, φ y * ψ (fbar^[j] y) ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hprod_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [φΔ, ψΔ, R1]
    rw [map_unitRoof_iterate, YoungTower.baseProj_baseIncl, YoungTower.baseProj_baseIncl]
  have hbound := hdec φΔ ψΔ hφΔ_bdd hφΔ_lip hψΔ_meas hψΔ_bdd j
  rw [hint_prod, hint_φ, hint_ψ] at hbound
  have hnorm_φ : towerSymbolicNorm φΔ ≤ Bφ + Lφ :=
    towerSymbolicNorm_le hBφ (fun p ↦ hφ_bdd p.baseProj) hLφ hφΔ_lip_le
  have hnorm_ψ : towerSupNorm ψΔ ≤ Bψ := towerSupNorm_le hBψ (fun p ↦ hψ_bdd p.baseProj)
  calc
    |∫ y, φ y * ψ (fbar^[j] y) ∂νbar - (∫ y, φ y ∂νbar) * (∫ y, ψ y ∂νbar)|
      ≤ C₃ * towerSymbolicNorm φΔ * towerSupNorm ψΔ * β₃ ^ j := hbound
    _ ≤ C₃ * (Bφ + Lφ) * Bψ * β₃ ^ j := by
        have hβpos : 0 ≤ β₃ ^ j := pow_nonneg hβ₃.1.le j
        have h1 : C₃ * towerSymbolicNorm φΔ ≤ C₃ * (Bφ + Lφ) :=
          mul_le_mul_of_nonneg_left hnorm_φ hC₃.le
        have h2 : C₃ * towerSymbolicNorm φΔ * towerSupNorm ψΔ ≤ C₃ * (Bφ + Lφ) * Bψ :=
          mul_le_mul h1 hnorm_ψ (towerSupNorm_nonneg ψΔ) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hβpos

private lemma tendsto_closed_bump_indicator {Q : Type*} [MetricSpace Q]
    {K : Set Q} (hK : IsClosed K) (hKne : K.Nonempty) (y : Q) :
    Tendsto (fun n : ℕ ↦ max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist y K))
      atTop (𝓝 (K.indicator (1 : Q → ℝ) y)) := by
  by_cases hy : y ∈ K
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, Metric.infDist_zero_of_mem hy,
      mul_zero, sub_zero, max_eq_right zero_le_one]
    exact tendsto_const_nhds
  · simp only [Set.indicator_of_notMem hy]
    have hd_pos : 0 < Metric.infDist y K := (hK.notMem_iff_infDist_pos hKne).mp hy
    have h_ev : ∀ᶠ n : ℕ in atTop,
        max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist y K) = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y K)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : 1 ≤ ((n : ℝ) + 1) * Metric.infDist y K := by
        have hN' : 1 < (N : ℝ) * Metric.infDist y K := (div_lt_iff₀ hd_pos).mp hN
        have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ n + 1)
        nlinarith
      exact max_eq_left (by linarith)
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- **Unconditional ergodicity of full-branch Gibbs–Markov maps**:
Every full-branch Gibbs–Markov map `(fbar, m, νbar, P, β₁)` on a complete Borel metric space `Q`
is ergodic (`Ergodic fbar νbar`). -/
theorem ergodic_of_isFullBranchGibbsMarkov
    {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable J] [Nonempty J]
    {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}
    (hgm : IsFullBranchGibbsMarkov fbar m νbar P β₁) :
    Ergodic fbar νbar := by
  have : IsProbabilityMeasure νbar := hgm.isProbabilityMeasure_inv
  obtain ⟨C₃, hC₃, β₃, hβ₃, hdec⟩ := exponential_decay_of_correlations_gibbsMarkov hgm
  refine Ergodic.of_preimage_eq hgm.measurePreserving_inv fun A hAm hAinv ↦ ?_
  have hAiter : ∀ (j : ℕ) (y : Q), A.indicator (1 : Q → ℝ) (fbar^[j] y) = A.indicator 1 y := by
    intro j y
    have hpre : fbar^[j] ⁻¹' A = A := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ, Set.preimage_comp, ih, hAinv]
    by_cases hy : y ∈ A
    · have hyj : fbar^[j] y ∈ A := by rwa [← Set.mem_preimage, hpre]
      simp [hy, hyj]
    · have hyj : fbar^[j] y ∉ A := by rwa [← Set.mem_preimage, hpre]
      simp [hy, hyj]
  have h_closed_eq : ∀ K : Set Q, K ⊆ A → IsClosed K →
      νbar.real K = νbar.real K * νbar.real A := by
    intro K hKA hKc
    by_cases hKne : K.Nonempty
    · let φn : ℕ → Q → ℝ := fun n y ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist y K)
      have hφn_nonneg : ∀ n y, 0 ≤ φn n y := fun _ _ ↦ le_max_left _ _
      have hφn_le1 : ∀ n y, φn n y ≤ 1 := fun n y ↦ max_le zero_le_one (by
        have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist y K :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith)
      have hφn_abs : ∀ n y, |φn n y| ≤ 1 := fun n y ↦ by
        rw [abs_of_nonneg (hφn_nonneg n y)]
        exact hφn_le1 n y
      have hφn_lip : ∀ n x y, |φn n x - φn n y| ≤ ((n : ℝ) + 1) * dist x y := by
        intro n x y
        simp only [φn]
        rw [max_comm 0, max_comm 0]
        have h1 : |max (1 - ((n : ℝ) + 1) * Metric.infDist x K) 0 -
            max (1 - ((n : ℝ) + 1) * Metric.infDist y K) 0| ≤
            |(1 - ((n : ℝ) + 1) * Metric.infDist x K) -
              (1 - ((n : ℝ) + 1) * Metric.infDist y K)| :=
          abs_max_sub_max_le_abs _ _ _
        have h2 : |(1 - ((n : ℝ) + 1) * Metric.infDist x K) -
            (1 - ((n : ℝ) + 1) * Metric.infDist y K)| =
            ((n : ℝ) + 1) * |Metric.infDist x K - Metric.infDist y K| := by
          have heq : (1 - ((n : ℝ) + 1) * Metric.infDist x K) -
              (1 - ((n : ℝ) + 1) * Metric.infDist y K) =
              -(((n : ℝ) + 1) * (Metric.infDist x K - Metric.infDist y K)) := by ring
          rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        have h3 : |Metric.infDist x K - Metric.infDist y K| ≤ dist x y := by
          have hlip := Metric.lipschitz_infDist_pt (s := K)
          simpa [Real.dist_eq] using hlip.dist_le_mul x y
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 (by positivity)))
      have hφn_meas : ∀ n, Measurable (φn n) := fun n ↦
        measurable_const.max (measurable_const.sub (measurable_infDist.const_mul ((n : ℝ) + 1)))
      have hψ_meas : Measurable (A.indicator (1 : Q → ℝ)) := measurable_const.indicator hAm
      have hψ_bdd : ∀ y, |A.indicator (1 : Q → ℝ) y| ≤ 1 := fun y ↦ by
        by_cases hy : y ∈ A <;> simp [hy]
      have h_step_eq : ∀ n : ℕ,
          ∫ y, φn n y * A.indicator (1 : Q → ℝ) y ∂νbar =
            (∫ y, φn n y ∂νbar) * (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar) := by
        intro n
        have hle : ∀ j : ℕ,
            |∫ y, φn n y * A.indicator (1 : Q → ℝ) y ∂νbar -
              (∫ y, φn n y ∂νbar) * (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar)| ≤
              C₃ * (1 + ((n : ℝ) + 1)) * 1 * β₃ ^ j := by
          intro j
          have h := hdec (φn n) (A.indicator 1) 1 ((n : ℝ) + 1) 1
            zero_le_one (by positivity) zero_le_one (hφn_abs n) (hφn_lip n) hψ_meas hψ_bdd j
          simpa [hAiter j] using h
        have htend0 : Tendsto (fun j : ℕ ↦ C₃ * (1 + ((n : ℝ) + 1)) * 1 * β₃ ^ j)
            atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₃.1.le hβ₃.2).const_mul
            (C₃ * (1 + ((n : ℝ) + 1)) * 1)
        have hnonpos : |∫ y, φn n y * A.indicator (1 : Q → ℝ) y ∂νbar -
            (∫ y, φn n y ∂νbar) * (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar)| ≤ 0 :=
          ge_of_tendsto' htend0 hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hnonpos)
      have h_lhs_tend : Tendsto (fun n : ℕ ↦ ∫ y, φn n y * A.indicator (1 : Q → ℝ) y ∂νbar)
          atTop (𝓝 (∫ y, K.indicator (1 : Q → ℝ) y * A.indicator (1 : Q → ℝ) y ∂νbar)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ ((hφn_meas n).mul hψ_meas).aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hφn_abs n y) (hψ_bdd y) (abs_nonneg _) zero_le_one).trans_eq
              (mul_one 1))
          (ae_of_all _ fun y ↦ (tendsto_closed_bump_indicator hKc hKne y).mul tendsto_const_nhds)
      have h_rhs_tend : Tendsto (fun n : ℕ ↦
          (∫ y, φn n y ∂νbar) * (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar))
          atTop (𝓝 ((∫ y, K.indicator (1 : Q → ℝ) y ∂νbar) *
            (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar))) := by
        refine Tendsto.mul ?_ tendsto_const_nhds
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (hφn_meas n).aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφn_abs n y)
          (ae_of_all _ fun y ↦ tendsto_closed_bump_indicator hKc hKne y)
      have h_eq_lim : ∫ y, K.indicator (1 : Q → ℝ) y * A.indicator (1 : Q → ℝ) y ∂νbar =
          (∫ y, K.indicator (1 : Q → ℝ) y ∂νbar) * (∫ y, A.indicator (1 : Q → ℝ) y ∂νbar) :=
        tendsto_nhds_unique (h_lhs_tend.congr fun n ↦ h_step_eq n) h_rhs_tend
      have hind_mul : (fun y : Q ↦ K.indicator (1 : Q → ℝ) y * A.indicator (1 : Q → ℝ) y) =
          K.indicator (1 : Q → ℝ) := by
        funext y
        by_cases hy : y ∈ K
        · simp [hy, hKA hy]
        · simp [hy]
      rw [hind_mul, integral_indicator_one hKc.measurableSet,
        integral_indicator_one hAm] at h_eq_lim
      exact h_eq_lim
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      simp [hKne]
  have hA_sq : νbar.real A = νbar.real A * νbar.real A := by
    have h_abs_le : ∀ ε > 0, |νbar.real A - νbar.real A * νbar.real A| ≤ 2 * ε := by
      intro ε hε
      have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
      obtain ⟨K, hKA, hKc, hdiff⟩ := hAm.exists_isClosed_sdiff_lt (measure_ne_top νbar A) hε_ne
      have hK_eq := h_closed_eq K hKA hKc
      have hdiff_real : νbar.real A - νbar.real K ≤ ε := by
        have h1 : νbar.real (A \ K) ≤ ε := by
          have := ENNReal.toReal_le_of_le_ofReal hε.le hdiff.le
          simpa [measureReal_def] using this
        have h2 : νbar.real (A \ K) = νbar.real A - νbar.real K :=
          MeasureTheory.measureReal_sdiff hKA hKc.measurableSet
        linarith
      have hK_le_A : νbar.real K ≤ νbar.real A := measureReal_mono hKA
      have hA_le_1 : νbar.real A ≤ 1 := measureReal_le_one
      have hA_nonneg : 0 ≤ νbar.real A := measureReal_nonneg
      have h_id : νbar.real A - νbar.real A * νbar.real A =
          (νbar.real A - νbar.real K) * (1 - νbar.real A) := by linarith
      rw [h_id, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith
    have h0 : |νbar.real A - νbar.real A * νbar.real A| ≤ 0 := by
      by_contra hpos
      have hgt : 0 < |νbar.real A - νbar.real A * νbar.real A| := lt_of_not_ge hpos
      have := h_abs_le (|νbar.real A - νbar.real A * νbar.real A| / 4) (by linarith)
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have h01 : νbar.real A = 0 ∨ νbar.real A = 1 := by
    have hfac : νbar.real A * (1 - νbar.real A) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases h01 with h0 | h1
  · left
    rw [MeasureTheory.ae_eq_empty]
    exact (measureReal_eq_zero_iff (measure_ne_top νbar A)).mp h0
  · right
    rw [MeasureTheory.ae_eq_univ]
    have hμA : νbar A = 1 := by
      rw [← MeasureTheory.ofReal_measureReal (s := A), h1, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff hAm).mpr hμA

end Corollaries

end Dynamics
