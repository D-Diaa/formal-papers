/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import PaperLib.Optimization.VariationalAnalysis.DistributionallyRobustStability
import PaperLib.Probability.Concentration.EmpiricalL1

/-!
# Empirical $\infty$-Wasserstein Concentration and Single-Hop Tree Couplings

This module develops exponential concentration for empirical $\infty$-Wasserstein distances
(`TauCeti.wassersteinEDist ⊤`) on bounded connected open subsets of proper real normed spaces and
bounded connected Lipschitz domains in $\mathbb{R}^m$ (the qualitative fixed-scale exponential tail
regime of García Trillos and Slepčev, 2015, Theorem 1.1), together with single-hop spanning-tree
discrete couplings, parameterized $W_\infty$ calibration radii, and domain sharpness results.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.HasUniformlyBoundedDensity`: predicate asserting that a probability
  measure `P` admits a measurable density bounded between `1 / lam` and `lam` (`lam ≥ 1`) on `Ω`
  with respect to `μ₀.restrict Ω`.
- `PaperLib.MeasureTheory.infCalibrationRadius`: parameterized $\infty$-Wasserstein confidence
  calibration radius combining the `θ`-quantile empirical tail threshold with a positive cushion
  `δ > 0`.
- `PaperLib.MeasureTheory.uniformBallProbMeasure`: normalized uniform Lebesgue probability measure
  on an open Euclidean ball `Metric.ball c r ⊆ ℝ^m`.

## Main results

- `PaperLib.MeasureTheory.HasUniformlyBoundedDensity.isProbabilityMeasure`,
  `PaperLib.MeasureTheory.HasUniformlyBoundedDensity.measure_compl_eq_zero`,
  `PaperLib.MeasureTheory.HasUniformlyBoundedDensity.measureReal_inter_pos`: support concentration
  and open-intersection positivity for uniformly bounded positive densities.
- `PaperLib.MeasureTheory.exists_isDiscreteCoupling_of_connected_graph`,
  `PaperLib.MeasureTheory.wassersteinEDist_top_finiteProbMeasure_le_of_connected_graph`: single-hop
  discrete coupling on finite connected graphs under $\ell_\infty$ weight perturbations and the
  resulting finite-support $W_\infty$ bound.
- `PaperLib.MeasureTheory.wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen`,
  `PaperLib.MeasureTheory.wassersteinEDist_top_empirical_exp_tail_of_isBoundedLipschitzDomain`:
  exponential empirical $W_\infty$ tail concentration on bounded connected open domains and bounded
  connected Lipschitz domains in $\mathbb{R}^m$.
- `PaperLib.MeasureTheory.infCalibrationRadius_pos`,
  `PaperLib.MeasureTheory.measure_wassersteinEDist_top_le_infCalibrationRadius`,
  `PaperLib.MeasureTheory.tendsto_infCalibrationRadius_zero`, and the Lipschitz-domain variants
  `..._of_isBoundedLipschitzDomain`: positivity, finite-sample coverage, and asymptotic vanishing
  of `infCalibrationRadius`.
- `PaperLib.MeasureTheory.not_isClosed_and_isBoundedLipschitzDomain`,
  `PaperLib.MeasureTheory.hasUniformlyBoundedDensity_uniformBallProbMeasure`,
  `PaperLib.MeasureTheory.measure_wassersteinEDist_top_ge_of_separated_components`,
  `PaperLib.MeasureTheory.exists_disconnected_boundedDensity_wassersteinEDist_top_ge_one`:
  clopen impossibility for nonempty bounded Lipschitz domains, Euclidean ball uniform density, and
  odd-sample separated-component and disconnected-domain sharpness bounds.

## References

- N. García Trillos and D. Slepčev, *On the rate of convergence of empirical measures in
  $\infty$-transportation distance*, Canad. J. Math. **67** (2015), no. 6, 1358–1383,
  `doi:10.4153/cjm-2014-044-6`.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`, `ISBN 978-3-540-71049-3`.
- F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications 87, Birkhäuser,
  2015, `doi:10.1007/978-3-319-20828-2`, `ISBN 978-3-319-20827-5`.
-/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Uniformly bounded positive density predicate -/

section BoundedDensity

/-- A measure `P` on `E` has a **uniformly bounded positive density** on `Ω` with respect to `μ₀`
if `P` is a probability measure and admits a measurable density `ρ : E → ℝ` bounded between
`1 / lam` and `lam` (`lam ≥ 1`) on `Ω` with respect to `μ₀.restrict Ω`. -/
@[expose]
public def HasUniformlyBoundedDensity {E : Type*} [MeasurableSpace E] (P μ₀ : Measure E)
    (Ω : Set E) : Prop :=
  IsProbabilityMeasure P ∧ ∃ lam ≥ (1 : ℝ), ∃ ρ : E → ℝ,
    Measurable ρ ∧ (∀ u ∈ Ω, 1 / lam ≤ ρ u ∧ ρ u ≤ lam) ∧
      P = (μ₀.restrict Ω).withDensity (fun u ↦ ENNReal.ofReal (ρ u))

/-- Definitional equation for `PaperLib.MeasureTheory.HasUniformlyBoundedDensity`. -/
public theorem hasUniformlyBoundedDensity_def {E : Type*} [MeasurableSpace E] (P μ₀ : Measure E)
    (Ω : Set E) :
    HasUniformlyBoundedDensity P μ₀ Ω =
      (IsProbabilityMeasure P ∧ ∃ lam ≥ (1 : ℝ), ∃ ρ : E → ℝ,
        Measurable ρ ∧ (∀ u ∈ Ω, 1 / lam ≤ ρ u ∧ ρ u ≤ lam) ∧
          P = (μ₀.restrict Ω).withDensity (fun u ↦ ENNReal.ofReal (ρ u))) := rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasUniformlyBoundedDensity`. -/
@[grind =]
public theorem hasUniformlyBoundedDensity_iff {E : Type*} [MeasurableSpace E] {P μ₀ : Measure E}
    {Ω : Set E} :
    HasUniformlyBoundedDensity P μ₀ Ω ↔
      IsProbabilityMeasure P ∧ ∃ lam ≥ (1 : ℝ), ∃ ρ : E → ℝ,
        Measurable ρ ∧ (∀ u ∈ Ω, 1 / lam ≤ ρ u ∧ ρ u ≤ lam) ∧
          P = (μ₀.restrict Ω).withDensity (fun u ↦ ENNReal.ofReal (ρ u)) := Iff.rfl

/-- Every measure satisfying `HasUniformlyBoundedDensity` is a probability measure. -/
public theorem HasUniformlyBoundedDensity.isProbabilityMeasure {E : Type*} [MeasurableSpace E]
    {P μ₀ : Measure E} {Ω : Set E} (h : HasUniformlyBoundedDensity P μ₀ Ω) :
    IsProbabilityMeasure P := h.1

/-- Any measure satisfying `HasUniformlyBoundedDensity P μ₀ Ω` on measurable `Ω` assigns `0` to
`Ωᶜ`. -/
public theorem HasUniformlyBoundedDensity.measure_compl_eq_zero {E : Type*} [MeasurableSpace E]
    {P μ₀ : Measure E} {Ω : Set E} (h : HasUniformlyBoundedDensity P μ₀ Ω)
    (hΩ : MeasurableSet Ω) : P Ωᶜ = 0 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Against an open-positive reference measure `μ₀`, a measure with uniformly bounded positive
density on an open set `Ω` assigns strictly positive real mass to every nonempty open `Ω ∩ U`. -/
public theorem HasUniformlyBoundedDensity.measureReal_inter_pos {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P μ₀ : Measure E} [μ₀.IsOpenPosMeasure]
    {Ω U : Set E} (h : HasUniformlyBoundedDensity P μ₀ Ω) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hne : (Ω ∩ U).Nonempty) : 0 < P.real (Ω ∩ U) := by
  have := h.isProbabilityMeasure
  obtain ⟨_, hlam, hlam_ge, ρ, _, hρ_bounds, hP_eq⟩ := h
  have hlam_pos : 0 < hlam := zero_lt_one.trans_le hlam_ge
  have hm : MeasurableSet (Ω ∩ U) := (hΩ.inter hU).measurableSet
  have hμ_pos : 0 < μ₀ (Ω ∩ U) := (hΩ.inter hU).measure_pos μ₀ hne
  have hP_pos : 0 < P (Ω ∩ U) := by
    rw [hP_eq, withDensity_apply _ hm, Measure.restrict_restrict hm,
      inter_right_comm Ω U Ω, inter_self]
    calc
      0 < ENNReal.ofReal (1 / hlam) * μ₀ (Ω ∩ U) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos zero_lt_one hlam_pos)).ne' hμ_pos.ne'
      _ = ∫⁻ _ in Ω ∩ U, ENNReal.ofReal (1 / hlam) ∂μ₀ := by simp
      _ ≤ ∫⁻ u in Ω ∩ U, ENNReal.ofReal (ρ u) ∂μ₀ :=
        setLIntegral_mono' hm fun u hu ↦ ENNReal.ofReal_le_ofReal (hρ_bounds u hu.1).1
  exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top P (Ω ∩ U))

end BoundedDensity

/-! ### 2. Single-hop spanning-tree discrete couplings -/

section SingleHopTreeCoupling

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun x ↦ by simp [Set.mem_compl_iff]),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma sum_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (g : ({v}ᶜ : Set V) → ℝ) (f : V → ℝ) (hfg : ∀ x : ({v}ᶜ : Set V), g x = f x.1) :
    ∑ x : ({v}ᶜ : Set V), g x = ∑ x ∈ Finset.univ.erase v, f x :=
  Finset.sum_bij (fun (x : ({v}ᶜ : Set V)) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.1 hb).1⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ hfg x

private lemma leaf_extend_row_sum {V : Type*} [Fintype V] [DecidableEq V] {v u : V} (huv : u ≠ v)
    (w_diag w_out w_in : ℝ) (M' : ({v}ᶜ : Set V) → ({v}ᶜ : Set V) → ℝ) (a : V → ℝ)
    (hrow_v : w_diag + w_out = a v)
    (hM' : ∀ x : ({v}ᶜ : Set V), ∑ y, M' x y = a x.1 - if x = ⟨u, huv⟩ then w_in else 0) (i : V) :
    (∑ j : V, if hi : i = v then (if j = v then w_diag else if j = u then w_out else 0)
      else if hj : j = v then (if i = u then w_in else 0) else M' ⟨i, hi⟩ ⟨j, hj⟩) = a i := by
  let F : V → V → ℝ := fun i j ↦
    if hi : i = v then (if j = v then w_diag else if j = u then w_out else 0)
    else if hj : j = v then (if i = u then w_in else 0) else M' ⟨i, hi⟩ ⟨j, hj⟩
  change ∑ j : V, F i j = a i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ F i j) (Finset.mem_univ v)]
  by_cases hi : i = v
  · subst hi
    have hu_mem : u ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨huv, Finset.mem_univ u⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun j ↦ F i j) hu_mem]
    have h0 : ∑ j ∈ (Finset.univ.erase i).erase u, F i j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hju : j ≠ u := (Finset.mem_erase.1 hj).1
      have hji : j ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      dsimp only [F]; simp only [↓reduceDIte, hji, hju, ↓reduceIte]
    rw [h0, add_zero]; dsimp only [F]; simp only [↓reduceDIte, huv, ↓reduceIte]; exact hrow_v
  · have herase : ∑ j ∈ Finset.univ.erase v, F i j =
        a i - if (⟨i, hi⟩ : ({v}ᶜ : Set V)) = ⟨u, huv⟩ then w_in else 0 := by
      rw [← sum_compl_singleton v (fun y ↦ M' ⟨i, hi⟩ y) (fun j ↦ F i j) fun y ↦ by
        have hy : y.1 ≠ v := y.2; dsimp only [F]; simp only [hi, hy, ↓reduceDIte]]
      exact hM' ⟨i, hi⟩
    have hiu : (⟨i, hi⟩ : ({v}ᶜ : Set V)) = ⟨u, huv⟩ ↔ i = u :=
      ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
    rw [herase]; simp only [F, hi, ↓reduceDIte, hiu]; ring

private lemma exists_isDiscreteCoupling_of_connected_aux :
    ∀ (k : ℕ), 0 < k → ∀ {V : Type*} [Fintype V], Fintype.card V = k →
      ∀ {G : SimpleGraph V}, G.Connected → ∀ {a b : V → ℝ} {S : ℝ},
        0 ≤ S → ∑ x : V, a x = ∑ x : V, b x → ∑ x : V, |b x - a x| ≤ S →
        (∀ x : V, ((k : ℝ) - 1) * S ≤ a x ∧ ((k : ℝ) - 1) * S ≤ b x) →
        ∃ W : V → V → ℝ, IsDiscreteCoupling a b W ∧
          ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0 := by
  intro k hk; induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ n ih =>
    rcases n with _ | m
    · intro V _ hcard _ _ a b _ _ hsum _ hlow
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hcard.le
      have huniv : ∀ x : V, Finset.univ = ({x} : Finset V) :=
        fun x ↦ by ext y; simp [Subsingleton.elim y x]
      have hab : ∀ x : V, a x = b x := fun x ↦ by simpa [huniv x] using hsum
      refine ⟨fun i _ ↦ a i,
        (isDiscreteCoupling_iff _ _ _).2 ⟨fun i _ ↦ by simpa using (hlow i).1,
          fun i ↦ by simp [huniv i], fun j ↦ by simp [huniv j, hab j]⟩,
        fun i j hij _ ↦ False.elim (hij (Subsingleton.elim i j))⟩
    · intro V _ hcard G hG a b S hS hsum hl1 hlow; classical
      -- Step 1: Peel a degree-1 leaf `v` from a spanning tree `T ≤ G` with unique neighbor `u`.
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
      obtain ⟨v, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hadj_vu, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
      have huv : u ≠ v := hadj_vu.ne.symm
      let T' : SimpleGraph ({v}ᶜ : Set V) := T.induce {v}ᶜ
      have hT'_conn : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
      have hcard' : Fintype.card ({v}ᶜ : Set V) = m + 1 := by
        rw [card_compl_singleton, hcard]; omega
      -- Step 2: Construct reduced marginals `a', b'` on `V \ {v}` and verify the invariant.
      let u' : ({v}ᶜ : Set V) := ⟨u, huv⟩
      let w_diag : ℝ := min (a v) (b v)
      let w_vu : ℝ := max (a v - b v) 0
      let w_uv : ℝ := max (b v - a v) 0
      have hk_nn : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hdiag_nn : 0 ≤ w_diag :=
        le_min ((mul_nonneg hk_nn hS).trans (hlow v).1) ((mul_nonneg hk_nn hS).trans (hlow v).2)
      have hrow_v : w_diag + w_vu = a v := by
        dsimp only [w_diag, w_vu]; rcases le_total (a v) (b v) with h | h
        · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
        · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), add_sub_cancel]
      have hcol_v : w_diag + w_uv = b v := by
        dsimp only [w_diag, w_uv]; rcases le_total (a v) (b v) with h | h
        · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), add_sub_cancel]
        · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), add_zero]
      have hw_abs : w_vu + w_uv = |b v - a v| := by
        dsimp only [w_vu, w_uv]; rcases le_total (a v) (b v) with h | h
        · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), zero_add,
            abs_of_nonneg (sub_nonneg.2 h)]
        · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), add_zero,
            abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      have hbv_le_S : |b v - a v| ≤ S :=
        (Finset.single_le_sum (fun x _ ↦ abs_nonneg (b x - a x)) (Finset.mem_univ v)).trans hl1
      let a' : ({v}ᶜ : Set V) → ℝ := fun x ↦ a x.1 - if x = u' then w_uv else 0
      let b' : ({v}ᶜ : Set V) → ℝ := fun x ↦ b x.1 - if x = u' then w_vu else 0
      have hsum' : ∑ x : ({v}ᶜ : Set V), a' x = ∑ x : ({v}ᶜ : Set V), b' x := by
        have ha_split := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ v)).symm
        have hb_split := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v)).symm
        have ha' : ∑ x : ({v}ᶜ : Set V), a' x = (∑ x ∈ Finset.univ.erase v, a x) - w_uv := by
          simp only [a', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [sum_compl_singleton v (fun x ↦ a x.1) a (fun _ ↦ rfl)]
        have hb' : ∑ x : ({v}ᶜ : Set V), b' x = (∑ x ∈ Finset.univ.erase v, b x) - w_vu := by
          simp only [b', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [sum_compl_singleton v (fun x ↦ b x.1) b (fun _ ↦ rfl)]
        linarith
      have hl1' : ∑ x : ({v}ᶜ : Set V), |b' x - a' x| ≤ S := by
        let g : V → ℝ := fun x ↦
          |(b x - if x = u then w_vu else 0) - (a x - if x = u then w_uv else 0)|
        rw [sum_compl_singleton v _ g fun x ↦ by
          have hxu : (x = u') ↔ (x.1 = u) := ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
          simp only [a', b', g, hxu]]
        have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨huv, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase v) g hu_mem]
        have hgu : g u ≤ |b u - a u| + |b v - a v| := by
          have hdiff_u : (b u - w_vu) - (a u - w_uv) = (b u - a u) + (b v - a v) := by linarith
          simpa only [g, ↓reduceIte, hdiff_u] using abs_add_le (b u - a u) (b v - a v)
        have hrest : ∑ x ∈ (Finset.univ.erase v).erase u, g x =
            ∑ x ∈ (Finset.univ.erase v).erase u, |b x - a x| :=
          Finset.sum_congr rfl fun x hx ↦ by simp [g, (Finset.mem_erase.1 hx).1]
        have hfull : |b v - a v| + (|b u - a u| + ∑ x ∈ (Finset.univ.erase v).erase u, |b x - a x|)
            = ∑ x : V, |b x - a x| := by
          rw [Finset.add_sum_erase (Finset.univ.erase v) (fun x ↦ |b x - a x|) hu_mem,
            Finset.add_sum_erase Finset.univ (fun x ↦ |b x - a x|) (Finset.mem_univ v)]
        linarith
      have hlow' : ∀ x : ({v}ᶜ : Set V),
          (((m + 1 : ℕ) : ℝ) - 1) * S ≤ a' x ∧ (((m + 1 : ℕ) : ℝ) - 1) * S ≤ b' x := fun x ↦ by
        have hcast : (((m + 1 : ℕ) : ℝ) - 1) * S = (((m + 2 : ℕ) : ℝ) - 1) * S - S := by
          push_cast; ring
        have hw_vu_nn : 0 ≤ w_vu := le_max_right _ _
        have hw_uv_nn : 0 ≤ w_uv := le_max_right _ _
        have hsub_a : (if x = u' then w_uv else 0) ≤ S := by split_ifs <;> linarith
        have hsub_b : (if x = u' then w_vu else 0) ≤ S := by split_ifs <;> linarith
        exact ⟨by dsimp only [a']; linarith [(hlow x.1).1],
          by dsimp only [b']; linarith [(hlow x.1).2]⟩
      -- Step 3: Extend the inductive coupling `W'` on `V \ {v}` across the single edge `{u, v}`.
      obtain ⟨W', hW'_coup, hW'_adj⟩ := ih (Nat.succ_pos m) hcard' hT'_conn hS hsum' hl1' hlow'
      let W : V → V → ℝ := fun i j ↦
        if hi : i = v then if j = v then w_diag else if j = u then w_vu else 0
        else if hj : j = v then if i = u then w_uv else 0 else W' ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨W, (isDiscreteCoupling_iff _ _ _).2 ⟨fun i j ↦ ?_,
        leaf_extend_row_sum huv w_diag w_vu w_uv W' a hrow_v hW'_coup.sum_snd, fun j ↦ ?_⟩,
        fun i j hij hnot_adj ↦ ?_⟩
      · dsimp only [W]; split_ifs
        exacts [hdiag_nn, le_max_right _ _, le_rfl, le_max_right _ _, le_rfl, hW'_coup.nonneg _ _]
      · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          (leaf_extend_row_sum huv w_diag w_uv w_vu (fun x y ↦ W' y x) b hcol_v hW'_coup.sum_fst j)
        dsimp only [W]; by_cases hi : i = v <;> by_cases hj : j = v <;> simp [hi, hj]
      · dsimp only [W]; split_ifs with hi hjeqv hju hj hiu
        exacts [False.elim (hij (hi.trans hjeqv.symm)),
          by subst hi hju; exact False.elim (hnot_adj (hTG hadj_vu)), rfl,
          by subst hj hiu; exact False.elim (hnot_adj (hTG hadj_vu.symm)), rfl,
          hW'_adj ⟨i, hi⟩ ⟨j, hj⟩ (fun h ↦ hij (congrArg Subtype.val h))
            fun hadj' ↦ hnot_adj (hTG hadj')]

/-- **Single-hop discrete coupling on a connected graph.** Given `0 < M`, a connected simple graph
`G` on `Fin M`, and two probability weight vectors `w₁, w₂` with `w₁ i ≥ p_min > 0` and
`|w₂ i - w₁ i| ≤ p_min / M^2`, there exists a discrete coupling `W` of `w₁` and `w₂` supported
exclusively on the diagonal and edges of `G`. -/
public theorem exists_isDiscreteCoupling_of_connected_graph {M : ℕ} (hM : 0 < M)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) {w₁ w₂ : Fin M → ℝ} (hw₁ : IsWeightVec w₁)
    (hw₂ : IsWeightVec w₂) {p_min : ℝ} (hp : 0 < p_min) (hw₁_ge : ∀ i, p_min ≤ w₁ i)
    (hdiff : ∀ i, |w₂ i - w₁ i| ≤ p_min / ((M : ℝ) ^ 2)) :
    ∃ W : Fin M → Fin M → ℝ, IsDiscreteCoupling w₁ w₂ W ∧
      ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0 := by
  let S : ℝ := p_min / (M : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hS_nn : 0 ≤ S := div_nonneg hp.le hM_pos.le
  have hl1 : ∑ i : Fin M, |w₂ i - w₁ i| ≤ S := calc
    ∑ i : Fin M, |w₂ i - w₁ i| ≤ ∑ _i : Fin M, p_min / ((M : ℝ) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hdiff i
    _ = (M : ℝ) * (p_min / ((M : ℝ) ^ 2)) := by simp
    _ = S := by dsimp only [S]; field_simp [hM_pos.ne']
  have hlow : ∀ i : Fin M, ((M : ℝ) - 1) * S ≤ w₁ i ∧ ((M : ℝ) - 1) * S ≤ w₂ i := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
    · rw [← hM1, Nat.cast_one, sub_self, zero_mul]; exact ⟨hw₁.nonneg i, hw₂.nonneg i⟩
    · have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      have hdiv_le : p_min / ((M : ℝ) ^ 2) ≤ p_min / (M : ℝ) :=
        div_le_div_of_nonneg_left hp.le hM_pos (by nlinarith)
      have hprod : ((M : ℝ) - 1) * S = p_min - p_min / (M : ℝ) := by
        dsimp only [S]; field_simp [hM_pos.ne']
      exact ⟨by linarith [hw₁_ge i, hS_nn], by linarith [(abs_le.1 (hdiff i)).1, hw₁_ge i]⟩
  exact exists_isDiscreteCoupling_of_connected_aux M hM (Fintype.card_fin M) hG hS_nn
    (hw₁.sum_eq_one.trans hw₂.sum_eq_one.symm) hl1 hlow

/-- **Finite-support $\infty$-Wasserstein bound along a connected proximity graph.** Under the
hypotheses of `exists_isDiscreteCoupling_of_connected_graph`, if adjacent support points `x : Fin M
→ X` lie within distance `D ≥ 0`, then `W_∞(finiteProbMeasure x w₁, finiteProbMeasure x w₂) ≤ D`. -/
public theorem wassersteinEDist_top_finiteProbMeasure_le_of_connected_graph {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] {M : ℕ} (hM : 0 < M)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (x : Fin M → X) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {p_min : ℝ} (hp : 0 < p_min)
    (hw₁_ge : ∀ i, p_min ≤ w₁ i) (hdiff : ∀ i, |w₂ i - w₁ i| ≤ p_min / ((M : ℝ) ^ 2))
    {D : ℝ} (hD : 0 ≤ D) (hadj_dist : ∀ i j, G.Adj i j → dist (x i) (x j) ≤ D) :
    TauCeti.wassersteinEDist ⊤ (finiteProbMeasure x w₁) (finiteProbMeasure x w₂) ≤
      ENNReal.ofReal D := by
  obtain ⟨W, hW, hW_zero⟩ :=
    exists_isDiscreteCoupling_of_connected_graph hM hG hw₁ hw₂ hp hw₁_ge hdiff
  let π : Measure (X × X) := discreteCouplingMeasure x x W
  have hmeas : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π :=
    (aemeasurable_discreteCouplingMeasure x x W
      (fun z : X × X ↦ edist z.1 z.2)).aestronglyMeasurable
  refine (TauCeti.wassersteinEDist_le (isCoupling_discreteCouplingMeasure x x hW) ⊤).trans ?_
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_; simp only [eNorm_eq_self]; refine ae_iff.2 ?_
  let B : Set (X × X) := {z | ¬ edist z.1 z.2 ≤ ENNReal.ofReal D}
  change π B = 0
  rw [show π = discreteCouplingMeasure x x W from rfl, discreteCouplingMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hok : i = j ∨ G.Adj i j
  · have hnotB : (x i, x j) ∉ B := by
      simp only [B, mem_ofPred_eq, not_not, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hok.elim (fun h ↦ by subst h; simpa using hD) (hadj_dist i j))
    simp [indicator_of_notMem hnotB]
  · rw [not_or] at hok; simp [hW_zero i j hok.1 hok.2]

end SingleHopTreeCoupling

/-! ### 3. Exponential empirical $W_\infty$ concentration on connected open domains -/

section EmpiricalInfinityConcentration

private lemma card_le_of_separated_in_compact {E : Type*} [PseudoMetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℕ, ∀ {m : ℕ} (f : Fin m → E), (∀ i, f i ∈ K) →
      Pairwise (fun i j ↦ r ≤ dist (f i) (f j)) → m ≤ B := by
  classical
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball (y : E) (r / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hr)⟩
  refine ⟨S.card, fun {m} f hf_mem hf_sep ↦ ?_⟩
  have hex : ∀ i : Fin m, ∃ y : S, f i ∈ Metric.ball (y.1 : E) (r / 2) := fun i ↦ by
    have hcov := hS_cov (hf_mem i); simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨y, hyS, hyb⟩ := hcov; exact ⟨⟨y, hyS⟩, hyb⟩
  choose g hg using hex
  refine (Fintype.card_fin m).symm.trans_le ((Fintype.card_le_of_injective g fun i j hij ↦ ?_).trans
    (Fintype.card_coe S).le)
  by_contra hne
  have h1 : dist (f i) ((g i).1 : E) < r / 2 := Metric.mem_ball.1 (hg i)
  have h2 : dist ((g i).1 : E) (f j) < r / 2 := by
    rw [dist_comm]; exact hij ▸ Metric.mem_ball.1 (hg j)
  exact (hf_sep hne).not_gt
    ((dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves r)))

private lemma exists_separated_net_voronoi_connected {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℕ) (_ : 0 < M) (x : Fin M → E),
      (∀ i, x i ∈ Ω) ∧ (∀ u ∈ Ω, ∃ i, dist u (x i) ≤ r) ∧
      (∀ i, Ω ∩ Metric.ball (x i) (r / 2) ⊆ VariationalAnalysis.canonicalVoronoiCell Ω x i) ∧
      (SimpleGraph.fromRel (fun i j : Fin M ↦ dist (x i) (x j) ≤ 2 * r)).Connected := by
  classical
  -- Step 1: Choose a maximal `r`-separated finite net `x : Fin M → E` in `Ω`.
  obtain ⟨B, hB⟩ := card_le_of_separated_in_compact hΩ_bdd.isCompact_closure hr
  let P_sep : ℕ → Prop := fun m ↦
    ∃ f : Fin m → E, (∀ i, f i ∈ Ω) ∧ Pairwise fun i j ↦ r ≤ dist (f i) (f j)
  obtain ⟨u₀, hu₀⟩ := hΩ_conn.nonempty
  have hP1 : P_sep 1 :=
    ⟨fun _ ↦ u₀, fun _ ↦ hu₀, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  have h1_le_B : 1 ≤ B :=
    let ⟨f₁, hf₁, hs₁⟩ := hP1; hB f₁ (fun i ↦ subset_closure (hf₁ i)) hs₁
  let valid : Finset ℕ := (Finset.range (B + 1)).filter P_sep
  have h1_mem : 1 ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hP1⟩
  let M : ℕ := valid.max' ⟨1, h1_mem⟩
  have hM : 0 < M := Nat.lt_of_lt_of_le zero_lt_one (Finset.le_max' valid 1 h1_mem)
  obtain ⟨x, hx_mem, hx_sep⟩ := (Finset.mem_filter.1 (Finset.max'_mem valid ⟨1, h1_mem⟩)).2
  -- Step 2: Deduce `< r` covering and `r / 2` Voronoi interior balls.
  have hcov_lt : ∀ u ∈ Ω, ∃ i : Fin M, dist u (x i) < r := fun u hu ↦ by
    by_contra hnot; push Not at hnot
    let x' : Fin (M + 1) → E := Fin.snoc x u
    have hx'_mem : ∀ i, x' i ∈ Ω :=
      Fin.lastCases (by simpa [x'] using hu) fun i ↦ by simpa [x'] using hx_mem i
    have hx'_sep : Pairwise fun i j ↦ r ≤ dist (x' i) (x' j) := fun i j hij ↦ by
      refine Fin.lastCases (motive := fun i ↦ i ≠ j → r ≤ dist (x' i) (x' j)) ?_ ?_ i hij
      · intro hnj; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hnj.symm; simpa [x'] using hnot j'
      · intro i' hij'
        refine Fin.lastCases
          (motive := fun j ↦ i'.castSucc ≠ j → r ≤ dist (x' i'.castSucc) (x' j)) ?_ ?_ j hij'
        · intro _; simpa [x', dist_comm] using hnot i'
        · intro j' hij''; simpa [x'] using hx_sep fun h ↦ hij'' (congrArg Fin.castSucc h)
    have hleB : M + 1 ≤ B := hB x' (fun i ↦ subset_closure (hx'_mem i)) hx'_sep
    exact (Finset.le_max' valid (M + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨x', hx'_mem, hx'_sep⟩⟩)).not_gt
      (Nat.lt_succ_self M)
  have hvor : ∀ i : Fin M,
      Ω ∩ Metric.ball (x i) (r / 2) ⊆ VariationalAnalysis.canonicalVoronoiCell Ω x i := by
    intro i u ⟨huΩ, hub⟩; rw [Metric.mem_ball] at hub
    have hlt : ∀ k : Fin M, k ≠ i → dist u (x i) < dist u (x k) := fun k hki ↦ by
      have htri := dist_triangle (x i) u (x k); rw [dist_comm (x i) u] at htri
      linarith [hx_sep hki.symm]
    rw [VariationalAnalysis.mem_canonicalVoronoiCell_iff]
    refine ⟨huΩ, Metric.mem_voronoiCell_iff.2 fun _ ⟨k, hk⟩ ↦ ?_, fun k hki hmem_k ↦
      (hlt k hki.ne).not_ge ((Metric.mem_voronoiCell_iff.1 hmem_k) (x i) ⟨i, rfl⟩)⟩
    subst hk; by_cases hki : k = i; exacts [hki ▸ le_rfl, (hlt k hki).le]
  -- Step 3: Prove connectedness of the `2 * r` proximity graph via connectedness of `Ω`.
  let G : SimpleGraph (Fin M) := SimpleGraph.fromRel (fun i j : Fin M ↦ dist (x i) (x j) ≤ 2 * r)
  have hG_conn : G.Connected := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    refine SimpleGraph.Connected.mk fun i₀ j₀ ↦ ?_; by_contra hnot_reach
    let A : Set (Fin M) := {i | G.Reachable i₀ i}
    let U_A : Set E := ⋃ i ∈ A, Metric.ball (x i) r
    let U_B : Set E := ⋃ j ∈ Aᶜ, Metric.ball (x j) r
    have hΩ_sub : Ω ⊆ U_A ∪ U_B := fun z hz ↦ by
      obtain ⟨k, hkz⟩ := hcov_lt z hz; by_cases hk : k ∈ A
      exacts [Or.inl (mem_iUnion₂.2 ⟨k, hk, Metric.mem_ball.2 hkz⟩),
        Or.inr (mem_iUnion₂.2 ⟨k, hk, Metric.mem_ball.2 hkz⟩)]
    obtain ⟨z, _, hzA, hzB⟩ := hΩ_conn.isPreconnected U_A U_B
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      hΩ_sub ⟨x i₀, hx_mem i₀, mem_iUnion₂.2 ⟨i₀, .refl i₀, Metric.mem_ball_self hr⟩⟩
      ⟨x j₀, hx_mem j₀, mem_iUnion₂.2 ⟨j₀, hnot_reach, Metric.mem_ball_self hr⟩⟩
    obtain ⟨i, hiA, hzi⟩ := mem_iUnion₂.1 hzA; obtain ⟨j, hjB, hzj⟩ := mem_iUnion₂.1 hzB
    have hadj : G.Adj i j := by
      simp only [G, SimpleGraph.fromRel_adj]; refine ⟨fun h ↦ hjB (h ▸ hiA), Or.inl ?_⟩
      have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri
      linarith [Metric.mem_ball.1 hzi, Metric.mem_ball.1 hzj]
    exact hjB (hiA.trans hadj.reachable)
  exact ⟨M, hM, x, hx_mem, fun u hu ↦ let ⟨i, hi⟩ := hcov_lt u hu; ⟨i, hi.le⟩, hvor, hG_conn⟩

private lemma pi_compl_pow_eq_zero {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {Ω : Set E} (hΩ : MeasurableSet Ω) (hP_compl : P Ωᶜ = 0) (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ P) {d : Fin N → E | ¬ ∀ k : Fin N, d k ∈ Ω} = 0 := by
  have hunion : {d : Fin N → E | ¬ ∀ k : Fin N, d k ∈ Ω} =
      ⋃ k : Fin N, (Function.eval k) ⁻¹' Ωᶜ := by ext d; simp
  rw [hunion]; refine nonpos_iff_eq_zero.1 ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_eq_zero fun k _ ↦ ?_).le
  rw [(measurePreserving_eval (fun _ : Fin N ↦ P) k).measure_preimage
    hΩ.compl.nullMeasurableSet, hP_compl]

private lemma uniformProbMeasure_compl_eq_zero {E : Type*} [MeasurableSpace E] {ι : Type*}
    [Fintype ι] {d : ι → E} {Ω : Set E} (hΩ : MeasurableSet Ω) (hd : ∀ k, d k ∈ Ω) :
    uniformProbMeasure d Ωᶜ = 0 := by
  rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hΩ.compl]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hk : d k ∉ Ωᶜ := fun h ↦ h (hd k); simp [indicator_of_notMem hk]

private lemma wassersteinEDist_top_map_le_of_compl_eq_zero {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {T : E → E} (hT : Measurable T) {Ω : Set E} {r : ℝ} (hcompl : μ Ωᶜ = 0)
    (hdist : ∀ u ∈ Ω, dist u (T u) ≤ r) :
    TauCeti.wassersteinEDist ⊤ μ (μ.map T) ≤ ENNReal.ofReal r := by
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hT.aemeasurable ⊤).trans ?_
  rw [eLpNorm_exponent_top (measurable_id'.edist hT).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_iff.2 hcompl] with u hu
  rw [eNorm_eq_self, edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist u hu)

/-- **Exponential empirical $W_\infty$ concentration on bounded connected open sets**
(García Trillos–Slepčev, 2015, qualitative fixed-scale exponential tail regime). On any proper
real normed space `E` with an open-positive Borel reference measure `μ₀`, if `Ω` is bounded,
connected, and open, and `P` has a uniformly bounded positive density on `Ω` with respect to `μ₀`,
then for every `ε > 0` there exist constants `C₁ > 0` and `C₂ > 0` such that
`P^⊗N {d | ofReal ε ≤ W_∞(P, uniformProbMeasure d)} ≤ ofReal (C₁ * exp (-C₂ * N))` for all `N ≥ 1`.
-/
public theorem wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P μ₀ : Measure E} [μ₀.IsOpenPosMeasure] {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_open : IsOpen Ω) (hP : HasUniformlyBoundedDensity P μ₀ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
      (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E | ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ))) := by
  have := hP.isProbabilityMeasure
  -- Step 1: Discretize `Ω` via an `r := ε / 5`-separated net and absorptive Voronoi partition `Q`.
  let r : ℝ := ε / 5
  have hr : 0 < r := by positivity
  obtain ⟨M, hM, x, hx_mem, hcov, hvor_ball, hG_conn⟩ :=
    exists_separated_net_voronoi_connected hΩ_bdd hΩ_conn hr
  let G : SimpleGraph (Fin M) := SimpleGraph.fromRel (fun i j : Fin M ↦ dist (x i) (x j) ≤ 2 * r)
  let V : Fin M → Set E := VariationalAnalysis.canonicalVoronoiCell Ω x
  have hpart := VariationalAnalysis.isVoronoiPartition_canonicalVoronoiCell hM Ω x
  have hV_meas := VariationalAnalysis.measurableSet_canonicalVoronoiCell hΩ_open.measurableSet x
  let i₀ : Fin M := ⟨0, hM⟩
  let Q : Fin M → Set E := fun i ↦ if i = i₀ then V i ∪ Ωᶜ else V i
  have hQ_meas : ∀ i, MeasurableSet (Q i) := fun i ↦ by
    dsimp only [Q]; split_ifs; exacts [(hV_meas i).union hΩ_open.measurableSet.compl, hV_meas i]
  have hQ_disj : Pairwise (Disjoint on Q) := fun i j hij ↦ by
    have hV_disj : Disjoint (V i) (V j) := hpart.pairwise_disjoint hij
    have hVi_sub : Disjoint (V i) Ωᶜ := disjoint_compl_right.mono_left (hpart.subset_support i)
    have hVj_sub : Disjoint Ωᶜ (V j) := disjoint_compl_left.mono_right (hpart.subset_support j)
    dsimp only [onFun, Q]; split_ifs with hi hj
    exacts [False.elim (hij (hi.trans hj.symm)), hV_disj.union_left hVj_sub,
      hV_disj.union_right hVi_sub, hV_disj]
  have hQ_cover : (⋃ i, Q i) = Set.univ := by
    ext u; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hu : u ∈ Ω
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hpart.iUnion_eq.symm ▸ hu)
      refine ⟨i, ?_⟩; dsimp only [Q]; split_ifs; exacts [Or.inl hi, hi]
    · exact ⟨i₀, by simp [Q, hu]⟩
  -- Step 2: Bound quantization error `W_∞(P, T_* P) ≤ r` and minimum cell mass `p_min > 0`.
  let T : E → E := quantizeMap Q x
  have hT_meas : Measurable T := measurable_quantizeMap hQ_meas hQ_disj hQ_cover x
  have hT_dist : ∀ u ∈ Ω, dist u (T u) ≤ r := fun u hu ↦ by
    obtain ⟨i, hiV⟩ := mem_iUnion.1 (hpart.iUnion_eq.symm ▸ hu)
    have hiQ : u ∈ Q i := by dsimp only [Q]; split_ifs; exacts [Or.inl hiV, hiV]
    dsimp only [T]; rw [quantizeMap_of_mem hQ_disj x hiQ]
    exact hpart.dist_le_of_forall_exists hcov hiV
  have hP_compl : P Ωᶜ = 0 := hP.measure_compl_eq_zero hΩ_open.measurableSet
  have hw₁_vec : IsWeightVec (quantizedWeights P Q) :=
    isWeightVec_quantizedWeights hQ_meas hQ_disj (by rw [hQ_cover, compl_univ, measure_empty])
  have hw₁_pos : ∀ i : Fin M, 0 < quantizedWeights P Q i := fun i ↦ by
    have hsub : Ω ∩ Metric.ball (x i) (r / 2) ⊆ Q i :=
      (hvor_ball i).trans (by dsimp only [Q]; split_ifs; exacts [subset_union_left, Subset.rfl])
    have hpos := hP.measureReal_inter_pos hΩ_open Metric.isOpen_ball
      ⟨x i, hx_mem i, Metric.mem_ball_self (half_pos hr)⟩
    rw [quantizedWeights_def, ← Measure.real_def]; exact hpos.trans_le (measureReal_mono hsub)
  have : Nonempty (Fin M) := ⟨i₀⟩
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (quantizedWeights P Q)
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff _).2 fun i _ ↦ hw₁_pos i
  have hw₁_ge : ∀ i : Fin M, p_min ≤ quantizedWeights P Q i :=
    fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let t : ℝ := p_min / ((M : ℝ) ^ 2)
  have ht_pos : 0 < t := div_pos hp_min_pos (by positivity)
  have hb1_P : TauCeti.wassersteinEDist ⊤ P (P.map T) ≤ ENNReal.ofReal r :=
    wassersteinEDist_top_map_le_of_compl_eq_zero P hT_meas hP_compl hT_dist
  have hP_map : P.map T = finiteProbMeasure x (quantizedWeights P Q) :=
    (map_quantizeMap P hQ_meas hQ_disj hQ_cover x).trans
      (quantizedMeasure_eq_finiteProbMeasure P Q x)
  have hadj_dist : ∀ i j : Fin M, G.Adj i j → dist (x i) (x j) ≤ 2 * r := fun i j hadj ↦ by
    simp only [G, SimpleGraph.fromRel_adj] at hadj
    exact hadj.2.elim id fun h ↦ dist_comm (x i) (x j) ▸ h
  -- Step 3: Reduce the tail event to off-support samples `B₀` and cell-frequency deviations `B₁`.
  refine ⟨2 * (M : ℝ), by positivity, 2 * t ^ 2, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le zero_lt_one hN
  let : NeZero N := ⟨hN_pos.ne'⟩
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let cellIdx : E → Fin M := fun u ↦ Classical.choose (mem_iUnion.1 (hQ_cover ▸ mem_univ u))
  have hcell_mem : ∀ u, u ∈ Q (cellIdx u) :=
    fun u ↦ Classical.choose_spec (mem_iUnion.1 (hQ_cover ▸ mem_univ u))
  have hcell_iff : ∀ (u : E) (i : Fin M), cellIdx u = i ↔ u ∈ Q i := fun u i ↦
    ⟨fun h ↦ h ▸ hcell_mem u, fun hui ↦ by
      by_contra hne; exact (hQ_disj hne).le_bot ⟨hcell_mem u, hui⟩⟩
  have hT_eq_comp : T = x ∘ cellIdx := funext fun u ↦ quantizeMap_of_mem hQ_disj x (hcell_mem u)
  let Y : Fin N → (Fin N → E) → Fin M := fun k d ↦ cellIdx (d k)
  let B₀ : Set (Fin N → E) := {d | ¬ ∀ k : Fin N, d k ∈ Ω}
  let f_ind : Fin M → E → ℝ := fun i u ↦ (Q i).indicator 1 u
  let B₁ : Set (Fin N → E) := {d | ∃ i : Fin M,
    (1 : ℝ) * t < |((N : ℝ)⁻¹ * ∑ k : Fin N, f_ind i (d k)) -
      ∫ d' : Fin N → E, f_ind i (d' 0) ∂μN|}
  have hf_mean : ∀ i : Fin M, ∫ d' : Fin N → E, f_ind i (d' 0) ∂μN = quantizedWeights P Q i := by
    intro i
    have hint : Integrable (f_ind i) P :=
      (integrable_indicator_iff (hQ_meas i)).2 (integrableOn_const (hs := measure_ne_top P _))
    rw [integral_comp_eval (μ := fun _ : Fin N ↦ P) hint.aestronglyMeasurable,
      integral_indicator_one (hQ_meas i), Measure.real_def, quantizedWeights_def]
  have hfreq_eq : ∀ (d : Fin N → E) (i : Fin M),
      ProbabilityTheory.empiricalFreq Y d i = (N : ℝ)⁻¹ * ∑ k : Fin N, f_ind i (d k) := fun d i ↦ by
    rw [ProbabilityTheory.empiricalFreq_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if cellIdx (d k) = i then (1 : ℝ) else 0) = (Q i).indicator 1 (d k)
    by_cases hk : d k ∈ Q i <;> simp [hcell_iff, hk]
  have hsub_bad :
      {d : Fin N → E | ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ⊆
        B₀ ∪ B₁ := fun d hd_ge ↦ by
    by_contra hnot_bad; rcases not_or.1 hnot_bad with ⟨hnotB₀, hnotB₁⟩
    simp only [B₀, mem_ofPred_eq, not_not] at hnotB₀
    simp only [B₁, mem_ofPred_eq, one_mul, hf_mean, ← hfreq_eq] at hnotB₁; push Not at hnotB₁
    have heq_emp_map : (uniformProbMeasure d).map T =
        finiteProbMeasure x (ProbabilityTheory.empiricalFreq Y d) := by
      rw [map_uniformProbMeasure d hT_meas, hT_eq_comp]
      have hmap_x := map_finiteProbMeasure id (ProbabilityTheory.empiricalFreq Y d)
        (f := x) (fun s _ ↦ (Set.toFinite (x ⁻¹' s)).measurableSet)
      rwa [ProbabilityTheory.finiteProbMeasure_id_empiricalFreq Y d,
        map_uniformProbMeasure _ (fun s _ ↦ (Set.toFinite (x ⁻¹' s)).measurableSet)] at hmap_x
    have hb2 : TauCeti.wassersteinEDist ⊤ (P.map T) ((uniformProbMeasure d).map T) ≤
        ENNReal.ofReal (2 * r) := by
      rw [hP_map, heq_emp_map]
      exact wassersteinEDist_top_finiteProbMeasure_le_of_connected_graph hM hG_conn x hw₁_vec
        (ProbabilityTheory.isWeightVec_empiricalFreq hN_pos Y d) hp_min_pos hw₁_ge hnotB₁
        (by positivity) hadj_dist
    have hb3 : TauCeti.wassersteinEDist ⊤ ((uniformProbMeasure d).map T) (uniformProbMeasure d) ≤
        ENNReal.ofReal r := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist ⊤]
      exact wassersteinEDist_top_map_le_of_compl_eq_zero (uniformProbMeasure d) hT_meas
        (uniformProbMeasure_compl_eq_zero hΩ_open.measurableSet hnotB₀) hT_dist
    have : IsFiniteMeasure (P.map T) := by rw [hP_map]; infer_instance
    have : IsFiniteMeasure ((uniformProbMeasure d).map T) := by rw [heq_emp_map]; infer_instance
    have htot : TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d) ≤ ENNReal.ofReal (4 * r) := calc
      TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)
          ≤ TauCeti.wassersteinEDist ⊤ P (P.map T) +
              (TauCeti.wassersteinEDist ⊤ (P.map T) ((uniformProbMeasure d).map T) +
                TauCeti.wassersteinEDist ⊤ ((uniformProbMeasure d).map T) (uniformProbMeasure d)) :=
        (TauCeti.wassersteinEDist_triangle measurable_edist le_top P (P.map T) _).trans
          (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist le_top (P.map T)
            ((uniformProbMeasure d).map T) _))
      _ ≤ ENNReal.ofReal r + (ENNReal.ofReal (2 * r) + ENNReal.ofReal r) :=
        add_le_add hb1_P (add_le_add hb2 hb3)
      _ = ENNReal.ofReal (4 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) hr.le, ← ENNReal.ofReal_add hr.le (by positivity)]
        congr 1; ring
    exact (htot.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by dsimp [r]; linarith))).not_ge hd_ge
  -- Step 4: Bound `μN B₀ = 0` and apply uniform Hoeffding to `B₁`.
  have hB₀_zero : μN B₀ = 0 := pi_compl_pow_eq_zero P hΩ_open.measurableSet hP_compl N
  have h_indep : ProbabilityTheory.iIndepFun (fun (k : Fin N) (d : Fin N → E) ↦ d k) μN :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h_ident : ∀ k : Fin N,
      ProbabilityTheory.IdentDistrib (fun d : Fin N → E ↦ d k) (fun d ↦ d 0) μN μN := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := ((measurePreserving_eval (fun _ : Fin N ↦ P) k).map_eq).trans
        (measurePreserving_eval (fun _ : Fin N ↦ P) 0).map_eq.symm }
  have hhoeff := ProbabilityTheory.uniform_hoeffding_finset_tail_le (f := f_ind) h_indep h_ident
    (fun i ↦ measurable_const.indicator (hQ_meas i)) (c_bar := 1)
    (fun i u ↦ by dsimp only [f_ind]; by_cases hu : u ∈ Q i <;> simp [hu]) ht_pos.le
  have hB₁_le : μN B₁ ≤ ENNReal.ofReal (2 * (M : ℝ) * Real.exp (-(2 * t ^ 2) * (N : ℝ))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μN B₁), ← Measure.real_def]
    refine ENNReal.ofReal_le_ofReal (hhoeff.trans_eq ?_)
    simp only [Fintype.card_fin]; congr 2; ring
  exact (measure_mono hsub_bad).trans ((measure_union_le B₀ B₁).trans
    (by rw [hB₀_zero, zero_add]; exact hB₁_le))

/-- **Exponential empirical $W_\infty$ concentration on bounded Lipschitz domains in
$\mathbb{R}^m$.** For any connected bounded Lipschitz domain `Ω ⊆ ℝ^m` and probability measure `P`
with uniformly bounded positive density on `Ω` with respect to Lebesgue volume, empirical
`W_∞(P, uniformProbMeasure d)` concentrates exponentially at every scale `ε > 0`. -/
public theorem wassersteinEDist_top_empirical_exp_tail_of_isBoundedLipschitzDomain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hΩ_lip : IsBoundedLipschitzDomain Ω) (hΩ_conn : IsConnected Ω)
    (hP : HasUniformlyBoundedDensity P volume Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ N ≥ 1,
      (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → EuclideanSpace ℝ (Fin m) |
          ENNReal.ofReal ε ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (N : ℝ))) :=
  wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen
    (isBoundedLipschitzDomain_iff.1 hΩ_lip).1 hΩ_conn hΩ_lip.isOpen hP hε

end EmpiricalInfinityConcentration

/-! ### 4. Parameterized $p = \infty$ calibration radius -/

section CalibrationRadius

/-- **Parameterized $\infty$-Wasserstein calibration radius.** Given a measure `P` on `E`, tail
tolerance `θ : ℝ`, cushion `δ : ℝ`, and sample size `N : ℕ`, `infCalibrationRadius P θ δ N` adds
`δ` to the infimum of thresholds `ε > 0` whose strict empirical `W_∞` upper tail is at most
`ENNReal.ofReal θ`. -/
@[expose]
public def infCalibrationRadius {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (θ δ : ℝ) (N : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
    {d : Fin N → E | ENNReal.ofReal ε < TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ≤
      ENNReal.ofReal θ} + δ

/-- Definitional equation for `PaperLib.MeasureTheory.infCalibrationRadius`. -/
public theorem infCalibrationRadius_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (θ δ : ℝ) (N : ℕ) :
    infCalibrationRadius P θ δ N =
      sInf {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
        {d : Fin N → E | ENNReal.ofReal ε < TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ≤
          ENNReal.ofReal θ} + δ := rfl

private abbrev infCalSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (θ : ℝ) (N : ℕ) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ (Measure.pi fun _ : Fin N ↦ P)
    {d : Fin N → E | ENNReal.ofReal ε < TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ≤
      ENNReal.ofReal θ}

/-- `PaperLib.MeasureTheory.infCalibrationRadius` is strictly positive whenever `0 < δ`. -/
public theorem infCalibrationRadius_pos {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    0 < infCalibrationRadius P θ δ N := by
  rw [infCalibrationRadius_def]
  have hsInf : 0 ≤ sInf (infCalSet P θ N) := Real.sInf_nonneg fun _ hε ↦ hε.1.le
  linarith

private lemma bddBelow_calibrationSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (θ : ℝ) (N : ℕ) : BddBelow (infCalSet P θ N) := ⟨0, fun _ hε ↦ hε.1.le⟩

private lemma nonempty_calibrationSet_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hP_compl : P Ωᶜ = 0) (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    (infCalSet P θ N).Nonempty := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hΩ_norm : ∀ u ∈ Ω, ‖u‖ ≤ R := fun u hu ↦ by
    linarith [mem_closedBall_zero_iff.1 (hR₀ hu), le_max_left R₀ 0]
  refine ⟨2 * R, by positivity, ?_⟩
  have hsub : {d : Fin N → E |
      ENNReal.ofReal (2 * R) < TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} ⊆
      {d : Fin N → E | ¬ ∀ k : Fin N, d k ∈ Ω} := fun d hd_gt hd_all ↦ by
    have := isProbabilityMeasure_uniformProbMeasure d
    have hd_compl := uniformProbMeasure_compl_eq_zero hΩ_meas hd_all
    let π : Measure (E × E) := P.prod (uniformProbMeasure d)
    have hcoup := TauCeti.isCoupling_prod P (uniformProbMeasure d)
    have hprod_compl : π (Ω ×ˢ Ω)ᶜ = 0 := by
      have hcov_compl : (Ω ×ˢ Ω)ᶜ ⊆ (Ωᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Ωᶜ) := fun ⟨u, v⟩ huv ↦ by
        simp only [mem_compl_iff, mem_prod, not_and_or] at huv
        exact huv.imp (fun hu ↦ ⟨hu, mem_univ v⟩) (fun hv ↦ ⟨mem_univ u, hv⟩)
      refine nonpos_iff_eq_zero.1
        ((measure_mono hcov_compl).trans ((measure_union_le _ _).trans ?_))
      rw [hcoup.measure_prod_univ hΩ_meas.compl, hcoup.measure_univ_prod hΩ_meas.compl,
        hP_compl, hd_compl, add_zero]
    have hle : TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d) ≤ ENNReal.ofReal (2 * R) := by
      refine (TauCeti.wassersteinEDist_le hcoup ⊤).trans ?_
      rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_iff.2 hprod_compl] with z hz
      rw [eNorm_eq_self, edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le z.1 z.2).trans
        ((add_le_add (hΩ_norm z.1 hz.1) (hΩ_norm z.2 hz.2)).trans_eq (two_mul R).symm))
    exact hle.not_gt hd_gt
  exact ((measure_mono hsub).trans_eq (pi_compl_pow_eq_zero P hΩ_meas hP_compl N)).trans zero_le

/-- **Finite-sample coverage of `infCalibrationRadius` on bounded supports.** Whenever a
probability measure `P` on a second-countable normed group `E` is concentrated on a bounded
measurable set `Ω` (`P Ωᶜ = 0`), for all `0 < N`, `0 ≤ θ ≤ 1`, and `0 < δ`,
`P^⊗N {d | W_∞(P, uniformProbMeasure d) ≤ ofReal (infCalibrationRadius P θ δ N)} ≥ ofReal (1 - θ)`.
-/
public theorem measure_wassersteinEDist_top_le_infCalibrationRadius {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω) (hP_compl : P Ωᶜ = 0)
    {N : ℕ} (hN : 0 < N) {θ δ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hδ : 0 < δ) :
    ENNReal.ofReal (1 - θ) ≤ (Measure.pi fun _ : Fin N ↦ P)
      {d : Fin N → E |
        TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d) ≤
          ENNReal.ofReal (infCalibrationRadius P θ δ N)} := by
  have hne := nonempty_calibrationSet_of_isBounded P hΩ_bdd hΩ_meas hP_compl θ hN
  obtain ⟨ε₀, hε₀_mem, hε₀_lt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (infCalSet P θ N) < infCalibrationRadius P θ δ N by
      rw [infCalibrationRadius_def]; linarith)
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let G_ev : Set (Fin N → E) :=
    {d | TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d) ≤
      ENNReal.ofReal (infCalibrationRadius P θ δ N)}
  have hcompl_sub : G_evᶜ ⊆
      {d : Fin N → E | ENNReal.ofReal ε₀ < TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} :=
    fun _ hd ↦ (ENNReal.ofReal_le_ofReal hε₀_lt.le).trans_lt (not_le.1 hd)
  have hcompl_le : μN G_evᶜ ≤ ENNReal.ofReal θ :=
    (measure_mono hcompl_sub).trans hε₀_mem.2
  have huniv : (1 : ℝ≥0∞) ≤ μN G_ev + μN G_evᶜ := by
    rw [← measure_univ (μ := μN), ← union_compl_self G_ev]; exact measure_union_le G_ev G_evᶜ
  have hsum_one : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
    (hsum_one.trans_le (huniv.trans (add_le_add le_rfl hcompl_le)))

/-- **Vanishing of `infCalibrationRadius` as $N \to \infty$.** Under the hypotheses of
`wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen`, for any `θ > 0` and any
nonnegative vanishing cushion sequence `δ N → 0`,
`infCalibrationRadius P θ (δ N) N → 0` as `N → ∞`. -/
public theorem tendsto_infCalibrationRadius_zero {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {P μ₀ : Measure E} [μ₀.IsOpenPosMeasure]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) (hΩ_open : IsOpen Ω)
    (hP : HasUniformlyBoundedDensity P μ₀ Ω) {θ : ℝ} (hθ : 0 < θ) {δ : ℕ → ℝ}
    (hδ_nn : ∀ N, 0 ≤ δ N) (hδ_tend : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun N ↦ infCalibrationRadius P θ (δ N) N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨C₁, _, C₂, hC₂, htail⟩ :=
    wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen hΩ_bdd hΩ_conn hΩ_open hP
      (ε := η / 3) (by positivity)
  have hexp_lim : Tendsto (fun N : ℕ ↦ C₁ * Real.exp (-C₂ * (N : ℝ))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun N : ℕ ↦ -C₂ * (N : ℝ)) atTop atBot := by
      simp_rw [neg_mul]
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hC₂ tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hexp_lim.eventually (ge_mem_nhds hθ))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (hδ_tend.eventually (gt_mem_nhds (by positivity : 0 < η / 3)))
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : N ≥ 1 := (le_max_right _ _).trans hN
  have hN_N1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hN
  have hN_N2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hN
  have hsInf_nn : 0 ≤ sInf (infCalSet P θ N) := Real.sInf_nonneg fun _ hε ↦ hε.1.le
  have hsInf_le : sInf (infCalSet P θ N) ≤ η / 3 :=
    csInf_le (bddBelow_calibrationSet P θ N) ⟨by positivity,
      (measure_mono fun _ hd ↦ mem_ofPred.2 (le_of_lt (mem_ofPred.1 hd))).trans
        ((htail N hN1).trans (ENNReal.ofReal_le_ofReal (hN₁ N hN_N1)))⟩
  have hrad_nn : 0 ≤ infCalibrationRadius P θ (δ N) N := by
    rw [infCalibrationRadius_def]; exact add_nonneg hsInf_nn (hδ_nn N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hrad_nn, infCalibrationRadius_def]
  linarith [hN₂ N hN_N2]

/-- **Finite-sample coverage of `infCalibrationRadius` on bounded Lipschitz domains.** -/
public theorem measure_wassersteinEDist_top_le_infCalibrationRadius_of_isBoundedLipschitzDomain
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hΩ_lip : IsBoundedLipschitzDomain Ω) (hP : HasUniformlyBoundedDensity P volume Ω)
    {N : ℕ} (hN : 0 < N) {θ δ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hδ : 0 < δ) :
    ENNReal.ofReal (1 - θ) ≤ (Measure.pi fun _ : Fin N ↦ P)
      {d : Fin N → EuclideanSpace ℝ (Fin m) |
        TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d) ≤
          ENNReal.ofReal (infCalibrationRadius P θ δ N)} := by
  have := hP.isProbabilityMeasure
  exact measure_wassersteinEDist_top_le_infCalibrationRadius P
    (isBoundedLipschitzDomain_iff.1 hΩ_lip).1 hΩ_lip.isOpen.measurableSet
    (hP.measure_compl_eq_zero hΩ_lip.isOpen.measurableSet) hN hθ₀ hθ₁ hδ

/-- **Vanishing of `infCalibrationRadius` on connected bounded Lipschitz domains.** -/
public theorem tendsto_infCalibrationRadius_zero_of_isBoundedLipschitzDomain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hΩ_lip : IsBoundedLipschitzDomain Ω) (hΩ_conn : IsConnected Ω)
    (hP : HasUniformlyBoundedDensity P volume Ω) {θ : ℝ} (hθ : 0 < θ) {δ : ℕ → ℝ}
    (hδ_nn : ∀ N, 0 ≤ δ N) (hδ_tend : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun N ↦ infCalibrationRadius P θ (δ N) N) atTop (𝓝 0) :=
  tendsto_infCalibrationRadius_zero (isBoundedLipschitzDomain_iff.1 hΩ_lip).1 hΩ_conn
    hΩ_lip.isOpen hP hθ hδ_nn hδ_tend

end CalibrationRadius

/-! ### 5. Clopen impossibility, uniform ball densities, and separated-component sharpness -/

section SharpnessAndExamples

/-- **Open-vs-closed impossibility for nonempty bounded Lipschitz domains.** For `m > 0`, no
nonempty subset `Ω ⊆ ℝ^m` can be simultaneously closed and a bounded Lipschitz domain. -/
public theorem not_isClosed_and_isBoundedLipschitzDomain {m : ℕ} (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : Ω.Nonempty) :
    ¬ (IsClosed Ω ∧ IsBoundedLipschitzDomain Ω) := by
  rintro ⟨hclosed, hlip⟩
  have hclopen : IsClopen Ω := ⟨hclosed, hlip.isOpen⟩
  have huniv : Ω = Set.univ := hclopen.eq_univ hΩ
  have hbdd : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin m))) :=
    huniv ▸ (isBoundedLipschitzDomain_iff.1 hlip).1
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let p : EuclideanSpace ℝ (Fin m) := @euclideanSplitJoin m 0 (max R 0 + 1)
  have hp_le : ‖p‖ ≤ R := mem_closedBall_zero_iff.1 (hR (mem_univ p))
  have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_euclideanSplitJoin hm]; simp
  have hnorm : ‖p‖ = max R 0 + 1 := by nlinarith [norm_nonneg p, le_max_right R 0]
  linarith [le_max_left R 0]

/-- Normalized uniform Lebesgue probability measure on an open ball `Metric.ball c r ⊆ ℝ^m`. -/
@[expose]
public def uniformBallProbMeasure {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (volume.restrict (Metric.ball c r)).withDensity
    (fun _ ↦ ENNReal.ofReal (1 / volume.real (Metric.ball c r)))

/-- Definitional equation for `PaperLib.MeasureTheory.uniformBallProbMeasure`. -/
public theorem uniformBallProbMeasure_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    uniformBallProbMeasure c r =
      (volume.restrict (Metric.ball c r)).withDensity
        (fun _ ↦ ENNReal.ofReal (1 / volume.real (Metric.ball c r))) :=
  rfl

/-- Every open Euclidean ball `Metric.ball c r ⊆ ℝ^m` (`r > 0`) carrying its normalized Lebesgue
probability measure satisfies `HasUniformlyBoundedDensity`. -/
public theorem hasUniformlyBoundedDensity_uniformBallProbMeasure {m : ℕ}
    (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    HasUniformlyBoundedDensity (uniformBallProbMeasure c r) volume (Metric.ball c r) := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball c r
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hr⟩
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let v : ℝ := volume.real B
  have hv_pos : 0 < v := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hprob : IsProbabilityMeasure (uniformBallProbMeasure c r) := by
    refine ⟨?_⟩
    rw [uniformBallProbMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ]
    have hv_eq : volume B = ENNReal.ofReal v := (ENNReal.ofReal_toReal hB_fin).symm
    change ENNReal.ofReal (1 / v) * volume B = 1
    rw [hv_eq, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hv_pos.ne',
      ENNReal.ofReal_one]
  refine ⟨hprob, max (max v (1 / v)) 1, le_max_right _ _, fun _ ↦ 1 / v, measurable_const,
    fun _ _ ↦ ⟨one_div_le_one_div_of_le hv_pos ((le_max_left v (1 / v)).trans (le_max_left _ _)),
      (le_max_right v (1 / v)).trans (le_max_left _ _)⟩, uniformBallProbMeasure_def c r⟩

-- Joint non-vacuity check on `Metric.ball 0 1 ⊆ ℝ^3` for all calibration hypotheses.
example {θ : ℝ} (hθ : 0 < θ) :
    IsBoundedLipschitzDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      HasUniformlyBoundedDensity (uniformBallProbMeasure (0 : EuclideanSpace ℝ (Fin 3)) 1) volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Tendsto (fun N : ℕ ↦
        infCalibrationRadius (uniformBallProbMeasure (0 : EuclideanSpace ℝ (Fin 3)) 1)
          θ (1 / ((N : ℝ) + 1)) N) atTop (𝓝 0) := by
  have hlip := isBoundedLipschitzDomain_ball3 0 zero_lt_one
  have hconn : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hdens := hasUniformlyBoundedDensity_uniformBallProbMeasure
    (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
  exact ⟨hlip, hconn, hdens,
    tendsto_infCalibrationRadius_zero_of_isBoundedLipschitzDomain hlip hconn hdens hθ
      (fun N ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat⟩

private lemma le_wassersteinEDist_top_of_separated_component {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {P ν : Measure E} {S Ω : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hS : MeasurableSet S) (hΩ : MeasurableSet Ω) (hν_compl : ν Ωᶜ = 0)
    (hsep : ∀ u ∈ S, ∀ v ∈ Ω, dist u v < δ → v ∈ S) (hmass : ν S < P S) :
    ENNReal.ofReal δ ≤ TauCeti.wassersteinEDist ⊤ P ν := by
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  by_contra hlt; rw [not_le] at hlt
  have hess : eLpNormEssSup (fun z : E × E ↦ edist z.1 z.2) π < ENNReal.ofReal δ :=
    eLpNormEssSup_le_eLpNorm_top.trans_lt hlt
  have hae_dist : ∀ᵐ z ∂π, edist z.1 z.2 < ENNReal.ofReal δ := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : E × E ↦ edist z.1 z.2) (μ := π)] with z hz
    rw [eNorm_eq_self] at hz; exact hz.trans_lt hess
  have hae_supp : ∀ᵐ z ∂π, z.2 ∈ Ω := by
    refine ae_iff.2 ?_
    have heq_s : {z : E × E | z.2 ∉ Ω} = Set.univ ×ˢ Ωᶜ := by ext ⟨_, _⟩; simp
    rw [heq_s, hπ.measure_univ_prod hΩ.compl, hν_compl]
  let N_null : Set (E × E) := {z | ¬ (edist z.1 z.2 < ENNReal.ofReal δ ∧ z.2 ∈ Ω)}
  have hN_zero : π N_null = 0 := ae_iff.1 (hae_dist.and hae_supp)
  have hsub_prod : S ×ˢ Set.univ ⊆ (Set.univ ×ˢ S) ∪ N_null := fun ⟨u, v⟩ ⟨huS, _⟩ ↦ by
    by_cases hgood : edist u v < ENNReal.ofReal δ ∧ v ∈ Ω
    · refine Or.inl ⟨mem_univ u, hsep u huS v hgood.2 ?_⟩; have hd := hgood.1
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hd
    · exact Or.inr hgood
  have hle_mass : P S ≤ ν S := (hπ.measure_prod_univ hS).symm.trans_le
    ((measure_mono hsub_prod).trans ((measure_union_le _ _).trans_eq
      (by rw [hN_zero, add_zero, hπ.measure_univ_prod hS])))
  exact hle_mass.not_gt hmass

/-- **Odd-sample $W_\infty$ lower bound on separated half-mass components.** If a probability
measure `P` on a pseudometric measurable space `E` is concentrated on `A ∪ B`, where `A` and `B`
are measurable sets at pairwise distance at least `δ > 0` and `P A = 1 / 2`, then at every odd
sample size `N = 2 * k + 1`, the empirical $W_\infty$ distance is at least `δ` with product
probability `1`. -/
public theorem measure_wassersteinEDist_top_ge_of_separated_components {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsupp : P (A ∪ B)ᶜ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ u ∈ A, ∀ v ∈ B, δ ≤ dist u v) (hPA : P A = 1 / 2) (k : ℕ) :
    (Measure.pi fun _ : Fin (2 * k + 1) ↦ P)
      {d : Fin (2 * k + 1) → E |
        ENNReal.ofReal δ ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} = 1 := by
  classical
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦ by
    have hle := hsep x hxA x hxB
    rw [dist_self] at hle; linarith
  have hP_union : P (A ∪ B) = 1 := by
    refine le_antisymm prob_le_one ?_
    have huniv : (1 : ℝ≥0∞) ≤ P (A ∪ B) + P (A ∪ B)ᶜ := by
      rw [← measure_univ (μ := P), ← union_compl_self (A ∪ B)]
      exact measure_union_le (A ∪ B) (A ∪ B)ᶜ
    rwa [hsupp, add_zero] at huniv
  have hPB : P B = 1 / 2 := by
    have hsum : (1 / 2 : ℝ≥0∞) + P B = 1 := by
      rw [← hPA, ← measure_union hdisj hB, hP_union]
    have hsum_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      simp [one_div, ENNReal.inv_two_add_inv_two]
    have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    exact le_antisymm
      ((ENNReal.add_le_add_iff_left htop).1 (hsum.trans hsum_half.symm).le)
      ((ENNReal.add_le_add_iff_left htop).1 (hsum_half.trans hsum.symm).le)
  let N : ℕ := 2 * k + 1
  have hN_pos : 0 < N := Nat.succ_pos (2 * k)
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let E_good : Set (Fin N → E) := {d | ∀ j : Fin N, d j ∈ A ∪ B}
  have hΩ_meas : MeasurableSet (A ∪ B) := hA.union hB
  have hcompl0 : μN E_goodᶜ = 0 := by
    have heq_c : E_goodᶜ = {d : Fin N → E | ¬ ∀ j : Fin N, d j ∈ A ∪ B} := by
      ext d; simp [E_good]
    rw [heq_c]; exact pi_compl_pow_eq_zero P hΩ_meas hsupp N
  have hsub_ev : E_good ⊆
      {d : Fin N → E | ENNReal.ofReal δ ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} := by
    intro d hd
    have := isProbabilityMeasure_uniformProbMeasure d
    have hd_compl := uniformProbMeasure_compl_eq_zero hΩ_meas hd
    let F_A : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ d j ∈ A
    let F_B : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ d j ∈ B
    have hAB_disj : Disjoint F_A F_B := Finset.disjoint_left.2 fun j hjA hjB ↦
      hdisj.le_bot ⟨(Finset.mem_filter.1 hjA).2, (Finset.mem_filter.1 hjB).2⟩
    have hAB_union : F_A ∪ F_B = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, F_A, F_B]
      exact hd j
    have hcard_sum : F_A.card + F_B.card = N := by
      have h := Finset.card_union_of_disjoint hAB_disj
      rwa [hAB_union, Finset.card_univ, Fintype.card_fin, eq_comm] at h
    have hmass_lt : ∀ (S : Set E) (F : Finset (Fin N)), MeasurableSet S →
        (∀ j, j ∈ F ↔ d j ∈ S) → P S = 1 / 2 →
        2 * F.card < N → uniformProbMeasure d S < P S := fun S F hS hF hPS hlt_card ↦ by
      rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hS, Fintype.card_fin,
        ← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ d j ∈ S)]
      have h1 : Finset.univ.filter (fun j : Fin N ↦ d j ∈ S) = F := by ext j; simp [hF j]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ d j ∉ S),
          S.indicator (1 : E → ℝ≥0∞) (d j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
      have h3 : ∑ j ∈ F, S.indicator (1 : E → ℝ≥0∞) (d j) = (F.card : ℝ≥0∞) := by
        have hc : ∑ j ∈ F, S.indicator (1 : E → ℝ≥0∞) (d j) = ∑ _j ∈ F, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(hF j).1 hj]
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hPS_ofReal : P S = ENNReal.ofReal (1 / 2) := by
        rw [hPS, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h1, h2, add_zero, h3, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), hPS_ofReal]
      refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
      have hlt_real : (2 : ℝ) * (F.card : ℝ) < (N : ℝ) := by exact_mod_cast hlt_card
      have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
      rw [inv_mul_eq_div, div_lt_div_iff₀ hN_real zero_lt_two]; linarith
    rcases lt_or_gt_of_ne (by omega : 2 * F_A.card ≠ N) with hltA | hgtA
    · exact le_wassersteinEDist_top_of_separated_component hδ hA hΩ_meas hd_compl
        (fun u hu v hv huv ↦ hv.elim id fun hvB ↦ absurd (hsep u hu v hvB) huv.not_ge)
        (hmass_lt A F_A hA (fun j ↦ Finset.mem_filter.trans
          ⟨And.right, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩) hPA hltA)
    · exact le_wassersteinEDist_top_of_separated_component hδ hB hΩ_meas hd_compl
        (fun u hu v hv huv ↦ hv.elim (fun hvA ↦ absurd
          ((hsep v hvA u hu).trans_eq (dist_comm v u)) huv.not_ge) id)
        (hmass_lt B F_B hB (fun j ↦ Finset.mem_filter.trans
          ⟨And.right, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩) hPB (by omega))
  refine le_antisymm prob_le_one ?_
  have huniv : (1 : ℝ≥0∞) ≤ μN E_good + μN E_goodᶜ := by
    rw [← measure_univ (μ := μN), ← union_compl_self E_good]; exact measure_union_le E_good E_goodᶜ
  rw [hcompl0, add_zero] at huniv; exact huniv.trans (measure_mono hsub_ev)

/-- **Disconnected open-domain sharpness.** Connectedness of `Ω` cannot be omitted in
`wassersteinEDist_top_empirical_exp_tail_of_isConnected_isOpen`: there exist a bounded open
disconnected set `Ω ⊆ ℝ` and a probability measure `P` with `HasUniformlyBoundedDensity P volume Ω`
such that `(Measure.pi fun _ : Fin (2 * k + 1) ↦ P) {d | ENNReal.ofReal 1 ≤ W_∞(P, P_N)} = 1`
for every `k : ℕ`. -/
public theorem exists_disconnected_boundedDensity_wassersteinEDist_top_ge_one :
    ∃ (Ω : Set ℝ) (P : Measure ℝ),
      Bornology.IsBounded Ω ∧ IsOpen Ω ∧ ¬ IsConnected Ω ∧
        HasUniformlyBoundedDensity P volume Ω ∧
        ∀ k : ℕ, (Measure.pi fun _ : Fin (2 * k + 1) ↦ P)
          {d : Fin (2 * k + 1) → ℝ |
            ENNReal.ofReal 1 ≤ TauCeti.wassersteinEDist ⊤ P (uniformProbMeasure d)} = 1 := by
  let I₁ : Set ℝ := Set.Ioo 0 1
  let I₂ : Set ℝ := Set.Ioo 2 3
  let Ω : Set ℝ := I₁ ∪ I₂
  let P : Measure ℝ := (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2))
  have hdisj : Disjoint I₁ I₂ := Set.disjoint_left.2 fun _ hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  have hvol : volume Ω = 2 := by
    rw [show Ω = I₁ ∪ I₂ from rfl, measure_union hdisj measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo]; norm_num
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [show P = (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
      Measure.restrict_apply_univ, hvol, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdens : HasUniformlyBoundedDensity P volume Ω :=
    ⟨hprob, 2, by norm_num, fun _ ↦ 1 / 2, measurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      rfl⟩
  have hbdd : Bornology.IsBounded Ω :=
    Metric.isBounded_Icc (0 : ℝ) 3 |>.subset fun _ hu ↦
      hu.elim (fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hopen : IsOpen Ω := isOpen_Ioo.union isOpen_Ioo
  have hnot_conn : ¬ IsConnected Ω := fun hconn ↦ by
    obtain ⟨z, _, hz1, hz2⟩ := hconn.isPreconnected I₁ I₂ isOpen_Ioo isOpen_Ioo Subset.rfl
      ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    linarith [hz1.2, hz2.1]
  have hPI₁ : P I₁ = 1 / 2 := by
    rw [show P = (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2)) from rfl,
      withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left subset_union_left, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hsep : ∀ u ∈ I₁, ∀ v ∈ I₂, (1 : ℝ) ≤ dist u v := fun u hu v hv ↦ by
    rw [Real.dist_eq, abs_of_neg (by linarith [hu.2, hv.1])]; linarith [hu.2, hv.1]
  refine ⟨Ω, P, hbdd, hopen, hnot_conn, hdens, fun k ↦
    measure_wassersteinEDist_top_ge_of_separated_components measurableSet_Ioo measurableSet_Ioo
      (hdens.measure_compl_eq_zero hopen.measurableSet) zero_lt_one hsep hPI₁ k⟩

end SharpnessAndExamples

end PaperLib.MeasureTheory

end
