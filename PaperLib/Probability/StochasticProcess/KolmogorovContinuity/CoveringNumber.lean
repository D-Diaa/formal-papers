/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.MetricSpace.CoveringExponent

import PaperLib.Combinatorics.ExtremalGraphTheory.GreedySpanner
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.MetricSpace.Holder

/-!
# Metric Kolmogorov–Chentsov Continuity via Covering Numbers and Greedy Spanners

This module establishes the metric Kolmogorov–Chentsov continuity theorem for stochastic processes
indexed by bounded metric spaces of finite covering dimension `D` (Krätschmer–Urusov, 2023). The
proof combines greedy `(2k - 1)`-spanners and Moore's edge bound
(`PaperLib.Combinatorics.ExtremalGraphTheory.GreedySpanner`) with multiscale spanner chaining
over minimal `2⁻¹ ^ m`-nets of the index space `T`: applying the Kolmogorov condition and
Borel–Cantelli along sparse spanner edges and inter-level vertical links yields a coordinatewise
measurable modification whose paths are simultaneously `γ`-Hölder continuous for every
`γ ∈ (0, (q - D) / p)`.

## Main declarations

* `Metric.HasCoveringExponent.of_coveringNumber_le_Ioc`: converts a covering-number growth bound
  on `(0, 1]` for a bounded set into `Metric.HasCoveringExponent`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_of_hasCoveringExponent`,
  `ProbabilityTheory.IsKolmogorovProcess.exists_holderModification_of_hasCoveringExponent`:
  existence of a coordinatewise measurable continuous modification simultaneously `γ`-Hölder for
  all `0 < γ < (q - D) / p`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_of_compact`,
  `ProbabilityTheory.IsKolmogorovProcess.exists_holderModification_of_compact`: compact metric
  space specialization from `(0, 1]` covering-number bounds.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Metric

/-- **Covering Exponent from `(0, 1]` Bound**: if a bounded set `A` in a pseudometric space has
covering number bounded by `c * ε ^ (-D)` on `(0, 1]` for constants `c > 0` and `D > 0`, then `A`
satisfies `Metric.HasCoveringExponent A (ENNReal.ofReal (c * (max 1 (Metric.diam A)) ^ D)) D`. -/
theorem HasCoveringExponent.of_coveringNumber_le_Ioc {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA_bdd : Bornology.IsBounded A) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hcov : ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      (Metric.coveringNumber ε.toNNReal A : ℝ≥0∞) ≤ ENNReal.ofReal (c * ε ^ (-D))) :
    HasCoveringExponent A (ENNReal.ofReal (c * (max 1 (Metric.diam A)) ^ D)) D where
  ediam_lt_top := hA_bdd.ediam_ne_top.lt_top
  coveringNumber_le ε hε := by
    let M : ℝ := max 1 (Metric.diam A)
    have hM_ge : 1 ≤ M := le_max_left 1 (Metric.diam A)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
    rcases eq_or_ne ε 0 with rfl | hε0
    · have hpos_mul : 0 < c * M ^ D := mul_pos hc (Real.rpow_pos_of_pos hM_pos D)
      rw [ENNReal.coe_zero, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hD,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_mul).ne']
      exact le_top
    · have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε0)
      have hMD : (1 : ℝ) ≤ M ^ D := Real.one_le_rpow hM_ge hD.le
      have hof_eq (r : ℝ) (hr : 0 < r) :
          ENNReal.ofReal (c * M ^ D) * ((ENNReal.ofReal r)⁻¹) ^ D =
            ENNReal.ofReal (c * M ^ D * r ^ (-D)) := by
        rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
          ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hr.le, Real.rpow_neg hr.le]
      by_cases hε_le : ε ≤ 1
      · have hmem : (ε : ℝ) ∈ Set.Ioc 0 1 := ⟨hε_pos, hε_le⟩
        have h0 := hcov (ε : ℝ) hmem
        simp only [Real.toNNReal_coe] at h0
        refine h0.trans ?_
        rw [← ENNReal.ofReal_coe_nnreal (p := ε), hof_eq (ε : ℝ) hε_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, mul_comm (M ^ D), ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hMD
      · have h1_le : (1 : ℝ) < (ε : ℝ) := lt_of_not_ge (by exact_mod_cast hε_le)
        have h1 : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ Metric.coveringNumber 1 A :=
          mod_cast Metric.coveringNumber_anti (le_of_lt (by exact_mod_cast h1_le))
        have hcov1 := hcov 1 ⟨zero_lt_one, le_rfl⟩
        simp only [Real.toNNReal_one, Real.one_rpow, mul_one] at hcov1
        have hε_diam : (ε : ℝ) ≤ M := by
          have hd : (ε : ℝ) ≤ Metric.diam A := by
            change (ε : ℝ) ≤ (Metric.ediam A).toReal
            simpa using ENNReal.toReal_mono hA_bdd.ediam_ne_top hε
          exact hd.trans (le_max_right 1 (Metric.diam A))
        have hratio : (1 : ℝ) ≤ (M / (ε : ℝ)) ^ D :=
          Real.one_le_rpow ((one_le_div hε_pos).mpr hε_diam) hD.le
        have hr_le : c ≤ c * M ^ D * (ε : ℝ) ^ (-D) := by
          have hdiv : M ^ D * (ε : ℝ) ^ (-D) = (M / (ε : ℝ)) ^ D := by
            rw [Real.div_rpow hM_pos.le hε_pos.le, div_eq_mul_inv, Real.rpow_neg hε_pos.le]
          rw [mul_assoc, hdiv]
          exact le_mul_of_one_le_right hc.le hratio
        refine h1.trans (hcov1.trans ?_)
        rw [← ENNReal.ofReal_coe_nnreal (p := ε), hof_eq (ε : ℝ) hε_pos]
        exact ENNReal.ofReal_le_ofReal hr_le

end Metric

namespace ProbabilityTheory

section CoveringChaining

private noncomputable def coveringSeqExp (p q D : ℝ) (n : ℕ) : ℝ≥0 :=
  ((q - D) / p * ((n : ℝ) + 1) / ((n : ℝ) + 2)).toNNReal

private lemma coveringSeqExp_pos {p q D : ℝ} (hp : 0 < p) (hDq : D < q) (n : ℕ) :
    0 < coveringSeqExp p q D n :=
  have : 0 < q - D := sub_pos.mpr hDq
  Real.toNNReal_pos.mpr (by positivity)

private lemma coe_coveringSeqExp_lt {p q D : ℝ} (hp : 0 < p) (hDq : D < q) (n : ℕ) :
    (coveringSeqExp p q D n : ℝ) < (q - D) / p := by
  have h1 : 0 < (q - D) / p := div_pos (sub_pos.mpr hDq) hp
  rw [coveringSeqExp, Real.coe_toNNReal _ (by positivity)]
  have hn : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left hn h1,
    show (q - D) / p * ((n : ℝ) + 1) / ((n : ℝ) + 2) =
      (q - D) / p * (((n : ℝ) + 1) / ((n : ℝ) + 2)) by ring]

private lemma exists_le_coveringSeqExp {p q D : ℝ} (hp : 0 < p) (hDq : D < q)
    {γ : ℝ≥0} (hγ : (γ : ℝ) < (q - D) / p) : ∃ n : ℕ, γ ≤ coveringSeqExp p q D n := by
  have htop : 0 < (q - D) / p := div_pos (sub_pos.mpr hDq) hp
  have hgap : 0 < (q - D) / p - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨n, hn⟩ := exists_nat_gt (((q - D) / p) / ((q - D) / p - (γ : ℝ)))
  refine ⟨n, ?_⟩
  rw [← NNReal.coe_le_coe, coveringSeqExp, Real.coe_toNNReal _ (by positivity),
    le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  nlinarith [(div_lt_iff₀ hgap).mp hn, γ.coe_nonneg]

private lemma coveringNumber_two_inv_le {T : Type*} [PseudoMetricSpace T]
    {c : ℝ≥0} {D : ℝ} (hcov : Metric.HasCoveringExponent (Set.univ : Set T) c D)
    (hD₀ : 0 ≤ D) (m : ℕ) :
    ((Metric.coveringNumber ((2⁻¹ : ℝ≥0) ^ m) (Set.univ : Set T)).toNat : ℝ) ≤
      max 1 (c : ℝ) * (2 : ℝ) ^ (D * m) := by
  let r : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ m
  have hr_ne : r ≠ 0 := by positivity
  have hlt_top : Metric.coveringNumber r (Set.univ : Set T) < ⊤ :=
    hcov.coveringNumber_lt_top hr_ne ENNReal.coe_ne_top hD₀
  have hcov_r : (Metric.coveringNumber r (Set.univ : Set T) : ℝ≥0∞) ≤
      ENNReal.ofReal (max 1 (c : ℝ) * (2 : ℝ) ^ (D * m)) := by
    by_cases hdiam : (r : ℝ≥0∞) ≤ Metric.ediam (Set.univ : Set T)
    · refine (hcov.coveringNumber_le r hdiam).trans ?_
      have hr_eq : ((r : ℝ≥0∞))⁻¹ ^ D = ENNReal.ofReal ((2 : ℝ) ^ (D * m)) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := r)]
        dsimp only [r]
        push_cast
        rw [← ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (by positivity))]
        congr 1
        rw [inv_pow, inv_inv, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
          mul_comm]
      rw [hr_eq, ← ENNReal.ofReal_coe_nnreal (p := c),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    · have hle1 : (Metric.coveringNumber r (Set.univ : Set T) : ℝ≥0∞) ≤ 1 :=
        mod_cast Metric.coveringNumber_le_one_of_ediam_le (not_le.mp hdiam).le
      refine hle1.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (D * m) :=
        Real.one_le_rpow one_le_two (mul_nonneg hD₀ (Nat.cast_nonneg m))
      calc
        (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ max 1 (c : ℝ) * (2 : ℝ) ^ (D * m) :=
          mul_le_mul (le_max_left 1 _) hpow1 zero_le_one (by positivity)
  cases hcn : Metric.coveringNumber r (Set.univ : Set T) with
  | top => simp [hcn] at hlt_top
  | coe k =>
    rw [hcn] at hcov_r
    simp only [ENat.toNat_natCast, ENat.toENNReal_coe] at hcov_r ⊢
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov_r
    rw [ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ max 1 (c : ℝ) * (2 : ℝ) ^ (D * m))] at htoReal
    exact htoReal

private lemma measure_dist_gt_le_of_kolmogorov {T Ω E : Type*}
    [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoMetricSpace E]
    {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0} (hX : IsKolmogorovProcess X P p q M)
    {a b : T} {R δ : ℝ} (hR : 0 ≤ R) (hab : dist a b ≤ R) (hδ : 0 < δ) :
    P {ω | δ < dist (X a ω) (X b ω)} ≤
      ENNReal.ofReal (M * R ^ q * δ ^ (-p)) := by
  have hp := hX.p_pos
  have hq := hX.q_pos
  set ε : ℝ≥0∞ := ENNReal.ofReal δ
  have hεp_ne_zero : ε ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top).ne'
  have hεp_ne_top : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hsub : {ω | δ < dist (X a ω) (X b ω)} ⊆ {ω | ε ^ p ≤ edist (X a ω) (X b ω) ^ p} :=
    fun ω hω ↦ ENNReal.rpow_le_rpow (edist_dist (X a ω) (X b ω) ▸ ENNReal.ofReal_le_ofReal hω.le)
      hp.le
  have hmk : P {ω | δ < dist (X a ω) (X b ω)} ≤
      (∫⁻ ω, edist (X a ω) (X b ω) ^ p ∂P) / ε ^ p :=
    (measure_mono hsub).trans
      (meas_ge_le_lintegral_div (hX.measurable_edist.aemeasurable.pow_const p) hεp_ne_zero
        hεp_ne_top)
  have hed : edist a b ^ q ≤ ENNReal.ofReal (R ^ q) := by
    rw [edist_dist, ← ENNReal.ofReal_rpow_of_nonneg hR hq.le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) hq.le
  have hkol : ∫⁻ ω, edist (X a ω) (X b ω) ^ p ∂P ≤ (M : ℝ≥0∞) * ENNReal.ofReal (R ^ q) :=
    (hX.kolmogorovCondition a b).trans (by gcongr)
  have hεp_inv : (ε ^ p)⁻¹ = ENNReal.ofReal (δ ^ (-p)) := by
    rw [ENNReal.ofReal_rpow_of_pos hδ, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ p),
      ← Real.rpow_neg hδ.le]
  refine hmk.trans ((ENNReal.div_le_div_right hkol (ε ^ p)).trans_eq ?_)
  rw [div_eq_mul_inv, hεp_inv, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul M.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]

/-- **Metric Kolmogorov–Chentsov Continuity Theorem (Covering-Exponent Form)**: let `(T, d)` be a
pseudometric space whose universe has covering exponent `D ≥ 0` with constant `c : ℝ≥0`, and let
`(E, d_E)` be a complete Borel metric space. If a stochastic process `X : T → Ω → E` satisfies
`IsAEKolmogorovProcess X P p q M` with `D < q`, then `X` admits a coordinatewise measurable
modification `Y : T → Ω → E` whose sample paths are everywhere continuous and simultaneously
`γ`-Hölder continuous for every `0 < (γ : ℝ) < (q - D) / p`. -/
theorem IsAEKolmogorovProcess.exists_holderModification_of_hasCoveringExponent
    {T Ω E : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} {p q : ℝ} {M c : ℝ≥0} {D : ℝ}
    (hX : IsAEKolmogorovProcess X P p q M)
    (hcov : Metric.HasCoveringExponent (Set.univ : Set T) c D)
    (hD₀ : 0 ≤ D) (hDq : D < q) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - D) / p →
        MemHolder γ (fun t : T ↦ Y t ω) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨X, fun t ↦ (hT.elim t), IsModification.refl P X,
      fun _ ↦ continuous_of_discreteTopology, fun _ _ _ _ ↦ ⟨0, HolderWith.of_isEmpty⟩⟩
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, fun _ _ _ ↦ Subsingleton.measurableSet, IsModification.refl P X,
      fun ω ↦ (hΩ.elim ω), fun ω ↦ (hΩ.elim ω)⟩
  let Z : T → Ω → E := hX.mk X
  have hZ : IsKolmogorovProcess Z P p q M := hX.IsKolmogorovProcess_mk
  have hp : 0 < p := hZ.p_pos
  let x₀ : E := Z (Classical.arbitrary T) (Classical.arbitrary Ω)
  -- Fix a multiscale sequence of finite minimal `2⁻¹ ^ m`-covers and projections `proj m`.
  have hcov_fin (m : ℕ) : Metric.coveringNumber ((2⁻¹ : ℝ≥0) ^ m) (Set.univ : Set T) ≠ ⊤ :=
    hcov.coveringNumber_ne_top (by positivity) ENNReal.coe_ne_top hD₀
  let S : ℕ → Finset T := fun m ↦
    (Metric.finite_minimalCover (ε := (2⁻¹ : ℝ≥0) ^ m) (A := Set.univ)).toFinset
  have hS_cover (m : ℕ) (t : T) : ∃ y ∈ S m, dist t y ≤ (2⁻¹ : ℝ) ^ m := by
    have hmc := Metric.isCover_minimalCover (hcov_fin m) (x := t) (Set.mem_univ t)
    obtain ⟨y, hy, hyed⟩ := hmc
    refine ⟨y, (Set.Finite.mem_toFinset _).mpr hy, ?_⟩
    change edist t y ≤ ((2⁻¹ : ℝ≥0) ^ m : ℝ≥0∞) at hyed
    have hcast : ((2⁻¹ : ℝ≥0) ^ m : ℝ≥0∞) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _), NNReal.coe_inv]
      norm_num
    rw [edist_dist, hcast] at hyed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyed
  have hS_card (m : ℕ) : ((S m).card : ℝ) ≤ max 1 (c : ℝ) * (2 : ℝ) ^ (D * m) := by
    have henc :
        ((S m).card : ENat) = Metric.coveringNumber ((2⁻¹ : ℝ≥0) ^ m) (Set.univ : Set T) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
        Metric.encard_minimalCover (hcov_fin m)]
    have hcard_eq : (S m).card =
        (Metric.coveringNumber ((2⁻¹ : ℝ≥0) ^ m) (Set.univ : Set T)).toNat := by
      rw [← henc, ENat.toNat_natCast]
    simpa [hcard_eq] using coveringNumber_two_inv_le hcov hD₀ m
  let proj : (m : ℕ) → T → S m := fun m t ↦
    ⟨Classical.choose (hS_cover m t), (Classical.choose_spec (hS_cover m t)).1⟩
  have hproj_dist (m : ℕ) (t : T) : dist t (proj m t).1 ≤ (2⁻¹ : ℝ) ^ m :=
    (Classical.choose_spec (hS_cover m t)).2
  -- For each exponent index `n`, select spanner parameter `kₙ` and spanners `Hₙ m`.
  have hgap_ex (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧
      D * (1 + 1 / (k : ℝ)) < q - p * (coveringSeqExp p q D n : ℝ) := by
    have hγ_lt : (coveringSeqExp p q D n : ℝ) < (q - D) / p := coe_coveringSeqExp_lt hp hDq n
    have hpos_gap : 0 < q - p * (coveringSeqExp p q D n : ℝ) - D := by
      linarith [(lt_div_iff₀ hp).mp hγ_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt (D / (q - p * (coveringSeqExp p q D n : ℝ) - D))
    refine ⟨max 1 k, le_max_left 1 k, ?_⟩
    have hk_pos : (0 : ℝ) < (max 1 k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hk_gt : D / (q - p * (coveringSeqExp p q D n : ℝ) - D) < (max 1 k : ℕ) :=
      hk.trans_le (Nat.cast_le.mpr (le_max_right 1 k))
    have hDdiv : D / (max 1 k : ℕ) < q - p * (coveringSeqExp p q D n : ℝ) - D :=
      (div_lt_iff₀ hk_pos).mpr (by nlinarith [(div_lt_iff₀ hpos_gap).mp hk_gt])
    linarith [show D * (1 + 1 / ((max 1 k : ℕ) : ℝ)) = D + D / (max 1 k : ℕ) by ring]
  let k : ℕ → ℕ := fun n ↦ Classical.choose (hgap_ex n)
  have hk_pos (n : ℕ) : 1 ≤ k n := (Classical.choose_spec (hgap_ex n)).1
  have hk_gap (n : ℕ) : D * (1 + 1 / (k n : ℝ)) < q - p * (coveringSeqExp p q D n : ℝ) :=
    (Classical.choose_spec (hgap_ex n)).2
  let G_prox : (m : ℕ) → SimpleGraph (S m) := fun m ↦
    { Adj := fun u v ↦ u ≠ v ∧ dist u.1 v.1 ≤ 3 * (2⁻¹ : ℝ) ^ m
      symm := ⟨fun u v ⟨hne, hd⟩ ↦ ⟨hne.symm, by rw [dist_comm]; exact hd⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hspan_ex (n m : ℕ) := SimpleGraph.exists_spanner_le_of_pos (G_prox m) (hk_pos n)
  let H : ℕ → (m : ℕ) → SimpleGraph (S m) := fun n m ↦ Classical.choose (hspan_ex n m)
  have hH_le (n m : ℕ) : H n m ≤ G_prox m := (Classical.choose_spec (hspan_ex n m)).1
  have hH_egirth (n m : ℕ) : (2 * k n + 1 : ℕ∞) ≤ (H n m).egirth :=
    (Classical.choose_spec (hspan_ex n m)).2.1
  have hH_walk (n m : ℕ) {u v : S m} (huv : (G_prox m).Adj u v) :
      ∃ w : (H n m).Walk u v, w.length ≤ 2 * k n - 1 :=
    (Classical.choose_spec (hspan_ex n m)).2.2 u v huv
  -- Define bad events for each `(n, m)` and verify Borel–Cantelli summability.
  let badEdge (n m : ℕ) : Set Ω :=
    ⋃ (u : S m) (v : S m) (_ : (H n m).Adj u v),
      {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) < dist (Z u.1 ω) (Z v.1 ω)}
  let badVert (n m : ℕ) : Set Ω :=
    ⋃ (u : S (m + 1)),
      {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) <
        dist (Z u.1 ω) (Z (proj m u.1).1 ω)}
  have hmeas_dist (a b : T) : Measurable (fun ω ↦ dist (Z a ω) (Z b ω)) := by
    simp_rw [dist_edist]
    exact hZ.measurable_edist.ennreal_toReal
  have hmeas_badEdge (n m : ℕ) : MeasurableSet (badEdge n m) :=
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt measurable_const (hmeas_dist u.1 v.1)
  have hmeas_badVert (n m : ℕ) : MeasurableSet (badVert n m) :=
    MeasurableSet.iUnion fun u ↦ measurableSet_lt measurable_const (hmeas_dist u.1 (proj m u.1).1)
  have htsum_lt_top (n : ℕ) : (∑' m : ℕ, P (badEdge n m ∪ badVert n m)) < ∞ := by
    let γ : ℝ≥0 := coveringSeqExp p q D n
    let kn : ℕ := k n
    let expk : ℝ := 1 + 1 / (kn : ℝ)
    let gap : ℝ := q - p * (γ : ℝ) - D * expk
    have hgap_pos : 0 < gap := sub_pos.mpr (hk_gap n)
    let ratio : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ gap)
    have hratio_lt : ratio < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hgap_pos)
    let C₀ : ℝ := max 1 (c : ℝ)
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_left 1 _)
    let A : ℝ≥0∞ := ENNReal.ofReal
      ((4 * C₀ ^ expk + C₀ * (2 : ℝ) ^ D) * ((M : ℝ) * 3 ^ q))
    have hA_lt : A < ∞ := ENNReal.ofReal_lt_top
    have hlevel (m : ℕ) : P (badEdge n m ∪ badVert n m) ≤ A * ratio ^ m := by
      have hed_pair (u v : S m) (huv : (H n m).Adj u v) :
          P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) < dist (Z u.1 ω) (Z v.1 ω)} ≤
            ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) := by
        have hdist_uv : dist u.1 v.1 ≤ 3 * (2⁻¹ : ℝ) ^ m := (hH_le n m huv).2
        refine (measure_dist_gt_le_of_kolmogorov hZ (by positivity) hdist_uv
          (by positivity)).trans_eq ?_
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2⁻¹ : ℝ) m,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        simp only [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]
        congr 3
        ring
      have hbadEdge_le : P (badEdge n m) ≤
          ((Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card : ℝ≥0∞) *
            ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) := by
        have hsub : badEdge n m ⊆
            ⋃ e ∈ (Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2),
              {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) < dist (Z e.1.1 ω) (Z e.2.1 ω)} := by
          intro ω hω
          simp only [badEdge, mem_iUnion, mem_ofPred_eq] at hω
          obtain ⟨u, v, huv, hdist⟩ := hω
          exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) hdist
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        calc
          ∑ e ∈ Finset.univ.filter (fun e : S m × S m ↦ (H n m).Adj e.1 e.2),
              P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) < dist (Z e.1.1 ω) (Z e.2.1 ω)}
              ≤ ∑ _ ∈ Finset.univ.filter (fun e : S m × S m ↦ (H n m).Adj e.1 e.2),
                  ENNReal.ofReal
                    ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) :=
            Finset.sum_le_sum fun e he ↦ hed_pair e.1 e.2 (Finset.mem_filter.mp he).2
          _ = _ := by simp [nsmul_eq_mul]
      have hcard_pairs :
          ((Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card : ℝ) ≤
            4 * C₀ ^ expk * (2 : ℝ) ^ (D * expk * m) := by
        have hsum_deg :
            (Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card =
              2 * (H n m).edgeFinset.card := by
          rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (H n m)]
          have hpair_eq :
              (Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card =
                ∑ u : S m, (Finset.univ.filter fun v : S m ↦ (H n m).Adj u v).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) (fun e he ↦ ?_)
              (fun a _ b _ hab ↦ by cases a; cases b; simp_all)
              (fun ⟨u, v⟩ huv ↦ ⟨(u, v), ?_, rfl⟩)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              simp [he]
            · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at huv
              simp [huv]
          rw [hpair_eq]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext v
          simp [SimpleGraph.mem_neighborFinset]
        have hmoore :=
          SimpleGraph.card_edgeFinset_le_of_le_egirth (H n m) (hk_pos n) (hH_egirth n m)
        have hS_le : (Fintype.card (S m) : ℝ) ≤ C₀ * (2 : ℝ) ^ (D * m) := by
          simpa [Fintype.card_coe] using hS_card m
        have h2_le_pow : (Fintype.card (S m) : ℝ) ≤
            (Fintype.card (S m) : ℝ) ^ expk := by
          rcases eq_or_ne (Fintype.card (S m)) 0 with h0 | hne
          · have hexpk_ne : expk ≠ 0 := by dsimp [expk]; positivity
            simp [h0, Real.zero_rpow hexpk_ne]
          · have h1 : (1 : ℝ) ≤ Fintype.card (S m) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
            have hexp_ge : 1 ≤ expk := le_add_of_nonneg_right (by positivity)
            exact Real.self_le_rpow_of_one_le h1 hexp_ge
        have hSm_pow : (Fintype.card (S m) : ℝ) ^ expk ≤ C₀ ^ expk * (2 : ℝ) ^ (D * expk * m) := by
          calc
            (Fintype.card (S m) : ℝ) ^ expk ≤ (C₀ * (2 : ℝ) ^ (D * m)) ^ expk :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le (by dsimp [expk]; positivity)
            _ = C₀ ^ expk * ((2 : ℝ) ^ (D * m)) ^ expk :=
              Real.mul_rpow hC₀_pos.le (by positivity)
            _ = C₀ ^ expk * (2 : ℝ) ^ (D * expk * m) := by
              rw [← Real.rpow_mul zero_le_two]
              congr 2; ring
        have hC₀_pow_ge : 1 ≤ C₀ ^ expk :=
          Real.one_le_rpow (le_max_left 1 _) (by dsimp [expk]; positivity)
        have hcalc : 2 * ((H n m).edgeFinset.card : ℝ) ≤
            4 * C₀ ^ expk * (2 : ℝ) ^ (D * expk * m) := by
          linarith
        have hcast :
            ((Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card : ℝ) =
              2 * ((H n m).edgeFinset.card : ℝ) := by
          exact_mod_cast hsum_deg
        linarith
      have hbadVert_le : P (badVert n m) ≤
          ((S (m + 1)).card : ℝ≥0∞) *
            ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) := by
        refine (measure_iUnion_le _).trans ?_
        have hterm (u : S (m + 1)) :
            P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) < dist (Z u.1 ω) (Z (proj m u.1).1 ω)} ≤
              ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) := by
          have hdu : dist u.1 (proj m u.1).1 ≤ 3 * (2⁻¹ : ℝ) ^ m := by
            have := hproj_dist m u.1
            linarith [show (2⁻¹ : ℝ) ^ m ≥ 0 by positivity]
          refine (measure_dist_gt_le_of_kolmogorov hZ (by positivity) hdu
            (by positivity)).trans_eq ?_
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2⁻¹ : ℝ) m,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          simp only [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]
          congr 3
          ring
        calc
          ∑' u : S (m + 1),
              P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) < dist (Z u.1 ω) (Z (proj m u.1).1 ω)}
              ≤ ∑' _ : S (m + 1),
                  ENNReal.ofReal
                    ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) :=
            tsum_le_tsum hterm
          _ = _ := by simp
      have hS1_le : ((S (m + 1)).card : ℝ) ≤ C₀ * (2 : ℝ) ^ D * (2 : ℝ) ^ (D * expk * m) := by
        have hbase := hS_card (m + 1)
        have h2pow : (2 : ℝ) ^ (D * ((m + 1 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ D * (2 : ℝ) ^ (D * expk * m) := by
          have hexp : D * ((m + 1 : ℕ) : ℝ) ≤ D + D * expk * m := by
            have : D * (m : ℝ) ≤ D * expk * m := by
              have hexp_ge : 1 ≤ expk := le_add_of_nonneg_right (by positivity)
              calc
                D * (m : ℝ) = D * 1 * m := by ring
                _ ≤ D * expk * m := by gcongr
            push_cast; linarith
          calc
            (2 : ℝ) ^ (D * ((m + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (D + D * expk * m) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp
            _ = (2 : ℝ) ^ D * (2 : ℝ) ^ (D * expk * m) := Real.rpow_add zero_lt_two _ _
        calc
          ((S (m + 1)).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (D * ((m + 1 : ℕ) : ℝ)) := hbase
          _ ≤ C₀ * ((2 : ℝ) ^ D * (2 : ℝ) ^ (D * expk * m)) :=
            mul_le_mul_of_nonneg_left h2pow hC₀_pos.le
          _ = C₀ * (2 : ℝ) ^ D * (2 : ℝ) ^ (D * expk * m) := by ring
      have hcomb :
          (P (badEdge n m ∪ badVert n m)) ≤ P (badEdge n m) + P (badVert n m) :=
        measure_union_le _ _
      refine hcomb.trans ((add_le_add hbadEdge_le hbadVert_le).trans ?_)
      rw [← add_mul]
      have hnat_add :
          ((Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card : ℝ≥0∞) +
            ((S (m + 1)).card : ℝ≥0∞) ≤
            ENNReal.ofReal ((4 * C₀ ^ expk + C₀ * (2 : ℝ) ^ D) * (2 : ℝ) ^ (D * expk * m)) := by
        rw [← Nat.cast_add, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
      have hmul_le :
          (((Finset.univ.filter fun e : S m × S m ↦ (H n m).Adj e.1 e.2).card : ℝ≥0∞) +
              ((S (m + 1)).card : ℝ≥0∞)) *
              ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) ≤
            ENNReal.ofReal ((4 * C₀ ^ expk + C₀ * (2 : ℝ) ^ D) * (2 : ℝ) ^ (D * expk * m)) *
              ENNReal.ofReal ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) := by
        gcongr
      refine hmul_le.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hpow_eq : ratio ^ m = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((m : ℝ) * gap)) := by
        rw [← ENNReal.ofReal_pow (by positivity),
          ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ gap) m, ← Real.rpow_mul (by norm_num), mul_comm gap]
      dsimp only [A]
      rw [hpow_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2_eq : (2 : ℝ) ^ (D * expk * m) = (2⁻¹ : ℝ) ^ (-(D * expk * m)) := by
        rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
      rw [h2_eq, show (4 * C₀ ^ expk + C₀ * (2 : ℝ) ^ D) * (2⁻¹ : ℝ) ^ (-(D * expk * m)) *
            ((M : ℝ) * 3 ^ q * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) =
          (4 * C₀ ^ expk + C₀ * (2 : ℝ) ^ D) * ((M : ℝ) * 3 ^ q) *
            ((2⁻¹ : ℝ) ^ (-(D * expk * m)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * (γ : ℝ)))) by ring,
        ← Real.rpow_add (by norm_num)]
      congr 2
      simp only [gap]; ring
    refine (tsum_le_tsum hlevel).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hA_lt (tsum_geometric_lt_top.mpr hratio_lt)
  -- Define measurable full-measure good sets `G n` and `G_all`.
  let G : ℕ → Set Ω := fun n ↦ {ω : Ω | ∀ᶠ m in atTop, ω ∉ badEdge n m ∪ badVert n m}
  have hG_meas (n : ℕ) : MeasurableSet (G n) := by
    have heq : G n = ⋃ m₀ : ℕ, ⋂ m : ℕ, {ω : Ω | m₀ ≤ m → ω ∉ badEdge n m ∪ badVert n m} := by
      ext ω
      simp [G, eventually_atTop]
    rw [heq]
    refine MeasurableSet.iUnion fun m₀ ↦ MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : m₀ ≤ m
    · simp only [hm, true_implies]
      exact ((hmeas_badEdge n m).union (hmeas_badVert n m)).compl
    · simp only [hm, false_implies, ofPred_true, MeasurableSet.univ]
  have hG_ae (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ G n := ae_eventually_notMem (htsum_lt_top n).ne
  let G_all : Set Ω := ⋂ n : ℕ, G n
  have hGall_meas : MeasurableSet G_all := MeasurableSet.iInter hG_meas
  have hGall_ae : ∀ᵐ ω ∂P, ω ∈ G_all := by
    simp only [G_all, mem_iInter, ae_all_iff]
    exact hG_ae
  -- Deterministic spanner chaining on `ω ∈ G n`.
  have hchain_n (n : ℕ) {ω : Ω} (hω : ω ∈ G n) :
      ∃ m₀ : ℕ, (∀ m ≥ m₀,
          (∀ u v : S m, (H n m).Adj u v →
            dist (Z u.1 ω) (Z v.1 ω) ≤ (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ))) ∧
          (∀ u : S (m + 1),
            dist (Z u.1 ω) (Z (proj m u.1).1 ω) ≤
              (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)))) := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hω
    refine ⟨m₀, fun m hm ↦ ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      exact hm₀ m hm (Or.inl (mem_iUnion₂.mpr ⟨u, v, mem_iUnion.mpr ⟨huv, hgt⟩⟩))
    · by_contra hgt
      push Not at hgt
      exact hm₀ m hm (Or.inr (mem_iUnion.mpr ⟨u, hgt⟩))
  have hwalk_dist {n m : ℕ} {ω : Ω} {γ : ℝ≥0}
      (hedge : ∀ u v : S m, (H n m).Adj u v →
        dist (Z u.1 ω) (Z v.1 ω) ≤ (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)))
      {u v : S m} (w : (H n m).Walk u v) :
      dist (Z u.1 ω) (Z v.1 ω) ≤ (w.length : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
    induction w with
    | nil => simp
    | @cons a b c hab q ih =>
      calc
        dist (Z a.1 ω) (Z c.1 ω) ≤ dist (Z a.1 ω) (Z b.1 ω) + dist (Z b.1 ω) (Z c.1 ω) :=
          dist_triangle _ _ _
        _ ≤ (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
            (q.length : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) :=
          add_le_add (hedge a b hab) ih
        _ = ((SimpleGraph.Walk.cons hab q).length : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
          simp [SimpleGraph.Walk.length_cons]; ring
  have hstep_cauchy {n : ℕ} {ω : Ω} (hω : ω ∈ G n) :
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : T,
        dist (Z (proj m t).1 ω) (Z (proj (m + 1) t).1 ω) ≤
          (2 * (k n : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by
    obtain ⟨m₀, hm₀⟩ := hchain_n n hω
    refine ⟨m₀, fun m hm t ↦ ?_⟩
    rcases hm₀ m hm with ⟨hedge, hvert⟩
    let u₁ : S m := proj m (proj (m + 1) t).1
    let u₀ : S m := proj m t
    have hdu : dist u₁.1 u₀.1 ≤ 3 * (2⁻¹ : ℝ) ^ m := by
      have d1 : dist u₁.1 (proj (m + 1) t).1 ≤ (2⁻¹ : ℝ) ^ m := by
        rw [dist_comm]; exact hproj_dist m (proj (m + 1) t).1
      have d2 : dist (proj (m + 1) t).1 t ≤ (2⁻¹ : ℝ) ^ (m + 1) := by
        rw [dist_comm]; exact hproj_dist (m + 1) t
      have d3 : dist t u₀.1 ≤ (2⁻¹ : ℝ) ^ m := hproj_dist m t
      have hhalf : (2⁻¹ : ℝ) ^ (m + 1) ≤ (2⁻¹ : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      linarith [dist_triangle u₁.1 (proj (m + 1) t).1 u₀.1,
        dist_triangle (proj (m + 1) t).1 t u₀.1]
    have hspan_dist :
        dist (Z u₁.1 ω) (Z u₀.1 ω) ≤
          ((2 * k n - 1 : ℕ) : ℝ) *
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by
      by_cases heq : u₁ = u₀
      · rw [heq, dist_self]; positivity
      · obtain ⟨w, hwlen⟩ := hH_walk n m ⟨heq, hdu⟩
        refine (hwalk_dist hedge w).trans ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwlen) (by positivity)
    have hvert_dist :
        dist (Z u₁.1 ω) (Z (proj (m + 1) t).1 ω) ≤
          (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by
      rw [dist_comm]; exact hvert (proj (m + 1) t)
    calc
      dist (Z u₀.1 ω) (Z (proj (m + 1) t).1 ω)
          ≤ dist (Z u₀.1 ω) (Z u₁.1 ω) + dist (Z u₁.1 ω) (Z (proj (m + 1) t).1 ω) :=
        dist_triangle _ _ _
      _ = dist (Z u₁.1 ω) (Z u₀.1 ω) + dist (Z u₁.1 ω) (Z (proj (m + 1) t).1 ω) := by
        rw [dist_comm (Z u₀.1 ω)]
      _ ≤ ((2 * k n - 1 : ℕ) : ℝ) *
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) +
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) :=
        add_le_add hspan_dist hvert_dist
      _ = (((2 * k n - 1 : ℕ) : ℝ) + 1) *
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by ring
      _ ≤ (2 * (k n : ℝ)) *
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hk1 : 1 ≤ k n := hk_pos n
        have : ((2 * k n - 1 : ℕ) : ℝ) + 1 = 2 * (k n : ℝ) := by
          have : 2 * k n - 1 + 1 = 2 * k n := by omega
          exact_mod_cast this
        linarith
  -- Uniform Cauchyness on `G 0` yields convergence of `Z (proj m t).1 ω` everywhere on `G_all`.
  have hconv_of_G0 {ω : Ω} (hω : ω ∈ G 0) (t : T) :
      ∃ z : E, Tendsto (fun m ↦ Z (proj m t).1 ω) atTop (𝓝 z) := by
    obtain ⟨m₀, hm₀⟩ := hstep_cauchy hω
    let γ₀ : ℝ := (coveringSeqExp p q D 0 : ℝ)
    have hγ₀_pos : 0 < γ₀ := coveringSeqExp_pos hp hDq 0
    have hr_lt : (2⁻¹ : ℝ) ^ γ₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ₀_pos
    have hbound (m : ℕ) (hm : m₀ ≤ m) :
        dist (Z (proj m t).1 ω) (Z (proj (m + 1) t).1 ω) ≤
          (2 * (k 0 : ℝ)) * ((2⁻¹ : ℝ) ^ γ₀) ^ m := by
      refine (hm₀ m hm t).trans_eq ?_
      rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ γ₀) m, ← Real.rpow_mul (by norm_num), mul_comm γ₀]
    refine cauchySeq_tendsto_of_complete ?_
    have h_shift : CauchySeq (fun m ↦ Z (proj (m + m₀) t).1 ω) := by
      refine cauchySeq_of_le_geometric ((2⁻¹ : ℝ) ^ γ₀)
        ((2 * (k 0 : ℝ)) * ((2⁻¹ : ℝ) ^ γ₀) ^ m₀) hr_lt fun m ↦ ?_
      have hidx : m + m₀ + 1 = m + 1 + m₀ := by omega
      have hb := hbound (m + m₀) (Nat.le_add_left m₀ m)
      rw [hidx] at hb
      refine hb.trans_eq ?_
      rw [pow_add]
      ring
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h_shift ε hε
    refine ⟨N + m₀, fun m hm n hn ↦ ?_⟩
    have hval {a b : ℕ} (h : a = b) : (proj a t).1 = (proj b t).1 := h ▸ rfl
    have hlt := hN (m - m₀) (by omega) (n - m₀) (by omega)
    rw [hval (Nat.sub_add_cancel (by omega)), hval (Nat.sub_add_cancel (by omega))] at hlt
    exact hlt
  -- Define the simultaneous modification `Y`.
  let Y : T → Ω → E := fun t ω ↦
    if hω : ω ∈ G_all then Classical.choose (hconv_of_G0 (mem_iInter.mp hω 0) t) else x₀
  have hY_tendsto {ω : Ω} (hω : ω ∈ G_all) (t : T) :
      Tendsto (fun m ↦ Z (proj m t).1 ω) atTop (𝓝 (Y t ω)) := by
    dsimp only [Y]
    split_ifs
    exact Classical.choose_spec (hconv_of_G0 (mem_iInter.mp hω 0) t)
  have hY_meas (t : T) : Measurable (Y t) := by
    let fn (m : ℕ) (ω : Ω) : E := if ω ∈ G_all then Z (proj m t).1 ω else x₀
    have hfn (m : ℕ) : Measurable (fn m) :=
      Measurable.ite hGall_meas (hZ.measurable (proj m t).1) measurable_const
    refine measurable_of_tendsto_metrizable hfn (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G_all
    · have hfn_eq : (fun m ↦ fn m ω) = (fun m ↦ Z (proj m t).1 ω) :=
        funext fun m ↦ by simp [fn, hω]
      rw [hfn_eq]
      exact hY_tendsto hω t
    · have hfn_eq : (fun m ↦ fn m ω) = fun _ ↦ x₀ :=
        funext fun m ↦ by simp [fn, hω]
      have hY_eq : Y t ω = x₀ := by simp [Y, hω]
      rw [hfn_eq, hY_eq]
      exact tendsto_const_nhds
  have htail_bound {n : ℕ} {ω : Ω} (hω_all : ω ∈ G_all) :
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : T,
        dist (Y t ω) (Z (proj m t).1 ω) ≤
          (2 * (k n : ℝ) / (1 - (2⁻¹ : ℝ) ^ (coveringSeqExp p q D n : ℝ))) *
            (2⁻¹ : ℝ) ^ ((m : ℝ) * (coveringSeqExp p q D n : ℝ)) := by
    obtain ⟨m₀, hm₀⟩ := hstep_cauchy (mem_iInter.mp hω_all n)
    let γn : ℝ := (coveringSeqExp p q D n : ℝ)
    have hγn_pos : 0 < γn := coveringSeqExp_pos hp hDq n
    let r : ℝ := (2⁻¹ : ℝ) ^ γn
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγn_pos
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    refine ⟨m₀, fun m hm t ↦ ?_⟩
    have hpartial (N : ℕ) :
        dist (Z (proj m t).1 ω) (Z (proj (m + N) t).1 ω) ≤
          (2 * (k n : ℝ) / (1 - r)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) := by
      have htri : dist (Z (proj m t).1 ω) (Z (proj (m + N) t).1 ω) ≤
          ∑ j ∈ Finset.range N, dist (Z (proj (m + j) t).1 ω) (Z (proj (m + j + 1) t).1 ω) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ← add_assoc m N 1]
          linarith [dist_triangle (Z (proj m t).1 ω) (Z (proj (m + N) t).1 ω)
            (Z (proj (m + N + 1) t).1 ω)]
      have hsum_term :
          ∑ j ∈ Finset.range N, dist (Z (proj (m + j) t).1 ω) (Z (proj (m + j + 1) t).1 ω) ≤
            ∑ j ∈ Finset.range N, (2 * (k n : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) * r ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ (hm₀ (m + j) (by omega) t).trans_eq ?_
        have hj : (2⁻¹ : ℝ) ^ ((((m + j : ℕ) : ℝ)) * γn) =
            (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) * r ^ j := by
          push_cast
          rw [add_mul, Real.rpow_add (by norm_num), ← Real.rpow_natCast r j]
          congr 1
          dsimp only [r]
          rw [← Real.rpow_mul (by norm_num), mul_comm γn]
        rw [hj]; ring
      have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt.ne]
        have hrN : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
        rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          have : r - 1 = -(1 - r) := by ring
          have : r ^ N - 1 = -(1 - r ^ N) := by ring
          rw [‹r ^ N - 1 = _›, ‹r - 1 = _›, neg_div_neg_eq]]
        exact div_le_div_of_nonneg_right (sub_le_self 1 hrN) h1r.le
      calc
        dist (Z (proj m t).1 ω) (Z (proj (m + N) t).1 ω)
            ≤ ∑ j ∈ Finset.range N, (2 * (k n : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) * r ^ j :=
          htri.trans hsum_term
        _ = (2 * (k n : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) * ∑ j ∈ Finset.range N, r ^ j := by
          rw [← Finset.mul_sum]
        _ ≤ (2 * (k n : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (2 * (k n : ℝ) / (1 - r)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * γn) := by ring
    have hlim_dist :
        Tendsto (fun N : ℕ ↦ dist (Z (proj m t).1 ω) (Z (proj (m + N) t).1 ω)) atTop
          (𝓝 (dist (Z (proj m t).1 ω) (Y t ω))) :=
      tendsto_const_nhds.dist
        ((hY_tendsto hω_all t).comp ((tendsto_add_atTop_nat m).congr (fun N ↦ Nat.add_comm N m)))
    rw [dist_comm]
    exact le_of_tendsto hlim_dist (Eventually.of_forall hpartial)
  -- Establish simultaneous Hölder bounds on `Y · ω`.
  obtain ⟨B_diam_nn, hB_diam⟩ : ∃ B : ℝ≥0, ∀ x y : T, edist x y ≤ B := by
    have hlt := hcov.ediam_lt_top
    refine ⟨(Metric.ediam (Set.univ : Set T)).toNNReal, fun x y ↦ ?_⟩
    exact (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)).trans
      (ENNReal.coe_toNNReal hlt.ne).ge
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - D) / p) :
      MemHolder γ (fun t : T ↦ Y t ω) := by
    by_cases hω : ω ∈ G_all
    · obtain ⟨n, hn⟩ := exists_le_coveringSeqExp hp hDq hγ
      let γn : ℝ≥0 := coveringSeqExp p q D n
      have hγn_pos : (0 : ℝ) < γn := coveringSeqExp_pos hp hDq n
      obtain ⟨m_ch, hm_ch⟩ := hchain_n n (mem_iInter.mp hω n)
      obtain ⟨m_tl, hm_tl⟩ := htail_bound (n := n) hω
      let m₁ : ℕ := max m_ch m_tl
      let C_tail : ℝ := 2 * (k n : ℝ) / (1 - (2⁻¹ : ℝ) ^ (γn : ℝ))
      have hr_lt : (2⁻¹ : ℝ) ^ (γn : ℝ) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) hγn_pos
      have hC_tail_nn : 0 ≤ C_tail := div_nonneg (by positivity) (sub_pos.mpr hr_lt).le
      let K_short : ℝ := (2 * C_tail + (2 * (k n : ℝ) - 1)) * (2 : ℝ) ^ (γn : ℝ)
      have hK_short_nn : 0 ≤ K_short := by
        dsimp [K_short]
        have hk1 : (1 : ℝ) ≤ k n := Nat.one_le_cast.mpr (hk_pos n)
        exact mul_nonneg (by linarith) (by positivity)
      have hshort {s t : T} (hst : dist s t < (2⁻¹ : ℝ) ^ m₁) :
          dist (Y s ω) (Y t ω) ≤ K_short * dist s t ^ (γn : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := s) (y := t)) with h0 | hpos
        · have hdist0 (m : ℕ) (hm : m₁ ≤ m) :
              dist (Z (proj m s).1 ω) (Z (proj m t).1 ω) ≤
                ((2 * k n - 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) := by
            by_cases heq : proj m s = proj m t
            · rw [heq, dist_self]; positivity
            · have hdu : dist (proj m s).1 (proj m t).1 ≤ 3 * (2⁻¹ : ℝ) ^ m := by
                have d1 : dist (proj m s).1 s ≤ (2⁻¹ : ℝ) ^ m := by
                  rw [dist_comm]; exact hproj_dist m s
                have d2 : dist t (proj m t).1 ≤ (2⁻¹ : ℝ) ^ m := hproj_dist m t
                linarith [dist_triangle (proj m s).1 s (proj m t).1,
                  dist_triangle s t (proj m t).1, h0.symm, show (2⁻¹ : ℝ) ^ m ≥ 0 by positivity]
              obtain ⟨w, hwlen⟩ := hH_walk n m ⟨heq, hdu⟩
              exact (hwalk_dist (hm_ch m (le_trans (le_max_left _ _) hm)).1 w).trans
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwlen) (by positivity))
          have hlim0 :
              Tendsto (fun m ↦ dist (Z (proj m s).1 ω) (Z (proj m t).1 ω)) atTop
                (𝓝 (dist (Y s ω) (Y t ω))) :=
            (hY_tendsto hω s).dist (hY_tendsto hω t)
          have hbound_0 :
              Tendsto (fun m : ℕ ↦ ((2 * k n - 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)))
                atTop (𝓝 0) := by
            have hpow : Tendsto (fun m : ℕ ↦ ((2⁻¹ : ℝ) ^ (γn : ℝ)) ^ m) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
            simpa [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (γn : ℝ)),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              mul_comm (γn : ℝ), mul_zero] using hpow.const_mul ((2 * k n - 1 : ℕ) : ℝ)
          have hd0 : dist (Y s ω) (Y t ω) ≤ 0 :=
            le_of_tendsto_of_tendsto hlim0 hbound_0 (eventually_atTop.mpr ⟨m₁, hdist0⟩)
          have hzero : dist (Y s ω) (Y t ω) = 0 := le_antisymm hd0 dist_nonneg
          rw [hzero]
          positivity
        · have hlim_pow : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
            have h0 : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            exact h0.comp (tendsto_add_atTop_nat 1)
          have hex_m : ∃ m : ℕ, ¬ dist s t < (2⁻¹ : ℝ) ^ (m + 1) := by
            obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_pow).2 (dist s t) hpos)
            exact ⟨m, not_lt_of_gt (hm m le_rfl)⟩
          let m : ℕ := Nat.find hex_m
          have hm_ge : m₁ ≤ m := by
            by_contra hlt
            have hmlt : m < m₁ := Nat.lt_of_not_ge hlt
            have hpow_le : (2⁻¹ : ℝ) ^ m₁ ≤ (2⁻¹ : ℝ) ^ (m + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            exact absurd (hst.trans_le hpow_le) (Nat.find_spec hex_m)
          have hm_lo : (2⁻¹ : ℝ) ^ (m + 1) ≤ dist s t := not_lt.mp (Nat.find_spec hex_m)
          have hm_hi : dist s t < (2⁻¹ : ℝ) ^ m := by
            by_cases hm0 : m = 0
            · rw [hm0, pow_zero]
              exact hst.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
            · have hpred : m - 1 < m := Nat.pred_lt hm0
              have hlt := not_not.mp (Nat.find_min hex_m hpred)
              simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)] using hlt
          have hdu : dist (proj m s).1 (proj m t).1 ≤ 3 * (2⁻¹ : ℝ) ^ m := by
            have d1 : dist (proj m s).1 s ≤ (2⁻¹ : ℝ) ^ m := by rw [dist_comm]; exact hproj_dist m s
            have d2 : dist t (proj m t).1 ≤ (2⁻¹ : ℝ) ^ m := hproj_dist m t
            linarith [dist_triangle (proj m s).1 s (proj m t).1, dist_triangle s t (proj m t).1]
          have hmid : dist (Z (proj m s).1 ω) (Z (proj m t).1 ω) ≤
              ((2 * k n - 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) := by
            by_cases heq : proj m s = proj m t
            · rw [heq, dist_self]; positivity
            · obtain ⟨w, hwlen⟩ := hH_walk n m ⟨heq, hdu⟩
              exact (hwalk_dist (hm_ch m (le_trans (le_max_left _ _) hm_ge)).1 w).trans
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwlen) (by positivity))
          have hs_tl : dist (Y s ω) (Z (proj m s).1 ω) ≤
              C_tail * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) :=
            hm_tl m (le_trans (le_max_right _ _) hm_ge) s
          have ht_tl : dist (Y t ω) (Z (proj m t).1 ω) ≤
              C_tail * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) :=
            hm_tl m (le_trans (le_max_right _ _) hm_ge) t
          have htri_y : dist (Y s ω) (Y t ω) ≤
              (2 * C_tail + ((2 * k n - 1 : ℕ) : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) := by
            have htri1 := dist_triangle (Y s ω) (Z (proj m s).1 ω) (Y t ω)
            have htri2 := dist_triangle (Z (proj m s).1 ω) (Z (proj m t).1 ω) (Y t ω)
            rw [dist_comm (Z (proj m t).1 ω) (Y t ω)] at htri2
            linarith
          have hpow_cmp : (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) ≤
              (2 : ℝ) ^ (γn : ℝ) * dist s t ^ (γn : ℝ) := by
            have h1 : (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γn : ℝ)) ≤ dist s t ^ (γn : ℝ) := by
              rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
              exact Real.rpow_le_rpow (by positivity) hm_lo hγn_pos.le
            have h2 : (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) =
                (2 : ℝ) ^ (γn : ℝ) * (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γn : ℝ)) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.rpow_add (by norm_num),
                show (2 : ℝ) ^ (γn : ℝ) *
                    ((2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) * (2⁻¹ : ℝ) ^ (γn : ℝ)) =
                  ((2 : ℝ) ^ (γn : ℝ) * (2⁻¹ : ℝ) ^ (γn : ℝ)) *
                    (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) by ring,
                ← Real.mul_rpow zero_le_two (by norm_num), mul_inv_cancel₀ two_ne_zero,
                Real.one_rpow, one_mul]
            rw [h2]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hkn_le : ((2 * k n - 1 : ℕ) : ℝ) ≤ 2 * (k n : ℝ) - 1 := by
            have hk1 : 1 ≤ k n := hk_pos n
            have : (2 * k n - 1 + 1 : ℕ) = 2 * k n := by omega
            have : ((2 * k n - 1 : ℕ) : ℝ) + 1 = 2 * (k n : ℝ) := by exact_mod_cast this
            linarith
          have hcoef : (2 * C_tail + ((2 * k n - 1 : ℕ) : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) ≤
              K_short * dist s t ^ (γn : ℝ) := by
            calc
              (2 * C_tail + ((2 * k n - 1 : ℕ) : ℝ)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ))
                  ≤ (2 * C_tail + (2 * (k n : ℝ) - 1)) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γn : ℝ)) := by
                gcongr
              _ ≤ (2 * C_tail + (2 * (k n : ℝ) - 1)) *
                    ((2 : ℝ) ^ (γn : ℝ) * dist s t ^ (γn : ℝ)) := by
                refine mul_le_mul_of_nonneg_left hpow_cmp ?_
                have hk1 : (1 : ℝ) ≤ k n := Nat.one_le_cast.mpr (hk_pos n)
                linarith
              _ = K_short * dist s t ^ (γn : ℝ) := by dsimp [K_short]; ring
          exact htri_y.trans hcoef
      let B_net : ℝ := ∑ u ∈ (S m₁).attach, dist (Z u.1 ω) x₀
      have hB_net_nn : 0 ≤ B_net := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hlong (s t : T) : dist (Y s ω) (Y t ω) ≤ 2 * (C_tail + B_net) := by
        have hpt (u : T) : dist (Y u ω) x₀ ≤ C_tail + B_net := by
          have h1 : dist (Y u ω) (Z (proj m₁ u).1 ω) ≤ C_tail := by
            have htl := hm_tl m₁ (le_max_right _ _) u
            have hpow_le : (2⁻¹ : ℝ) ^ ((m₁ : ℝ) * (γn : ℝ)) ≤ 1 :=
              Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
            exact htl.trans (mul_le_of_le_one_right hC_tail_nn hpow_le)
          have h2 : dist (Z (proj m₁ u).1 ω) x₀ ≤ B_net :=
            Finset.single_le_sum (f := fun v : {x // x ∈ S m₁} ↦ dist (Z v.1 ω) x₀)
              (fun _ _ ↦ dist_nonneg) (Finset.mem_attach (S m₁) (proj m₁ u))
          exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
        have := dist_triangle_right (Y s ω) (Y t ω) x₀
        linarith [hpt s, hpt t]
      let K₀ : ℝ≥0 := K_short.toNNReal +
        (2 * (C_tail + B_net)).toNNReal * (((2⁻¹ : ℝ) ^ m₁).toNNReal) ^ (-(γn : ℝ))
      have hHold_n : HolderWith K₀ γn (fun t : T ↦ Y t ω) := by
        rw [← holderOnWith_univ]
        refine HolderOnWith.of_dist_lt_of_dist_le
          (Real.toNNReal_pos.mpr (by positivity)) (fun s _ t _ hst ↦ ?_) (fun s _ t _ ↦ ?_)
        · rw [Real.coe_toNNReal _ hK_short_nn]
          rw [Real.coe_toNNReal _ (by positivity)] at hst
          exact hshort hst
        · rw [Real.coe_toNNReal _ (by positivity)]
          exact hlong s t
      exact (hHold_n.of_le hB_diam hn).memHolder
    · have hpath : (fun t : T ↦ Y t ω) = Function.const T x₀ :=
        funext fun t ↦ by simp [Y, hω]
      rw [hpath]
      exact memHolder_const
  have hY_cont (ω : Ω) : Continuous (fun t : T ↦ Y t ω) := by
    let γ₀ := coveringSeqExp p q D 0
    obtain ⟨_, hC⟩ := hY_hold ω γ₀ (coveringSeqExp_pos hp hDq 0) (coe_coveringSeqExp_lt hp hDq 0)
    exact hC.continuous (coveringSeqExp_pos hp hDq 0)
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    let γ₀ : ℝ := (coveringSeqExp p q D 0 : ℝ)
    have hγ₀_pos : 0 < γ₀ := coveringSeqExp_pos hp hDq 0
    have hγ₀_lt : γ₀ < (q - D) / p := coe_coveringSeqExp_lt hp hDq 0
    have hgap0 : 0 < q - p * γ₀ := by
      have : p * γ₀ < q - D := (lt_div_iff₀' hp).mp hγ₀_lt
      linarith
    let ratio₀ : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - p * γ₀))
    have hratio₀_lt : ratio₀ < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hgap0)
    have htsum_t : (∑' m : ℕ,
        P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * γ₀) < dist (Z (proj m t).1 ω) (Z t ω)}) < ∞ := by
      have hterm (m : ℕ) :
          P {ω | (2⁻¹ : ℝ) ^ ((m : ℝ) * γ₀) < dist (Z (proj m t).1 ω) (Z t ω)} ≤
            (M : ℝ≥0∞) * ratio₀ ^ m := by
        have hdt : dist (proj m t).1 t ≤ (2⁻¹ : ℝ) ^ m := by rw [dist_comm]; exact hproj_dist m t
        refine (measure_dist_gt_le_of_kolmogorov hZ (by positivity) hdt (by positivity)).trans_eq ?_
        rw [mul_assoc (M : ℝ), ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        congr 1
        have hpow_m : ratio₀ ^ m = ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((m : ℝ) * (q - p * γ₀))) := by
          rw [← ENNReal.ofReal_pow (by positivity),
            ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - p * γ₀)) m,
            ← Real.rpow_mul (by norm_num), mul_comm (q - p * γ₀)]
        rw [hpow_m]
        congr 1
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) m, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; ring
      refine (tsum_le_tsum hterm).trans_lt ?_
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (tsum_geometric_lt_top.mpr hratio₀_lt)
    filter_upwards [hX.ae_eq_mk t, hGall_ae, ae_eventually_notMem htsum_t.ne] with
      ω hXZ hω_all hω_t
    have htend : Tendsto (fun m ↦ Z (proj m t).1 ω) atTop (𝓝 (Z t ω)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω_t
      have hpow0 : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ ((m : ℝ) * γ₀)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((2⁻¹ : ℝ) ^ γ₀) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (Real.rpow_lt_one (by norm_num) (by norm_num) hγ₀_pos)
        simpa [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ γ₀), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          mul_comm γ₀] using h0
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hpow0).2 ε hε)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      exact (not_lt.mp (hN₁ m (le_trans (le_max_left _ _) hm))).trans_lt
        (hN₂ m (le_trans (le_max_right _ _) hm))
    exact hXZ.trans (tendsto_nhds_unique htend (hY_tendsto hω_all t))
  exact ⟨Y, hY_meas, hY_mod, hY_cont, hY_hold⟩

/-- **Metric Kolmogorov–Chentsov Continuity Theorem (`IsKolmogorovProcess`, Covering Exponent)**:
direct `IsKolmogorovProcess` specialization of
`IsAEKolmogorovProcess.exists_holderModification_of_hasCoveringExponent`. -/
theorem IsKolmogorovProcess.exists_holderModification_of_hasCoveringExponent
    {T Ω E : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} {p q : ℝ} {M c : ℝ≥0} {D : ℝ}
    (hX : IsKolmogorovProcess X P p q M)
    (hcov : Metric.HasCoveringExponent (Set.univ : Set T) c D)
    (hD₀ : 0 ≤ D) (hDq : D < q) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - D) / p →
        MemHolder γ (fun t : T ↦ Y t ω) :=
  hX.IsAEKolmogorovProcess.exists_holderModification_of_hasCoveringExponent hcov hD₀ hDq

/-- **Metric Kolmogorov–Chentsov Continuity Theorem (Compact Space Form, `IsAEKolmogorovProcess`)**:
on a compact pseudometric space `(T, d)` satisfying `coveringNumber ε univ ≤ c * ε ^ (-D)` on
`ε ∈ (0, 1]` with `c > 0` and `0 < D < q`, every `IsAEKolmogorovProcess X P p q M` admits a
coordinatewise measurable modification simultaneously `γ`-Hölder continuous for all
`0 < γ < (q - D) / p`. -/
theorem IsAEKolmogorovProcess.exists_holderModification_of_compact
    {T Ω E : Type*} [PseudoMetricSpace T] [CompactSpace T] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} {p q c D : ℝ} {M : ℝ≥0}
    (hX : IsAEKolmogorovProcess X P p q M) (hc : 0 < c) (hD : 0 < D) (hDq : D < q)
    (hcov : ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      (Metric.coveringNumber ε.toNNReal (Set.univ : Set T) : ℝ≥0∞) ≤
        ENNReal.ofReal (c * ε ^ (-D))) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - D) / p →
        MemHolder γ (fun t : T ↦ Y t ω) := by
  have hcov_exp := Metric.HasCoveringExponent.of_coveringNumber_le_Ioc
    isCompact_univ.isBounded hc hD hcov
  let c' : ℝ≥0 :=
    ⟨c * (max 1 (Metric.diam (Set.univ : Set T))) ^ D,
      mul_nonneg hc.le (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)⟩
  have hc'_eq :
      ENNReal.ofReal (c * (max 1 (Metric.diam (Set.univ : Set T))) ^ D) = (c' : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal c'.2
  rw [hc'_eq] at hcov_exp
  exact hX.exists_holderModification_of_hasCoveringExponent hcov_exp hD.le hDq

/-- **Metric Kolmogorov–Chentsov Continuity Theorem (Compact Space Form, `IsKolmogorovProcess`)**:
direct `IsKolmogorovProcess` specialization of
`IsAEKolmogorovProcess.exists_holderModification_of_compact`. -/
theorem IsKolmogorovProcess.exists_holderModification_of_compact
    {T Ω E : Type*} [PseudoMetricSpace T] [CompactSpace T] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} {p q c D : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (hc : 0 < c) (hD : 0 < D) (hDq : D < q)
    (hcov : ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      (Metric.coveringNumber ε.toNNReal (Set.univ : Set T) : ℝ≥0∞) ≤
        ENNReal.ofReal (c * ε ^ (-D))) :
    ∃ Y : T → Ω → E, (∀ t : T, Measurable (Y t)) ∧ IsModification P X Y ∧
      (∀ ω : Ω, Continuous (fun t : T ↦ Y t ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - D) / p →
        MemHolder γ (fun t : T ↦ Y t ω) :=
  hX.IsAEKolmogorovProcess.exists_holderModification_of_compact hc hD hDq hcov

end CoveringChaining

end ProbabilityTheory
