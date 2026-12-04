/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.OrbitCompactification.EuclideanMetric
public import PaperLib.MeasureTheory.Measure.OrbitCompactification.EuclideanConcentration
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Mukherjee–Varadhan Orbit Compactification on Euclidean Space

This module proves compactness of the Mukherjee–Varadhan translation-orbit space
`(EuclideanOrbitComp d, metricSpace T)` in every dimension `d : ℕ` (including the isolated
zero-dimensional boundary case `d = 0`, obtained by lifting into `ℝ¹` and testing against a
diagonal-vanishing kernel) and establishes the Euclidean Mukherjee–Varadhan compactification
theorem `MeasureTheory.EuclideanOrbitComp.mukherjeeVaradhan_compactification` for `d ≥ 1`,
identifying `(EuclideanOrbitComp d, metricSpace T)` isometrically with the metric completion
`UniformSpace.Completion (ProbOrbit d)`.

All carrier, test-function, metric, density, and concentration-compactness declarations from
`PaperLib.MeasureTheory.Measure.OrbitCompactification.EuclideanMetric` and
`PaperLib.MeasureTheory.Measure.OrbitCompactification.EuclideanConcentration` are re-exported
via `public import`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `MeasureTheory.EuclideanOrbitComp.compactSpace`: compactness (and sequential compactness) of
  `(EuclideanOrbitComp d, metricSpace T)` for every `d : ℕ` and every dense test sequence `T`.
* `MeasureTheory.EuclideanOrbitComp.mukherjeeVaradhan_compactification`: for `d ≥ 1`,
  `EuclideanOrbitComp d` is compact and complete, `ProbOrbit d` is totally bounded and embeds
  isometrically as a dense subspace, and `UniformSpace.Completion (ProbOrbit d)` is isometrically
  equivalent to `EuclideanOrbitComp d`.

## References

* C. Mukherjee and S. R. S. Varadhan (2016), *Brownian occupation measures, compactness and large
  deviations*, The Annals of Probability **44**, no. 6, 3934–3964, doi:10.1214/15-aop1065.
* P.-L. Lions (1984), *The concentration-compactness principle in the Calculus of Variations. The
  locally compact case, part 1*, Annales de l'Institut Henri Poincaré C, Analyse non linéaire **1**,
  no. 2, 109–145, doi:10.1016/s0294-1449(16)30428-0.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed.,
  John Wiley & Sons, Inc., New York, ISBN 0-471-19745-9, doi:10.1002/9780470316962.
* K. R. Parthasarathy (1967), *Probability Measures on Metric Spaces*, Academic Press, New York,
  doi:10.1016/c2013-0-08107-8.

## Tags

orbit compactification, concentration compactness, Mukherjee-Varadhan, Euclidean space,
probability measures, metric completion
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ZeroAtInfty

namespace MeasureTheory

namespace EuclideanOrbitComp

section Compactification

variable {d : ℕ}

private lemma compactSpace_succ (d' : ℕ) (T : EuclidDenseTestSeq (d' + 1)) :
    let _ : MetricSpace (EuclideanOrbitComp (d' + 1)) := metricSpace T
    CompactSpace (EuclideanOrbitComp (d' + 1)) := by
  let _ : MetricSpace (EuclideanOrbitComp (d' + 1)) := metricSpace T
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  intro ξ _
  have hdense := Metric.denseRange_iff.mp (denseRange_embedProbOrbit T)
  choose p hp using fun n : ℕ ↦ hdense (ξ n) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨φ, η, hφm, hlim⟩ := exists_subseq_tendsto_of_subProb (fun n ↦ (p n).rep.1)
  refine ⟨η, mem_univ η, φ, hφm, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_p : Tendsto (fun n ↦ euclidMVDist T (embedProbOrbit (p (φ n))) η) atTop (𝓝 0) :=
    tendsto_euclidMVDist_of_forall_eval T (fun n ↦ embedProbOrbit (p (φ n))) η fun k hk f ↦ by
      simpa [evalEuclidComp_embedProbOrbit] using hlim k hk f
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφm.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hinv.add hdist_p) (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have htri : dist (ξ (φ n)) η ≤ dist (ξ (φ n)) (embedProbOrbit (p (φ n))) +
      dist (embedProbOrbit (p (φ n))) η := dist_triangle _ _ _
  exact htri.trans (add_le_add (hp (φ n)).le le_rfl)

/-! #### Helpers for the `d = 0` boundary case -/

private lemma mass_ofReal_smul_dirac {d' : ℕ} {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (c : EuclideanSpace ℝ (Fin d')) :
    (toSubProbOrbit ⟨ENNReal.ofReal m • Measure.dirac c,
      by simp [ENNReal.ofReal_le_one.mpr hm1]⟩).mass = m := by
  rw [SubProbOrbit.mass_toSubProbOrbit, mass_def, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal hm0]

private def diracZeroOrbit1 (o : NonzeroSubProbOrbit 0) : NonzeroSubProbOrbit 1 :=
  ⟨toSubProbOrbit ⟨ENNReal.ofReal o.mass • Measure.dirac 0,
    by simp [ENNReal.ofReal_le_one.mpr o.mass_le_one]⟩,
    by rw [mass_ofReal_smul_dirac o.mass_pos.le o.mass_le_one 0]; exact o.mass_pos⟩

private lemma diracZeroOrbit1_mass (o : NonzeroSubProbOrbit 0) :
    (diracZeroOrbit1 o).mass = o.mass :=
  mass_ofReal_smul_dirac o.mass_pos.le o.mass_le_one 0

private lemma diracZeroOrbit1_injective : Function.Injective diracZeroOrbit1 := by
  intro o₁ o₂ h
  have hm : o₁.mass = o₂.mass := by
    simpa only [diracZeroOrbit1_mass] using congrArg NonzeroSubProbOrbit.mass h
  apply Subtype.ext
  rw [← o₁.1.toSubProbOrbit_rep, ← o₂.1.toSubProbOrbit_rep]
  refine toSubProbOrbit_eq_iff.mpr ⟨0, Subtype.ext <| by
    rw [translateSubProb_zero]
    refine Measure.ext fun s _ ↦ ?_
    have h0_eq : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x ↦ by
      ext i; exact Fin.elim0 i
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by rwa [h0_eq x]
      rw [hs]
      change o₁.1.rep.1 Set.univ = o₂.1.rep.1 Set.univ
      rw [← ENNReal.ofReal_toReal (measure_ne_top o₁.1.rep.1 Set.univ),
        ← ENNReal.ofReal_toReal (measure_ne_top o₂.1.rep.1 Set.univ)]
      exact congrArg ENNReal.ofReal (by
        rw [← mass_def, ← mass_def, SubProbOrbit.mass_rep, SubProbOrbit.mass_rep]; exact hm)
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0 (h0_eq x ▸ hx)
      simp [hs]⟩

private def liftZeroToOne (η : EuclideanOrbitComp 0) : EuclideanOrbitComp 1 := by
  classical
  refine
    { mult := fun o₁ ↦ if h : ∃ o, diracZeroOrbit1 o = o₁ then η.mult (Classical.choose h) else 0
      summable_mass := ?_
      totalMass_le_one := ?_ }
  · refine (diracZeroOrbit1_injective.summable_iff ?_).mp ?_
    · intro o₁ ho₁; simp only [mem_range] at ho₁
      simp only [ho₁, ↓reduceDIte, Nat.cast_zero, zero_mul]
    · have hfun : ((fun o₁ ↦ ((if h : ∃ o, diracZeroOrbit1 o = o₁ then
          η.mult (Classical.choose h) else 0 : ℕ) : ℝ) * o₁.mass) ∘ diracZeroOrbit1) =
          fun o ↦ (η.mult o : ℝ) * o.mass := by
        ext o
        have hex : ∃ o', diracZeroOrbit1 o' = diracZeroOrbit1 o := ⟨o, rfl⟩
        simp only [Function.comp_def, hex, ↓reduceDIte,
          diracZeroOrbit1_injective (Classical.choose_spec hex), diracZeroOrbit1_mass]
      rw [hfun]; exact η.summable_mass
  · have hsupp : Function.support (fun o₁ : NonzeroSubProbOrbit 1 ↦
        ((if h : ∃ o, diracZeroOrbit1 o = o₁ then
          η.mult (Classical.choose h) else 0 : ℕ) : ℝ) * o₁.mass) ⊆
        Set.range diracZeroOrbit1 := fun o₁ ho₁ ↦ by
      by_contra hnr; simp only [mem_range] at hnr
      simp only [hnr, ↓reduceDIte, Nat.cast_zero, zero_mul, Function.mem_support, ne_eq,
        not_true_eq_false] at ho₁
    rw [← diracZeroOrbit1_injective.tsum_eq hsupp]
    have heq : (fun o ↦ ((if h : ∃ o', diracZeroOrbit1 o' = diracZeroOrbit1 o then
        η.mult (Classical.choose h) else 0 : ℕ) : ℝ) * (diracZeroOrbit1 o).mass) =
        fun o ↦ (η.mult o : ℝ) * o.mass := by
      ext o
      have hex : ∃ o', diracZeroOrbit1 o' = diracZeroOrbit1 o := ⟨o, rfl⟩
      simp only [hex, ↓reduceDIte, diracZeroOrbit1_injective (Classical.choose_spec hex),
        diracZeroOrbit1_mass]
    rw [heq]; exact η.totalMass_le_one

private def collapseOrbitToZero (o₁ : NonzeroSubProbOrbit 1) : NonzeroSubProbOrbit 0 :=
  ⟨toSubProbOrbit ⟨ENNReal.ofReal o₁.mass • Measure.dirac 0,
    by simp [ENNReal.ofReal_le_one.mpr o₁.mass_le_one]⟩,
    by rw [mass_ofReal_smul_dirac o₁.mass_pos.le o₁.mass_le_one 0]; exact o₁.mass_pos⟩

private lemma collapseOrbitToZero_mass (o₁ : NonzeroSubProbOrbit 1) :
    (collapseOrbitToZero o₁).mass = o₁.mass :=
  mass_ofReal_smul_dirac o₁.mass_pos.le o₁.mass_le_one 0

private lemma finite_collapse_fiber (η₁ : EuclideanOrbitComp 1) (o₀ : NonzeroSubProbOrbit 0) :
    { o₁ | η₁.mult o₁ ≠ 0 ∧ collapseOrbitToZero o₁ = o₀ }.Finite :=
  (finite_support_ge_mass η₁ o₀.mass_pos).subset fun o₁ ⟨hm, heq⟩ ↦
    ⟨hm, by rw [← collapseOrbitToZero_mass o₁, heq]⟩

private def projOneToZeroMult (η₁ : EuclideanOrbitComp 1) (o₀ : NonzeroSubProbOrbit 0) : ℕ := by
  classical
  exact ∑ o₁ ∈ (finite_collapse_fiber η₁ o₀).toFinset, η₁.mult o₁

private lemma hasSum_fiberwise_collapse (η₁ : EuclideanOrbitComp 1)
    (w : NonzeroSubProbOrbit 0 → ℝ)
    (hsum : Summable fun o₁ : NonzeroSubProbOrbit 1 ↦
      (η₁.mult o₁ : ℝ) * w (collapseOrbitToZero o₁)) :
    HasSum (fun o₀ : NonzeroSubProbOrbit 0 ↦ (projOneToZeroMult η₁ o₀ : ℝ) * w o₀)
      (∑' o₁ : NonzeroSubProbOrbit 1, (η₁.mult o₁ : ℝ) * w (collapseOrbitToZero o₁)) := by
  classical
  have hfib := hsum.hasSum.tsum_fiberwise collapseOrbitToZero
  have hfeq : ∀ o₀ : NonzeroSubProbOrbit 0,
      ∑' o₁ : collapseOrbitToZero ⁻¹' {o₀},
        (η₁.mult o₁.1 : ℝ) * w (collapseOrbitToZero o₁.1) =
        (projOneToZeroMult η₁ o₀ : ℝ) * w o₀ := fun o₀ ↦ by
    have hfin := finite_collapse_fiber η₁ o₀
    let emb : { x // x ∈ hfin.toFinset } ↪ collapseOrbitToZero ⁻¹' {o₀} :=
      ⟨fun x ↦ ⟨x.1, (hfin.mem_toFinset.mp x.2).2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (fun y : collapseOrbitToZero ⁻¹' {o₀} ↦ y.1) h)⟩
    rw [tsum_eq_sum (s := hfin.toFinset.attach.map emb) (fun o₁ ho₁ ↦ by
      by_cases hm : η₁.mult o₁.1 = 0
      · simp [hm]
      · exact (ho₁ (Finset.mem_map.mpr ⟨⟨o₁.1, hfin.mem_toFinset.mpr ⟨hm, o₁.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩)).elim)]
    rw [Finset.sum_map]
    change ∑ x ∈ hfin.toFinset.attach,
        (η₁.mult x.1 : ℝ) * w (collapseOrbitToZero x.1) = _
    rw [Finset.sum_attach hfin.toFinset (fun x ↦ (η₁.mult x : ℝ) * w (collapseOrbitToZero x))]
    simp only [projOneToZeroMult, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(hfin.mem_toFinset.mp hx).2]
  simp_rw [hfeq] at hfib
  exact hfib

private def projOneToZero (η₁ : EuclideanOrbitComp 1) : EuclideanOrbitComp 0 :=
  have hsum : Summable fun o₁ : NonzeroSubProbOrbit 1 ↦
      (η₁.mult o₁ : ℝ) * (collapseOrbitToZero o₁).mass := by
    simpa only [collapseOrbitToZero_mass] using η₁.summable_mass
  have hfib := hasSum_fiberwise_collapse η₁ NonzeroSubProbOrbit.mass hsum
  have hle : ∑' o₀, (projOneToZeroMult η₁ o₀ : ℝ) * o₀.mass ≤ 1 := by
    rw [hfib.tsum_eq]
    simpa only [collapseOrbitToZero_mass] using η₁.totalMass_le_one
  ⟨projOneToZeroMult η₁, hfib.summable, hle⟩

private lemma projOneToZero_mult (η₁ : EuclideanOrbitComp 1) (o₀ : NonzeroSubProbOrbit 0) :
    (projOneToZero η₁).mult o₀ = projOneToZeroMult η₁ o₀ := rfl

private lemma tendsto_evalEuclidComp_of_tendsto_dist (T : EuclidDenseTestSeq d)
    (ξ : ℕ → EuclideanOrbitComp d) (η : EuclideanOrbitComp d)
    (hlim : let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
      Tendsto ξ atTop (𝓝 η))
    {k : ℕ} (hk : 2 ≤ k) (g : EuclidDiagC0 d k) :
    Tendsto (fun n ↦ evalEuclidComp g (ξ n)) atTop (𝓝 (evalEuclidComp g η)) := by
  let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hkr, hr⟩ := T.dense k hk g (ε := ε / 3) (by positivity)
  have hcast : ∀ ζ, evalEuclidComp (castDiag hkr g) ζ = evalEuclidComp g ζ := fun ζ ↦ by
    revert hr; cases hkr; intro _; rfl
  have h1 : ∀ ζ, |evalEuclidComp (T.f r) ζ - evalEuclidComp g ζ| ≤ ε / 3 := fun ζ ↦ by
    have hle := abs_evalEuclidComp_sub_le (f := T.f r) (g := castDiag hkr g)
      (by linarith [T.hk r]) (by positivity) hr ζ
    rwa [hcast] at hle
  have htr := (tendsto_euclidMVDist_zero_iff T ξ η).mp
    (tendsto_iff_dist_tendsto_zero.mp hlim) r
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htr (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hn' : |evalEuclidComp (T.f r) (ξ n) - evalEuclidComp (T.f r) η| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have ha := h1 (ξ n)
  have hb := h1 η
  rw [abs_sub_comm] at ha
  linarith [abs_sub_le (evalEuclidComp g (ξ n)) (evalEuclidComp (T.f r) (ξ n))
      (evalEuclidComp g η),
    abs_sub_le (evalEuclidComp (T.f r) (ξ n)) (evalEuclidComp (T.f r) η)
      (evalEuclidComp g η)]

private lemma measure_pi_const_smul_dirac {d' k : ℕ} (m : ℝ)
    (c : EuclideanSpace ℝ (Fin d')) :
    (Measure.pi fun _ : Fin k ↦ ENNReal.ofReal m • Measure.dirac c) =
      (ENNReal.ofReal m) ^ k • Measure.dirac (fun _ : Fin k ↦ c) := by
  have : IsFiniteMeasure (ENNReal.ofReal m • Measure.dirac c) :=
    ⟨by
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hmem : ∀ i : Fin k, c ∈ s i
  · have hmem' : (fun _ : Fin k ↦ c) ∈ Set.univ.pi s := fun i _ ↦ hmem i
    rw [Set.indicator_of_mem hmem', Pi.one_apply, mul_one,
      show ENNReal.ofReal m ^ k = ∏ _i : Fin k, ENNReal.ofReal m by simp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply, mul_one]
  · have hnot : ¬ (fun _ : Fin k ↦ c) ∈ Set.univ.pi s := fun h ↦ hmem fun i ↦ h i (mem_univ _)
    push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [Set.indicator_of_notMem hnot, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi, mul_zero])).symm

private lemma tendsto_exp_neg_sum_sq_cocompact {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] :
    Tendsto (fun y : Fin m → E ↦ Real.exp (-∑ j : Fin m, ‖y j‖ ^ 2)) (cocompact _) (𝓝 0) := by
  have hnorm_sq : Tendsto (fun y : Fin m → E ↦ ‖y‖ ^ 2) (cocompact _) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
  have hsum_ge : ∀ y : Fin m → E, ‖y‖ ^ 2 ≤ ∑ j : Fin m, ‖y j‖ ^ 2 := fun y ↦ by
    have hle : ‖y‖ ≤ Real.sqrt (∑ j : Fin m, ‖y j‖ ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (y j))]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun i ↦ ‖y i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j))
    exact (sq_le_sq'
      (by linarith [norm_nonneg y, Real.sqrt_nonneg (∑ j, ‖y j‖ ^ 2)]) hle).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono hsum_ge hnorm_sq))

private lemma eq_dirac_of_lift_limit (T₁ : EuclidDenseTestSeq 1)
    (ξ : ℕ → EuclideanOrbitComp 0) (η₁ : EuclideanOrbitComp 1)
    (hlim1 : let _ : MetricSpace (EuclideanOrbitComp 1) := metricSpace T₁
      Tendsto (fun n ↦ liftZeroToOne (ξ n)) atTop (𝓝 η₁))
    (o₁ : NonzeroSubProbOrbit 1) (ho₁ : η₁.mult o₁ ≠ 0) :
    ∃ c : EuclideanSpace ℝ (Fin 1), o₁.rep.1 = ENNReal.ofReal o₁.mass • Measure.dirac c := by
  -- Step 1: Build the nonnegative diagonal-vanishing kernel `f_pos` on `(ℝ¹)²`.
  let g_pos : C₀(Fin 1 → EuclideanSpace ℝ (Fin 1), ℝ) :=
    ⟨⟨fun y ↦ (1 - Real.exp (-‖y 0‖ ^ 2)) * Real.exp (-‖y 0‖ ^ 2), by fun_prop⟩, by
      have hsum_exp : Tendsto
          (fun y : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖y 0‖ ^ 2))
          (cocompact _) (𝓝 0) := by
        simpa only [Fin.sum_univ_one] using
          tendsto_exp_neg_sum_sq_cocompact (m := 1) (E := EuclideanSpace ℝ (Fin 1))
      simpa only [sub_zero, mul_zero] using (tendsto_const_nhds.sub hsum_exp).mul hsum_exp⟩
  let f_pos : EuclidDiagC0 1 2 := EuclidDiagC0.ofC0 (by omega) g_pos
  have hf_nn : ∀ x, 0 ≤ f_pos x := fun x ↦ by
    change 0 ≤ (1 - Real.exp (-‖diffCoords (by omega) x 0‖ ^ 2)) *
      Real.exp (-‖diffCoords (by omega) x 0‖ ^ 2)
    exact mul_nonneg
      (by linarith [(Real.exp_le_exp.mpr
        (neg_nonpos.mpr (sq_nonneg ‖diffCoords (by omega) x 0‖))).trans_eq Real.exp_zero])
      (Real.exp_pos _).le
  -- Step 2: `f_pos` vanishes on every lifted element, hence on `η₁` and on `o₁.rep`.
  have hzero_n : ∀ n, evalEuclidComp f_pos (liftZeroToOne (ξ n)) = 0 := fun n ↦ by
    rw [evalEuclidComp_def]
    have hterm0 : ∀ o : NonzeroSubProbOrbit 1,
        ((liftZeroToOne (ξ n)).mult o : ℝ) * evalSubProb f_pos o.rep = 0 := fun o ↦ by
      classical
      by_cases hex : ∃ o₀, diracZeroOrbit1 o₀ = o
      · obtain ⟨o₀, rfl⟩ := hex
        have hev : evalSubProb f_pos (diracZeroOrbit1 o₀).rep = 0 := by
          change evalSubProb f_pos (diracZeroOrbit1 o₀).1.rep = 0
          rw [evalSubProb_eq_of_toSubProbOrbit_eq f_pos (diracZeroOrbit1 o₀).1.toSubProbOrbit_rep,
            evalSubProb_def]
          change ∫ x : Fin 2 → _, f_pos x ∂(Measure.pi fun _ ↦
            ENNReal.ofReal o₀.mass • Measure.dirac 0) = 0
          rw [measure_pi_const_smul_dirac, integral_smul_measure, integral_dirac, smul_eq_mul]
          change (ENNReal.ofReal o₀.mass ^ 2).toReal *
            ((1 - Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2)) *
              Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2)) = 0
          simp
        rw [hev, mul_zero]
      · dsimp only [liftZeroToOne]
        simp only [hex, ↓reduceDIte, Nat.cast_zero, zero_mul]
    simp_rw [hterm0, tsum_zero]
  have hconv := tendsto_evalEuclidComp_of_tendsto_dist T₁ (fun n ↦ liftZeroToOne (ξ n)) η₁
    hlim1 le_rfl f_pos
  simp_rw [hzero_n] at hconv
  have hf_zero : evalEuclidComp f_pos η₁ = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
  have hterm_nn : ∀ o, 0 ≤ (η₁.mult o : ℝ) * evalSubProb f_pos o.rep := fun o ↦
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hf_nn)
  have hle := Summable.le_tsum (summable_evalEuclidComp f_pos (by omega) η₁) o₁
    fun o _ ↦ hterm_nn o
  rw [← evalEuclidComp_def, hf_zero] at hle
  have ho_zero : evalSubProb f_pos o₁.rep = 0 :=
    (mul_eq_zero.mp (le_antisymm hle (hterm_nn o₁))).resolve_left (Nat.cast_ne_zero.mpr ho₁)
  -- Step 3: Vanishing of the `2`-fold product integral forces `o₁.rep` to be a Dirac mass.
  have hae0 := (integral_eq_zero_iff_of_nonneg hf_nn (f_pos.integrable_pi o₁.rep)).mp ho_zero
  have hdiag_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ o₁.rep.1), x 1 = x 0 :=
    hae0.mono fun x hx ↦ by
      change (1 - Real.exp (-‖x 1 - x 0‖ ^ 2)) * Real.exp (-‖x 1 - x 0‖ ^ 2) = 0 at hx
      have h1 : Real.exp (-‖x 1 - x 0‖ ^ 2) = 1 :=
        by linarith [(mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne']
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (neg_eq_zero.mp (Real.exp_injective (h1.trans Real.exp_zero.symm)))))
  have hprod_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
      ∂(o₁.rep.1.prod o₁.rep.1), p.2 = p.1 := by
    have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ o₁.rep.1)
    rw [ae_iff]
    have hmeas : MeasurableSet
        { p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | ¬ p.2 = p.1 } :=
      (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
    exact hdiag_ae
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 1), ∀ᵐ y ∂o₁.rep.1, y = c := by
    have hcurry := Measure.ae_ae_of_ae_prod hprod_ae
    have hne0 : o₁.rep.1 ≠ 0 := (mass_pos_iff _).mp (by simpa using o₁.mass_pos)
    have : (ae o₁.rep.1).NeBot := ae_neBot.mpr hne0
    exact hcurry.exists
  refine ⟨c, ?_⟩
  ext s hs
  have hcompl : o₁.rep.1 {c}ᶜ = 0 := ae_iff.mp hc
  by_cases hcs : c ∈ s
  · have hs_c : o₁.rep.1 sᶜ = 0 :=
      measure_mono_null (t := {c}ᶜ) (fun _ hy h ↦ hy (h.symm ▸ hcs)) hcompl
    have h1 : o₁.rep.1 s = o₁.rep.1 Set.univ := by
      have := measure_add_measure_compl hs (μ := o₁.rep.1); rwa [hs_c, add_zero] at this
    rw [h1, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_of_mem hcs,
      Pi.one_apply, mul_one, ← NonzeroSubProbOrbit.mass_rep, mass_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [measure_mono_null (t := {c}ᶜ) (fun _ hy h ↦ hcs (h ▸ hy)) hcompl,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hcs, mul_zero]

private lemma evalEuclidComp_proj_eq_evalEuclidComp_lift {k : ℕ} (hk : 2 ≤ k)
    (f : EuclidDiagC0 0 k) (η₁ : EuclideanOrbitComp 1)
    (hdiag : ∀ o₁ : NonzeroSubProbOrbit 1, η₁.mult o₁ ≠ 0 →
      ∃ c : EuclideanSpace ℝ (Fin 1), o₁.rep.1 = ENNReal.ofReal o₁.mass • Measure.dirac c) :
    ∃ f₁ : EuclidDiagC0 1 k,
      (∀ η₀ : EuclideanOrbitComp 0, evalEuclidComp f₁ (liftZeroToOne η₀) = evalEuclidComp f η₀) ∧
      evalEuclidComp f (projOneToZero η₁) = evalEuclidComp f₁ η₁ := by
  let g₁ : C₀(Fin (k - 1) → EuclideanSpace ℝ (Fin 1), ℝ) :=
    ⟨⟨fun y ↦ f 0 * Real.exp (-∑ j : Fin (k - 1), ‖y j‖ ^ 2), by fun_prop⟩, by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_exp_neg_sum_sq_cocompact (m := k - 1) (E := EuclideanSpace ℝ (Fin 1)))⟩
  let f₁ : EuclidDiagC0 1 k := EuclidDiagC0.ofC0 (by omega) g₁
  have heval_dirac : ∀ (m : ℝ), 0 ≤ m → ∀ (hm1 : m ≤ 1) (c : EuclideanSpace ℝ (Fin 1)),
      evalSubProb f₁ ⟨ENNReal.ofReal m • Measure.dirac c, by simp [ENNReal.ofReal_le_one.mpr hm1]⟩ =
        f 0 * m ^ k := fun m hm0 hm1 c ↦ by
    rw [evalSubProb_def]
    change ∫ x : Fin k → _, f₁ x ∂(Measure.pi fun _ ↦ ENNReal.ofReal m • Measure.dirac c) = _
    rw [measure_pi_const_smul_dirac, integral_smul_measure, integral_dirac, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hm0, smul_eq_mul, mul_comm]
    change f 0 * Real.exp (-∑ _j : Fin (k - 1), ‖(c - c : EuclideanSpace ℝ (Fin 1))‖ ^ 2) *
      m ^ k = f 0 * m ^ k
    simp
  have heval_const0 : ∀ (ν : SubProbMeasure 0), evalSubProb f ν = f 0 * (mass ν) ^ k := fun ν ↦ by
    rw [evalSubProb_def, show (fun x : Fin k → EuclideanSpace ℝ (Fin 0) ↦ f x) = fun _ ↦ f 0 by
      ext x; congr 1; ext i j; exact Fin.elim0 j,
      integral_const, smul_eq_mul, pi_real_univ, mul_comm]
  refine ⟨f₁, fun η₀ ↦ ?_, ?_⟩
  · classical
    rw [evalEuclidComp_def, evalEuclidComp_def]
    have hsupp : Function.support (fun o₁ : NonzeroSubProbOrbit 1 ↦
        ((liftZeroToOne η₀).mult o₁ : ℝ) * evalSubProb f₁ o₁.rep) ⊆
        Set.range diracZeroOrbit1 := fun o₁ ho₁ ↦ by
      by_contra hnr; simp only [mem_range] at hnr
      dsimp only [liftZeroToOne] at ho₁
      simp only [hnr, ↓reduceDIte, Nat.cast_zero, zero_mul, Function.mem_support, ne_eq,
        not_true_eq_false] at ho₁
    rw [← diracZeroOrbit1_injective.tsum_eq hsupp]
    congr 1; ext o
    have hex : ∃ o', diracZeroOrbit1 o' = diracZeroOrbit1 o := ⟨o, rfl⟩
    have hev : evalSubProb f₁ (diracZeroOrbit1 o).rep = evalSubProb f o.rep := by
      change evalSubProb f₁ (diracZeroOrbit1 o).1.rep = evalSubProb f o.rep
      rw [evalSubProb_eq_of_toSubProbOrbit_eq f₁ (diracZeroOrbit1 o).1.toSubProbOrbit_rep,
        heval_dirac o.mass o.mass_pos.le o.mass_le_one 0, heval_const0,
        NonzeroSubProbOrbit.mass_rep]
    dsimp only [liftZeroToOne]
    simp only [hex, ↓reduceDIte, diracZeroOrbit1_injective (Classical.choose_spec hex), hev]
  · have h1 : ∀ o₁ : NonzeroSubProbOrbit 1, (η₁.mult o₁ : ℝ) * evalSubProb f₁ o₁.rep =
        (η₁.mult o₁ : ℝ) * (f 0 * o₁.mass ^ k) := fun o₁ ↦ by
      by_cases hm : η₁.mult o₁ = 0
      · simp [hm]
      · obtain ⟨c, hc⟩ := hdiag o₁ hm
        have heq : o₁.rep = ⟨ENNReal.ofReal o₁.mass • Measure.dirac c,
          by simp [ENNReal.ofReal_le_one.mpr o₁.mass_le_one]⟩ := Subtype.ext hc
        rw [heq, heval_dirac o₁.mass o₁.mass_pos.le o₁.mass_le_one c]
    rw [evalEuclidComp_def, evalEuclidComp_def]
    simp_rw [h1, heval_const0, NonzeroSubProbOrbit.mass_rep, projOneToZero_mult]
    have hsum1 :
        Summable fun o₁ : NonzeroSubProbOrbit 1 ↦ (η₁.mult o₁ : ℝ) * (f 0 * o₁.mass ^ k) :=
      Summable.of_norm_bounded (η₁.summable_mass.mul_left |f 0|) fun o₁ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg o₁.mass_pos.le k)]
        have hle := mul_le_mul_of_nonneg_left
          (pow_mass_le_mass (by omega : 1 ≤ k) o₁) (abs_nonneg (f 0))
        calc (η₁.mult o₁ : ℝ) * (|f 0| * o₁.mass ^ k) ≤ (η₁.mult o₁ : ℝ) * (|f 0| * o₁.mass) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
          _ = |f 0| * ((η₁.mult o₁ : ℝ) * o₁.mass) := by ring
    have hsum1' : Summable fun o₁ : NonzeroSubProbOrbit 1 ↦
        (η₁.mult o₁ : ℝ) * (f 0 * (collapseOrbitToZero o₁).mass ^ k) := by
      simpa only [collapseOrbitToZero_mass] using hsum1
    have hfib := hasSum_fiberwise_collapse η₁ (fun o₀ ↦ f 0 * o₀.mass ^ k) hsum1'
    simpa only [collapseOrbitToZero_mass] using hfib.tsum_eq

private lemma compactSpace_zero (T : EuclidDenseTestSeq 0) :
    let _ : MetricSpace (EuclideanOrbitComp 0) := metricSpace T
    CompactSpace (EuclideanOrbitComp 0) := by
  let _ : MetricSpace (EuclideanOrbitComp 0) := metricSpace T
  obtain ⟨T₁⟩ := exists_euclidDenseTestSeq 1
  let _ : MetricSpace (EuclideanOrbitComp 1) := metricSpace T₁
  have : CompactSpace (EuclideanOrbitComp 1) := compactSpace_succ 0 T₁
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  intro ξ _
  -- Step 1: Lift `(ξ n)` into `EuclideanOrbitComp 1` and extract a convergent subsequence.
  obtain ⟨η₁, _, φ, hφm, hlim1⟩ :=
    isCompact_univ.isSeqCompact (x := fun n ↦ liftZeroToOne (ξ n)) (fun _ ↦ mem_univ _)
  -- Step 2: Every orbit appearing in `η₁` is a single Dirac mass.
  have hdiag : ∀ o₁ : NonzeroSubProbOrbit 1, η₁.mult o₁ ≠ 0 →
      ∃ c : EuclideanSpace ℝ (Fin 1), o₁.rep.1 = ENNReal.ofReal o₁.mass • Measure.dirac c :=
    eq_dirac_of_lift_limit T₁ (fun n ↦ ξ (φ n)) η₁ hlim1
  -- Step 3: Project `η₁` back to `EuclideanOrbitComp 0` and match every test functional.
  refine ⟨projOneToZero η₁, mem_univ _, φ, hφm, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_euclidMVDist_of_forall_eval T (ξ ∘ φ) (projOneToZero η₁) fun k hk f ↦ ?_
  obtain ⟨f₁, heval_lift, heval_proj⟩ :=
    evalEuclidComp_proj_eq_evalEuclidComp_lift hk f η₁ hdiag
  rw [heval_proj]
  simp_rw [Function.comp_apply, ← heval_lift]
  exact tendsto_evalEuclidComp_of_tendsto_dist T₁ (fun n ↦ liftZeroToOne (ξ (φ n))) η₁
    hlim1 hk f₁

/-- **Sequential compactness and compactness** of `(EuclideanOrbitComp d, metricSpace T)` for every
dimension `d : ℕ` and every dense test sequence `T : EuclidDenseTestSeq d`. -/
theorem compactSpace (T : EuclidDenseTestSeq d) :
    let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
    CompactSpace (EuclideanOrbitComp d) := by
  cases d with
  | zero => exact compactSpace_zero T
  | succ d' => exact compactSpace_succ d' T

/-- **Mukherjee–Varadhan compactification theorem** on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`):
`(EuclideanOrbitComp d, metricSpace T)` is a compact, complete metric space containing the totally
bounded metric space `(ProbOrbit d, probOrbitMetricSpace T)` isometrically as a dense subspace, and
is isometrically equivalent to `UniformSpace.Completion (ProbOrbit d)`. -/
theorem mukherjeeVaradhan_compactification [NeZero d] (T : EuclidDenseTestSeq d) :
    let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
    let _ : MetricSpace (ProbOrbit d) := probOrbitMetricSpace T
    CompactSpace (EuclideanOrbitComp d) ∧
    CompleteSpace (EuclideanOrbitComp d) ∧
    TotallyBounded (Set.univ : Set (ProbOrbit d)) ∧
    Isometry (embedProbOrbit (d := d)) ∧
    DenseRange (embedProbOrbit (d := d)) ∧
    Nonempty (UniformSpace.Completion (ProbOrbit d) ≃ᵢ EuclideanOrbitComp d) := by
  -- Step 1: Establish compactness, completeness, isometry, density, and total boundedness.
  let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
  let _ : MetricSpace (ProbOrbit d) := probOrbitMetricSpace T
  have hcomp : CompactSpace (EuclideanOrbitComp d) := compactSpace T
  have hcomplete : CompleteSpace (EuclideanOrbitComp d) := inferInstance
  have hisom : Isometry (embedProbOrbit (d := d)) := isometry_embedProbOrbit T
  have hdense : DenseRange (embedProbOrbit (d := d)) := denseRange_embedProbOrbit T
  have htb : TotallyBounded (Set.univ : Set (ProbOrbit d)) := by
    have htb_range : TotallyBounded (range (embedProbOrbit (d := d))) :=
      (isCompact_univ.totallyBounded).subset (subset_univ _)
    rw [← Set.preimage_range (embedProbOrbit (d := d))]
    exact totallyBounded_preimage hisom.isUniformInducing htb_range
  -- Step 2: Identify `UniformSpace.Completion (ProbOrbit d)` isometrically with the limit space.
  let pkg : AbstractCompletion (ProbOrbit d) :=
    ⟨EuclideanOrbitComp d, embedProbOrbit, inferInstance, hcomplete, inferInstance,
      hisom.isUniformInducing, hdense⟩
  let e : UniformSpace.Completion (ProbOrbit d) ≃ᵤ EuclideanOrbitComp d :=
    UniformSpace.Completion.cPkg.compareEquiv pkg
  have he_isom : Isometry e := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b ↦ ?_
    · exact isClosed_eq
        (e.continuous.comp continuous_fst |>.dist (e.continuous.comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    · have ha : e (a : UniformSpace.Completion (ProbOrbit d)) = embedProbOrbit a :=
        UniformSpace.Completion.cPkg.compare_coe pkg a
      have hb : e (b : UniformSpace.Completion (ProbOrbit d)) = embedProbOrbit b :=
        UniformSpace.Completion.cPkg.compare_coe pkg b
      rw [ha, hb, hisom.dist_eq, UniformSpace.Completion.dist_eq]
  exact ⟨hcomp, hcomplete, htb, hisom, hdense, ⟨⟨e.toEquiv, he_isom⟩⟩⟩

end Compactification

end EuclideanOrbitComp

end MeasureTheory
