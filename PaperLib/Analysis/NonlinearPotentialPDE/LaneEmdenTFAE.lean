/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.HardyDoubling
public import PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.IteratedToSol
public import PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.TestingToIterated

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.CapacityOfSol
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.CapacityToWolff
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.SubcriticalRegime

/-!
# Phuc–Verbitsky Four-Way Lane–Emden Equivalence (Proof) (under standard Lean axioms)

This module assembles the complete proof under standard Lean axioms (zero `sorry`, zero `axiom`,
zero `megatheorem`)
of the Phuc–Verbitsky (2008) four-way Lane–Emden equivalence across all $N \ge 1$, $1 < p \le N$,
and $q > p - 1$, re-exporting its three submodules:

1. `PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.HardyDoubling`: weighted reverse
   Hardy inequality on $(0, R]$ (`TauCeti.PDE.lintegral_rpow_lintegral_Ioc_le`) and radius-$2r$
   doubling for truncated Wolff potentials
   (`TauCeti.PDE.lintegral_wolffIntegrand_two_mul_le_three_mul`).
2. `PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.TestingToIterated`: uniform
   self-testing ball Morrey bound (`TauCeti.PDE.exists_ball_morrey_bound_of_wolffTestingCond`) and
   Phuc–Verbitsky Lemma 3.1 implication `(3) → (4)`
   (`TauCeti.PDE.satisfiesIteratedWolffCond_of_wolffTestingCond`).
3. `PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.IteratedToSol`: Phuc–Verbitsky
   implication `(4) → (1)` (`TauCeti.PDE.hasPowerSourceRenormalizedSol_of_iteratedWolffCond`) via
   Wolff quasi-subadditivity and (under standard Lean axioms) almost-everywhere barrier monotone
   iteration.

In the Serrin-subcritical and borderline $p = N$ regime $((N - p) q < N (p - 1))$, conditions `(2)`
and `(3)` hold unconditionally via `satisfiesBesselCapacityCond_of_subcritical` and
`satisfiesWolffTestingCond_of_subcritical`, yielding `(4)` and `(1)` by `(3) → (4) → (1)`. In the
supercritical/critical regime $(N (p - 1) \le (N - p) q$, which forces $p < N)$, the full cycle
`(1) → (2) → (3) → (4) → (1)` closes via `DyadicBesselCapacity`, `TestingToIterated`, and
`IteratedToSol`.

## Main declarations

* `TauCeti.PDE.phucVerbitsky_laneEmden_tfae_proved`: pure-proof under standard Lean axioms of the
  four-way Phuc–Verbitsky
  Lane–Emden `List.TFAE` matching the exact signature of `phucVerbitsky_laneEmden_tfae`.
* `TauCeti.PDE.hasPowerSourceRenormalizedSol_iff_iteratedWolff_proved`: direct `(1) ↔ (4)`
  equivalence under standard Lean axioms.
* `TauCeti.PDE.exists_pos_measure_laneEmden_all_four_ball_proved`: active positive-measure witness
  on $B_1(0) \subseteq \mathbb{R}^N$ satisfying all four conditions for every $1 < p \le N$,
  $q > p - 1$.
* `TauCeti.PDE.not_laneEmden_dirac_ball_fin3_supercritical_proved`: proved in Lean with standard
  axioms, supercritical
  obstruction showing all four conditions fail for $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$
  at $(p, q) = (2, 4)$.
* `TauCeti.PDE.laneEmden_dirac_ball_fin3_subcritical_proved`: proved under standard Lean axioms,
  subcritical witness showing
  all four conditions hold for $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ at $(p, q) = (2, 2)$.
* `TauCeti.PDE.laneEmden_dirac_ball_fin2_borderline_proved`: proved under standard Lean axioms,
  borderline $p = N$ witness
  showing all four conditions hold for $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^2$ at
  $(p, q) = (2, 2)$.
-/

public section
noncomputable section

open Bornology MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. standard Lean axioms Four-Way Phuc–Verbitsky Lane–Emden Equivalence -/

section LaneEmdenTFAE

/-- **Phuc–Verbitsky four-way Lane–Emden equivalence (pure-proof under standard Lean axioms).**
For $N \ge 1$,
$1 < p \le N$, $q > p - 1$, bounded open $\Omega \subseteq \mathbb{R}^N$, and a finite Borel
measure $\mu$ compactly supported inside $\Omega$, the four conditions — power-source renormalized
solvability, Bessel capacity domination, localized Wolff testing, and the iterated Wolff bound —
are pairwise equivalent.

Reference: N. C. Phuc & I. E. Verbitsky, *Quasilinear and Hessian equations of Lane–Emden type*,
Ann. of Math. (2) 168 (2008), 859–914. -/
theorem phucVerbitsky_laneEmden_tfae_proved {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ K ⊆ Ω ∧ μ (Ω \ K) = 0) :
    List.TFAE [
      HasPowerSourceRenormalizedSol p q Ω μ,
      SatisfiesBesselCapacityCond p q Ω μ,
      SatisfiesWolffTestingCond p q Ω μ,
      SatisfiesIteratedWolffCond p q Ω μ
    ] := by
  rcases lt_or_ge (((N : ℝ) - p) * q) ((N : ℝ) * (p - 1)) with hsub | hsup
  · have h2 : SatisfiesBesselCapacityCond p q Ω μ :=
      satisfiesBesselCapacityCond_of_subcritical hp1 hq hsub hμ
    have h3 : SatisfiesWolffTestingCond p q Ω μ :=
      satisfiesWolffTestingCond_of_subcritical hp1 hq hsub hμ
    have h4 : SatisfiesIteratedWolffCond p q Ω μ :=
      satisfiesIteratedWolffCond_of_wolffTestingCond hp1 hpN hq hΩ.measurableSet hΩb hμ h3
    have h1 : HasPowerSourceRenormalizedSol p q Ω μ :=
      hasPowerSourceRenormalizedSol_of_iteratedWolffCond hp1 hpN hq hΩ hΩb hμ h4
    tfae_have 1 → 2 := fun _ ↦ h2
    tfae_have 2 → 3 := fun _ ↦ h3
    tfae_have 3 → 4 := fun _ ↦ h4
    tfae_have 4 → 1 := fun _ ↦ h1
    tfae_finish
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hq_pos : 0 < q := hp1_pos.trans hq
    have hpN_lt : p < (N : ℝ) := by
      have hprod_pos : 0 < ((N : ℝ) - p) * q :=
        (mul_pos hN_pos hp1_pos).trans_le hsup
      linarith [(mul_pos_iff_of_pos_right hq_pos).mp hprod_pos]
    tfae_have 1 → 2 := fun h1 ↦ by
      obtain ⟨K, hK, hKΩ, hμK⟩ := hsupp
      exact satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_supercritical
        hp1 hpN_lt hq hΩ hΩb hμ hK hKΩ hμK h1
    tfae_have 2 → 3 := fun h2 ↦
      PaperLib.satisfiesWolffTestingCond_of_besselCapacityCond hp1 hpN_lt hq hΩ.measurableSet
        hΩb hμ h2
    tfae_have 3 → 4 := fun h3 ↦
      satisfiesIteratedWolffCond_of_wolffTestingCond hp1 hpN hq hΩ.measurableSet hΩb hμ h3
    tfae_have 4 → 1 := fun h4 ↦
      hasPowerSourceRenormalizedSol_of_iteratedWolffCond hp1 hpN hq hΩ hΩb hμ h4
    tfae_finish

/-- Under standard Lean axioms, equivalence between power-source renormalized solvability and the
iterated Wolff
condition on bounded open $\Omega \subseteq \mathbb{R}^N$. -/
theorem hasPowerSourceRenormalizedSol_iff_iteratedWolff_proved {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ K ⊆ Ω ∧ μ (Ω \ K) = 0) :
    HasPowerSourceRenormalizedSol p q Ω μ ↔ SatisfiesIteratedWolffCond p q Ω μ :=
  (phucVerbitsky_laneEmden_tfae_proved hp1 hpN hq hΩ hΩb hμ hsupp).out 1 4

end LaneEmdenTFAE

/-! ### 2. standard Lean axioms Active, Subcritical, Borderline, and Supercritical Obstruction
Witnesses -/

section Witnesses

private lemma dirac_zero_compact_support_unitBall {N : ℕ} :
    ∃ K : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact K ∧ K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ∧
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin N)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ K) = 0 :=
  ⟨{0}, isCompact_singleton, singleton_subset_iff.mpr (Metric.mem_ball_self one_pos), by
    rw [Measure.dirac_apply' 0 (measurableSet_ball.diff (measurableSet_singleton 0)),
      indicator_of_notMem (show (0 : EuclideanSpace ℝ (Fin N)) ∉ Metric.ball 0 1 \ {0} from
        fun h ↦ h.2 (mem_singleton 0))]⟩

/-- Active (under standard Lean axioms) positive-measure witness on $B_1(0) \subseteq \mathbb{R}^N$:
for every
$N \ge 1$, $1 < p \le N$, and $q > p - 1$, there exists a nonzero finite compactly supported
Borel measure $\mu$ on $B_1(0)$ satisfying all four Phuc–Verbitsky Lane–Emden conditions. -/
theorem exists_pos_measure_laneEmden_all_four_ball_proved {N : ℕ} [NeZero N] {p q : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q) :
    let B₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    ∃ μ : Measure (EuclideanSpace ℝ (Fin N)),
      μ B₁ ≠ 0 ∧ μ B₁ < ⊤ ∧
      HasPowerSourceRenormalizedSol p q B₁ μ ∧
      SatisfiesBesselCapacityCond p q B₁ μ ∧
      SatisfiesWolffTestingCond p q B₁ μ ∧
      SatisfiesIteratedWolffCond p q B₁ μ := by
  intro B₁
  set K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (1 / 2)
  set μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (K.indicator (fun _ ↦ (1 : ℝ)) x)
  have hK_sub : K ⊆ B₁ := Metric.closedBall_subset_ball (by norm_num)
  have hμ_eq : μ = volume.restrict K := by
    refine Measure.ext fun A hAm ↦ ?_
    rw [withDensity_apply _ hAm, Measure.restrict_apply hAm]
    have hfun : (fun x ↦ ENNReal.ofReal (K.indicator (fun _ ↦ (1 : ℝ)) x)) =
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [hfun, lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_closedBall, inter_comm]
  have hμ_pos : μ B₁ ≠ 0 := by
    rw [hμ_eq, Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hK_sub]
    exact ((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N))
      (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
  have hμ_fin : μ B₁ < ⊤ := by
    rw [hμ_eq, Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hK_sub]
    exact measure_closedBall_lt_top
  have hsupp : ∃ K' : Set (EuclideanSpace ℝ (Fin N)), IsCompact K' ∧ K' ⊆ B₁ ∧ μ (B₁ \ K') = 0 :=
    ⟨K, isCompact_closedBall 0 (1 / 2), hK_sub, by
      rw [hμ_eq, Measure.restrict_apply (measurableSet_ball.diff measurableSet_closedBall),
        sdiff_inter_self, measure_empty]⟩
  have hbes : SatisfiesBesselCapacityCond p q B₁ μ :=
    satisfiesBesselCapacityCond_withDensity_of_le hp1 hq zero_le_one fun x _ ↦ by
      by_cases hx : x ∈ K <;> simp [hx]
  have htfae := phucVerbitsky_laneEmden_tfae_proved hp1 hpN hq Metric.isOpen_ball
    Metric.isBounded_ball hμ_fin hsupp
  exact ⟨μ, hμ_pos, hμ_fin, (htfae.out 1 2).mpr hbes, hbes, (htfae.out 3 2).mpr hbes,
    (htfae.out 4 2).mpr hbes⟩

/-- Under standard Lean axioms, supercritical Dirac obstruction: on $B_1(0) \subseteq
\mathbb{R}^3$ at
$(p, q) = (2, 4)$, the unit Dirac mass $\delta_0$ violates all four Phuc–Verbitsky Lane–Emden
conditions simultaneously. -/
theorem not_laneEmden_dirac_ball_fin3_supercritical_proved :
    let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let δ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    ¬ HasPowerSourceRenormalizedSol 2 4 B₁ δ₀ ∧
    ¬ SatisfiesBesselCapacityCond 2 4 B₁ δ₀ ∧
    ¬ SatisfiesWolffTestingCond 2 4 B₁ δ₀ ∧
    ¬ SatisfiesIteratedWolffCond 2 4 B₁ δ₀ := by
  intro B₁ δ₀
  have htfae := phucVerbitsky_laneEmden_tfae_proved (N := 3) (p := 2) (q := 4)
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball
    (measure_lt_top _ _) dirac_zero_compact_support_unitBall
  have hnot3 : ¬ SatisfiesWolffTestingCond 2 4 B₁ δ₀ := not_satisfiesWolffTestingCond_dirac_ball
  exact ⟨fun h ↦ hnot3 ((htfae.out 1 3).mp h), fun h ↦ hnot3 ((htfae.out 2 3).mp h),
    hnot3, not_satisfiesIteratedWolffCond_dirac_ball⟩

/-- Under standard Lean axioms, subcritical Dirac witness: on $B_1(0) \subseteq \mathbb{R}^3$ at
$(p, q) = (2, 2)$,
the unit Dirac mass $\delta_0$ satisfies all four Phuc–Verbitsky Lane–Emden conditions. -/
theorem laneEmden_dirac_ball_fin3_subcritical_proved :
    let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let δ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    HasPowerSourceRenormalizedSol 2 2 B₁ δ₀ ∧
    SatisfiesBesselCapacityCond 2 2 B₁ δ₀ ∧
    SatisfiesWolffTestingCond 2 2 B₁ δ₀ ∧
    SatisfiesIteratedWolffCond 2 2 B₁ δ₀ := by
  intro B₁ δ₀
  have htfae := phucVerbitsky_laneEmden_tfae_proved (N := 3) (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball
    (measure_lt_top _ _) dirac_zero_compact_support_unitBall
  have h3 : SatisfiesWolffTestingCond 2 2 B₁ δ₀ := satisfiesWolffTestingCond_dirac_subcritical
  exact ⟨(htfae.out 1 3).mpr h3, satisfiesBesselCapacityCond_dirac_subcritical, h3,
    (htfae.out 4 3).mpr h3⟩

/-- Under standard Lean axioms, borderline ($p = N$) Dirac witness: on $B_1(0) \subseteq
\mathbb{R}^2$ at
$(p, q) = (2, 2)$, the unit Dirac mass $\delta_0$ satisfies all four Phuc–Verbitsky Lane–Emden
conditions. -/
theorem laneEmden_dirac_ball_fin2_borderline_proved :
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let δ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    HasPowerSourceRenormalizedSol 2 2 B₁ δ₀ ∧
    SatisfiesBesselCapacityCond 2 2 B₁ δ₀ ∧
    SatisfiesWolffTestingCond 2 2 B₁ δ₀ ∧
    SatisfiesIteratedWolffCond 2 2 B₁ δ₀ := by
  intro B₁ δ₀
  have hμ : δ₀ B₁ < ⊤ := measure_lt_top _ _
  have htfae := phucVerbitsky_laneEmden_tfae_proved (N := 2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball
    hμ dirac_zero_compact_support_unitBall
  have h3 : SatisfiesWolffTestingCond 2 2 B₁ δ₀ :=
    satisfiesWolffTestingCond_of_subcritical (by norm_num) (by norm_num) (by norm_num) hμ
  exact ⟨(htfae.out 1 3).mpr h3, (htfae.out 2 3).mpr h3, h3, (htfae.out 4 3).mpr h3⟩

end Witnesses

end TauCeti.PDE
