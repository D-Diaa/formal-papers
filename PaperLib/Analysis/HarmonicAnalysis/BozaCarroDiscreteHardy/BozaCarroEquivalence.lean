/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.BiorthogonalSplines
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.BozaCarroExtension

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Boza--Carro Equivalence Between Discrete and Continuous Atomic Hardy Spaces

Two-sided Boza--Carro equivalence between `H^{p, q, s}_{at}(ℤ^n)` and `H^{p, ∞, s}_{at}(ℝ^n)`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
left-inverse identity `R_χ ∘ E_Φ = id`, backward restriction boundedness on `H^{p, ∞, s}_{at}(ℝ^n)`,
two-sided energy/membership/quasinorm equivalence (`H^p(ℤ^n) ≃ H^p(ℝ^n)`), and non-vacuity and
point-mass separation witnesses.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.contToDiscreteRestriction_extension_apply`,
  `PaperLib.BozaCarroDiscreteHardy.contToDiscreteRestriction_extension_eq_self`,
  `PaperLib.BozaCarroDiscreteHardy.IsBiorthogonalSplinePair.restriction_extension_eq_self`,
  `PaperLib.BozaCarroDiscreteHardy.contToDiscreteRestriction_biorthogonalSpline_extension_eq_self`:
  left-inverse identities `R_χ (E_Φ b) = b`.
* `PaperLib.BozaCarroDiscreteHardy.isDiscretePQAtom_contToDiscreteRestriction`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_top_restriction_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_restriction_le`,
  `PaperLib.BozaCarroDiscreteHardy.MemContAtomicHardy.restriction`: backward Hardy-space
  boundedness.
* `exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_extension`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_iff_memContAtomicHardy_extension`,
  `exists_discreteAtomicHardyNorm_equiv_contAtomicHardyNorm_extension`:
  two-sided Boza--Carro energy, membership, and quasinorm equivalence.
* `PaperLib.BozaCarroDiscreteHardy.discreteToContExtension_tentKernel_apply_int`,
  `PaperLib.BozaCarroDiscreteHardy.not_memContAtomicHardy_extension_single`: interpolation and
  point-mass separation witnesses.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

variable {n : ℕ}

/-! ### 1. Left Inverse (`R_χ ∘ E_Φ = id`) -/

section LeftInverse

private lemma exists_nat_ball_subset_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : E → ℂ} (hf : HasCompactSupport f) :
    ∃ R : ℕ, 1 ≤ R ∧ Function.support f ⊆ Metric.ball (0 : E) (R : ℝ) := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_ball (0 : E)
  refine ⟨Nat.ceil r + 1, Nat.le_add_left 1 _, fun x hx ↦ ?_⟩
  have hmem := hr (subset_tsupport f hx)
  rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
  exact hmem.trans_le ((Nat.le_ceil r).trans (by exact_mod_cast Nat.le_succ _))

private lemma integrable_of_bounded_compactSupport {f : (Fin n → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_supp : HasCompactSupport f)
    {M : ℝ} (hf_bd : ∀ x, ‖f x‖ ≤ M) : Integrable f volume := by
  obtain ⟨R, _, hR⟩ := exists_nat_ball_subset_of_hasCompactSupport hf_supp
  have hint : IntegrableOn f (Metric.closedBall 0 (R : ℝ)) volume :=
    IntegrableOn.of_bound (isCompact_closedBall (0 : Fin n → ℝ) (R : ℝ)).measure_lt_top
      hf_meas.restrict (max M 0) (ae_restrict_of_forall_mem
        Metric.isClosed_closedBall.measurableSet fun x _ ↦ (hf_bd x).trans (le_max_left _ _))
  rw [← Set.indicator_eq_self.mpr fun _ hx ↦ Metric.ball_subset_closedBall (hR hx)]
  exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hint

private lemma bddAbove_range_norm_of_isContTestFun {s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsContTestFun n s φ) : BddAbove (Set.range fun x : Fin n → ℝ ↦ ‖φ x‖) := by
  obtain ⟨M, hM⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  exact ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hM x⟩

private lemma isContTestFun_sub_int {s : ℕ} {χ : (Fin n → ℝ) → ℂ}
    (hχ : IsContTestFun n s χ) (j : Fin n → ℤ) :
    IsContTestFun n s (fun x : Fin n → ℝ ↦ χ (x - fun l ↦ (j l : ℝ))) :=
  ⟨hχ.1.comp (contDiff_id.sub contDiff_const),
    hχ.2.comp_homeomorph (Homeomorph.subRight (fun l ↦ (j l : ℝ)))⟩

/-- Pointwise left-inverse identity `R_χ (E_Φ b) j = b j` for any bounded, compactly
supported, `AEStronglyMeasurable` biorthogonal kernel pair `(Φ, χ)`. -/
theorem contToDiscreteRestriction_extension_apply {Φ χ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_bd : BddAbove (Set.range fun x ↦ ‖Φ x‖))
    (hχ_meas : AEStronglyMeasurable χ volume) (hχ_supp : HasCompactSupport χ)
    (hχ_bd : BddAbove (Set.range fun x ↦ ‖χ x‖))
    (horth : ∀ k : Fin n → ℤ,
      ∫ x : Fin n → ℝ, Φ x * χ (x - fun l ↦ (k l : ℝ)) = if k = 0 then 1 else 0)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction χ (discreteToContExtension Φ b) j = b j := by
  obtain ⟨MΦ, hMΦ_bd⟩ := hΦ_bd; obtain ⟨Mχ, hMχ_bd⟩ := hχ_bd
  obtain ⟨RΦ, _, hRΦ⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ_supp
  obtain ⟨Rχ, _, hRχ⟩ := exists_nat_ball_subset_of_hasCompactSupport hχ_supp
  let J : Finset (Fin n → ℤ) := Fintype.piFinset fun l : Fin n ↦
    Finset.Icc (j l - (Rχ : ℤ) - (RΦ : ℤ) - 1) (j l + (Rχ : ℤ) + (RΦ : ℤ) + 1)
  have hj_mem : j ∈ J := Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_Icc.mpr (by omega)
  have hk_mem : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ),
      χ (x - fun l ↦ (j l : ℝ)) ≠ 0 → Φ (x - fun l ↦ (k l : ℝ)) ≠ 0 → k ∈ J := by
    intro x k hχ_ne hΦ_ne
    have hbx := hRχ hχ_ne; have hbk := hRΦ hΦ_ne; rw [Metric.mem_ball, dist_zero_right] at hbx hbk
    refine Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_Icc.mpr ?_
    have h1 := Real.norm_eq_abs _ ▸ (norm_le_pi_norm (x - fun l ↦ (j l : ℝ)) l).trans_lt hbx
    have h2 := Real.norm_eq_abs _ ▸ (norm_le_pi_norm (x - fun l ↦ (k l : ℝ)) l).trans_lt hbk
    rw [Pi.sub_apply, abs_lt] at h1 h2
    exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
      Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩
  have hfun_eq : (fun x : Fin n → ℝ ↦
        discreteToContExtension Φ b x * χ (x - fun l ↦ (j l : ℝ))) =
      fun x ↦ ∑ k ∈ J, b k * (Φ (x - fun l ↦ (k l : ℝ)) * χ (x - fun l ↦ (j l : ℝ))) := by
    ext x; by_cases hχ0 : χ (x - fun l ↦ (j l : ℝ)) = 0
    · simp [hχ0]
    · rw [discreteToContExtension_def, tsum_eq_sum (s := J) fun k hk ↦ by
        by_contra hm; exact hk (hk_mem x k hχ0 (right_ne_zero_of_mul hm)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hintΦ := integrable_of_bounded_compactSupport hΦ_meas hΦ_supp fun x ↦ hMΦ_bd ⟨x, rfl⟩
  have hint_term : ∀ k : Fin n → ℤ, Integrable (fun x : Fin n → ℝ ↦
      Φ (x - fun l ↦ (k l : ℝ)) * χ (x - fun l ↦ (j l : ℝ))) volume := fun k ↦ by
    have hΦk := ((measurePreserving_sub_right (volume : Measure (Fin n → ℝ))
      (fun l ↦ (k l : ℝ))).integrable_comp_emb (Homeomorph.subRight _).measurableEmbedding).mpr
        hintΦ
    simpa only [Function.comp_apply, mul_comm] using hΦk.bdd_mul
      (hχ_meas.comp_quasiMeasurePreserving (measurePreserving_sub_right
        (volume : Measure (Fin n → ℝ)) (fun l ↦ (j l : ℝ))).quasiMeasurePreserving)
      (ae_of_all _ fun _ ↦ hMχ_bd ⟨_, rfl⟩)
  rw [contToDiscreteRestriction_def, hfun_eq,
    integral_finsetSum _ fun k _ ↦ (hint_term k).const_mul (b k)]
  have hshift_int : ∀ k : Fin n → ℤ,
      ∫ x : Fin n → ℝ, Φ (x - fun l ↦ (k l : ℝ)) * χ (x - fun l ↦ (j l : ℝ)) =
        if k = j then (1 : ℂ) else 0 := fun k ↦ by
    have hsub_eq : (fun y : Fin n → ℝ ↦
          Φ ((y + fun l ↦ (k l : ℝ)) - fun l ↦ (k l : ℝ)) *
            χ ((y + fun l ↦ (k l : ℝ)) - fun l ↦ (j l : ℝ))) =
        fun y ↦ Φ y * χ (y - fun l ↦ ((j - k) l : ℝ)) := by
      ext y; rw [add_sub_cancel_right]; congr 2; ext l
      simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]; ring
    rw [← (measurePreserving_add_right (volume : Measure (Fin n → ℝ))
        (fun l ↦ (k l : ℝ))).integral_comp (Homeomorph.addRight _).measurableEmbedding
        (fun x : Fin n → ℝ ↦ Φ (x - fun l ↦ (k l : ℝ)) * χ (x - fun l ↦ (j l : ℝ))),
      hsub_eq, horth (j - k)]
    simp only [sub_eq_zero, eq_comm]
  simp_rw [integral_const_mul, hshift_int]
  rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne]) (fun h ↦ absurd hj_mem h)]; simp

/-- Global left-inverse identity `R_χ (E_Φ b) = b` for any bounded, compactly supported,
`AEStronglyMeasurable` biorthogonal kernel pair `(Φ, χ)`. -/
theorem contToDiscreteRestriction_extension_eq_self {Φ χ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_bd : BddAbove (Set.range fun x ↦ ‖Φ x‖))
    (hχ_meas : AEStronglyMeasurable χ volume) (hχ_supp : HasCompactSupport χ)
    (hχ_bd : BddAbove (Set.range fun x ↦ ‖χ x‖))
    (horth : ∀ k : Fin n → ℤ,
      ∫ x : Fin n → ℝ, Φ x * χ (x - fun l ↦ (k l : ℝ)) = if k = 0 then 1 else 0)
    (b : (Fin n → ℤ) → ℂ) :
    contToDiscreteRestriction χ (discreteToContExtension Φ b) = b :=
  funext fun j ↦ contToDiscreteRestriction_extension_apply hΦ_meas hΦ_supp hΦ_bd
    hχ_meas hχ_supp hχ_bd horth b j

/-- Pointwise left-inverse identity for a biorthogonal spline pair `(Φ, χ)`. -/
theorem IsBiorthogonalSplinePair.restriction_extension_apply {s : ℕ} {Φ χ : (Fin n → ℝ) → ℂ}
    (hpair : IsBiorthogonalSplinePair n s Φ χ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction χ (discreteToContExtension Φ b) j = b j :=
  contToDiscreteRestriction_extension_apply
    hpair.testFun_left.1.continuous.aestronglyMeasurable hpair.testFun_left.2
    (bddAbove_range_norm_of_isContTestFun hpair.testFun_left)
    hpair.testFun_right.1.continuous.aestronglyMeasurable hpair.testFun_right.2
    (bddAbove_range_norm_of_isContTestFun hpair.testFun_right) hpair.biorthogonal b j

/-- Global left-inverse identity for a biorthogonal spline pair `(Φ, χ)`. -/
theorem IsBiorthogonalSplinePair.restriction_extension_eq_self {s : ℕ} {Φ χ : (Fin n → ℝ) → ℂ}
    (hpair : IsBiorthogonalSplinePair n s Φ χ) (b : (Fin n → ℤ) → ℂ) :
    contToDiscreteRestriction χ (discreteToContExtension Φ b) = b :=
  funext fun j ↦ hpair.restriction_extension_apply b j

/-- Pointwise left-inverse identity for the explicit biorthogonal spline pair. -/
theorem contToDiscreteRestriction_biorthogonalSpline_extension_apply (n s : ℕ)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction (biorthogonalSplineRight n s)
      (discreteToContExtension (biorthogonalSplineLeft n s) b) j = b j :=
  (isBiorthogonalSplinePair_biorthogonalSpline n s).restriction_extension_apply b j

/-- Global left-inverse identity for the explicit biorthogonal spline pair. -/
theorem contToDiscreteRestriction_biorthogonalSpline_extension_eq_self (n s : ℕ)
    (b : (Fin n → ℤ) → ℂ) :
    contToDiscreteRestriction (biorthogonalSplineRight n s)
      (discreteToContExtension (biorthogonalSplineLeft n s) b) = b :=
  (isBiorthogonalSplinePair_biorthogonalSpline n s).restriction_extension_eq_self b

end LeftInverse

/-! ### 2. Backward Restriction (`R_χ : H^{p,∞,s}_{at}(ℝ^n) → H^{p,q,s'}_{at}(ℤ^n)`) -/

section BackwardRestriction

/-- Single continuous-atom mapping under `R_χ`: for `0 < p`, `discreteHardyOrder n p ≤ s`, and
a `C^{s+1}_c(ℝ^n)` kernel `χ` reproducing degree-`≤ s` polynomials, there exists a uniform `C > 0`
such that `(C⁻¹) • R_χ a` is a discrete `(p, ∞, s)`-atom for every continuous `(p, ∞, s)`-atom
`a`. -/
theorem isDiscretePQAtom_contToDiscreteRestriction {p : ℝ} (hp₀ : 0 < p)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {χ : (Fin n → ℝ) → ℂ} (hχ : IsContTestFun n s χ)
    (hpoly : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
        contPolySubmodule n s) :
    ∃ C > (0 : ℝ), ∀ (a₀ : Fin n → ℝ) (r : ℝ), 0 < r → ∀ {a : (Fin n → ℝ) → ℂ},
      IsContCubePQAtom p ∞ s (contCube a₀ r) a →
        ∃ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L ∧
          IsDiscretePQAtom p ∞ s (discreteCube k₀ L)
            ((C⁻¹ : ℂ) • contToDiscreteRestriction χ a) := by
  obtain ⟨Rχ, hRχ_pos, hRχ⟩ := exists_nat_ball_subset_of_hasCompactSupport hχ.2
  obtain ⟨Mχ, _, hMχ⟩ := hχ.2.exists_bound_iteratedFDeriv_of_contDiff hχ.1
  let M : ℝ := max Mχ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Mχ 1)
  have hχ_bd : ∀ y : Fin n → ℝ, ‖χ y‖ ≤ M := fun y ↦ by
    simpa only [norm_iteratedFDeriv_zero] using (hMχ 0 (Nat.zero_le _) y).trans (le_max_left Mχ 1)
  let C : ℝ := M * (2 * (Rχ : ℝ)) ^ n * (2 * (Rχ : ℝ) + 5) ^ ((n : ℝ) / p)
  have hC_pos : 0 < C := by have : (1 : ℝ) ≤ (Rχ : ℝ) := Nat.one_le_cast.mpr hRχ_pos; positivity
  refine ⟨C, hC_pos, fun a₀ r hr a ha ↦ ?_⟩
  let k₀ : Fin n → ℤ := fun l ↦ ⌊a₀ l⌋ - (Rχ : ℤ) - 1; let L : ℕ := Nat.ceil r + 2 * Rχ + 3
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hchi_zero_of : ∀ x ∈ contCube a₀ r, ∀ j : Fin n → ℤ,
      j ∉ discreteCube k₀ L → χ (x - fun l ↦ (j l : ℝ)) = 0 := fun x hx j hj ↦ by
    by_contra hne; have hball := hRχ hne; rw [Metric.mem_ball, dist_zero_right] at hball
    apply hj; rw [mem_discreteCube]; intro l
    have hnl : ‖x l - (j l : ℝ)‖ < (Rχ : ℝ) :=
      (norm_le_pi_norm (x - fun l ↦ (j l : ℝ)) l).trans_lt hball
    rw [Real.norm_eq_abs, abs_lt] at hnl
    have hxl := (mem_contCube.mp hx) l; have hfl := Int.floor_le (a₀ l)
    have hfl1 := Int.lt_floor_add_one (a₀ l); have hcr := Nat.le_ceil r
    exact ⟨Int.cast_le (R := ℝ).mp (by dsimp [k₀]; push_cast; linarith),
      Int.cast_lt (R := ℝ).mp (by dsimp [k₀, L]; push_cast; linarith)⟩
  have hsupp : ∀ j, j ∉ discreteCube k₀ L →
      ((C⁻¹ : ℂ) • contToDiscreteRestriction χ a) j = 0 := fun j hj ↦ by
    rw [Pi.smul_apply, smul_eq_mul, contToDiscreteRestriction_def]
    simp [show (fun x : Fin n → ℝ ↦ a x * χ (x - fun l ↦ (j l : ℝ))) = 0 from funext fun x ↦ by
      by_cases hx : x ∈ contCube a₀ r
      · simp [hchi_zero_of x hx j hj]
      · simp [ha.eq_zero_of_notMem x hx]]
  have hint_j : ∀ j : Fin n → ℤ,
      Integrable (fun x : Fin n → ℝ ↦ a x * χ (x - fun l ↦ (j l : ℝ))) volume := fun j ↦
    (ha.norm_integral_mul_le_zero_order le_top
      (hχ.1.continuous.comp (continuous_id.sub continuous_const)) hr (fun _ _ ↦ hχ_bd _)).1
  have hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      ∑ j ∈ discreteCube k₀ L, multiPow j β * ((C⁻¹ : ℂ) • contToDiscreteRestriction χ a) j =
        0 := fun β hβ ↦ by
    have hterm : ∀ j ∈ discreteCube k₀ L,
        multiPow j β * ((C⁻¹ : ℂ) • contToDiscreteRestriction χ a) j =
          (C⁻¹ : ℂ) * ∫ x : Fin n → ℝ,
            a x * (multiPow j β * χ (x - fun l ↦ (j l : ℝ))) := fun j _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, contToDiscreteRestriction_def,
        show (fun x : Fin n → ℝ ↦ a x * (multiPow j β * χ (x - fun l ↦ (j l : ℝ)))) =
          fun x ↦ multiPow j β * (a x * χ (x - fun l ↦ (j l : ℝ))) by ext x; ring,
        integral_const_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← integral_finsetSum _ fun j _ ↦ by
        simpa only [mul_left_comm] using (hint_j j).const_mul (multiPow j β)]
    have hint_eq : ∫ x : Fin n → ℝ, ∑ j ∈ discreteCube k₀ L,
          a x * (multiPow j β * χ (x - fun l ↦ (j l : ℝ))) =
        ∫ x : Fin n → ℝ, a x * (∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) :=
      integral_congr_ae (ae_of_all volume fun x ↦ by
        dsimp only; rw [← Finset.mul_sum]
        by_cases hx : x ∈ contCube a₀ r
        · congr 1; exact (tsum_eq_sum fun j hj ↦ by rw [hchi_zero_of x hx j hj, mul_zero]).symm
        · simp [ha.eq_zero_of_notMem x hx])
    rw [hint_eq, ha.integral_mul_poly_eq_zero le_top le_rfl (hpoly β hβ), mul_zero]
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hcard_pow : ((discreteCube k₀ L).card : ℝ) ^ (-p⁻¹) = (L : ℝ) ^ (-((n : ℝ) / p)) := by
    rw [card_discreteCube, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL_r_pos.le]
    congr 1; ring
  have hnorm_res : ∀ j : Fin n → ℤ,
      ‖((C⁻¹ : ℂ) • contToDiscreteRestriction χ a) j‖ ≤
        ((discreteCube k₀ L).card : ℝ) ^ (-p⁻¹) := fun j ↦ by
    rw [hcard_pow, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hC_pos, inv_mul_le_iff₀ hC_pos, contToDiscreteRestriction_def]
    rcases le_or_gt r 1 with hr1 | hr1
    · let φ : (Fin n → ℝ) → ℂ := fun x ↦ χ (x - fun l ↦ (j l : ℝ))
      have htay := (ha.norm_integral_mul_le_taylor le_top
        (hχ.1.comp (contDiff_id.sub contDiff_const)) hr fun x _ ↦ by
          change ‖iteratedFDeriv ℝ (s + 1) φ x‖ ≤ M
          dsimp [φ]; rw [iteratedFDeriv_comp_sub]
          exact (hMχ (s + 1) le_rfl _).trans (le_max_left Mχ 1)).2
      have hfact : (Nat.factorial s : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos s)
      have hexp : 0 ≤ (s : ℝ) + 1 + (n : ℝ) * (1 - p⁻¹) := by
        have hlt := lt_discreteHardyOrder_add_one n p
        have hs_c : (discreteHardyOrder n p : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs; linarith
      have hbdM : ‖∫ x, a x * χ (x - fun l ↦ (j l : ℝ))‖ ≤ M :=
        htay.trans ((mul_le_of_le_one_right (mul_nonneg (by positivity) hM_pos.le)
          (Real.rpow_le_one hr.le hr1 hexp)).trans (mul_le_of_le_one_left hM_pos.le hfact))
      have hL_ub : (L : ℝ) ≤ 2 * (Rχ : ℝ) + 5 := by
        have hc : (Nat.ceil r : ℝ) ≤ 1 := by exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast hr1)
        dsimp [L]; push_cast; linarith
      have hL_pow : 1 ≤ (2 * (Rχ : ℝ) + 5) ^ ((n : ℝ) / p) * (L : ℝ) ^ (-((n : ℝ) / p)) := by
        rw [Real.rpow_neg hL_r_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos hL_r_pos _)]
        exact Real.rpow_le_rpow hL_r_pos.le hL_ub (div_nonneg (Nat.cast_nonneg n) hp₀.le)
      have hR_pow : (1 : ℝ) ≤ (2 * (Rχ : ℝ)) ^ n :=
        one_le_pow₀ (by linarith [show (1 : ℝ) ≤ (Rχ : ℝ) from Nat.one_le_cast.mpr hRχ_pos])
      exact hbdM.trans <| (by linarith : M ≤ M * 1 * 1).trans <|
        (mul_le_mul (mul_le_mul_of_nonneg_left hR_pow hM_pos.le) hL_pow zero_le_one
          (by positivity)).trans_eq (by dsimp [C]; ring)
    · have ha_norm_ae : ∀ᵐ x ∂volume, ‖a x‖ ≤ r ^ (-((n : ℝ) / p)) := by
        have heLp := ha.eLpNorm_le
        rw [eLpNorm_exponent_top ha.aestronglyMeasurable, ENNReal.toReal_top, inv_zero, zero_sub,
          volume_real_contCube a₀ hr.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
          show (n : ℝ) * (-p⁻¹) = -((n : ℝ) / p) by ring] at heLp
        filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := volume)] with x hx
        have hx' := hx.trans heLp; rw [← ofReal_norm] at hx'
        exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hr.le _)).mp hx'
      let Bj : Set (Fin n → ℝ) := Metric.ball (fun l : Fin n ↦ (j l : ℝ)) (Rχ : ℝ)
      have hBj_vol : volume Bj = ENNReal.ofReal ((2 * (Rχ : ℝ)) ^ n) :=
        volume_ball_fin (fun l : Fin n ↦ (j l : ℝ)) (by positivity)
      have hdom_int : Integrable (Bj.indicator fun _ : Fin n → ℝ ↦ r ^ (-((n : ℝ) / p)) * M)
          volume := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := by rw [hBj_vol]; exact ENNReal.ofReal_ne_top))
      have hae_dom : ∀ᵐ x ∂volume, ‖a x * χ (x - fun l ↦ (j l : ℝ))‖ ≤
          Bj.indicator (fun _ : Fin n → ℝ ↦ r ^ (-((n : ℝ) / p)) * M) x :=
        ha_norm_ae.mono fun x hx ↦ by
          by_cases hxB : x ∈ Bj
          · rw [Set.indicator_of_mem hxB, norm_mul]
            exact mul_le_mul hx (hχ_bd _) (norm_nonneg _) (Real.rpow_nonneg hr.le _)
          · have hχ0 : χ (x - fun l ↦ (j l : ℝ)) = 0 := by
              by_contra hne; have hball := Metric.mem_ball.mp (hRχ hne)
              rw [dist_zero_right, ← dist_eq_norm] at hball; exact hxB (Metric.mem_ball.mpr hball)
            rw [Set.indicator_of_notMem hxB, hχ0, mul_zero, norm_zero]
      have hbd_int : ‖∫ x, a x * χ (x - fun l ↦ (j l : ℝ))‖ ≤
          M * (2 * (Rχ : ℝ)) ^ n * r ^ (-((n : ℝ) / p)) :=
        (norm_integral_le_integral_norm _).trans <|
          (integral_mono_ae (hint_j j).norm hdom_int hae_dom).trans_eq <| by
            rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
              measureReal_def, hBj_vol, ENNReal.toReal_ofReal (by positivity)]; ring
      have hL_ub : (L : ℝ) ≤ (2 * (Rχ : ℝ) + 5) * r := by
        have hceil := Nat.ceil_lt_add_one hr.le; have : (0 : ℝ) ≤ (Rχ : ℝ) := Nat.cast_nonneg Rχ
        dsimp [L]; push_cast; nlinarith [hr1.le]
      have hr_le : r ^ (-((n : ℝ) / p)) ≤
          (2 * (Rχ : ℝ) + 5) ^ ((n : ℝ) / p) * (L : ℝ) ^ (-((n : ℝ) / p)) := by
        have hpow := (Real.rpow_le_rpow hL_r_pos.le hL_ub
          (div_nonneg (Nat.cast_nonneg n) hp₀.le)).trans_eq (Real.mul_rpow (by positivity) hr.le)
        rw [Real.rpow_neg hr.le, Real.rpow_neg hL_r_pos.le, inv_eq_one_div, inv_eq_one_div,
          mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hr _)
          (Real.rpow_pos_of_pos hL_r_pos _), one_mul]; exact hpow
      exact hbd_int.trans <| (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq
        (by dsimp [C]; ring)
  exact ⟨k₀, L, hL_pos, isDiscretePQAtom_top_iff.mpr
    ⟨isDiscreteCube_discreteCube k₀ hL_pos, hsupp, hnorm_res, hmom⟩⟩

/-- Backward restriction energy bound `H^{p, ∞, s}_{at}(ℝ^n) → H^{p, ∞, s}_{at}(ℤ^n)`. -/
theorem exists_discreteAtomicHardyEPow_top_restriction_le {p : ℝ} (hp₀ : 0 < p)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {χ : (Fin n → ℝ) → ℂ} (hχ : IsContTestFun n s χ)
    (hpoly : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
        contPolySubmodule n s) :
    ∃ C > (0 : ℝ), ∀ F : (Fin n → ℝ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s (contToDiscreteRestriction χ F) ≤
        ENNReal.ofReal C * contAtomicHardyEPow n p ∞ s F := by
  obtain ⟨C₀, hC₀_pos, hatom⟩ := isDiscretePQAtom_contToDiscreteRestriction hp₀ hs hχ hpoly
  let C : ℝ := C₀ ^ p; have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₀_pos p
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  refine ⟨C, hC_pos, fun F ↦ ?_⟩
  have hinv : (ENNReal.ofReal C)⁻¹ *
        discreteAtomicHardyEPow n p ∞ s (contToDiscreteRestriction χ F) ≤
      contAtomicHardyEPow n p ∞ s F := by
    rw [contAtomicHardyEPow_def]
    refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hatom_res : ∀ k : ℕ, ∃ (Qk' : Finset (Fin n → ℤ)) (ak' : (Fin n → ℤ) → ℂ),
        IsDiscretePQAtom p ∞ s Qk' ak' ∧ contToDiscreteRestriction χ (a k) = (C₀ : ℂ) • ak' := by
      intro k; obtain ⟨a₀, r, hr, hQk⟩ := (hdec.atom k).isContCube
      obtain ⟨k₀, L, _, hda⟩ := hatom a₀ r hr (hQk ▸ hdec.atom k)
      refine ⟨discreteCube k₀ L, (C₀⁻¹ : ℂ) • contToDiscreteRestriction χ (a k), hda, ?_⟩
      ext j; simp [Pi.smul_apply, smul_eq_mul, hC₀_pos.ne']
    choose Q' a' ha'_atom ha'_eq using hatom_res
    let lam' : ℕ → ℂ := fun k ↦ (C₀ : ℂ) * lam k
    have hdec' : IsDiscreteAtomicDecomp p ∞ s (contToDiscreteRestriction χ F) lam' Q' a' :=
      { atom := ha'_atom
        summable_rpow := (show (fun k : ℕ ↦ ‖lam' k‖ ^ p) = fun k ↦ C * ‖lam k‖ ^ p from
          funext fun k ↦ by dsimp [lam', C]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hC₀_pos, Real.mul_rpow hC₀_pos.le (norm_nonneg _)]) ▸
          (hdec.summable_rpow hp₀).mul_left C
        hasSum := fun j ↦ by
          have hpt : (fun k : ℕ ↦ lam' k * a' k j) =
              fun k ↦ lam k * ∫ x : Fin n → ℝ, a k x * χ (x - fun l ↦ (j l : ℝ)) := funext fun k ↦
            by
              have hmul : (C₀ : ℂ) * a' k j = contToDiscreteRestriction χ (a k) j := by
                simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (ha'_eq k) j).symm
              rw [show lam' k * a' k j = lam k * ((C₀ : ℂ) * a' k j) by dsimp [lam']; ring,
                hmul, contToDiscreteRestriction_def]
          rw [hpt, contToDiscreteRestriction_def]
          exact hdec.hasSum (fun x ↦ χ (x - fun l ↦ (j l : ℝ))) (isContTestFun_sub_int hχ j) }
    have htsum_eq : ∑' k : ℕ, ‖lam' k‖ₑ ^ p = ENNReal.ofReal C * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_; dsimp [lam', C]
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hC₀_pos, ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le hp₀.le]
    have hmul := mul_le_mul_of_nonneg_left
      ((discreteAtomicHardyEPow_le_of_decomp hdec').trans_eq htsum_eq) bot_le
      (a := (ENNReal.ofReal C)⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at hmul
  have hmul := mul_le_mul_of_nonneg_left hinv bot_le (a := ENNReal.ofReal C)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at hmul

private lemma eq_zero_of_memContAtomicHardy_dim_zero {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin 0 → ℝ) → ℂ} (hf : MemContAtomicHardy 0 p q s f) : f = 0 := by
  obtain ⟨lam, Q, a, hdec⟩ := memContAtomicHardy_iff.mp hf
  let φ : (Fin 0 → ℝ) → ℂ := fun _ ↦ 1
  have hsum := hdec.hasSum φ ⟨contDiff_const,
    HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _)⟩
  simp_rw [show ∀ k : ℕ, lam k * ∫ x : Fin 0 → ℝ, a k x * φ x = 0 from fun k ↦ by
    simp only [φ, mul_one, (hdec.atom k).integral_eq_zero, mul_zero]] at hsum
  have hint0 : ∫ x : Fin 0 → ℝ, f x * φ x = 0 := hsum.unique hasSum_zero
  have hf_const : (fun x : Fin 0 → ℝ ↦ f x * φ x) = fun _ ↦ f 0 := by
    ext x; simp [φ, Subsingleton.elim x 0]
  have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    have huniv : contCube (0 : Fin 0 → ℝ) 1 = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ mem_contCube.mpr fun l ↦ l.elim0
    rw [← huniv, volume_real_contCube 0 zero_le_one, pow_zero]
  rw [hf_const, integral_const, Complex.real_smul, hvol, Complex.ofReal_one, one_mul] at hint0
  ext x; rw [Subsingleton.elim x 0, hint0]; rfl

/-- Backward restriction boundedness `R_χ : H^{p, ∞, s}_{at}(ℝ^n) → H^{p, q, s'}_{at}(ℤ^n)`
for arbitrary admissible discrete parameters `1 ≤ q ≤ ∞`, `p < q`, and
`discreteHardyOrder n p ≤ s'`. -/
theorem exists_discreteAtomicHardyEPow_restriction_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {χ : (Fin n → ℝ) → ℂ} (hχ : IsContTestFun n s χ)
    (hpoly : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
        contPolySubmodule n s) :
    ∃ C > (0 : ℝ), ∀ F : (Fin n → ℝ) → ℂ,
      discreteAtomicHardyEPow n p q s' (contToDiscreteRestriction χ F) ≤
        ENNReal.ofReal C * contAtomicHardyEPow n p ∞ s F := by
  obtain ⟨C₁, hC₁, htop⟩ := exists_discreteAtomicHardyEPow_top_restriction_le hp₀ hs hχ hpoly
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨C₁, hC₁, fun F ↦ ?_⟩
    by_cases hF : MemContAtomicHardy 0 p ∞ s F
    · obtain rfl := eq_zero_of_memContAtomicHardy_dim_zero hF
      rw [show contToDiscreteRestriction χ (0 : (Fin 0 → ℝ) → ℂ) = 0 from
          funext (contToDiscreteRestriction_zero χ),
        discreteAtomicHardyEPow_zero hp₀, contAtomicHardyEPow_zero hp₀, mul_zero]
    · rw [eq_top_iff.mpr (not_lt.mp hF), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁).ne']
      exact le_top
  · obtain ⟨C₂, hC₂, _, _, heqv⟩ := discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁
      hq hpq le_top (hpq.trans_le (le_top : q ≤ ∞)) hs' hs
    refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun F ↦ ?_⟩
    exact ((heqv _).1.trans (mul_le_mul_of_nonneg_left (htop F) bot_le)).trans_eq
      (by rw [← mul_assoc, ENNReal.ofReal_mul hC₂.le])

/-- Backward membership: `R_χ F ∈ H^{p, q, s'}_{at}(ℤ^n)` for every `F ∈ H^{p, ∞, s}_{at}(ℝ^n)`. -/
theorem MemContAtomicHardy.restriction {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {χ : (Fin n → ℝ) → ℂ} (hχ : IsContTestFun n s χ)
    (hpoly : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      (fun x : Fin n → ℝ ↦ ∑' j : Fin n → ℤ, multiPow j β * χ (x - fun l ↦ (j l : ℝ))) ∈
        contPolySubmodule n s)
    {F : (Fin n → ℝ) → ℂ} (hF : MemContAtomicHardy n p ∞ s F) :
    MemDiscreteAtomicHardy n p q s' (contToDiscreteRestriction χ F) := by
  obtain ⟨_, _, hle⟩ :=
    exists_discreteAtomicHardyEPow_restriction_le hp₀ hp₁ hq hpq hs hs' hχ hpoly
  exact (hle F).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF)

/-- Backward restriction energy bound for any biorthogonal spline pair `(Φ, χ)`. -/
theorem IsBiorthogonalSplinePair.exists_discreteAtomicHardyEPow_restriction_le {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s s' : ℕ} (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {Φ χ : (Fin n → ℝ) → ℂ} (hpair : IsBiorthogonalSplinePair n s Φ χ) :
    ∃ C > (0 : ℝ), ∀ F : (Fin n → ℝ) → ℂ,
      discreteAtomicHardyEPow n p q s' (contToDiscreteRestriction χ F) ≤
        ENNReal.ofReal C * contAtomicHardyEPow n p ∞ s F :=
  PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_restriction_le
    hp₀ hp₁ hq hpq hs hs' hpair.testFun_right hpair.poly_repro

/-- Backward restriction membership for any biorthogonal spline pair `(Φ, χ)`. -/
theorem IsBiorthogonalSplinePair.restriction {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {Φ χ : (Fin n → ℝ) → ℂ} (hpair : IsBiorthogonalSplinePair n s Φ χ)
    {F : (Fin n → ℝ) → ℂ} (hF : MemContAtomicHardy n p ∞ s F) :
    MemDiscreteAtomicHardy n p q s' (contToDiscreteRestriction χ F) :=
  hF.restriction hp₀ hp₁ hq hpq hs hs' hpair.testFun_right hpair.poly_repro

/-- Backward restriction energy bound for the explicit biorthogonal spline kernel. -/
theorem exists_discreteAtomicHardyEPow_biorthogonalSpline_restriction_le {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s s' : ℕ} (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s') :
    ∃ C > (0 : ℝ), ∀ F : (Fin n → ℝ) → ℂ,
      discreteAtomicHardyEPow n p q s'
          (contToDiscreteRestriction (biorthogonalSplineRight n s) F) ≤
        ENNReal.ofReal C * contAtomicHardyEPow n p ∞ s F :=
  (isBiorthogonalSplinePair_biorthogonalSpline n s).exists_discreteAtomicHardyEPow_restriction_le
    hp₀ hp₁ hq hpq hs hs'

end BackwardRestriction

/-! ### 3. Two-Sided Boza--Carro Equivalence (`H^p(ℤ^n) ≃ H^p(ℝ^n)`) -/

section TwoSidedEquivalence

/-- Two-sided `p`-energy equivalence `H^{p, q, s}_{at}(ℤ^n) ≃ H^{p, ∞, s}_{at}(ℝ^n)` via
`discreteToContExtension Φ` for any biorthogonal Strang--Fix spline pair `(Φ, χ)`. -/
theorem exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_extension {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {Φ χ : (Fin n → ℝ) → ℂ}
    (hpair : IsBiorthogonalSplinePair n s Φ χ) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p q s b ≤
          ENNReal.ofReal C₁ * contAtomicHardyEPow n p ∞ s (discreteToContExtension Φ b) ∧
        contAtomicHardyEPow n p ∞ s (discreteToContExtension Φ b) ≤
          ENNReal.ofReal C₂ * discreteAtomicHardyEPow n p q s b := by
  obtain ⟨C₁, hC₁, hres⟩ :=
    hpair.exists_discreteAtomicHardyEPow_restriction_le hp₀ hp₁ hq hpq hs hs
  obtain ⟨C₂, hC₂, hext⟩ := exists_contAtomicHardyEPow_extension_le (n := n) hp₀ hp₁ hq hpq hs
    hpair.testFun_left.1.continuous.aestronglyMeasurable hpair.testFun_left.2
    (bddAbove_range_norm_of_isContTestFun hpair.testFun_left)
  refine ⟨C₁, hC₁, C₂, hC₂, fun b ↦ ⟨?_, hext b⟩⟩
  simpa only [hpair.restriction_extension_eq_self b] using hres (discreteToContExtension Φ b)

/-- Membership equivalence `b ∈ H^{p, q, s}_{at}(ℤ^n) ↔ E_Φ b ∈ H^{p, ∞, s}_{at}(ℝ^n)`
for any biorthogonal Strang--Fix spline pair `(Φ, χ)`. -/
theorem memDiscreteAtomicHardy_iff_memContAtomicHardy_extension {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {Φ χ : (Fin n → ℝ) → ℂ}
    (hpair : IsBiorthogonalSplinePair n s Φ χ) (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteAtomicHardy n p q s b ↔
      MemContAtomicHardy n p ∞ s (discreteToContExtension Φ b) := by
  obtain ⟨_, _, _, _, heqv⟩ :=
    exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_extension hp₀ hp₁ hq hpq hs hpair
  exact ⟨fun hb ↦ (heqv b).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb),
    fun hb ↦ (heqv b).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)⟩

private lemma toReal_rpow_inv_le_of_epow_le {p K : ℝ} (hp₀ : 0 < p) (hK : 0 < K)
    {A B : ℝ≥0∞} (hAB : A ≤ ENNReal.ofReal K * B) (hB : B < ⊤) :
    (A ^ (1 / p)).toReal ≤ K ^ (1 / p) * (B ^ (1 / p)).toReal := by
  have h1 : A ^ (1 / p) ≤ ENNReal.ofReal (K ^ (1 / p)) * B ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow hAB (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
      ENNReal.ofReal_rpow_of_nonneg hK.le (one_div_nonneg.mpr hp₀.le)]
  have hBnt := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hB.ne
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBnt) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hK.le _)] at htr

/-- Two-sided quasinorm equivalence between `discreteAtomicHardyNorm` and `contAtomicHardyNorm`
under `discreteToContExtension Φ` for any biorthogonal Strang--Fix spline pair `(Φ, χ)`. -/
theorem exists_discreteAtomicHardyNorm_equiv_contAtomicHardyNorm_extension {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {Φ χ : (Fin n → ℝ) → ℂ}
    (hpair : IsBiorthogonalSplinePair n s Φ χ) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyNorm n p q s b ≤
          C₁ * contAtomicHardyNorm n p ∞ s (discreteToContExtension Φ b) ∧
        contAtomicHardyNorm n p ∞ s (discreteToContExtension Φ b) ≤
          C₂ * discreteAtomicHardyNorm n p q s b := by
  obtain ⟨K₁, hK₁, K₂, hK₂, heqv⟩ :=
    exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_extension hp₀ hp₁ hq hpq hs hpair
  have hiff := memDiscreteAtomicHardy_iff_memContAtomicHardy_extension hp₀ hp₁ hq hpq hs hpair
  refine ⟨K₁ ^ (1 / p), Real.rpow_pos_of_pos hK₁ _, K₂ ^ (1 / p), Real.rpow_pos_of_pos hK₂ _,
    fun b ↦ ?_⟩
  rw [discreteAtomicHardyNorm_def, contAtomicHardyNorm_def,
    discreteAtomicHardyENorm_def, contAtomicHardyENorm_def]
  by_cases hb : MemDiscreteAtomicHardy n p q s b
  · exact ⟨toReal_rpow_inv_le_of_epow_le hp₀ hK₁ (heqv b).1 ((hiff b).mp hb),
      toReal_rpow_inv_le_of_epow_le hp₀ hK₂ (heqv b).2 hb⟩
  · have hcb : ¬ MemContAtomicHardy n p ∞ s (discreteToContExtension Φ b) :=
      fun h ↦ hb ((hiff b).mpr h)
    rw [eq_top_iff.mpr (not_lt.mp hb), eq_top_iff.mpr (not_lt.mp hcb),
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀), ENNReal.toReal_top]; simp

/-- Two-sided `p`-energy equivalence via the explicit biorthogonal spline extension. -/
theorem exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_biorthogonalSpline {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p q s b ≤ ENNReal.ofReal C₁ * contAtomicHardyEPow n p ∞ s
          (discreteToContExtension (biorthogonalSplineLeft n s) b) ∧
        contAtomicHardyEPow n p ∞ s (discreteToContExtension (biorthogonalSplineLeft n s) b) ≤
          ENNReal.ofReal C₂ * discreteAtomicHardyEPow n p q s b :=
  exists_discreteAtomicHardyEPow_equiv_contAtomicHardyEPow_extension hp₀ hp₁ hq hpq hs
    (isBiorthogonalSplinePair_biorthogonalSpline n s)

/-- Membership equivalence via the explicit biorthogonal spline extension. -/
theorem memDiscreteAtomicHardy_iff_memContAtomicHardy_biorthogonalSpline {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteAtomicHardy n p q s b ↔
      MemContAtomicHardy n p ∞ s (discreteToContExtension (biorthogonalSplineLeft n s) b) :=
  memDiscreteAtomicHardy_iff_memContAtomicHardy_extension hp₀ hp₁ hq hpq hs
    (isBiorthogonalSplinePair_biorthogonalSpline n s) b

/-- Two-sided quasinorm equivalence via the explicit biorthogonal spline extension. -/
theorem exists_discreteAtomicHardyNorm_equiv_contAtomicHardyNorm_biorthogonalSpline {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyNorm n p q s b ≤ C₁ * contAtomicHardyNorm n p ∞ s
          (discreteToContExtension (biorthogonalSplineLeft n s) b) ∧
        contAtomicHardyNorm n p ∞ s (discreteToContExtension (biorthogonalSplineLeft n s) b) ≤
          C₂ * discreteAtomicHardyNorm n p q s b :=
  exists_discreteAtomicHardyNorm_equiv_contAtomicHardyNorm_extension hp₀ hp₁ hq hpq hs
    (isBiorthogonalSplinePair_biorthogonalSpline n s)

end TwoSidedEquivalence

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma continuous_discreteToContExtension_of_hasCompactSupport {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) (b : (Fin n → ℤ) → ℂ) :
    Continuous (discreteToContExtension Φ b) := by
  obtain ⟨R, _, hR⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ_supp
  rw [continuous_iff_continuousAt]; intro x₀
  let N : ℕ := Nat.ceil (‖x₀‖ + 1)
  let J : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (-((N + R + 1 : ℕ) : ℤ)) ((N + R + 1 : ℕ) : ℤ)
  have heq : Set.EqOn (discreteToContExtension Φ b)
      (fun x ↦ ∑ j ∈ J, b j * Φ (x - fun l ↦ (j l : ℝ))) (Metric.ball x₀ 1) := fun x hx ↦ by
    rw [discreteToContExtension_def]; refine tsum_eq_sum fun j hj ↦ ?_
    by_contra hmul; apply hj
    have hball := hR (right_ne_zero_of_mul hmul); rw [Metric.mem_ball, dist_zero_right] at hball
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hceil : ‖x‖ < (N : ℝ) :=
      ((norm_le_norm_sub_add x x₀).trans_lt (by linarith)).trans_le (Nat.le_ceil _)
    refine Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_Icc.mpr ?_
    have h1 := Real.norm_eq_abs _ ▸ (norm_le_pi_norm x l).trans_lt hceil
    have h2 := Real.norm_eq_abs _ ▸ (norm_le_pi_norm (x - fun l ↦ (j l : ℝ)) l).trans_lt hball
    rw [abs_lt] at h1; rw [Pi.sub_apply, abs_lt] at h2
    exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
      Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩
  have _ : ∀ j : Fin n → ℤ, Continuous fun x : Fin n → ℝ ↦ b j * Φ (x - fun l ↦ (j l : ℝ)) :=
    fun j ↦ continuous_const.mul (hΦ_cont.comp (continuous_id.sub continuous_const))
  exact (by fun_prop : Continuous fun x : Fin n → ℝ ↦
      ∑ j ∈ J, b j * Φ (x - fun l ↦ (j l : ℝ))).continuousAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ heq hx)

/-- Nodal interpolation property of the tent kernel:
`discreteToContExtension (tentKernel n) b j = b j` at every integer lattice point `j`. -/
theorem discreteToContExtension_tentKernel_apply_int (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteToContExtension (tentKernel n) b (fun l ↦ (j l : ℝ)) = b j := by
  rw [discreteToContExtension_def]
  have hterm : ∀ k : Fin n → ℤ, b k * tentKernel n ((fun l ↦ (j l : ℝ)) - fun l ↦ (k l : ℝ)) =
      if k = j then b j else 0 := fun k ↦ by
    rw [tentKernel_apply]; by_cases hkj : k = j
    · subst hkj; simp
    · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hkj
      have hdiff : (1 : ℝ) ≤ |(j l₀ : ℝ) - (k l₀ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hl₀))
      have hprod0 : (∏ l : Fin n, ((max (0 : ℝ) (1 - |(j l : ℝ) - (k l : ℝ)|) : ℝ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [max_eq_left (sub_nonpos.mpr hdiff)])
      simp only [hkj, ↓reduceIte, Pi.sub_apply, hprod0, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

/-- Non-vacuity and non-degeneracy witness for the Boza--Carro extension and equivalence: for
every admissible `(n, p, q, s)` (`n ≥ 1`), there exists `b ≠ 0` in `H^{p, q, s}_{at}(ℤ^n)` whose
extensions by both `tentKernel n` and `biorthogonalSplineLeft n s` are nonzero in
`H^{p, ∞, s}_{at}(ℝ^n)` with strictly positive `p`-energies. -/
private theorem exists_nonzero_memContAtomicHardy_extension_witness {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ b : (Fin n → ℤ) → ℂ, b ≠ 0 ∧
      MemDiscreteAtomicHardy n p q s b ∧ 0 < discreteAtomicHardyEPow n p q s b ∧
      discreteToContExtension (tentKernel n) b ≠ 0 ∧
      MemContAtomicHardy n p ∞ s (discreteToContExtension (tentKernel n) b) ∧
      0 < contAtomicHardyEPow n p ∞ s (discreteToContExtension (tentKernel n) b) ∧
      discreteToContExtension (biorthogonalSplineLeft n s) b ≠ 0 ∧
      MemContAtomicHardy n p ∞ s (discreteToContExtension (biorthogonalSplineLeft n s) b) ∧
      0 < contAtomicHardyEPow n p ∞ s
        (discreteToContExtension (biorthogonalSplineLeft n s) b) := by
  obtain ⟨b, hb_ne, hb_mem⟩ := exists_nonzero_memDiscreteAtomicHardy hn hp₀ hp₁ hq s
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb_ne
  have htent_ne : discreteToContExtension (tentKernel n) b ≠ 0 := fun h0 ↦
    hj₀ (by simpa [discreteToContExtension_tentKernel_apply_int] using
      congrFun h0 (fun l ↦ (j₀ l : ℝ)))
  have htent_nae : ¬ (discreteToContExtension (tentKernel n) b =ᵐ[volume] 0) := fun hae ↦ by
    have hcont := continuous_discreteToContExtension_of_hasCompactSupport
      (continuous_tentKernel n) (hasCompactSupport_tentKernel n) b
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_ne
      (by rw [discreteToContExtension_tentKernel_apply_int]; exact hj₀))
    have hnull := measure_mono_null (fun x hx ↦ hδ (Metric.mem_ball.mp hx)) hae
    rw [volume_ball_fin _ hδ_pos, ENNReal.ofReal_eq_zero] at hnull
    have hpos : 0 < (2 * δ) ^ n := pow_pos (by positivity) n; linarith
  have hsp_ne : discreteToContExtension (biorthogonalSplineLeft n s) b ≠ 0 := fun h0 ↦ hb_ne <| by
    ext j; have h1 :=
      congrFun (contToDiscreteRestriction_biorthogonalSpline_extension_eq_self n s b) j
    simp only [h0, contToDiscreteRestriction_zero] at h1; exact h1.symm
  have hsp_nae :
      ¬ (discreteToContExtension (biorthogonalSplineLeft n s) b =ᵐ[volume] 0) := fun hae ↦ by
    apply hj₀
    have hres := contToDiscreteRestriction_biorthogonalSpline_extension_apply n s b j₀
    rw [contToDiscreteRestriction_def, integral_congr_ae
      (hae.mono fun x hx ↦ by simp [hx] : (fun x : Fin n → ℝ ↦
        discreteToContExtension (biorthogonalSplineLeft n s) b x *
          biorthogonalSplineRight n s (x - fun l ↦ (j₀ l : ℝ))) =ᵐ[volume] fun _ ↦ 0),
      integral_zero] at hres
    exact hres.symm
  exact ⟨b, hb_ne, hb_mem,
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ hq s).mp hb_ne),
    htent_ne, hb_mem.extension_tent hp₀ hp₁ hq hpq hs,
    pos_iff_ne_zero.mpr (mt (contAtomicHardyEPow_eq_zero_iff hp₀ hp₁ le_top hs).mp htent_nae),
    hsp_ne, (memDiscreteAtomicHardy_iff_memContAtomicHardy_biorthogonalSpline
      hp₀ hp₁ hq hpq hs b).mp hb_mem,
    pos_iff_ne_zero.mpr (mt (contAtomicHardyEPow_eq_zero_iff hp₀ hp₁ le_top hs).mp hsp_nae)⟩

/-- Negative separation witness: the extension `E_Φ(δ₀) = Φ` of the point mass `δ₀` does not
belong to `H^{p, ∞, s}_{at}(ℝ^n)` for `0 < p ≤ 1` and `discreteHardyOrder n p ≤ s`. -/
theorem not_memContAtomicHardy_extension_single {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ¬ MemContAtomicHardy n p ∞ s
      (discreteToContExtension (biorthogonalSplineLeft n s)
        (Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1)) := by
  intro hf
  have hpair := isBiorthogonalSplinePair_biorthogonalSpline n s
  have hdis := hpair.restriction hp₀ hp₁ le_top ENNReal.ofReal_lt_top hs hs hf
  rw [hpair.restriction_extension_eq_self] at hdis
  exact not_memDiscreteAtomicHardy_single hp₀ hp₁ le_top s hdis

end Witnesses

end PaperLib.BozaCarroDiscreteHardy
