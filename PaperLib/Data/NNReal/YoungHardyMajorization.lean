/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MeanInequalities.MajorizationSchur.HardyPolyaMuirhead
public import PaperLib.Analysis.Convex.SchurConvex.Basic
public import PaperLib.Data.Fin.DescendingSort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SequenceSpace.DiscreteHardy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonnegative Orlicz–Young Duality, Karamata Majorization, Discrete Hardy, and Carleman Bounds

This module develops four classical analytical inequality pillars on `ℝ≥0` in
`namespace PaperLib.Data.NNReal` under standard Lean axioms:

1. **General `ℝ≥0` Orlicz–Young duality and exact equality**: for a continuous strictly increasing
   surjection `φ : ℝ≥0 → ℝ≥0` (which automatically satisfies `φ 0 = 0`), we define the integral
   primitive `nnrealYoungPrimitive φ a = ∫ t in 0..a, φ t` and conjugate
   `nnrealYoungConjugate φ b = ∫ s in 0..b, φ⁻¹ s`, prove Young's inequality
   `nnrealOrliczYoung_le` (`a * b ≤ Φ a + Ψ b`) and the exact equality characterization
   `nnrealOrliczYoung_equality_iff` (`a * b = Φ a + Ψ b ↔ b = φ a`), establish convexity,
   continuity, strict positivity, and the Legendre–Fenchel supremum identity
   `iSup_mul_sub_nnrealYoungPrimitive`, and specialize to conjugate
   power exponents `(p, q)` (`nnrealYoung_rpow_le`, `nnrealYoung_rpow_equality_iff`,
   `nnrealYoung_nnreal_equality_iff`) matching `NNReal.young_inequality`.
2. **Hardy–Littlewood–Pólya rearrangement and Karamata majorization on `ℝ≥0`**: bridging
   `Tuple.descendingSort`, `PaperLib.Analysis.MajorizationEquicont`, `TauCeti.MajorizedBy`, and
   `PaperLib.SchurConvex`, we establish `nnrealNonincRearrangement`, `NNRealMajorizes`,
   `karamata_majorization_convexSum`, `karamata_majorization_concaveSum`,
   `karamata_majorization_rpowSum`, Muirhead's symmetric-mean inequality
   (`nnrealMuirhead_symmetricMean_le`), AM-GM (`nnrealMuirhead_am_gm`), and weighted power-mean
   monotonicity (`nnrealWeightedPowerMean_mono`).
3. **Discrete `ℓ^p` Hardy inequality and sharp constant on `ℝ≥0`**: bridging
   `SequenceSpace.sum_div_rpow_le_hardy`, `SequenceSpace.tsum_div_rpow_le_hardy`, and
   `SequenceSpace.discrete_hardy_constant_sharp`, we prove `hardyDiscreteLp_finset_nnreal`,
   `hardyDiscreteLp_summable_nnreal`, `hardyDiscreteLp_tsum_nnreal`, and sharpness of
   `(p / (p - 1)) ^ p` (`hardyDiscreteLp_sharpConstant`).
4. **Carleman's geometric-mean inequality and sharpness of `e`**: using Pólya's telescoping weight
   optimization and `(1 + 1/(n + 1))^(n + 1) < e`, we prove `carleman_geometricMean_finsetBound`,
   `carleman_geometricMean_summable`, `carleman_geometricMean_seriesBound`,
   `carleman_geometricMean_strict_of_pos`, and sharpness of `Real.exp 1`
   (`carleman_constant_sharp`).

## References

* W. H. Young, *On classes of summable functions and their Fourier Series*,
  Proceedings of the Royal Society of London. Series A 87 (1912), no. 594, 225–229,
  DOI `10.1098/rspa.1912.0076`.
* J. Karamata, *Sur une inégalité relative aux fonctions convexes*,
  Publications Mathématiques de l'Université de Belgrade 1 (1932), 145–148.
* R. F. Muirhead, *Inequalities relating to some Algebraic Means*,
  Proceedings of the Edinburgh Mathematical Society 21 (1902), 144–157,
  DOI `10.1017/s0013091500032594`.
* G. H. Hardy, *Note on a theorem of Hilbert*, Mathematische Zeitschrift 6 (1920), 314–317,
  DOI `10.1007/bf01199965`.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed.,
  Cambridge University Press, 1952 (1st ed. 1934), ISBN `978-0-521-35880-4`.
* A. W. Marshall, I. Olkin, and B. C. Arnold,
  *Inequalities: Theory of Majorization and Its Applications*, 2nd ed.,
  Springer Series in Statistics, Springer, 2011, DOI `10.1007/978-0-387-68276-1`.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace PaperLib.Data.NNReal

/-! ### 1. General `ℝ≥0` Orlicz–Young Primitives, Conjugates, and Exact Equality -/

/-- Integral Young primitive `Φ(a) = ∫ t in 0..a, φ(t)` of `φ : ℝ≥0 → ℝ≥0`, valued in `ℝ≥0`. -/
noncomputable def nnrealYoungPrimitive (φ : ℝ≥0 → ℝ≥0) (a : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ))

theorem nnrealYoungPrimitive_def (φ : ℝ≥0 → ℝ≥0) :
    nnrealYoungPrimitive φ =
      fun a : ℝ≥0 ↦ Real.toNNReal (∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ)) := (rfl)

@[simp]
theorem nnrealYoungPrimitive_apply (φ : ℝ≥0 → ℝ≥0) (a : ℝ≥0) :
    nnrealYoungPrimitive φ a =
      Real.toNNReal (∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ)) := (rfl)

theorem nnrealYoungPrimitive_zero (φ : ℝ≥0 → ℝ≥0) :
    nnrealYoungPrimitive φ 0 = 0 := by
  simp [nnrealYoungPrimitive_apply]

/-- Integral Young conjugate `Ψ(b) = ∫ s in 0..b, φ⁻¹(s)` built from `Function.invFun φ`. -/
noncomputable def nnrealYoungConjugate (φ : ℝ≥0 → ℝ≥0) (b : ℝ≥0) : ℝ≥0 :=
  nnrealYoungPrimitive (Function.invFun φ) b

theorem nnrealYoungConjugate_def (φ : ℝ≥0 → ℝ≥0) :
    nnrealYoungConjugate φ = nnrealYoungPrimitive (Function.invFun φ) := (rfl)

@[simp]
theorem nnrealYoungConjugate_apply (φ : ℝ≥0 → ℝ≥0) (b : ℝ≥0) :
    nnrealYoungConjugate φ b = nnrealYoungPrimitive (Function.invFun φ) b := (rfl)

theorem nnrealYoungConjugate_zero (φ : ℝ≥0 → ℝ≥0) :
    nnrealYoungConjugate φ 0 = 0 := by
  simp [nnrealYoungConjugate_apply]

theorem coe_nnrealYoungPrimitive (φ : ℝ≥0 → ℝ≥0) (a : ℝ≥0) :
    (nnrealYoungPrimitive φ a : ℝ) = ∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ) := by
  rw [nnrealYoungPrimitive_apply, Real.coe_toNNReal]
  exact intervalIntegral.integral_nonneg a.coe_nonneg fun t _ ↦ (φ (Real.toNNReal t)).coe_nonneg

theorem coe_nnrealYoungConjugate (φ : ℝ≥0 → ℝ≥0) (b : ℝ≥0) :
    (nnrealYoungConjugate φ b : ℝ) =
      ∫ s in (0 : ℝ)..(b : ℝ), ((Function.invFun φ) (Real.toNNReal s) : ℝ) :=
  coe_nnrealYoungPrimitive (Function.invFun φ) b

/-- Every strictly increasing surjection `φ : ℝ≥0 → ℝ≥0` automatically satisfies `φ 0 = 0`. -/
theorem map_zero_of_strictMono_surjective {φ : ℝ≥0 → ℝ≥0}
    (hmono : StrictMono φ) (hsurj : Function.Surjective φ) : φ 0 = 0 := by
  obtain ⟨x, hx⟩ := hsurj 0
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ x) with rfl | hxpos
  · exact hx
  · exact absurd (hx ▸ hmono hxpos) (not_lt_of_ge bot_le)

/-- A continuous function `φ : ℝ≥0 → ℝ≥0` vanishing at `0` and tending to `atTop` is
surjective. -/
theorem surjective_of_continuous_strictMono_tendsto {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (h0 : φ 0 = 0)
    (htop : Tendsto φ atTop atTop) : Function.Surjective φ := by
  intro y
  obtain ⟨x, hx⟩ := (tendsto_atTop.mp htop y).exists
  have hmem : y ∈ Set.Icc (φ 0) (φ x) := by rw [h0]; exact ⟨bot_le, hx⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc bot_le hcont.continuousOn hmem
  exact ⟨t, ht⟩

/-- The functional inverse of a strictly increasing surjection `φ : ℝ≥0 → ℝ≥0` is strictly
increasing. -/
theorem strictMono_invFun_of_strictMono_surjective {φ : ℝ≥0 → ℝ≥0}
    (hmono : StrictMono φ) (hsurj : Function.Surjective φ) :
    StrictMono (Function.invFun φ) := by
  intro y₁ y₂ hy
  have hlt : φ (Function.invFun φ y₁) < φ (Function.invFun φ y₂) := by
    rwa [Function.rightInverse_invFun hsurj y₁, Function.rightInverse_invFun hsurj y₂]
  exact hmono.lt_iff_lt.mp hlt

/-- The functional inverse of a strictly increasing surjection `φ : ℝ≥0 → ℝ≥0` is continuous. -/
theorem continuous_invFun_of_strictMono_surjective {φ : ℝ≥0 → ℝ≥0}
    (hmono : StrictMono φ) (hsurj : Function.Surjective φ) :
    Continuous (Function.invFun φ) := by
  let e : ℝ≥0 ≃o ℝ≥0 := hmono.orderIsoOfSurjective φ hsurj
  have heq : Function.invFun φ = e.symm := by
    funext y
    apply hmono.injective
    rw [Function.rightInverse_invFun hsurj y]
    exact (e.apply_symm_apply y).symm
  rw [heq]
  exact e.symm.continuous

private lemma continuous_coe_comp_toNNReal {φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ) :
    Continuous (fun t : ℝ ↦ (φ (Real.toNNReal t) : ℝ)) :=
  NNReal.continuous_coe.comp (hcont.comp continuous_real_toNNReal)

private lemma intervalIntegral_sub_eq_of_continuous {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (a b : ℝ≥0) :
    (nnrealYoungPrimitive φ b : ℝ) - (nnrealYoungPrimitive φ a : ℝ) =
      ∫ t in (a : ℝ)..(b : ℝ), (φ (Real.toNNReal t) : ℝ) := by
  rw [coe_nnrealYoungPrimitive, coe_nnrealYoungPrimitive]
  have hf := continuous_coe_comp_toNNReal hcont
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (0 : ℝ) (a : ℝ))
    (hf.intervalIntegrable (μ := volume) (a : ℝ) (b : ℝ))
  linarith

/-- Tonelli rectangle decomposition on `(0, a] × (0, φ(a)]`: the exact Young identity
`Φ(a) + Ψ(φ(a)) = a * φ(a)` holds for every continuous strictly increasing surjection
`φ : ℝ≥0 → ℝ≥0`. -/
theorem nnrealYoungPrimitive_add_conjugate_eq_mul {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsurj : Function.Surjective φ) (a : ℝ≥0) :
    nnrealYoungPrimitive φ a + nnrealYoungConjugate φ (φ a) = a * φ a := by
  set ψ := Function.invFun φ
  have hψ_mono := strictMono_invFun_of_strictMono_surjective hmono hsurj
  have hψ_cont := continuous_invFun_of_strictMono_surjective hmono hsurj
  have hψ_left : ∀ x, ψ (φ x) = x := Function.leftInverse_invFun hmono.injective
  have hψ_right : ∀ y, φ (ψ y) = y := Function.rightInverse_invFun hsurj
  suffices hF_real : (nnrealYoungPrimitive φ a : ℝ) + (nnrealYoungConjugate φ (φ a) : ℝ) =
      (a : ℝ) * (φ a : ℝ) by exact_mod_cast hF_real
  rw [coe_nnrealYoungPrimitive, coe_nnrealYoungConjugate]
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (a : ℝ))
  set μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (φ a : ℝ))
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ (φ (Real.toNNReal p.1) : ℝ)}
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | (φ (Real.toNNReal p.1) : ℝ) < p.2}
  have hA_meas : MeasurableSet A :=
    isClosed_le continuous_snd ((continuous_coe_comp_toNNReal hcont).comp continuous_fst)
      |>.measurableSet
  have hB_meas : MeasurableSet B :=
    isOpen_lt ((continuous_coe_comp_toNNReal hcont).comp continuous_fst) continuous_snd
      |>.measurableSet
  set f : ℝ × ℝ → ℝ≥0∞ := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  set g : ℝ × ℝ → ℝ≥0∞ := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hg_meas : Measurable g := measurable_const.indicator hB_meas
  have hfg : ∀ p : ℝ × ℝ, f p + g p = 1 := fun p ↦ by
    by_cases hp : p.2 ≤ (φ (Real.toNNReal p.1) : ℝ)
    · simp [f, g, A, B, hp, not_lt.mpr hp]
    · simp [f, g, A, B, hp, lt_of_not_ge hp]
  have hsum : (∫⁻ p, f p ∂(μ₁.prod μ₂)) + (∫⁻ p, g p ∂(μ₁.prod μ₂)) =
      ENNReal.ofReal ((a : ℝ) * (φ a : ℝ)) := by
    rw [← lintegral_add_left hf_meas]
    simp_rw [hfg]
    rw [lintegral_one, ← Set.univ_prod_univ, Measure.prod_prod]
    simp only [μ₁, μ₂, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [ENNReal.ofReal_mul a.coe_nonneg]
  have hI_f : ∫⁻ p, f p ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ)) := by
    rw [lintegral_prod f hf_meas.aemeasurable]
    have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) (a : ℝ),
        ∫⁻ s, f (t, s) ∂μ₂ = ENNReal.ofReal (φ (Real.toNNReal t) : ℝ) := by
      intro t ht
      have hle : (φ (Real.toNNReal t) : ℝ) ≤ (φ a : ℝ) := by
        exact_mod_cast hmono.monotone (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      have hset : Set.Iic (φ (Real.toNNReal t) : ℝ) ∩ Set.Ioc (0 : ℝ) (φ a : ℝ) =
          Set.Ioc (0 : ℝ) (φ (Real.toNNReal t) : ℝ) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hle⟩⟩
      have hsect : (fun s ↦ f (t, s)) =
          Set.indicator (Set.Iic (φ (Real.toNNReal t) : ℝ)) (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext s; by_cases hs : s ≤ (φ (Real.toNNReal t) : ℝ) <;> simp [f, A, hs]
      rw [hsect, lintegral_indicator isClosed_Iic.measurableSet, lintegral_one,
        Measure.restrict_apply_univ, Measure.restrict_apply isClosed_Iic.measurableSet,
        hset, Real.volume_Ioc, sub_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      intervalIntegral.integral_of_le a.coe_nonneg]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((continuous_coe_comp_toNNReal hcont).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun t ↦ (φ (Real.toNNReal t)).coe_nonneg)).symm
  have hI_g : ∫⁻ p, g p ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..(φ a : ℝ), (ψ (Real.toNNReal s) : ℝ)) := by
    rw [lintegral_prod_symm g hg_meas.aemeasurable]
    have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) (φ a : ℝ),
        ∫⁻ t, g (t, s) ∂μ₁ = ENNReal.ofReal (ψ (Real.toNNReal s) : ℝ) := by
      intro s hs
      have hle : (ψ (Real.toNNReal s) : ℝ) ≤ (a : ℝ) := by
        have h1 : ψ (Real.toNNReal s) ≤ ψ (φ a) :=
          hψ_mono.monotone (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        rw [hψ_left a] at h1; exact_mod_cast h1
      have hset : {t : ℝ | (φ (Real.toNNReal t) : ℝ) < s} ∩ Set.Ioc (0 : ℝ) (a : ℝ) =
          Set.Ioo (0 : ℝ) (ψ (Real.toNNReal s) : ℝ) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨hlt, ht0, _⟩
          refine ⟨ht0, ?_⟩
          have h1 : φ (Real.toNNReal t) < Real.toNNReal s := by
            rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal s (le_of_lt hs.1)]
          have h2 : Real.toNNReal t < ψ (Real.toNNReal s) := by
            have h3 : ψ (φ (Real.toNNReal t)) < ψ (Real.toNNReal s) := hψ_mono h1
            rwa [hψ_left] at h3
          rw [← Real.coe_toNNReal t (le_of_lt ht0)]; exact_mod_cast h2
        · rintro ⟨ht0, htψ⟩
          refine ⟨?_, ht0, (le_of_lt htψ).trans hle⟩
          have h1 : Real.toNNReal t < ψ (Real.toNNReal s) := by
            rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal t (le_of_lt ht0)]
          have h2 := hmono h1; rw [hψ_right] at h2
          rw [← Real.coe_toNNReal s (le_of_lt hs.1)]; exact_mod_cast h2
      have hmeas_sect : MeasurableSet {t : ℝ | (φ (Real.toNNReal t) : ℝ) < s} :=
        isOpen_lt (continuous_coe_comp_toNNReal hcont) continuous_const |>.measurableSet
      have hsect : (fun t ↦ g (t, s)) =
          Set.indicator {t : ℝ | (φ (Real.toNNReal t) : ℝ) < s} (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext t; by_cases ht : (φ (Real.toNNReal t) : ℝ) < s <;> simp [g, B, ht]
      rw [hsect, lintegral_indicator hmeas_sect, lintegral_one, Measure.restrict_apply_univ,
        Measure.restrict_apply hmeas_sect, hset, Real.volume_Ioo, sub_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      intervalIntegral.integral_of_le (φ a).coe_nonneg]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((continuous_coe_comp_toNNReal hψ_cont).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun s ↦ (ψ (Real.toNNReal s)).coe_nonneg)).symm
  have hF_nn : 0 ≤ ∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ) :=
    intervalIntegral.integral_nonneg a.coe_nonneg fun t _ ↦ (φ (Real.toNNReal t)).coe_nonneg
  have hG_nn : 0 ≤ ∫ s in (0 : ℝ)..(φ a : ℝ), (ψ (Real.toNNReal s) : ℝ) :=
    intervalIntegral.integral_nonneg (φ a).coe_nonneg fun s _ ↦ (ψ (Real.toNNReal s)).coe_nonneg
  rw [hI_f, hI_g, ← ENNReal.ofReal_add hF_nn hG_nn] at hsum
  exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hF_nn hG_nn)
    (mul_nonneg a.coe_nonneg (φ a).coe_nonneg)).mp hsum

/-- Strict Young inequality whenever `b ≠ φ a`. -/
theorem nnrealOrliczYoung_lt_of_ne {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsurj : Function.Surjective φ) {a b : ℝ≥0} (hne : b ≠ φ a) :
    a * b < nnrealYoungPrimitive φ a + nnrealYoungConjugate φ b := by
  set a₀ := Function.invFun φ b
  have ha₀ : φ a₀ = b := Function.rightInverse_invFun hsurj b
  have ha_ne : a ≠ a₀ := fun h ↦ hne (by rw [h, ha₀])
  have heq₀ : (nnrealYoungPrimitive φ a₀ : ℝ) + (nnrealYoungConjugate φ b : ℝ) =
      (a₀ : ℝ) * (b : ℝ) := by
    have h := nnrealYoungPrimitive_add_conjugate_eq_mul hcont hmono hsurj a₀
    rw [ha₀] at h; exact_mod_cast h
  have hf_cont := continuous_coe_comp_toNNReal hcont
  suffices hlt : (a : ℝ) * (b : ℝ) <
      (nnrealYoungPrimitive φ a : ℝ) + (nnrealYoungConjugate φ b : ℝ) by exact_mod_cast hlt
  rcases lt_or_gt_of_ne ha_ne with hlt | hgt
  · have hsub := intervalIntegral_sub_eq_of_continuous hcont a a₀
    have hint_lt : (∫ t in (a : ℝ)..(a₀ : ℝ), (φ (Real.toNNReal t) : ℝ)) <
        ∫ _ in (a : ℝ)..(a₀ : ℝ), (b : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (NNReal.coe_lt_coe.mpr hlt) hf_cont.continuousOn continuousOn_const ?_ ?_
      · intro t ht
        have hle : φ (Real.toNNReal t) ≤ φ a₀ :=
          hmono.monotone (Real.toNNReal_le_iff_le_coe.mpr ht.2)
        rw [ha₀] at hle; exact_mod_cast hle
      · refine ⟨(a : ℝ), Set.left_mem_Icc.mpr (NNReal.coe_le_coe.mpr (le_of_lt hlt)), ?_⟩
        rw [Real.toNNReal_coe]
        have hstrict : φ a < φ a₀ := hmono hlt
        rw [ha₀] at hstrict; exact_mod_cast hstrict
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lt
    linarith
  · have hsub := intervalIntegral_sub_eq_of_continuous hcont a₀ a
    have hint_lt : (∫ _ in (a₀ : ℝ)..(a : ℝ), (b : ℝ)) <
        ∫ t in (a₀ : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (NNReal.coe_lt_coe.mpr hgt) continuousOn_const hf_cont.continuousOn ?_ ?_
      · intro t ht
        have ht' : a₀ ≤ Real.toNNReal t :=
          (Real.le_toNNReal_iff_coe_le (a₀.coe_nonneg.trans (le_of_lt ht.1))).mpr (le_of_lt ht.1)
        have hle : φ a₀ ≤ φ (Real.toNNReal t) := hmono.monotone ht'
        rw [ha₀] at hle; exact_mod_cast hle
      · refine ⟨(a : ℝ), Set.right_mem_Icc.mpr (NNReal.coe_le_coe.mpr (le_of_lt hgt)), ?_⟩
        rw [Real.toNNReal_coe]
        have hstrict : φ a₀ < φ a := hmono hgt
        rw [ha₀] at hstrict; exact_mod_cast hstrict
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lt
    linarith

/-- General `ℝ≥0` Orlicz–Young inequality: `a * b ≤ Φ(a) + Ψ(b)`. -/
theorem nnrealOrliczYoung_le {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsurj : Function.Surjective φ) (a b : ℝ≥0) :
    a * b ≤ nnrealYoungPrimitive φ a + nnrealYoungConjugate φ b := by
  by_cases h : b = φ a
  · rw [h, nnrealYoungPrimitive_add_conjugate_eq_mul hcont hmono hsurj a]
  · exact le_of_lt (nnrealOrliczYoung_lt_of_ne hcont hmono hsurj h)

/-- Exact equality characterization for the general `ℝ≥0` Orlicz–Young inequality:
`a * b = Φ(a) + Ψ(b)` holds if and only if `b = φ(a)`. -/
theorem nnrealOrliczYoung_equality_iff {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsurj : Function.Surjective φ) (a b : ℝ≥0) :
    a * b = nnrealYoungPrimitive φ a + nnrealYoungConjugate φ b ↔ b = φ a := by
  constructor
  · intro heq; by_contra hne
    exact ne_of_lt (nnrealOrliczYoung_lt_of_ne hcont hmono hsurj hne) heq
  · rintro rfl
    exact (nnrealYoungPrimitive_add_conjugate_eq_mul hcont hmono hsurj a).symm

/-- Conjugation involution on `ℝ≥0` Young primitives: `Ψ_{φ⁻¹} = Φ_φ`. -/
theorem nnrealYoungConjugate_involutive {φ : ℝ≥0 → ℝ≥0}
    (hmono : StrictMono φ) (hsurj : Function.Surjective φ) (a : ℝ≥0) :
    nnrealYoungConjugate (Function.invFun φ) a = nnrealYoungPrimitive φ a := by
  have hinv : Function.invFun (Function.invFun φ) = φ := by
    funext x
    apply (strictMono_invFun_of_strictMono_surjective hmono hsurj).injective
    have hψ_surj : Function.Surjective (Function.invFun φ) :=
      fun t ↦ ⟨φ t, Function.leftInverse_invFun hmono.injective t⟩
    rw [Function.rightInverse_invFun hψ_surj x, Function.leftInverse_invFun hmono.injective x]
  rw [nnrealYoungConjugate_apply, hinv]

/-- Convexity of the Young primitive `Φ`: for continuous strictly increasing `φ`,
`Φ(t₁ * a + t₂ * b) ≤ t₁ * Φ(a) + t₂ * Φ(b)` whenever `t₁ + t₂ = 1`. -/
theorem nnrealYoungPrimitive_convex_le {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    {a b t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) :
    nnrealYoungPrimitive φ (t₁ * a + t₂ * b) ≤
      t₁ * nnrealYoungPrimitive φ a + t₂ * nnrealYoungPrimitive φ b := by
  suffices hreal : (nnrealYoungPrimitive φ (t₁ * a + t₂ * b) : ℝ) ≤
      (t₁ : ℝ) * (nnrealYoungPrimitive φ a : ℝ) + (t₂ : ℝ) * (nnrealYoungPrimitive φ b : ℝ) by
    exact_mod_cast hreal
  have hf_cont := continuous_coe_comp_toNNReal hcont
  have hcase : ∀ {x y s₁ s₂ : ℝ≥0}, x ≤ y → s₁ + s₂ = 1 →
      (nnrealYoungPrimitive φ (s₁ * x + s₂ * y) : ℝ) ≤
        (s₁ : ℝ) * (nnrealYoungPrimitive φ x : ℝ) + (s₂ : ℝ) * (nnrealYoungPrimitive φ y : ℝ) := by
    intro x y s₁ s₂ hxy hs
    set z := s₁ * x + s₂ * y
    have hsR : (s₁ : ℝ) + (s₂ : ℝ) = 1 := by exact_mod_cast hs
    have hxz : x ≤ z := by
      calc x = (s₁ + s₂) * x := by rw [hs, one_mul]
        _ = s₁ * x + s₂ * x := add_mul _ _ _
        _ ≤ s₁ * x + s₂ * y := by gcongr
    have hzy : z ≤ y := by
      calc z = s₁ * x + s₂ * y := rfl
        _ ≤ s₁ * y + s₂ * y := by gcongr
        _ = (s₁ + s₂) * y := (add_mul _ _ _).symm
        _ = y := by rw [hs, one_mul]
    have hleft : (nnrealYoungPrimitive φ z : ℝ) - (nnrealYoungPrimitive φ x : ℝ) ≤
        ((z : ℝ) - (x : ℝ)) * (φ z : ℝ) := by
      rw [intervalIntegral_sub_eq_of_continuous hcont x z]
      have h1 : (∫ t in (x : ℝ)..(z : ℝ), (φ (Real.toNNReal t) : ℝ)) ≤
          ∫ _ in (x : ℝ)..(z : ℝ), (φ z : ℝ) := by
        refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hxz)
          (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
        exact_mod_cast hmono.monotone (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hright : ((y : ℝ) - (z : ℝ)) * (φ z : ℝ) ≤
        (nnrealYoungPrimitive φ y : ℝ) - (nnrealYoungPrimitive φ z : ℝ) := by
      rw [intervalIntegral_sub_eq_of_continuous hcont z y]
      have h1 : (∫ _ in (z : ℝ)..(y : ℝ), (φ z : ℝ)) ≤
          ∫ t in (z : ℝ)..(y : ℝ), (φ (Real.toNNReal t) : ℝ) := by
        refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hzy)
          intervalIntegrable_const (hf_cont.intervalIntegrable _ _) fun t ht ↦ ?_
        have hzt : z ≤ Real.toNNReal t :=
          (Real.le_toNNReal_iff_coe_le (z.coe_nonneg.trans ht.1)).mpr ht.1
        exact_mod_cast hmono.monotone hzt
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hs1_eq : (s₁ : ℝ) = 1 - (s₂ : ℝ) := by linarith
    have hzR : (z : ℝ) = (s₁ : ℝ) * (x : ℝ) + (s₂ : ℝ) * (y : ℝ) := by push_cast [z]; ring
    have hzx_eq : (z : ℝ) - (x : ℝ) = (s₂ : ℝ) * ((y : ℝ) - (x : ℝ)) := by
      rw [hzR, hs1_eq]; ring
    have hyz_eq : (y : ℝ) - (z : ℝ) = (s₁ : ℝ) * ((y : ℝ) - (x : ℝ)) := by
      rw [hzR, hs1_eq]; ring
    have hmul1 : (s₁ : ℝ) * ((nnrealYoungPrimitive φ z : ℝ) - (nnrealYoungPrimitive φ x : ℝ)) ≤
        (s₁ : ℝ) * ((s₂ : ℝ) * ((y : ℝ) - (x : ℝ)) * (φ z : ℝ)) := by
      rw [← hzx_eq]; exact mul_le_mul_of_nonneg_left hleft s₁.coe_nonneg
    have hmul2 : (s₂ : ℝ) * ((s₁ : ℝ) * ((y : ℝ) - (x : ℝ)) * (φ z : ℝ)) ≤
        (s₂ : ℝ) * ((nnrealYoungPrimitive φ y : ℝ) - (nnrealYoungPrimitive φ z : ℝ)) := by
      rw [← hyz_eq]; exact mul_le_mul_of_nonneg_left hright s₂.coe_nonneg
    have hcomb : (s₁ : ℝ) * ((nnrealYoungPrimitive φ z : ℝ) - (nnrealYoungPrimitive φ x : ℝ)) ≤
        (s₂ : ℝ) * ((nnrealYoungPrimitive φ y : ℝ) - (nnrealYoungPrimitive φ z : ℝ)) :=
      le_trans hmul1 (by convert hmul2 using 1; ring)
    have hcomb' : ((s₁ : ℝ) + (s₂ : ℝ)) * (nnrealYoungPrimitive φ z : ℝ) ≤
        (s₁ : ℝ) * (nnrealYoungPrimitive φ x : ℝ) + (s₂ : ℝ) * (nnrealYoungPrimitive φ y : ℝ) := by
      linarith [hcomb]
    rwa [hsR, one_mul] at hcomb'
  rcases le_total a b with hab | hba
  · exact hcase hab ht
  · rw [add_comm (t₁ * a) (t₂ * b), add_comm ((t₁ : ℝ) * _) _]
    exact hcase hba (by rw [add_comm, ht])

/-- Continuity of the integral Young primitive `nnrealYoungPrimitive φ`. -/
theorem continuous_nnrealYoungPrimitive {φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ) :
    Continuous (nnrealYoungPrimitive φ) := by
  rw [nnrealYoungPrimitive_def]
  exact continuous_real_toNNReal.comp
    ((intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_coe_comp_toNNReal hcont).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe)

/-- Strict positivity of the Young primitive `Φ(a) > 0` for `a > 0`. -/
theorem nnrealYoungPrimitive_pos_of_pos {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ) (h0 : φ 0 = 0) {a : ℝ≥0} (ha : 0 < a) :
    0 < nnrealYoungPrimitive φ a := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpos : (0 : ℝ) < (nnrealYoungPrimitive φ a : ℝ) := by
    rw [coe_nnrealYoungPrimitive]
    have hlt : (∫ _ in (0 : ℝ)..(a : ℝ), (0 : ℝ)) <
        ∫ t in (0 : ℝ)..(a : ℝ), (φ (Real.toNNReal t) : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        haR continuousOn_const (continuous_coe_comp_toNNReal hcont).continuousOn
        (fun t _ ↦ (φ (Real.toNNReal t)).coe_nonneg) ?_
      refine ⟨a, Set.right_mem_Icc.mpr a.coe_nonneg, ?_⟩
      rw [Real.toNNReal_coe]
      have : φ 0 < φ a := hmono ha
      rw [h0] at this; exact_mod_cast this
    simpa using hlt
  exact_mod_cast hpos

/-- Legendre–Fenchel supremum characterization of the Young conjugate in `ℝ≥0∞`:
`⨆ t : ℝ≥0, (t * b - Φ(t)) = Ψ(b)`. -/
theorem iSup_mul_sub_nnrealYoungPrimitive {φ : ℝ≥0 → ℝ≥0}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsurj : Function.Surjective φ) (b : ℝ≥0) :
    (⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (b : ℝ≥0∞) - (nnrealYoungPrimitive φ t : ℝ≥0∞))) =
      (nnrealYoungConjugate φ b : ℝ≥0∞) := by
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    rw [tsub_le_iff_left]
    exact_mod_cast nnrealOrliczYoung_le hcont hmono hsurj t b
  · set a₀ := Function.invFun φ b
    have ha₀ : φ a₀ = b := Function.rightInverse_invFun hsurj b
    have heq := nnrealYoungPrimitive_add_conjugate_eq_mul hcont hmono hsurj a₀
    rw [ha₀] at heq
    calc (nnrealYoungConjugate φ b : ℝ≥0∞)
        = (a₀ : ℝ≥0∞) * (b : ℝ≥0∞) - (nnrealYoungPrimitive φ a₀ : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul, ← ENNReal.coe_sub]
            congr 1; exact (tsub_eq_of_eq_add_rev heq.symm).symm
      _ ≤ ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (b : ℝ≥0∞) - (nnrealYoungPrimitive φ t : ℝ≥0∞)) :=
            le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (b : ℝ≥0∞) - (nnrealYoungPrimitive φ t : ℝ≥0∞)) a₀

private lemma holderConjugate_sub_one_mul {p q : ℝ} (hpq : p.HolderConjugate q) :
    (p - 1) * (q - 1) = 1 := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hpq.lt)
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans hpq.symm.lt)
  have hinv := hpq.inv_add_inv_eq_one
  field_simp [hp0, hq0] at hinv
  nlinarith

private lemma rpow_sub_one_surjective {p q : ℝ} (hpq : p.HolderConjugate q) :
    Function.Surjective (fun t : ℝ≥0 ↦ t ^ (p - 1)) := fun y ↦ by
  refine ⟨y ^ (q - 1), ?_⟩
  dsimp only
  rw [← NNReal.rpow_mul, mul_comm, holderConjugate_sub_one_mul hpq, NNReal.rpow_one]

/-- Power-function specialization: for `1 < p`, the Young primitive of `t ↦ t ^ (p - 1)` is
`a ^ p / Real.toNNReal p`. -/
theorem nnrealYoungPrimitive_rpow {p : ℝ} (hp : 1 < p) (a : ℝ≥0) :
    nnrealYoungPrimitive (fun t : ℝ≥0 ↦ t ^ (p - 1)) a = a ^ p / Real.toNNReal p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  suffices hreal : (nnrealYoungPrimitive (fun t : ℝ≥0 ↦ t ^ (p - 1)) a : ℝ) =
      (a : ℝ) ^ p / p by
    rw [← NNReal.coe_inj, hreal, NNReal.coe_div, NNReal.coe_rpow,
      Real.coe_toNNReal p (le_of_lt hp0)]
  rw [coe_nnrealYoungPrimitive]
  have hcongr : Set.EqOn (fun t : ℝ ↦ ((Real.toNNReal t ^ (p - 1) : ℝ≥0) : ℝ))
      (fun t : ℝ ↦ t ^ (p - 1)) (Set.uIcc (0 : ℝ) (a : ℝ)) := fun t ht ↦ by
    rw [Set.uIcc_of_le a.coe_nonneg] at ht
    dsimp only; rw [NNReal.coe_rpow, Real.coe_toNNReal t ht.1]
  rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel p 1, Real.zero_rpow (ne_of_gt hp0), sub_zero]

/-- Power-function specialization: for Hölder conjugate exponents `(p, q)`, the Young conjugate
of `t ↦ t ^ (p - 1)` is `b ^ q / Real.toNNReal q`. -/
theorem nnrealYoungConjugate_rpow {p q : ℝ} (hpq : p.HolderConjugate q) (b : ℝ≥0) :
    nnrealYoungConjugate (fun t : ℝ≥0 ↦ t ^ (p - 1)) b = b ^ q / Real.toNNReal q := by
  have hinv : Function.invFun (fun t : ℝ≥0 ↦ t ^ (p - 1)) = fun s : ℝ≥0 ↦ s ^ (q - 1) := by
    funext s
    have hmono : StrictMono (fun t : ℝ≥0 ↦ t ^ (p - 1)) :=
      fun _ _ hxy ↦ NNReal.rpow_lt_rpow hxy (sub_pos.mpr hpq.lt)
    apply hmono.injective
    rw [Function.rightInverse_invFun (rpow_sub_one_surjective hpq) s]
    dsimp only
    rw [← NNReal.rpow_mul, mul_comm, holderConjugate_sub_one_mul hpq, NNReal.rpow_one]
  rw [nnrealYoungConjugate_apply, hinv]
  exact nnrealYoungPrimitive_rpow hpq.symm.lt b

/-- Exact equality characterization for power Young's inequality on `ℝ≥0` (refining
`NNReal.young_inequality`): `a * b = a ^ p / p + b ^ q / q` iff `b = a ^ (p - 1)`. -/
theorem nnrealYoung_rpow_equality_iff {p q : ℝ} (hpq : p.HolderConjugate q) (a b : ℝ≥0) :
    a * b = a ^ p / Real.toNNReal p + b ^ q / Real.toNNReal q ↔ b = a ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hpq.lt
  have hmain := nnrealOrliczYoung_equality_iff
    (NNReal.continuous_rpow_const (le_of_lt hp1))
    (fun _ _ hxy ↦ NNReal.rpow_lt_rpow hxy hp1) (rpow_sub_one_surjective hpq) a b
  rw [nnrealYoungPrimitive_rpow hpq.lt a, nnrealYoungConjugate_rpow hpq b] at hmain
  exact hmain

/-- Power Young's inequality on `ℝ≥0` recovered from general Orlicz–Young duality, matching
`NNReal.young_inequality`. -/
theorem nnrealYoung_rpow_le {p q : ℝ≥0} (hpq : p.HolderConjugate q) (a b : ℝ≥0) :
    a * b ≤ a ^ (p : ℝ) / p + b ^ (q : ℝ) / q :=
  NNReal.young_inequality a b hpq

/-- Exact equality refinement of `NNReal.young_inequality` for `ℝ≥0` Hölder conjugate
exponents `(p, q)`. -/
theorem nnrealYoung_nnreal_equality_iff {p q : ℝ≥0} (hpq : p.HolderConjugate q) (a b : ℝ≥0) :
    a * b = a ^ (p : ℝ) / p + b ^ (q : ℝ) / q ↔ b = a ^ ((p : ℝ) - 1) := by
  have hpqR : (p : ℝ).HolderConjugate (q : ℝ) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by exact_mod_cast hpq.lt, by exact_mod_cast hpq.inv_add_inv_eq_one⟩
  simpa [Real.toNNReal_coe] using nnrealYoung_rpow_equality_iff hpqR a b

/-! ### 2. Hardy–Littlewood–Pólya Rearrangement and Karamata Majorization on `ℝ≥0` -/

/-- Nonincreasing rearrangement of a finite `ℝ≥0`-valued tuple `x : Fin n → ℝ≥0`, defined via
`Tuple.descendingSort`. -/
noncomputable def nnrealNonincRearrangement {n : ℕ} (x : Fin n → ℝ≥0) : Fin n → ℝ≥0 :=
  Tuple.descendingSort x

theorem nnrealNonincRearrangement_def {n : ℕ} (x : Fin n → ℝ≥0) :
    nnrealNonincRearrangement x = Tuple.descendingSort x := (rfl)

@[simp]
theorem nnrealNonincRearrangement_antitone {n : ℕ} (x : Fin n → ℝ≥0) :
    Antitone (nnrealNonincRearrangement x) := by
  rw [nnrealNonincRearrangement_def]
  exact Tuple.antitone_descendingSort x

@[simp]
theorem nnrealNonincRearrangement_sum_eq {n : ℕ} (x : Fin n → ℝ≥0) :
    ∑ i, nnrealNonincRearrangement x i = ∑ i, x i := by
  rw [nnrealNonincRearrangement_def]
  exact Tuple.sum_descendingSort x

/-- Coercing `nnrealNonincRearrangement x` to `ℝ` coincides with
`PaperLib.Analysis.MajorizationEquicont.nonincRearrangement`. -/
theorem coe_nnrealNonincRearrangement {n : ℕ} (x : Fin n → ℝ≥0) :
    (fun i ↦ (nnrealNonincRearrangement x i : ℝ)) =
      PaperLib.Analysis.MajorizationEquicont.nonincRearrangement (fun i ↦ (x i : ℝ)) := by
  have hcomp := Tuple.descendingSort_comp_of_monotone NNReal.coe_mono x
  rw [nnrealNonincRearrangement_def, PaperLib.Analysis.MajorizationEquicont.nonincRearrangement_def,
    ← Tuple.descendingSort_def]
  exact hcomp.symm

/-- Majorization relation on `Fin n → ℝ≥0`: `NNRealMajorizes y x` means `y` majorizes `x`
(i.e. `x ≺ y`) via coercion into `PaperLib.Analysis.MajorizationEquicont.Majorizes`. -/
def NNRealMajorizes {n : ℕ} (y x : Fin n → ℝ≥0) : Prop :=
  PaperLib.Analysis.MajorizationEquicont.Majorizes (fun i ↦ (y i : ℝ)) (fun i ↦ (x i : ℝ))

theorem nnrealMajorizes_def {n : ℕ} (y x : Fin n → ℝ≥0) :
    NNRealMajorizes y x ↔
      PaperLib.Analysis.MajorizationEquicont.Majorizes (fun i ↦ (y i : ℝ)) (fun i ↦ (x i : ℝ)) :=
  Iff.rfl

@[simp]
theorem nnrealMajorizes_iff {n : ℕ} (y x : Fin n → ℝ≥0) :
    NNRealMajorizes y x ↔
      PaperLib.Analysis.MajorizationEquicont.Majorizes (fun i ↦ (y i : ℝ)) (fun i ↦ (x i : ℝ)) :=
  Iff.rfl

/-- Intrinsic `ℝ≥0` partial-sum characterization of `NNRealMajorizes y x`. -/
theorem nnrealMajorizes_iff_partialSums {n : ℕ} (y x : Fin n → ℝ≥0) :
    NNRealMajorizes y x ↔
      (∀ k : ℕ, ∑ i : Fin n with i.1 < k, nnrealNonincRearrangement x i ≤
        ∑ i : Fin n with i.1 < k, nnrealNonincRearrangement y i) ∧
      ∑ i, x i = ∑ i, y i := by
  rw [nnrealMajorizes_iff, PaperLib.Analysis.MajorizationEquicont.majorizes_iff]
  simp_rw [← coe_nnrealNonincRearrangement]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ by exact_mod_cast h1 k, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ by exact_mod_cast h1 k, by exact_mod_cast h2⟩⟩

/-- Bridge between `NNRealMajorizes y x` and `TauCeti.MajorizedBy`. -/
theorem nnrealMajorizes_iff_majorizedBy {n : ℕ} (y x : Fin n → ℝ≥0) :
    NNRealMajorizes y x ↔
      TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) := by
  rw [nnrealMajorizes_iff, PaperLib.Analysis.MajorizationEquicont.majorizes_iff,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  have hdec : ∀ (z : Fin n → ℝ) (k : ℕ),
      ∑ i : Fin n with i.1 < k, PaperLib.Analysis.MajorizationEquicont.nonincRearrangement z i =
        TauCeti.prefixSum k (TauCeti.decSort z) := by
    intro z k
    rw [TauCeti.prefixSum_def, PaperLib.Analysis.MajorizationEquicont.nonincRearrangement_def,
      TauCeti.decSort_eq_comp_sortDesc]
  simp_rw [hdec]

/-- Constant-average majorization on `ℝ≥0`: every nonempty tuple `z : Fin n → ℝ≥0` majorizes its
constant arithmetic-mean tuple. -/
theorem nnrealMajorizes_const_average {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ≥0) :
    NNRealMajorizes z (fun _ : Fin n ↦ (∑ r, z r) / (n : ℝ≥0)) := by
  rw [nnrealMajorizes_iff]
  have h := PaperLib.Analysis.MajorizationEquicont.majorizes_const_average hn (fun i ↦ (z i : ℝ))
  have heq : (fun _ : Fin n ↦ (((∑ r, z r) / (n : ℝ≥0) : ℝ≥0) : ℝ)) =
      (fun _ : Fin n ↦ (∑ r, (z r : ℝ)) / (n : ℝ)) := by
    funext _; push_cast; rfl
  rwa [heq]

/-- Karamata's majorization inequality on `ℝ≥0`: if `y` majorizes `x` and `φ` is convex on
`[0, ∞)`, then `∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem karamata_majorization_convexSum {n : ℕ} {y x : Fin n → ℝ≥0} {φ : ℝ → ℝ}
    (h : NNRealMajorizes y x) (hφ : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) :
    ∑ i : Fin n, φ (x i : ℝ) ≤ ∑ i : Fin n, φ (y i : ℝ) :=
  PaperLib.Analysis.MajorizationEquicont.karamata_convexSum_le_of_majorizes h hφ
    (fun i ↦ (y i).coe_nonneg)

/-- Concave Karamata majorization inequality on `ℝ≥0`: if `y` majorizes `x` and `φ` is concave on
`[0, ∞)`, then `∑ i, φ (y i) ≤ ∑ i, φ (x i)`. -/
theorem karamata_majorization_concaveSum {n : ℕ} {y x : Fin n → ℝ≥0} {φ : ℝ → ℝ}
    (h : NNRealMajorizes y x) (hφ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) :
    ∑ i : Fin n, φ (y i : ℝ) ≤ ∑ i : Fin n, φ (x i : ℝ) :=
  ((nnrealMajorizes_iff_majorizedBy y x).mp h).sum_comp_ge_of_concaveOn hφ
    (fun i ↦ (y i).coe_nonneg)

/-- Power-sum specialization of Karamata's inequality on `ℝ≥0` for `1 ≤ p`:
`∑ i, (x i) ^ p ≤ ∑ i, (y i) ^ p`. -/
theorem karamata_majorization_rpowSum {n : ℕ} {y x : Fin n → ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    (h : NNRealMajorizes y x) :
    ∑ i : Fin n, (x i) ^ p ≤ ∑ i : Fin n, (y i) ^ p := by
  have hreal : ∑ i : Fin n, (x i : ℝ) ^ p ≤ ∑ i : Fin n, (y i : ℝ) ^ p :=
    karamata_majorization_convexSum h (convexOn_rpow hp)
  exact_mod_cast hreal

/-- Bridge to `PaperLib.SchurConvex.SchurConvexOn`: separable sums `x ↦ ∑ i, g (x i)` of a convex
function `g` on `[0, ∞)` are Schur-convex on `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem nnrealOrthant_schurConvexOn_sum {n : ℕ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici (0 : ℝ)) g) :
    PaperLib.SchurConvex.SchurConvexOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ ∑ i, g (x i)) :=
  PaperLib.SchurConvex.schurConvexOn_sum_comp_of_convexOn hg (fun _ hx i ↦ hx i)

/-- Muirhead's symmetric-mean inequality for `ℝ≥0` exponent tuples and strictly positive `ℝ≥0`
inputs. -/
theorem nnrealMuirhead_symmetricMean_le {n : ℕ} {β α a : Fin n → ℝ≥0}
    (h : NNRealMajorizes β α) (ha : ∀ i, 0 < a i) :
    PaperLib.Analysis.MajorizationEquicont.symmetricMean
        (fun i ↦ (α i : ℝ)) (fun i ↦ (a i : ℝ)) ≤
      PaperLib.Analysis.MajorizationEquicont.symmetricMean
        (fun i ↦ (β i : ℝ)) (fun i ↦ (a i : ℝ)) :=
  PaperLib.Analysis.MajorizationEquicont.muirhead_symmetricMean_le_of_majorizes h
    (fun i ↦ NNReal.coe_pos.mpr (ha i))

/-- Arithmetic–geometric mean inequality on `ℝ≥0` derived from Muirhead's inequality. -/
theorem nnrealMuirhead_am_gm {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ≥0} (ha : ∀ i, 0 < a i) :
    ∏ i : Fin n, (a i : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (∑ i : Fin n, (a i : ℝ)) / (n : ℝ) :=
  PaperLib.Analysis.MajorizationEquicont.muirhead_am_gm_inequality hn
    (fun i ↦ NNReal.coe_pos.mpr (ha i))

/-- Weighted power-mean monotonicity on `ℝ≥0`: for nonnegative weights summing to `1` and strictly
positive `x : ι → ℝ≥0`, `p ≤ q` implies `M_p(x; w) ≤ M_q(x; w)`. -/
theorem nnrealWeightedPowerMean_mono {ι : Type*} (s : Finset ι) {w x : ι → ℝ≥0}
    (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i) {p q : ℝ} (hpq : p ≤ q) :
    PaperLib.Analysis.MajorizationEquicont.weightedPowerMean s
        (fun i ↦ (w i : ℝ)) (fun i ↦ (x i : ℝ)) p ≤
      PaperLib.Analysis.MajorizationEquicont.weightedPowerMean s
        (fun i ↦ (w i : ℝ)) (fun i ↦ (x i : ℝ)) q :=
  PaperLib.Analysis.MajorizationEquicont.weightedPowerMean_mono s (fun i _ ↦ (w i).coe_nonneg)
    (by exact_mod_cast hw1) (fun i hi ↦ NNReal.coe_pos.mpr (hx i hi)) hpq

/-! ### 3. Hardy's Discrete `ℓ^p` Cesàro-Average Inequality and Sharp Constant -/

/-- Finite-horizon discrete `ℓ^p` Hardy inequality for Cesàro averages on `ℝ≥0` (`p > 1`). -/
theorem hardyDiscreteLp_finset_nnreal {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ≥0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.range n, (a k : ℝ)) / (n : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ k ∈ Finset.range N, (a k : ℝ) ^ p :=
  SequenceSpace.sum_div_rpow_le_hardy hp (fun k ↦ (a k).coe_nonneg) N

/-- Summability of the `p`-th powers of Cesàro averages of an `ℓ^p`-summable `ℝ≥0` sequence
(`p > 1`). -/
theorem hardyDiscreteLp_summable_nnreal {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0}
    (hsum : Summable (fun k : ℕ ↦ (a k : ℝ) ^ p)) :
    Summable (fun n : ℕ ↦
      ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p) :=
  SequenceSpace.summable_div_rpow_of_summable_rpow hp (fun k ↦ (a k).coe_nonneg) hsum

/-- Infinite-series discrete `ℓ^p` Hardy inequality for Cesàro averages on `ℝ≥0` (`p > 1`). -/
theorem hardyDiscreteLp_tsum_nnreal {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0}
    (hsum : Summable (fun k : ℕ ↦ (a k : ℝ) ^ p)) :
    ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑' k : ℕ, (a k : ℝ) ^ p :=
  SequenceSpace.tsum_div_rpow_le_hardy hp (fun k ↦ (a k).coe_nonneg) hsum

/-- Sharpness of the discrete `ℓ^p` Hardy constant `(p / (p - 1)) ^ p` for every `p > 1`:
for any `C < (p / (p - 1)) ^ p`, there exists an `ℓ^p`-summable sequence `a : ℕ → ℝ≥0` whose
Cesàro-average `ℓ^p` sum strictly exceeds `C * ∑' k, (a k) ^ p`. -/
theorem hardyDiscreteLp_sharpConstant {p C : ℝ} (hp : 1 < p) (hC : C < (p / (p - 1)) ^ p) :
    ∃ a : ℕ → ℝ≥0, Summable (fun k : ℕ ↦ (a k : ℝ) ^ p) ∧
      C * ∑' k : ℕ, (a k : ℝ) ^ p <
        ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hC0 : C ≤ 0
  · set a : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 1 else 0
    have hsum_a : Summable (fun k : ℕ ↦ (a k : ℝ) ^ p) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [a, show k ≠ 0 by simpa using hk, Real.zero_rpow (ne_of_gt hp0)]
    refine ⟨a, hsum_a, ?_⟩
    have htsum_a : ∑' k : ℕ, (a k : ℝ) ^ p = 1 := by
      rw [tsum_eq_single 0]
      · simp [a]
      · intro k hk; simp [a, hk, Real.zero_rpow (ne_of_gt hp0)]
    have hge1 : (1 : ℝ) ≤ ∑' n : ℕ,
        ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p := by
      simpa [a] using (hardyDiscreteLp_summable_nnreal hp hsum_a).le_tsum (0 : ℕ)
        fun n _ ↦ by positivity
    rw [htsum_a]; linarith
  · push Not at hC0
    have hinv_eq : ((p - 1) / p) ^ p = ((p / (p - 1)) ^ p)⁻¹ := by
      rw [← Real.inv_rpow (div_nonneg (le_of_lt hp0) (le_of_lt hp1)), inv_div]
    have hCinv : ((p - 1) / p) ^ p < C⁻¹ := by
      rw [hinv_eq]; exact (inv_lt_inv₀ (by positivity) hC0).mpr hC
    obtain ⟨φ, hφ0, hsharp⟩ := SequenceSpace.discrete_hardy_constant_sharp hp hCinv
    set a : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal |φ k - φ (k + 1)|
    have ha_coe : ∀ k, (a k : ℝ) = |φ k - φ (k + 1)| :=
      fun k ↦ Real.coe_toNNReal _ (abs_nonneg _)
    have hsum_a : Summable (fun k : ℕ ↦ (a k : ℝ) ^ p) := by
      simp_rw [ha_coe]
      exact SequenceSpace.summable_abs_sub_succ_rpow_of_finsupp hp0 φ
    have hpt : ∀ n : ℕ, |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p ≤
        ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p := by
      intro n
      have habs : |φ (n + 1)| ≤ ∑ k ∈ Finset.range (n + 1), (a k : ℝ) := by
        have htel : φ (n + 1) = ∑ k ∈ Finset.range (n + 1), (φ (k + 1) - φ k) := by
          rw [Finset.sum_range_sub φ (n + 1), hφ0, sub_zero]
        rw [htel]
        calc |∑ k ∈ Finset.range (n + 1), (φ (k + 1) - φ k)|
            ≤ ∑ k ∈ Finset.range (n + 1), |φ (k + 1) - φ k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range (n + 1), (a k : ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [ha_coe, abs_sub_comm]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.div_rpow (abs_nonneg _) (le_of_lt hn_pos)]
      exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (le_of_lt hn_pos))
        (div_le_div_of_nonneg_right habs (le_of_lt hn_pos)) (le_of_lt hp0)
    have htsum_le : ∑' n : ℕ, |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p ≤
        ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p :=
      (SequenceSpace.summable_abs_succ_div_rpow_of_finsupp hp0 φ).tsum_le_tsum hpt
        (hardyDiscreteLp_summable_nnreal hp hsum_a)
    refine ⟨a, hsum_a, ?_⟩
    have hsum_eq : ∑' k : ℕ, (a k : ℝ) ^ p = ∑' k : ℕ, |φ k - φ (k + 1)| ^ p := by
      simp_rw [ha_coe]
    have hlt_inv : ∑' k : ℕ, (a k : ℝ) ^ p <
        C⁻¹ * ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ p := by
      rw [hsum_eq]
      exact lt_of_lt_of_le hsharp
        (mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr (le_of_lt hC0)))
    have hmul := mul_lt_mul_of_pos_left hlt_inv hC0
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC0), one_mul] at hmul

/-! ### 4. Carleman's Geometric-Mean Inequality and Sharpness of `e` -/

/-- Strict Euler bound `(1 + 1 / (n + 1)) ^ (n + 1) < e` for every `n : ℕ`. -/
theorem one_add_inv_pow_lt_exp_one (n : ℕ) :
    (1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) < Real.exp 1 := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : 1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < Real.exp ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    simpa [add_comm] using Real.add_one_lt_exp (div_ne_zero one_ne_zero (ne_of_gt hn_pos))
  have hpow := pow_lt_pow_left₀ hlt (by positivity) (Nat.succ_ne_zero n)
  rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hn_pos)] at hpow
  exact hpow

private noncomputable def polyaWeight (k : ℕ) : ℝ :=
  ((k + 2 : ℝ) ^ (k + 1)) / ((k + 1 : ℝ) ^ k)

private lemma polyaWeight_pos (k : ℕ) : 0 < polyaWeight k := by
  unfold polyaWeight; positivity

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_polyaWeight (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), polyaWeight k = (n + 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp [polyaWeight]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    unfold polyaWeight
    have hpos : (m + 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    push_cast
    have hcast : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [hcast]
    field_simp [hpos]

private lemma polyaWeight_div_succ (k : ℕ) :
    polyaWeight k / ((k + 1 : ℕ) : ℝ) = (1 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  unfold polyaWeight
  have h1 : (1 : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = (k + 2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [h1, div_pow, div_div]
  push_cast
  rw [← pow_succ]

private lemma telescoping_inv_mul_succ (k N : ℕ) (hk : k < N) :
    ∑ n ∈ Finset.Ico k N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  have hstep : ∀ n : ℕ,
      (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
        -((1 : ℝ) / ((n + 2 : ℕ) : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    push_cast; field_simp; ring
  simp_rw [hstep, Finset.sum_neg_distrib]
  have htel := Finset.sum_Ico_sub (fun n ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (le_of_lt hk)
  rw [htel, neg_sub]

private lemma polya_geometricMean_term_bound (a : ℕ → ℝ≥0) (n : ℕ) :
    (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (n + 1), polyaWeight k * (a k : ℝ) := by
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hw_sum : ∑ _ ∈ Finset.range m, (1 : ℝ) / (m : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hm_pos)]
  have hx_nn : ∀ k ∈ Finset.range m, 0 ≤ polyaWeight k * (a k : ℝ) :=
    fun k _ ↦ mul_nonneg (le_of_lt (polyaWeight_pos k)) (a k).coe_nonneg
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range m)
    (fun _ ↦ (1 : ℝ) / (m : ℝ)) (fun k ↦ polyaWeight k * (a k : ℝ))
    (fun _ _ ↦ by positivity) hw_sum hx_nn
  have hprod_eq : ∏ k ∈ Finset.range m, (polyaWeight k * (a k : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) =
      ((n + 2 : ℕ) : ℝ) * (∏ k ∈ Finset.range m, (a k : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← prod_rpow_eq _ _ _ hx_nn, Finset.prod_mul_distrib, prod_polyaWeight n,
      Real.mul_rpow (by positivity) (Finset.prod_nonneg fun k _ ↦ (a k).coe_nonneg)]
    congr 1
    have hcast : ((n + 2 : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = (n + 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one]
    simpa [m] using hcast
  rw [hprod_eq, ← Finset.mul_sum] at hamgm
  have hdiv := div_le_div_of_nonneg_right hamgm (le_of_lt hm2_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hm2_pos)] at hdiv
  calc (∏ i ∈ Finset.range m, (a i : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
      ≤ ((1 : ℝ) / (m : ℝ) * ∑ k ∈ Finset.range m, polyaWeight k * (a k : ℝ)) /
          ((n + 2 : ℕ) : ℝ) := hdiv
    _ = ((1 : ℝ) / ((m : ℝ) * ((n + 2 : ℕ) : ℝ))) *
          ∑ k ∈ Finset.range m, polyaWeight k * (a k : ℝ) := by ring

private lemma carleman_polya_weight_sum_bound (a : ℕ → ℝ≥0) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.range N, (1 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * (a k : ℝ) := by
  calc ∑ n ∈ Finset.range N,
          (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      ≤ ∑ n ∈ Finset.range N,
          ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
            ∑ k ∈ Finset.range (n + 1), polyaWeight k * (a k : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ polya_geometricMean_term_bound a n
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) * (polyaWeight k * (a k : ℝ)) :=
        Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
    _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico k N,
          ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) * (polyaWeight k * (a k : ℝ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          exact ⟨Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hp.2) hp.1, Nat.lt_succ_iff.mp hp.2, hp.1⟩
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
          exact ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_range]
            exact ⟨hq.2.2, Nat.lt_succ_of_le hq.2.1⟩, rfl⟩
    _ = ∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) *
            (polyaWeight k * (a k : ℝ)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [← Finset.sum_mul, telescoping_inv_mul_succ k N (Finset.mem_range.mp hk)]
    _ ≤ ∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (polyaWeight k * (a k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (le_of_lt (polyaWeight_pos k)) (a k).coe_nonneg)
          have : (0 : ℝ) ≤ (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
          linarith
    _ = ∑ k ∈ Finset.range N,
          (1 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * (a k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← polyaWeight_div_succ k]; ring

/-- Finite-horizon Carleman geometric-mean inequality on `ℝ≥0`. -/
theorem carleman_geometricMean_finsetBound (a : ℕ → ℝ≥0) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      Real.exp 1 * ∑ n ∈ Finset.range N, (a n : ℝ) := by
  calc ∑ n ∈ Finset.range N,
          (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range N, (1 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * (a k : ℝ) :=
        carleman_polya_weight_sum_bound a N
    _ ≤ ∑ k ∈ Finset.range N, Real.exp 1 * (a k : ℝ) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (le_of_lt (one_add_inv_pow_lt_exp_one k)) (a k).coe_nonneg
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, (a k : ℝ) := (Finset.mul_sum _ _ _).symm

/-- Strict finite-horizon Carleman inequality whenever the finite partial sum is positive. -/
theorem carleman_geometricMean_strict_of_pos {a : ℕ → ℝ≥0} {N : ℕ}
    (hpos : 0 < ∑ n ∈ Finset.range N, (a n : ℝ)) :
    ∑ n ∈ Finset.range N,
        (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) <
      Real.exp 1 * ∑ n ∈ Finset.range N, (a n : ℝ) := by
  have hex : ∃ k ∈ Finset.range N, (0 : ℝ) < (a k : ℝ) := by
    by_contra hall; push Not at hall
    have : ∑ n ∈ Finset.range N, (a n : ℝ) ≤ 0 := Finset.sum_nonpos fun n hn ↦ hall n hn
    linarith
  obtain ⟨k₀, hk₀, ha₀⟩ := hex
  calc ∑ n ∈ Finset.range N,
          (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range N, (1 + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * (a k : ℝ) :=
        carleman_polya_weight_sum_bound a N
    _ < ∑ k ∈ Finset.range N, Real.exp 1 * (a k : ℝ) :=
        Finset.sum_lt_sum (fun k _ ↦
          mul_le_mul_of_nonneg_right (le_of_lt (one_add_inv_pow_lt_exp_one k)) (a k).coe_nonneg)
          ⟨k₀, hk₀, mul_lt_mul_of_pos_right (one_add_inv_pow_lt_exp_one k₀) ha₀⟩
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, (a k : ℝ) := (Finset.mul_sum _ _ _).symm

/-- Summability of prefix geometric means for every summable `ℝ≥0` sequence. -/
theorem carleman_geometricMean_summable {a : ℕ → ℝ≥0}
    (hsum : Summable (fun n : ℕ ↦ (a n : ℝ))) :
    Summable (fun n : ℕ ↦
      (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
  _root_.summable_of_sum_range_le (c := Real.exp 1 * ∑' n : ℕ, (a n : ℝ))
    (fun _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (a i).coe_nonneg) _) fun N ↦
    (carleman_geometricMean_finsetBound a N).trans <|
      mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ (a k).coe_nonneg)
        (le_of_lt (Real.exp_pos 1))

/-- Carleman's geometric-mean series inequality: for every summable sequence `a : ℕ → ℝ≥0`,
`∑' n, (∏ i ∈ range (n + 1), a i) ^ (1 / (n + 1)) ≤ e * ∑' n, a n`. -/
theorem carleman_geometricMean_seriesBound {a : ℕ → ℝ≥0}
    (hsum : Summable (fun n : ℕ ↦ (a n : ℝ))) :
    ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      Real.exp 1 * ∑' n : ℕ, (a n : ℝ) :=
  le_of_tendsto_of_tendsto (carleman_geometricMean_summable hsum).hasSum.tendsto_sum_nat
    ((hsum.hasSum.tendsto_sum_nat).const_mul (Real.exp 1))
    (Filter.Eventually.of_forall fun N ↦ carleman_geometricMean_finsetBound a N)

private lemma exp_one_le_one_add_inv_pow_add_two (m : ℕ) :
    Real.exp 1 ≤ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 2) := by
  have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
      Real.exp (-((1 : ℝ) / ((m + 2 : ℕ) : ℝ))) := by
    have h := Real.add_one_le_exp (-((1 : ℝ) / ((m + 2 : ℕ) : ℝ)))
    have heq : -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) + 1 =
        ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by push_cast; field_simp; ring
    rwa [heq] at h
  have h2 : Real.exp ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
      ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [Real.exp_neg] at h1
    simpa [inv_div] using inv_anti₀ (div_pos hm1 hm2) h1
  have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 (m + 2)
  rwa [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hm2)] at hpow

private lemma factorial_le_stirling_upper (m : ℕ) :
    (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hstep := exp_one_le_one_add_inv_pow_add_two k
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ (k + 2) / (Real.exp 1) ^ k := by rw [div_pow]; ring
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) / (Real.exp 1) ^ (k + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_pow, le_div_iff₀ (by positivity)] at hstep
          calc ((k + 1 : ℕ) : ℝ) ^ (k + 2) * (Real.exp 1) ^ (k + 1)
              = (Real.exp 1 * ((k + 1 : ℕ) : ℝ) ^ (k + 2)) * (Real.exp 1) ^ k := by
                  rw [pow_succ]; ring
            _ ≤ ((k + 2 : ℕ) : ℝ) ^ (k + 2) * (Real.exp 1) ^ k :=
                  mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          rw [div_pow, pow_succ]; ring

private lemma quadratic_le_one_add_pow {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    1 + (m : ℝ) * ε + ((m * (m - 1) : ℕ) : ℝ) / 2 * ε ^ 2 ≤ (1 + ε) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + (k : ℝ) * ε + ((k * (k - 1) : ℕ) : ℝ) / 2 * ε ^ 2) * (1 + ε) ≤
        (1 + ε) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    refine le_trans ?_ hmul
    cases k with
    | zero => simp
    | succ j =>
      have h1 : (j + 1) * (j + 1 - 1) = (j + 1) * j := rfl
      have h2 : (j + 1 + 1) * (j + 1 + 1 - 1) = (j + 2) * (j + 1) := rfl
      rw [h1, h2]; push_cast
      have hcube : 0 ≤ ((j + 1 : ℝ) * j / 2) * ε ^ 3 := by positivity
      nlinarith

private lemma harmonic_unbounded (B : ℝ) :
    ∃ N : ℕ, B < ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  by_contra h; push Not at h
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    _root_.summable_of_sum_range_le (fun k ↦ by positivity) h
  exact Real.not_summable_natCast_inv <|
    (_root_.summable_nat_add_iff 1).mp (by simpa [one_div] using hsum)

/-- Sharpness of the constant `e` in Carleman's inequality: for every `C < Real.exp 1`, there
exists a summable sequence `a : ℕ → ℝ≥0` whose prefix geometric-mean series strictly exceeds
`C * ∑' n, a n`. -/
theorem carleman_constant_sharp {C : ℝ} (hC : C < Real.exp 1) :
    ∃ a : ℕ → ℝ≥0, Summable (fun n : ℕ ↦ (a n : ℝ)) ∧
      C * ∑' n : ℕ, (a n : ℝ) <
        ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  by_cases hC0 : C ≤ 0
  · set a : ℕ → ℝ≥0 := fun n ↦ if n = 0 then 1 else 0
    have hsum_a : Summable (fun n : ℕ ↦ (a n : ℝ)) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [a, show n ≠ 0 by simpa using hn]
    have htsum_a : ∑' n : ℕ, (a n : ℝ) = 1 := by
      rw [tsum_eq_single 0]
      · simp [a]
      · intro n hn; simp [a, hn]
    have htsum_g : (1 : ℝ) ≤
        ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      simpa [a] using (carleman_geometricMean_summable hsum_a).le_tsum (0 : ℕ) fun n _ ↦
        Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (a i).coe_nonneg) _
    exact ⟨a, hsum_a, by rw [htsum_a]; linarith⟩
  · push Not at hC0
    set ε : ℝ := (Real.exp 1 / C - 1) / 2
    have hε_pos : 0 < ε := by
      have hgt : 1 < Real.exp 1 / C := (one_lt_div hC0).mpr hC
      dsimp [ε]; linarith
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hC_lt_ratio : C < Real.exp 1 / (1 + ε) := by
      rw [lt_div_iff₀ h1ε_pos]
      have : C * (1 + ε) = (C + Real.exp 1) / 2 := by
        dsimp [ε]; field_simp [ne_of_gt hC0]; ring
      linarith
    set δ : ℝ := Real.exp 1 / (1 + ε) - C
    have hδ_pos : 0 < δ := sub_pos.mpr hC_lt_ratio
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 / ε ^ 2)
    set M : ℕ := max 2 (M₀ + 1)
    have hM_bound : ∀ m : ℕ, M ≤ m → ((m + 1 : ℕ) : ℝ) ≤ (1 + ε) ^ m := by
      intro m hm
      have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
      have hm_sub : (M₀ : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        have h1 : M₀ < m := lt_of_lt_of_le (Nat.lt_succ_self M₀) ((le_max_right _ _).trans hm)
        exact_mod_cast Nat.le_sub_one_of_lt h1
      have hmul_ge : (4 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * ε ^ 2 :=
        le_of_lt ((div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp (lt_of_lt_of_le hM₀ hm_sub))
      have hq := quadratic_le_one_add_pow (le_of_lt hε_pos) m
      rw [Nat.cast_mul] at hq
      have h2m : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 * ε ^ 2 := by
        have : (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 * ε ^ 2 =
            ((m : ℝ) / 2) * (((m - 1 : ℕ) : ℝ) * ε ^ 2) := by ring
        rw [this]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
        nlinarith [hm0, hmul_ge]
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hm2)
      have hterm : 0 ≤ (m : ℝ) * ε := by positivity
      push_cast; linarith
    set H_M : ℝ := ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    obtain ⟨N₀, hN₀⟩ := harmonic_unbounded (max (M : ℝ) ((Real.exp 1 / (1 + ε)) * H_M / δ))
    set N : ℕ := max (M + 1) N₀
    have hN_ge : M < N := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
    have hHN_gt : (Real.exp 1 / (1 + ε)) * H_M / δ <
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) <| lt_of_lt_of_le hN₀ <|
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
          fun _ _ _ ↦ by positivity
    set a : ℕ → ℝ≥0 := fun k ↦ if k < N then ((k + 1 : ℕ) : ℝ≥0)⁻¹ else 0
    have hsum_a : Summable (fun k : ℕ ↦ (a k : ℝ)) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
        simp [a, show ¬ k < N by simpa using hk]
    have htsum_a : ∑' k : ℕ, (a k : ℝ) = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [a, Finset.mem_range.mp hk, one_div]
      · intro k hk; simp [a, show ¬ k < N by simpa using hk]
    have hterm_lb : ∀ n ∈ Finset.Ico M N,
        (Real.exp 1 / (1 + ε)) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
          (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hprod_fact : ∏ i ∈ Finset.range (n + 1), (a i : ℝ) =
          (((n + 1).factorial : ℝ))⁻¹ := by
        have h1 : ∏ i ∈ Finset.range (n + 1), (a i : ℝ) =
            ∏ i ∈ Finset.range (n + 1), (((i + 1 : ℕ) : ℝ))⁻¹ :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp [a, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hnN]
        rw [h1, Finset.prod_inv_distrib]
        congr 1
        have hfact : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
          intro m; induction m with
          | zero => simp
          | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
        exact hfact (n + 1)
      rw [hprod_fact]
      set m := n + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hfact_ub : (m.factorial : ℝ) ≤ (((1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m) :=
        calc (m.factorial : ℝ)
            ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m :=
              factorial_le_stirling_upper m
          _ ≤ (1 + ε) ^ m * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m :=
              mul_le_mul_of_nonneg_right (hM_bound m (hnM.trans (Nat.le_succ n))) (by positivity)
          _ = ((1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m := by rw [← mul_pow, mul_div_assoc]
      have hbase_pos : (0 : ℝ) < (1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1 := by positivity
      have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hrpow_ub : (m.factorial : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
          (1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1 :=
        calc (m.factorial : ℝ) ^ ((1 : ℝ) / (m : ℝ))
            ≤ (((1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
              Real.rpow_le_rpow (le_of_lt hfact_pos) hfact_ub (by positivity)
          _ = (1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos),
                mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one]
      rw [Real.inv_rpow (le_of_lt hfact_pos)]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hfact_pos _) hrpow_ub
      have heq_rhs : ((1 + ε) * ((m + 1 : ℕ) : ℝ) / Real.exp 1)⁻¹ =
          (Real.exp 1 / (1 + ε)) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
        have hm1 : ((m + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := rfl
        rw [hm1]; field_simp
      rwa [heq_rhs] at hinv
    have hsum_Ico : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - H_M ≤
        ∑ n ∈ Finset.Ico M N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      have hshift : ∑ n ∈ Finset.Ico M N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Ico (M + 1) (N + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ fun _ _ ↦ rfl
        · intro n hn; simp only [Finset.mem_Ico] at hn ⊢
          exact ⟨Nat.succ_le_succ hn.1, Nat.succ_lt_succ hn.2⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hshift]
      have hsplit := (Finset.sum_range_add_sum_Ico
        (fun k ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (Nat.succ_le_succ (le_of_lt hN_ge))).symm
      have hle : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ ↦ by positivity
      linarith
    have htsum_g_lb :
        (Real.exp 1 / (1 + ε)) * (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - H_M) ≤
          ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      calc (Real.exp 1 / (1 + ε)) *
              (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - H_M)
          ≤ (Real.exp 1 / (1 + ε)) * ∑ n ∈ Finset.Ico M N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_Ico (by positivity)
        _ = ∑ n ∈ Finset.Ico M N, (Real.exp 1 / (1 + ε)) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.Ico M N,
              (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_lb
        _ ≤ ∑' n : ℕ,
              (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            (carleman_geometricMean_summable hsum_a).sum_le_tsum (Finset.Ico M N)
              fun n _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (a i).coe_nonneg) _
    refine ⟨a, hsum_a, ?_⟩
    rw [htsum_a]
    have hstrict : C * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) <
        (Real.exp 1 / (1 + ε)) * (∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - H_M) := by
      have h1 := (div_lt_iff₀ hδ_pos).mp hHN_gt
      dsimp [δ] at h1; nlinarith
    exact lt_of_lt_of_le hstrict htsum_g_lb

/-! ### 5. Non-Degenerate Positive and Sharpness/Boundary Witnesses -/

/-- Non-degenerate Orlicz–Young equality and strictness witness for `φ(t) = t^2` (conjugate pair
`p = 3`, `q = 3/2`): exact equality at `(2, 4)` and strict inequality at `(2, 1)`. -/
private theorem exists_nnrealOrliczYoung_eq_and_strict_witness :
    ∃ (φ : ℝ≥0 → ℝ≥0) (a b₁ b₂ : ℝ≥0),
      Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ Function.Surjective φ ∧
      0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ b₁ = φ a ∧ b₂ ≠ φ a ∧
      a * b₁ = nnrealYoungPrimitive φ a + nnrealYoungConjugate φ b₁ ∧
      a * b₂ < nnrealYoungPrimitive φ a + nnrealYoungConjugate φ b₂ := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ t ^ ((3 : ℝ) - 1)) :=
    NNReal.continuous_rpow_const (by norm_num)
  have hmono : StrictMono (fun t : ℝ≥0 ↦ t ^ ((3 : ℝ) - 1)) :=
    fun x y hxy ↦ NNReal.rpow_lt_rpow hxy (by norm_num)
  have h0 : (0 : ℝ≥0) ^ ((3 : ℝ) - 1) = 0 := NNReal.zero_rpow (by norm_num)
  have hsurj : Function.Surjective (fun t : ℝ≥0 ↦ t ^ ((3 : ℝ) - 1)) := fun y ↦ by
    refine ⟨y ^ ((3 / 2 : ℝ) - 1), ?_⟩
    dsimp only; rw [← NNReal.rpow_mul]; norm_num
  have hval : (2 : ℝ≥0) ^ ((3 : ℝ) - 1) = 4 := by
    rw [← NNReal.coe_inj, NNReal.coe_rpow]; norm_num
  refine ⟨fun t ↦ t ^ ((3 : ℝ) - 1), 2, 4, 1, hcont, hmono, h0, hsurj,
    by norm_num, by norm_num, by norm_num, hval.symm, ?_, ?_, ?_⟩
  · dsimp only; rw [hval]; norm_num
  · exact (nnrealOrliczYoung_equality_iff hcont hmono hsurj 2 4).mpr hval.symm
  · refine nnrealOrliczYoung_lt_of_ne hcont hmono hsurj ?_
    rw [hval]; norm_num

/-- Non-degenerate `ℝ≥0` majorization and strict Karamata convex-sum witness:
`![3, 0]` strictly majorizes `![2, 1]` with `2^2 + 1^2 = 5 < 9 = 3^2 + 0^2`. -/
private theorem exists_nnrealMajorizes_karamata_strict_witness :
    ∃ y x : Fin 2 → ℝ≥0,
      NNRealMajorizes y x ∧ ¬ NNRealMajorizes x y ∧
      ∑ i : Fin 2, (x i) ^ (2 : ℝ) < ∑ i : Fin 2, (y i) ^ (2 : ℝ) := by
  have hy : (fun i : Fin 2 ↦ ((![(3 : ℝ≥0), 0] i : ℝ≥0) : ℝ)) = ![(3 : ℝ), 0] := by
    ext i; fin_cases i <;> simp
  have hx : (fun i : Fin 2 ↦ ((![(2 : ℝ≥0), 1] i : ℝ≥0) : ℝ)) = ![(2 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  refine ⟨![(3 : ℝ≥0), 0], ![(2 : ℝ≥0), 1], ?_, ?_, ?_⟩
  · rw [nnrealMajorizes_iff, hy, hx,
      PaperLib.Analysis.MajorizationEquicont.majorizes_fin2_iff]
    norm_num
  · rw [nnrealMajorizes_iff, hy, hx,
      PaperLib.Analysis.MajorizationEquicont.majorizes_fin2_iff]
    norm_num
  · rw [← NNReal.coe_lt_coe]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_add,
      NNReal.coe_rpow]
    norm_num

/-- Concrete `p = 2` positive witness for the discrete Hardy inequality and boundary witness
showing that `C = 3 < 4 = (2 / (2 - 1)) ^ 2` fails. -/
private theorem exists_hardyDiscreteLp_p2_positive_and_sharp_witness :
    (∃ a : ℕ → ℝ≥0,
      (∑ k ∈ Finset.range 2, (a k : ℝ) ^ (2 : ℝ)) = 1 ∧
      (∑ n ∈ Finset.Icc 1 2, ((∑ k ∈ Finset.range n, (a k : ℝ)) / (n : ℝ)) ^ (2 : ℝ)) = 5 / 4 ∧
      (5 / 4 : ℝ) < ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (2 : ℝ) * 1) ∧
    (∃ a : ℕ → ℝ≥0, Summable (fun k : ℕ ↦ (a k : ℝ) ^ (2 : ℝ)) ∧
      (3 : ℝ) * ∑' k : ℕ, (a k : ℝ) ^ (2 : ℝ) <
        ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), (a k : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ)) := by
  constructor
  · refine ⟨fun k ↦ if k = 0 then 1 else 0, ?_, ?_, ?_⟩
    · simp [Finset.sum_range_succ]
    · norm_num [Finset.sum_Icc_succ_top, Finset.sum_range_succ]
    · norm_num
  · exact hardyDiscreteLp_sharpConstant (p := 2) (C := 3) (by norm_num) (by norm_num)

/-- Concrete positive witness for Carleman's inequality (`a = (1, 4, 0, ...)`, giving geometric
means `1 + 2 = 3 < 5 * e`) and boundary witness showing that `C = 2 < e` fails. -/
private theorem exists_carleman_positive_and_sharp_witness :
    (∃ a : ℕ → ℝ≥0, Summable (fun n : ℕ ↦ (a n : ℝ)) ∧
      (∑' n : ℕ, (a n : ℝ)) = 5 ∧
      (∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) = 3 ∧
      (3 : ℝ) < Real.exp 1 * 5) ∧
    (∃ a : ℕ → ℝ≥0, Summable (fun n : ℕ ↦ (a n : ℝ)) ∧
      (2 : ℝ) * ∑' n : ℕ, (a n : ℝ) <
        ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  constructor
  · set a : ℕ → ℝ≥0 := fun n ↦ if n = 0 then 1 else if n = 1 then 4 else 0
    have hsum_a : Summable (fun n : ℕ ↦ (a n : ℝ)) :=
      summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ by
        have hn2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
        simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
    have htsum_a : ∑' n : ℕ, (a n : ℝ) = 5 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · norm_num [Finset.sum_range_succ, a]
      · intro n hn
        have hn2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
        simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
    have htsum_g :
        ∑' n : ℕ, (∏ i ∈ Finset.range (n + 1), (a i : ℝ)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 3 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : (∏ i ∈ Finset.range 1, (a i : ℝ)) ^ ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) = 1 := by
          simp [a]
        have h1 : (∏ i ∈ Finset.range 2, (a i : ℝ)) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) = 2 := by
          have hprod : ∏ i ∈ Finset.range 2, (a i : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
            norm_num [Finset.prod_range_succ, a]
          rw [hprod]; norm_num [← Real.rpow_natCast, ← Real.rpow_mul]
        rw [h0, h1]; norm_num
      · intro n hn
        have hn2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
        have hprod0 : ∏ i ∈ Finset.range (n + 1), (a i : ℝ) = 0 :=
          Finset.prod_eq_zero (i := 2) (Finset.mem_range.mpr (by omega)) (by simp [a])
        rw [hprod0, Real.zero_rpow (by positivity)]
    refine ⟨a, hsum_a, htsum_a, htsum_g, ?_⟩
    have := Real.exp_one_gt_d9; linarith
  · refine carleman_constant_sharp ?_
    have := Real.exp_one_gt_d9; linarith

end PaperLib.Data.NNReal
