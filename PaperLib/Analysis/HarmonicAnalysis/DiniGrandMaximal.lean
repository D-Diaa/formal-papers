module

public import PaperLib.Analysis.HarmonicAnalysis.GrandMaximalSparse

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType

/-!
# Dini Moduli of Continuity, Weak-Type `(1, 1)`, and Dini Grand Maximal Bounds

This module extends the Calderón–Zygmund and grand-maximal infrastructure from Hölder kernels
to general Dini-smooth kernels on `ι → ℝ`:

1. `MeasureTheory.IsDiniModulus` and `MeasureTheory.diniIntegral`: nonnegative, monotone moduli
   of continuity `ω : ℝ → ℝ` on `[0, 1]` with `ω 0 = 0` and finite Dini integral
   `∫ u in Ioc 0 1, ω u / u`, together with closure properties (`add`, `const_mul`, `id`,
   truncated rescaling `u ↦ ω (min (c * u) 1)`) and the dyadic geometric summation bound.
2. `ContinuousLinearMap.mul_volume_lt_enorm_le_of_dini_hormander`: weak-type `(1, 1)` bound for
   an `L²`-bounded operator with a Dini-smooth kernel via dyadic annulus summation and Hörmander's
   theorem.
3. `MeasureTheory.ae_dini_oscillation_fiveCube_compl` and
   `MeasureTheory.mul_volume_lt_dini_grandMaximalOp_le`: kernel oscillation on `5`-cube complements
   and weak-type `(1, 1)` bound for `MeasureTheory.grandMaximalOp` under Dini smoothness.

## Main declarations

* `MeasureTheory.IsDiniModulus`, `MeasureTheory.diniIntegral`, `MeasureTheory.isDiniModulus_id`,
  `MeasureTheory.IsDiniModulus.tsum_ofReal_neg_zpow_le`.
* `ContinuousLinearMap.mul_volume_lt_enorm_le_of_dini_hormander`.
* `MeasureTheory.ae_dini_oscillation_fiveCube_compl`,
  `MeasureTheory.mul_volume_lt_dini_grandMaximalOp_le`.

## References

* F. Ballesta–Yagüe, J. M. Conde–Alonso, *Sparse domination via the Calderón–Zygmund
  decomposition: the example of Dini-smooth kernels*, J. Geom. Anal. **35** (2025), Article 348.
* A. K. Lerner, *On pointwise estimates involving sparse operators*, New York J. Math. **22**
  (2016), 341–349.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Dini Moduli of Continuity and Dyadic Summation -/

section DiniModulus

/-- A **Dini modulus of continuity** on `[0, 1]`: a function `ω : ℝ → ℝ` that is nonnegative and
monotone on `[0, 1]`, vanishes at `0`, and satisfies `∫ u in Ioc 0 1, ω u / u < ∞`. -/
@[expose] def IsDiniModulus (ω : ℝ → ℝ) : Prop :=
  (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ω u) ∧ MonotoneOn ω (Icc (0 : ℝ) 1) ∧ ω 0 = 0 ∧
    IntegrableOn (fun u : ℝ => ω u / u) (Ioc (0 : ℝ) 1) volume

/-- Definitional characterization of `MeasureTheory.IsDiniModulus`. -/
theorem isDiniModulus_def (ω : ℝ → ℝ) :
    IsDiniModulus ω ↔
      (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ω u) ∧ MonotoneOn ω (Icc (0 : ℝ) 1) ∧ ω 0 = 0 ∧
        IntegrableOn (fun u : ℝ => ω u / u) (Ioc (0 : ℝ) 1) volume :=
  Iff.rfl

/-- The Dini integral functional `∫ u in Ioc 0 1, ω u / u`. -/
@[expose] noncomputable def diniIntegral (ω : ℝ → ℝ) : ℝ :=
  ∫ u in Ioc (0 : ℝ) 1, ω u / u

/-- Definitional unfolding of `MeasureTheory.diniIntegral`. -/
theorem diniIntegral_def (ω : ℝ → ℝ) :
    diniIntegral ω = ∫ u in Ioc (0 : ℝ) 1, ω u / u :=
  rfl

/-- The linear function `u ↦ u` is a Dini modulus of continuity on `[0, 1]`. -/
theorem isDiniModulus_id : IsDiniModulus (fun u : ℝ => u) := by
  refine ⟨fun u hu => hu.1, fun _ _ _ _ h => h, rfl, ?_⟩
  refine ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1)).integrableOn_Icc
    ).mono_set Ioc_subset_Icc_self |>.congr_fun ?_ measurableSet_Ioc
  intro u hu
  exact (div_self hu.1.ne').symm

namespace IsDiniModulus

variable {ω ω₁ ω₂ : ℝ → ℝ}

theorem nonneg (hω : IsDiniModulus ω) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ ω u :=
  hω.1 u hu

theorem monotoneOn (hω : IsDiniModulus ω) : MonotoneOn ω (Icc (0 : ℝ) 1) :=
  hω.2.1

theorem map_zero (hω : IsDiniModulus ω) : ω 0 = 0 :=
  hω.2.2.1

theorem integrableOn (hω : IsDiniModulus ω) :
    IntegrableOn (fun u : ℝ => ω u / u) (Ioc (0 : ℝ) 1) volume :=
  hω.2.2.2

theorem diniIntegral_nonneg (hω : IsDiniModulus ω) : 0 ≤ diniIntegral ω := by
  rw [diniIntegral_def]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
    div_nonneg (hω.nonneg (Ioc_subset_Icc_self hu)) hu.1.le

theorem add (h₁ : IsDiniModulus ω₁) (h₂ : IsDiniModulus ω₂) :
    IsDiniModulus (fun u => ω₁ u + ω₂ u) := by
  refine ⟨fun u hu => add_nonneg (h₁.nonneg hu) (h₂.nonneg hu),
    h₁.monotoneOn.add h₂.monotoneOn, ?_, ?_⟩
  · simp [h₁.map_zero, h₂.map_zero]
  · refine (h₁.integrableOn.add h₂.integrableOn).congr_fun (fun u _ => ?_) measurableSet_Ioc
    exact (add_div (ω₁ u) (ω₂ u) u).symm

theorem const_mul (hω : IsDiniModulus ω) {c : ℝ} (hc : 0 ≤ c) :
    IsDiniModulus (fun u => c * ω u) := by
  refine ⟨fun u hu => mul_nonneg hc (hω.nonneg hu), ?_, ?_, ?_⟩
  · intro u hu v hv huv
    exact mul_le_mul_of_nonneg_left (hω.monotoneOn hu hv huv) hc
  · simp [hω.map_zero]
  · refine IntegrableOn.congr_fun (hω.integrableOn.const_mul c) (fun u _ => ?_) measurableSet_Ioc
    exact (mul_div_assoc c (ω u) u).symm

/-- Truncated dilation `u ↦ ω (min (c * u) 1)` preserves Dini regularity for every `c ≥ 0`. -/
theorem comp_min_mul (hω : IsDiniModulus ω) {c : ℝ} (hc : 0 ≤ c) :
    IsDiniModulus (fun u => ω (min (c * u) 1)) := by
  refine ⟨fun u hu => hω.nonneg ⟨le_min (mul_nonneg hc hu.1) zero_le_one, min_le_right _ _⟩,
    ?_, ?_, ?_⟩
  · intro u hu v hv huv
    refine hω.monotoneOn
      ⟨le_min (mul_nonneg hc hu.1) zero_le_one, min_le_right _ _⟩
      ⟨le_min (mul_nonneg hc hv.1) zero_le_one, min_le_right _ _⟩ ?_
    exact min_le_min (mul_le_mul_of_nonneg_left huv hc) le_rfl
  · simp [hω.map_zero]
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [hω.map_zero]
    · have hint_ind : Integrable (fun v : ℝ => (Ioc (0 : ℝ) 1).indicator
          (fun t => ω t / t) v) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr hω.integrableOn
      have hcomp : Integrable (fun u : ℝ =>
          c * (Ioc (0 : ℝ) 1).indicator (fun t => ω t / t) (c * u)) volume :=
        Integrable.const_mul (Integrable.comp_mul_left' hint_ind hc_pos.ne') c
      have hlow : IntegrableOn (fun u : ℝ => ω (min (c * u) 1) / u)
          (Ioc (0 : ℝ) (min (1 / c) 1)) volume := by
        refine (hcomp.integrableOn (s := Ioc (0 : ℝ) (min (1 / c) 1))).congr_fun ?_
          measurableSet_Ioc
        intro u hu
        dsimp only
        have hu_pos : 0 < u := hu.1
        have hcu_le : c * u ≤ 1 := by
          have h1 : u ≤ 1 / c := hu.2.trans (min_le_left _ _)
          exact (le_div_iff₀' hc_pos).mp h1
        have hcu_mem : c * u ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hc_pos hu_pos, hcu_le⟩
        rw [indicator_of_mem hcu_mem, min_eq_left hcu_le]
        field_simp [hc_pos.ne', hu_pos.ne']
      have hhi : IntegrableOn (fun u : ℝ => ω (min (c * u) 1) / u)
          (Ioc (min (1 / c) 1) 1) volume := by
        rcases le_or_gt 1 (1 / c) with hle | hlt
        · rw [min_eq_right hle, Ioc_self]; exact integrableOn_empty
        · have hmin : min (1 / c) 1 = 1 / c := min_eq_left hlt.le
          rw [hmin]
          have hcont : ContinuousOn (fun u : ℝ => ω 1 / u) (Icc (1 / c) 1) :=
            continuousOn_const.div continuousOn_id fun u hu =>
              (lt_of_lt_of_le (by positivity) hu.1).ne'
          refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_
            measurableSet_Ioc
          intro u hu
          dsimp only
          have hge : 1 ≤ c * u := (div_le_iff₀' hc_pos).mp hu.1.le
          rw [min_eq_right hge]
      refine (hlow.union hhi).mono_set ?_
      intro u hu
      rcases le_or_gt u (min (1 / c) 1) with h1 | h1
      · exact Or.inl ⟨hu.1, h1⟩
      · exact Or.inr ⟨h1, hu.2⟩

/-- **Dyadic geometric summation for a Dini modulus**:
`∑' j : ℕ, ENNReal.ofReal (ω (2 ^ (-(j : ℤ) - 1))) ≤ ENNReal.ofReal (2 * diniIntegral ω)`. -/
theorem tsum_ofReal_neg_zpow_le (hω : IsDiniModulus ω) :
    ∑' j : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) ≤
      ENNReal.ofReal (2 * diniIntegral ω) := by
  let J : ℕ → Set ℝ := fun j => Ioc ((2 : ℝ) ^ (-(j : ℤ) - 1)) ((2 : ℝ) ^ (-(j : ℤ)))
  have hJ_meas : ∀ j : ℕ, MeasurableSet (J j) := fun _ => measurableSet_Ioc
  have hJ_sub : ∀ j : ℕ, J j ⊆ Ioc (0 : ℝ) 1 := fun j u hu => by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ) - 1) := by positivity
    have hpow_le1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    exact ⟨hpow_pos.trans hu.1, hu.2.trans hpow_le1⟩
  have hJ_disj : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro u hui huj
    have hle : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(i : ℤ) - 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    exact not_lt_of_ge (huj.2.trans hle) hui.1
  have hJ_term : ∀ j : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) ≤
      2 * ∫⁻ u in J j, ENNReal.ofReal (ω u / u) := by
    intro j
    set a : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1)
    set b : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hab : a ≤ b := zpow_le_zpow_right₀ one_le_two (by omega)
    have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
      ⟨ha_pos.le, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩
    have hpt : ∀ u ∈ J j, ENNReal.ofReal (ω a * (2 : ℝ) ^ (j : ℤ)) ≤
        ENNReal.ofReal (ω u / u) := by
      intro u hu
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hJ_sub j hu)
      have hωu : ω a ≤ ω u := hω.monotoneOn ha_mem hu_mem hu.1.le
      have h2j : (2 : ℝ) ^ (j : ℤ) = b⁻¹ := by
        dsimp only [b]
        rw [zpow_neg, inv_inv]
      have hinv : (2 : ℝ) ^ (j : ℤ) ≤ u⁻¹ := by
        rw [h2j, inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (ha_pos.trans hu.1) hu.2
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul hωu hinv (by positivity) (hω.nonneg hu_mem)
    have hvol : volume (J j) = ENNReal.ofReal a := by
      rw [Real.volume_Ioc]
      congr 1
      have hba : b - a = a := by
        dsimp only [a, b]
        have heq : (2 : ℝ) ^ (-(j : ℤ)) = 2 * (2 : ℝ) ^ (-(j : ℤ) - 1) := by
          rw [← zpow_one_add₀ two_ne_zero]
          congr 1; ring
        linarith
      exact hba
    have hmul : (2 : ℝ≥0∞) * (ENNReal.ofReal (ω a * (2 : ℝ) ^ (j : ℤ)) * volume (J j)) =
        ENNReal.ofReal (ω a) := by
      rw [hvol, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (mul_nonneg (hω.nonneg ha_mem) (by positivity)),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      dsimp only [a]
      have hpow : (2 : ℝ) * ((2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (-(j : ℤ) - 1)) = 1 := by
        rw [← zpow_add₀ two_ne_zero, show (j : ℤ) + (-(j : ℤ) - 1) = -1 by ring]
        norm_num
      calc (2 : ℝ) * (ω a * (2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (-(j : ℤ) - 1))
          = ω a * ((2 : ℝ) * ((2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (-(j : ℤ) - 1))) := by ring
        _ = ω a := by rw [hpow, mul_one]
    calc ENNReal.ofReal (ω a)
        = 2 * (ENNReal.ofReal (ω a * (2 : ℝ) ^ (j : ℤ)) * volume (J j)) := hmul.symm
      _ = 2 * ∫⁻ _ in J j, ENNReal.ofReal (ω a * (2 : ℝ) ^ (j : ℤ)) := by
          rw [setLIntegral_const]
      _ ≤ 2 * ∫⁻ u in J j, ENNReal.ofReal (ω u / u) := by
          refine mul_le_mul_right ?_ 2
          exact setLIntegral_mono_ae' (hJ_meas j) (.of_forall hpt)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  calc ∑ j ∈ Finset.range N, ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1)))
      ≤ ∑ j ∈ Finset.range N, 2 * ∫⁻ u in J j, ENNReal.ofReal (ω u / u) :=
        Finset.sum_le_sum fun j _ => hJ_term j
    _ = 2 * ∑ j ∈ Finset.range N, ∫⁻ u in J j, ENNReal.ofReal (ω u / u) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫⁻ u in ⋃ j ∈ Finset.range N, J j, ENNReal.ofReal (ω u / u) := by
        rw [lintegral_biUnion_finset (s := Finset.range N)
          (fun i _ j _ hij => hJ_disj hij) (fun j _ => hJ_meas j)]
    _ ≤ 2 * ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (ω u / u) :=
        mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun j _ => hJ_sub j)) 2
    _ = ENNReal.ofReal (2 * diniIntegral ω) := by
        rw [diniIntegral_def, ← ofReal_integral_eq_lintegral_ofReal hω.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
            div_nonneg (hω.nonneg (Ioc_subset_Icc_self hu)) hu.1.le),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]

end IsDiniModulus

end DiniModulus

end MeasureTheory

/-! ### 2. Dini Weak-Type `(1, 1)` Bound via Hörmander's Condition -/

namespace ContinuousLinearMap

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

section DiniWeakType

/-- **Dini Calderón–Zygmund weak-type `(1, 1)` theorem**: any `L²`-bounded linear operator whose
off-diagonal kernel satisfies a Dini modulus regularity condition in the second variable obeys
Hörmander's integral condition and is therefore of weak type `(1, 1)`. -/
theorem mul_volume_lt_enorm_le_of_dini_hormander {ι H G : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₁ : ℝ≥0} {ω : ℝ → ℝ}
    (hK : StronglyMeasurable (Function.uncurry K)) (hω : IsDiniModulus ω)
    (hsmooth₂ : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤
        C₁ * (ω (dist y y' / dist x y') * dist x y' ^ (-(Fintype.card ι : ℝ))))
    (hrep : ∀ (b : Lp H 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y r → T b x = ∫ z, K x z (b z))
    (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ Fintype.card ι * (4 * ‖T‖ₑ ^ 2 + 1) +
        4 * ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * Fintype.card ι + 1) *
          diniIntegral ω)) *
        ∫⁻ x, ‖f x‖ₑ := by
  set d := Fintype.card ι
  set B : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d + 1) * diniIntegral ω)
  have hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B := by
    intro y y'
    set r : ℝ := dist y y'
    rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := y')) with hr0 | hr_pos
    · have hyy' : y = y' := dist_eq_zero.mp hr0.symm
      subst hyy'
      simp
    · let A : ℕ → Set (ι → ℝ) := fun j =>
        {x | (2 : ℝ) ^ (j + 1) * r < dist x y' ∧ dist x y' ≤ (2 : ℝ) ^ (j + 2) * r}
      have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
        (measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable).inter
          (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const)
      have hcov : {x | 2 * r < dist x y'} ⊆ ⋃ j : ℕ, A j := by
        intro x hx
        have hex : ∃ n : ℕ, dist x y' ≤ (2 : ℝ) ^ (n + 2) * r := by
          obtain ⟨N, hN⟩ := exists_nat_gt (dist x y' / r)
          refine ⟨N, ?_⟩
          have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (N + 2) := by
            have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
            have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N 2)
            exact h1.trans h2
          nlinarith [(div_lt_iff₀ hr_pos).mp hN]
        classical
        refine mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
        cases h0 : Nat.find hex with
        | zero => simpa [h0] using hx
        | succ j' =>
          have hnot := Nat.find_min hex (show j' < Nat.find hex by omega)
          push Not at hnot
          simpa [Nat.succ_eq_add_one] using hnot
      have hA_term : ∀ j : ℕ, ∫⁻ x in A j, ‖K x y - K x y'‖ₑ ≤
          ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) *
            ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) := by
        intro j
        set u_j : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1)
        set bd : ℝ :=
          (C₁ : ℝ) * ω u_j * ((2 : ℝ) ^ (j + 1) * r) ^ (-(d : ℝ))
        have hu_mem : u_j ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩
        have hbd_nn : 0 ≤ bd :=
          mul_nonneg (mul_nonneg C₁.coe_nonneg (hω.nonneg hu_mem)) (by positivity)
        have hsub_ball : A j ⊆ closedBall y' ((2 : ℝ) ^ (j + 2) * r) := fun x hx => hx.2
        have hpt : ∀ x ∈ A j, ‖K x y - K x y'‖ₑ ≤ ENNReal.ofReal bd := by
          intro x hx
          have h2r : 2 * r < dist x y' := by
            have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) :=
              le_self_pow₀ (by norm_num) (by omega)
            nlinarith [hx.1]
          have hcond : 2 * dist y y' < dist x y' := h2r
          have hK_bd := hsmooth₂ x y y' hcond
          have hlo : (2 : ℝ) ^ (j + 1) * r < dist x y' := hx.1
          have hlo_pos : 0 < (2 : ℝ) ^ (j + 1) * r := by positivity
          have hratio : dist y y' / dist x y' ≤ u_j := by
            have h1 : r / dist x y' ≤ r / ((2 : ℝ) ^ (j + 1) * r) :=
              div_le_div_of_nonneg_left hr_pos.le hlo_pos hlo.le
            refine h1.trans_eq ?_
            rw [mul_comm ((2 : ℝ) ^ (j + 1)) r, div_mul_cancel_left₀ hr_pos.ne']
            dsimp only [u_j]
            rw [← zpow_natCast (2 : ℝ) (j + 1), ← zpow_neg]
            congr 1; push_cast; ring
          have hratio_mem : dist y y' / dist x y' ∈ Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            exact hratio.trans hu_mem.2
          have hω_le : ω (dist y y' / dist x y') ≤ ω u_j :=
            hω.monotoneOn hratio_mem hu_mem hratio
          have hrpow_le : dist x y' ^ (-(d : ℝ)) ≤ ((2 : ℝ) ^ (j + 1) * r) ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hlo_pos hlo.le (by simp)
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal (hK_bd.trans ?_)
          dsimp only [bd]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hω_le hrpow_le (by positivity) (hω.nonneg hu_mem)) C₁.coe_nonneg
        have hvol : volume (closedBall y' ((2 : ℝ) ^ (j + 2) * r)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (3 * d) * ((2 : ℝ) ^ (j + 1) * r) ^ (d : ℝ)) := by
          rw [closedBall_pi _ (by positivity)]
          have hpi : (univ.pi fun i : ι => closedBall (y' i) ((2 : ℝ) ^ (j + 2) * r)) =
              univ.pi fun i : ι => Icc (y' i - (2 : ℝ) ^ (j + 2) * r)
                (y' i + (2 : ℝ) ^ (j + 2) * r) :=
            pi_congr rfl fun i _ => Real.closedBall_eq_Icc
          rw [hpi, volume_pi, Measure.pi_pi]
          have hsub : ∀ i : ι, volume (Icc (y' i - (2 : ℝ) ^ (j + 2) * r)
              (y' i + (2 : ℝ) ^ (j + 2) * r)) =
              ENNReal.ofReal (2 * ((2 : ℝ) ^ (j + 2) * r)) := fun i => by
            rw [Real.volume_Icc]; congr 1; ring
          simp_rw [hsub, Finset.prod_const, Finset.card_univ]
          rw [← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (2 : ℝ) * ((2 : ℝ) ^ (j + 2) * r) = 4 * ((2 : ℝ) ^ (j + 1) * r) by
              rw [pow_succ _ (j + 1)]; ring,
            mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (j + 1) * r) d]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (4 : ℝ) ^ d = (2 ^ 2 : ℝ) ^ d := by norm_num
            _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ (3 * d) := pow_le_pow_right₀ one_le_two (by omega)
        have hprod : ENNReal.ofReal bd * volume (closedBall y' ((2 : ℝ) ^ (j + 2) * r)) ≤
            ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) * ENNReal.ofReal (ω u_j) := by
          refine (mul_le_mul_right hvol _).trans_eq ?_
          rw [← ENNReal.ofReal_mul hbd_nn,
            ← ENNReal.ofReal_mul (mul_nonneg C₁.coe_nonneg (by positivity))]
          congr 1
          have hcanc : ((2 : ℝ) ^ (j + 1) * r) ^ (-(d : ℝ)) *
              ((2 : ℝ) ^ (j + 1) * r) ^ (d : ℝ) = 1 := by
            rw [← Real.rpow_add (by positivity)]; simp
          dsimp only [bd]
          calc (C₁ : ℝ) * ω u_j * ((2 : ℝ) ^ (j + 1) * r) ^ (-(d : ℝ)) *
                ((2 : ℝ) ^ (3 * d) * ((2 : ℝ) ^ (j + 1) * r) ^ (d : ℝ))
              = (C₁ : ℝ) * (2 : ℝ) ^ (3 * d) * ω u_j *
                  (((2 : ℝ) ^ (j + 1) * r) ^ (-(d : ℝ)) * ((2 : ℝ) ^ (j + 1) * r) ^ (d : ℝ)) := by
                ring
            _ = (C₁ : ℝ) * (2 : ℝ) ^ (3 * d) * ω u_j := by rw [hcanc, mul_one]
        calc ∫⁻ x in A j, ‖K x y - K x y'‖ₑ
            ≤ ∫⁻ _ in A j, ENNReal.ofReal bd := setLIntegral_mono_ae' (hA_meas j) (.of_forall hpt)
          _ = ENNReal.ofReal bd * volume (A j) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal bd * volume (closedBall y' ((2 : ℝ) ^ (j + 2) * r)) :=
              mul_le_mul_right (measure_mono hsub_ball) _
          _ ≤ ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) * ENNReal.ofReal (ω u_j) := hprod
      calc ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ
          ≤ ∫⁻ x in ⋃ j : ℕ, A j, ‖K x y - K x y'‖ₑ := lintegral_mono_set hcov
        _ ≤ ∑' j : ℕ, ∫⁻ x in A j, ‖K x y - K x y'‖ₑ := lintegral_iUnion_le A _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) *
              ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) := tsum_le_tsum hA_term
        _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) *
              ∑' j : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (3 * d)) *
              ENNReal.ofReal (2 * diniIntegral ω) :=
            mul_le_mul_right hω.tsum_ofReal_neg_zpow_le _
        _ = B := by
            rw [← ENNReal.ofReal_mul (mul_nonneg C₁.coe_nonneg (by positivity))]
            congr 1
            rw [pow_succ (2 : ℝ) (3 * d)]
            ring
  exact mul_volume_lt_enorm_le_of_hormander T hK hB hrep f t

end DiniWeakType

end ContinuousLinearMap

/-! ### 3. Dini Grand Maximal Oscillation and Weak-Type `(1, 1)` Bound -/

namespace MeasureTheory

section DiniGrandMaximal

variable {ι H G : Type*} [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma volume_ball_pi (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) ^ Fintype.card ι := by
  rw [ball_pi x hr, volume_pi, Measure.pi_pi]
  simp only [Real.ball_eq_Ioo, Real.volume_Ioo,
    show ∀ a : ℝ, a + r - (a - r) = 2 * r by intro a; ring, Finset.prod_const, Finset.card_univ]

private lemma fiveCube_subset_ball_four {ωg : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ shiftedDyadicCube ωg k m) :
    fiveCube ωg k m ⊆ ball x (4 * (2 : ℝ) ^ k) := by
  intro y hy
  rw [fiveCube_def, mem_closedBall] at hy
  have hxc : dist x (shiftedCenter ωg k m) ≤ (2 : ℝ) ^ k / 2 :=
    mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ωg k m hx)
  rw [mem_ball]
  have htri := dist_triangle_right y x (shiftedCenter ωg k m)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  linarith

private lemma volume_ball_four_eq (ωg : ι → Fin 3) (k : ℤ) (m : ι → ℤ) (x : ι → ℝ) :
    volume (ball x (4 * (2 : ℝ) ^ k)) =
      (8 : ℝ≥0∞) ^ Fintype.card ι * volume (shiftedDyadicCube ωg k m) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [volume_ball_pi x (by positivity), volume_shiftedDyadicCube ωg k m,
    show (2 : ℝ) * (4 * (2 : ℝ) ^ k) = 8 * (2 : ℝ) ^ k by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow, ENNReal.ofReal_pow hk.le]

private lemma tsum_dini_annulus_weights {ω : ℝ → ℝ} (hω : IsDiniModulus ω) :
    ∑' j : ℕ, ENNReal.ofReal (ω (if j = 0 then (2 : ℝ) ^ (-1 : ℤ) else (2 : ℝ) ^ (-(j : ℤ)))) ≤
      ENNReal.ofReal (4 * diniIntegral ω) := by
  let g : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (ω (if j = 0 then (2 : ℝ) ^ (-1 : ℤ) else (2 : ℝ) ^ (-(j : ℤ))))
  change ∑' j : ℕ, g j ≤ ENNReal.ofReal (4 * diniIntegral ω)
  have hg0 : g 0 ≤ ENNReal.ofReal (2 * diniIntegral ω) := by
    have h0eq : g 0 = ENNReal.ofReal (ω ((2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 1))) := by
      dsimp only [g]; simp
    rw [h0eq]
    refine le_trans ?_ hω.tsum_ofReal_neg_zpow_le
    exact le_tsum (f := fun j : ℕ => ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1)))) (0 : ℕ)
  have hgtail : ∀ N : ℕ, ∑ j ∈ Finset.range N, g (j + 1) ≤ ENNReal.ofReal (2 * diniIntegral ω) :=
    fun N => by
    have heq : (fun j : ℕ => g (j + 1)) =
        fun j : ℕ => ENNReal.ofReal (ω ((2 : ℝ) ^ (-(j : ℤ) - 1))) := by
      ext j
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h => False.elim (Nat.succ_ne_zero j h))]
      congr 3; push_cast; ring
    simp_rw [heq]
    exact (sum_le_tsum (Finset.range N)).trans hω.tsum_ofReal_neg_zpow_le
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  calc ∑ j ∈ Finset.range N, g j
      ≤ ∑ j ∈ Finset.range (N + 1), g j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
    _ = g 0 + ∑ j ∈ Finset.range N, g (j + 1) := by
        rw [Finset.sum_range_succ', add_comm]
    _ ≤ ENNReal.ofReal (2 * diniIntegral ω) + ENNReal.ofReal (2 * diniIntegral ω) :=
        add_le_add hg0 (hgtail N)
    _ = ENNReal.ofReal (4 * diniIntegral ω) := by
        have hnn : 0 ≤ 2 * diniIntegral ω := mul_nonneg zero_le_two hω.diniIntegral_nonneg
        rw [← ENNReal.ofReal_add hnn hnn]
        congr 1; ring

/-- **Dini kernel oscillation on dyadic annuli**: for compactly supported `h ∈ L²`, on any shifted
dyadic cube `R = Q^ωg(k, m)` containing `x`, the truncated operator `T'(h · 1_{(5R)^c})` varies by
at most `C₁ * 2^(4 * d + 2) * diniIntegral ω * M h x` between almost every pair `ξ, ξ' ∈ R`. -/
theorem ae_dini_oscillation_fiveCube_compl
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ : ℝ≥0} {ω : ℝ → ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hω : IsDiniModulus ω)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-(Fintype.card ι : ℝ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (ωg : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0)
    {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} (hx : x ∈ shiftedDyadicCube ωg k m) :
    let h_out := lpIndicator (fiveCube ωg k m)ᶜ (measurableSet_fiveCube ωg k m).compl h
    ∀ᵐ ξ ∂volume.restrict (shiftedDyadicCube ωg k m),
      ∀ᵐ ξ' ∂volume.restrict (shiftedDyadicCube ωg k m),
        ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤
          ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω) *
            TauCeti.maximalFunction volume h x := by
  intro h_out
  set R := shiftedDyadicCube ωg k m
  set F5 := fiveCube ωg k m
  set c := shiftedCenter ωg k m
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicCube ωg k m
  have hF5_meas : MeasurableSet F5 := measurableSet_fiveCube ωg k m
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set s : Set (ι → ℝ) := K₀ ∩ (ball c (5 * (2 : ℝ) ^ k / 2))ᶜ
  have hs_comp : IsCompact s := hK₀.inter_right isOpen_ball.isClosed_compl
  have hh_out_supp : ∀ᵐ y, y ∉ s → h_out y = 0 := by
    filter_upwards [coeFn_lpIndicator F5ᶜ hF5_meas.compl h, hh_supp] with y hy_ind hyK hnot
    rw [hy_ind]
    by_cases hyF : y ∈ F5ᶜ
    · have hyK' : y ∉ K₀ := fun hmem => hnot ⟨hmem, fun hball =>
        hyF (by change y ∈ fiveCube ωg k m; rw [fiveCube_def]; exact ball_subset_closedBall hball)⟩
      rw [indicator_of_mem hyF, hyK hyK']
    · exact indicator_of_notMem hyF _
  have hR_not_s : ∀ ξ ∈ R, ξ ∉ s := fun ξ hξ hmem => by
    have hξc : dist ξ c ≤ (2 : ℝ) ^ k / 2 :=
      mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ωg k m hξ)
    have hlt : dist ξ c < 5 * (2 : ℝ) ^ k / 2 := by linarith
    exact hmem.2 (mem_ball.mpr hlt)
  have hh_out_L1 : ∫⁻ y, ‖h_out y‖ₑ < ∞ := by
    have hle : ∫⁻ y, ‖h_out y‖ₑ ≤ ∫⁻ y in K₀, ‖h y‖ₑ := by
      rw [← lintegral_indicator hK₀.measurableSet]
      refine lintegral_mono_ae ?_
      filter_upwards [coeFn_lpIndicator F5ᶜ hF5_meas.compl h, hh_supp] with y hy hyK
      rw [hy]
      by_cases hyK0 : y ∈ K₀
      · rw [indicator_of_mem hyK0]
        by_cases hyF : y ∈ F5ᶜ <;> simp [hyF]
      · rw [indicator_of_notMem hyK0]
        by_cases hyF : y ∈ F5ᶜ <;> simp [hyF, hyK hyK0]
    exact hle.trans_lt (setLIntegral_enorm_lt_top_of_memLp h hK₀.measure_lt_top)
  have hint : ∀ ξ ∈ R, Integrable (fun y => K' ξ y (h_out y)) volume := by
    intro ξ hξ
    refine ⟨(ContinuousLinearMap.apply ℝ G).aestronglyMeasurable_comp₂
      (Lp.aestronglyMeasurable h_out)
      (hK'_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    set B : ℝ := (C₀ : ℝ) * (2 * (2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))
    have hB_nn : 0 ≤ B := by positivity
    have hae : ∀ᵐ y, ‖K' ξ y (h_out y)‖ₑ ≤ ENNReal.ofReal B * ‖h_out y‖ₑ := by
      filter_upwards [ae_eq_zero_of_notMem_lpIndicator F5ᶜ hF5_meas.compl h] with y hy
      by_cases hyF : y ∈ F5ᶜ
      · have hdist : 2 * (2 : ℝ) ^ k < dist ξ y :=
          two_mul_zpow_lt_dist_of_notMem_fiveCube hξ hyF
        have hne : ξ ≠ y := fun heq => by subst heq; linarith [dist_self ξ]
        have hKbd : ‖K' ξ y‖ ≤ B := (hsize ξ y hne).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hdist.le
              (neg_nonpos.mpr (Nat.cast_nonneg _)))
            C₀.coe_nonneg)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB_nn]
        exact ENNReal.ofReal_le_ofReal
          ((ContinuousLinearMap.le_opNorm (K' ξ y) (h_out y)).trans
            (mul_le_mul_of_nonneg_right hKbd (norm_nonneg _)))
      · rw [hy hyF, map_zero, eNorm_zero]; exact zero_le
    exact (lintegral_mono_ae hae).trans_lt <| by
      rw [lintegral_const_mul'' _ (Lp.aestronglyMeasurable h_out).eNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_out_L1
  have hrep_R : ∀ᵐ ξ ∂volume.restrict R, ξ ∈ R ∧ T' h_out ξ = ∫ y, K' ξ y (h_out y) := by
    filter_upwards [ae_restrict_mem hR_meas, ae_restrict_of_ae (hrep h_out s hs_comp hh_out_supp)]
      with ξ hξ hTξ
    exact ⟨hξ, hTξ (hR_not_s ξ hξ)⟩
  filter_upwards [hrep_R] with ξ ⟨hξR, hTξ⟩
  filter_upwards [hrep_R] with ξ' ⟨hξ'R, hTξ'⟩
  have hsub : T' h_out ξ - T' h_out ξ' = ∫ y, (K' ξ y - K' ξ' y) (h_out y) := by
    rw [hTξ, hTξ', ← integral_sub (hint ξ hξR) (hint ξ' hξ'R)]
    exact integral_congr_ae (.of_forall fun y => by simp)
  let A : ℕ → Set (ι → ℝ) := fun j =>
    {y | (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k < dist x y ∧
      dist x y ≤ (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ k}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
  have hcov : F5ᶜ ⊆ ⋃ j : ℕ, A j := by
    intro y hy
    have hgt : 2 * (2 : ℝ) ^ k < dist x y := two_mul_zpow_lt_dist_of_notMem_fiveCube hx hy
    have hex : ∃ n : ℕ, dist x y ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ k := by
      obtain ⟨N, hN⟩ := exists_nat_gt (dist x y / (2 : ℝ) ^ k)
      refine ⟨N, ?_⟩
      have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (N + 2) := by
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N 2)
        exact h1.trans h2
      nlinarith [(div_lt_iff₀ hk_pos).mp hN]
    classical
    refine mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases h0 : Nat.find hex with
    | zero => simpa [h0] using hgt
    | succ j' =>
      have hnot := Nat.find_min hex (show j' < Nat.find hex by omega)
      push Not at hnot
      simpa [Nat.succ_eq_add_one] using hnot
  let u_of : ℕ → ℝ := fun j =>
    if j = 0 then (2 : ℝ) ^ (-1 : ℤ) else (2 : ℝ) ^ (-(j : ℤ))
  have hu_mem : ∀ j, u_of j ∈ Icc (0 : ℝ) 1 := fun j => by
    dsimp only [u_of]
    split_ifs <;> exact ⟨by positivity, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩
  have hAnn_pt : ∀ (j : ℕ) (y : ι → ℝ), y ∈ F5ᶜ → y ∈ A j →
      ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
          ω (u_of j) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))) * ‖h_out y‖ₑ := by
    intro j y hyF hyA
    have hξξ' : dist ξ ξ' < (2 : ℝ) ^ k := dist_lt_of_mem_shiftedDyadicCube hξR hξ'R
    have hxξ' : dist x ξ' < (2 : ℝ) ^ k := dist_lt_of_mem_shiftedDyadicCube hx hξ'R
    have hξ'y : 2 * (2 : ℝ) ^ k < dist ξ' y := two_mul_zpow_lt_dist_of_notMem_fiveCube hξ'R hyF
    have hcond : 2 * dist ξ ξ' < dist ξ' y := by linarith
    have hlo : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k < dist x y := hyA.1
    have hlo_pos : 0 < (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k := by positivity
    have hhalf_gt : (2 : ℝ) ^ j * (2 : ℝ) ^ k < dist x y / 2 := by
      have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
      nlinarith
    have hhalf : dist x y / 2 ≤ dist ξ' y := by linarith [dist_triangle x ξ' y]
    have hratio : dist ξ ξ' / dist ξ' y ≤ u_of j := by
      dsimp only [u_of]
      split_ifs with hj0
      · have h1 : dist ξ ξ' / dist ξ' y ≤ (2 : ℝ) ^ k / (2 * (2 : ℝ) ^ k) :=
          div_le_div₀ (by positivity) hξξ'.le (by positivity) hξ'y.le
        refine h1.trans_eq ?_
        rw [div_mul_cancel_right₀ hk_pos.ne']
        norm_num
      · have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j * (2 : ℝ) ^ k := by positivity
        have hξ'y_gt : (2 : ℝ) ^ j * (2 : ℝ) ^ k < dist ξ' y := by
          have hpow1 : (2 : ℝ) ^ j + 1 ≤ (2 : ℝ) ^ (j + 1) := by
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            rw [pow_succ' 2 j]; linarith
          nlinarith
        have h1 : dist ξ ξ' / dist ξ' y ≤ (2 : ℝ) ^ k / ((2 : ℝ) ^ j * (2 : ℝ) ^ k) :=
          div_le_div₀ (by positivity) hξξ'.le h2j_pos hξ'y_gt.le
        refine h1.trans_eq ?_
        rw [div_mul_cancel_right₀ hk_pos.ne', zpow_neg, zpow_natCast]
    have hratio_mem : dist ξ ξ' / dist ξ' y ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, hratio.trans (hu_mem j).2⟩
    have hω_le : ω (dist ξ ξ' / dist ξ' y) ≤ ω (u_of j) :=
      hω.monotoneOn hratio_mem (hu_mem j) hratio
    have hrpow : dist ξ' y ^ (-(Fintype.card ι : ℝ)) ≤
        (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
          ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) := by
      have h1 : dist ξ' y ^ (-(Fintype.card ι : ℝ)) ≤
          ((2 : ℝ) ^ j * (2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hhalf_gt.le.trans hhalf) (by simp)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) hk_pos.le,
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
      congr 1; simp [mul_comm]
    have hK_bd : ‖K' ξ y - K' ξ' y‖ ≤
        (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
          ω (u_of j) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) := by
      refine (hsmooth₁ ξ ξ' y hcond).trans ?_
      calc (C₁ : ℝ) * (ω (dist ξ ξ' / dist ξ' y) * dist ξ' y ^ (-(Fintype.card ι : ℝ)))
          ≤ (C₁ : ℝ) * (ω (u_of j) * ((2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
              ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hω_le hrpow (by positivity) (hω.nonneg (hu_mem j))) C₁.coe_nonneg
        _ = _ := by ring
    have hbd_nn : 0 ≤ (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
        ω (u_of j) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg C₁.coe_nonneg (by positivity))
        (hω.nonneg (hu_mem j))) (by positivity)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hbd_nn]
    exact ENNReal.ofReal_le_ofReal
      ((ContinuousLinearMap.le_opNorm (K' ξ y - K' ξ' y) (h_out y)).trans
        (mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)))
  have hAnn_sum : ∀ j : ℕ,
      ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          ENNReal.ofReal (ω (u_of j)) * TauCeti.maximalFunction volume h x := by
    intro j
    set coef : ℝ := (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
      ω (u_of j) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))
    have hcoef_nn : 0 ≤ coef := mul_nonneg (mul_nonneg (mul_nonneg C₁.coe_nonneg
      (by positivity)) (hω.nonneg (hu_mem j))) (by positivity)
    have hae_j : ∀ᵐ y ∂volume.restrict (A j),
        ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤ ENNReal.ofReal coef * ‖h y‖ₑ := by
      filter_upwards [ae_restrict_mem (hA_meas j),
        ae_restrict_of_ae (coeFn_lpIndicator F5ᶜ hF5_meas.compl h)] with y hyA hy_ind
      by_cases hyF : y ∈ F5ᶜ
      · refine (hAnn_pt j y hyF hyA).trans ?_
        rw [hy_ind, indicator_of_mem hyF]
      · rw [hy_ind, indicator_of_notMem hyF, map_zero, eNorm_zero]; exact zero_le
    have hsub_ball : A j ⊆ ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k) := by
      intro y hy
      rw [mem_ball, dist_comm]
      have h1 : (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ k < (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two (by omega)) hk_pos
      exact hy.2.trans_lt h1
    have hvol : volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((2 : ℝ) ^ (4 * Fintype.card ι) *
          (2 : ℝ) ^ ((j : ℤ) * (Fintype.card ι : ℝ)) *
          ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ)) := by
      rw [volume_ball_pi x (by positivity), ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [mul_pow, mul_pow, ← pow_mul, ← mul_assoc,
        ← Real.rpow_natCast ((2 : ℝ) ^ k),
        ← Real.rpow_natCast (2 : ℝ) ((j + 3) * Fintype.card ι),
        ← Real.rpow_natCast (2 : ℝ) (Fintype.card ι),
        ← Real.rpow_natCast (2 : ℝ) (4 * Fintype.card ι),
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    have hprod : ENNReal.ofReal coef * volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          ENNReal.ofReal (ω (u_of j)) := by
      rw [hvol, ← ENNReal.ofReal_mul hcoef_nn,
        ← ENNReal.ofReal_mul (mul_nonneg C₁.coe_nonneg (by positivity))]
      congr 1
      have h1 : (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
          (2 : ℝ) ^ ((j : ℤ) * (Fintype.card ι : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      have h2 : ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
          ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ) = 1 := by
        rw [← Real.rpow_add hk_pos]; simp
      dsimp only [coef]
      calc (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) * ω (u_of j) *
            ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
            ((2 : ℝ) ^ (4 * Fintype.card ι) * (2 : ℝ) ^ ((j : ℤ) * (Fintype.card ι : ℝ)) *
              ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ))
          = (C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) * ω (u_of j) *
            ((2 : ℝ) ^ (-(j : ℤ) * (Fintype.card ι : ℝ)) *
              (2 : ℝ) ^ ((j : ℤ) * (Fintype.card ι : ℝ))) *
            (((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
              ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ)) := by ring
        _ = (C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) * ω (u_of j) := by
            rw [h1, h2, mul_one, mul_one]
    calc ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ
        ≤ ∫⁻ y in A j, ENNReal.ofReal coef * ‖h y‖ₑ := lintegral_mono_ae hae_j
      _ = ENNReal.ofReal coef * ∫⁻ y in A j, ‖h y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal coef * ∫⁻ y in ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k), ‖h y‖ₑ :=
          mul_le_mul_right (lintegral_mono_set hsub_ball) _
      _ ≤ ENNReal.ofReal coef *
            (volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) *
              TauCeti.maximalFunction volume h x) :=
          mul_le_mul_right
            (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
              (by positivity) measure_ball_lt_top.ne) _
      _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
            ENNReal.ofReal (ω (u_of j)) * TauCeti.maximalFunction volume h x := by
          rw [← mul_assoc, hprod]
  calc ‖T' h_out ξ - T' h_out ξ'‖ₑ
      = ‖∫ y, (K' ξ y - K' ξ' y) (h_out y)‖ₑ := by rw [hsub]
    _ ≤ ∫⁻ y, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y in F5ᶜ, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := by
        rw [← lintegral_indicator hF5_meas.compl]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_eq_zero_of_notMem_lpIndicator F5ᶜ hF5_meas.compl h] with y hy
        by_cases hyF : y ∈ F5ᶜ
        · rw [indicator_of_mem hyF]
        · rw [indicator_of_notMem hyF, hy hyF, map_zero, eNorm_zero]
    _ ≤ ∫⁻ y in ⋃ j : ℕ, A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := lintegral_mono_set hcov
    _ ≤ ∑' j : ℕ, ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := lintegral_iUnion_le A _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          ENNReal.ofReal (ω (u_of j)) * TauCeti.maximalFunction volume h x :=
        tsum_le_tsum hAnn_sum
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          (∑' j : ℕ, ENNReal.ofReal (ω (u_of j))) *
          TauCeti.maximalFunction volume h x := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          ENNReal.ofReal (4 * diniIntegral ω) * TauCeti.maximalFunction volume h x := by
        gcongr
        exact tsum_dini_annulus_weights hω
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω) *
          TauCeti.maximalFunction volume h x := by
        rw [← ENNReal.ofReal_mul (mul_nonneg C₁.coe_nonneg (by positivity))]
        congr 2
        rw [pow_add (2 : ℝ) (4 * Fintype.card ι) 2]
        norm_num; ring

private lemma dini_grandMaximalOp_le_maximalFunction_add
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {ω : ℝ → ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hω : IsDiniModulus ω)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-(Fintype.card ι : ℝ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ωg : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0) (x : ι → ℝ) :
    grandMaximalOp T' ωg h x ≤
      (ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω) +
        3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι) *
          TauCeti.maximalFunction volume h x +
        9 * (shiftedDyadicMaximal ωg volume (fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)) x) ^ (2 : ℝ) := by
  set C_osc : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω)
  set C_wk : ℝ≥0∞ := 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι
  set M₁ : ℝ≥0∞ := TauCeti.maximalFunction volume h x
  set M₂ : ℝ≥0∞ := shiftedDyadicMaximal ωg volume (fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)) x
  have hCwk_pos : C_wk ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by simp)) (pow_ne_zero _ (by norm_num))
  rcases eq_or_ne M₁ ∞ with hM₁ | hM₁
  · rw [hM₁, ENNReal.mul_top (by simp [hCwk_pos]), top_add]; exact le_top
  rcases eq_or_ne M₂ ∞ with hM₂ | hM₂
  · rw [hM₂, ENNReal.top_rpow_of_pos two_pos, ENNReal.mul_top (by norm_num), add_top]; exact le_top
  rw [grandMaximalOp_def]
  refine iSup_le fun k => ?_
  set m := shiftedDyadicIndex ωg k x
  set R := shiftedDyadicCube ωg k m
  set F5 := fiveCube ωg k m
  have hxR : x ∈ R := mem_shiftedDyadicCube_index ωg k x
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicCube ωg k m
  have hR_pos : 0 < volume R := volume_shiftedDyadicCube_pos ωg k m
  have hR_fin : volume R ≠ ∞ := volume_shiftedDyadicCube_ne_top ωg k m
  set h_in := lpIndicator F5 (measurableSet_fiveCube ωg k m) h
  set h_out := lpIndicator F5ᶜ (measurableSet_fiveCube ωg k m).compl h
  set t₁ : ℝ≥0∞ := C_wk * M₁
  set t₂ : ℝ≥0∞ := 9 * M₂ ^ (2 : ℝ)
  have ht₁_fin : t₁ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp))
      (ENNReal.pow_ne_top (by norm_num))) hM₁
  have hsplit : ∀ᵐ ξ' ∂volume.restrict R, T' h_out ξ' = T' h ξ' - T' h_in ξ' := by
    have hsum : T' h_in + T' h_out = T' h := by
      rw [← map_add, lpIndicator_add_compl F5 (measurableSet_fiveCube ωg k m) h]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (T' h_in) (T' h_out))] with ξ' hξ'
    have heq : (T' h_in + T' h_out) ξ' = T' h ξ' := by rw [hsum]
    rw [← heq, hξ', Pi.add_apply, add_sub_cancel_left]
  have hball_le : ∫⁻ y in F5, ‖h y‖ₑ ≤
      (8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁ := by
    have hk4 : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
    calc ∫⁻ y in F5, ‖h y‖ₑ
        ≤ ∫⁻ y in ball x (4 * (2 : ℝ) ^ k), ‖h y‖ₑ :=
          lintegral_mono_set (fiveCube_subset_ball_four hxR)
      _ ≤ volume (ball x (4 * (2 : ℝ) ^ k)) * M₁ :=
          TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hk4 measure_ball_lt_top.ne
      _ = (8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁ := by rw [volume_ball_four_eq]
  set B₁ : Set (ι → ℝ) := R ∩ {ξ' | t₁ < ‖T' h_in ξ'‖ₑ}
  have hB₁ : volume B₁ ≤ volume R / 3 := by
    have hin_L1 : ∫⁻ y, ‖h_in y‖ₑ ≤ (8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁ := by
      rw [lintegral_enorm_lpIndicator]; exact hball_le
    rcases eq_or_ne M₁ 0 with hM₁0 | hM₁0
    · rw [hM₁0, mul_zero, nonpos_iff_eq_zero] at hin_L1
      have h0 : h_in = 0 := lp_eq_zero_of_lintegral_enorm_eq_zero hin_L1
      have hT0 : ∀ᵐ ξ', ‖T' h_in ξ'‖ₑ = 0 := by
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero G 2 (volume : Measure (ι → ℝ))] with ξ' hξ'
        rw [hξ', Pi.zero_apply, eNorm_zero]
      have hnull : volume B₁ = 0 := by
        refine measure_mono_null (t := {ξ' | ‖T' h_in ξ'‖ₑ ≠ 0}) ?_ ?_
        · intro ξ' hξ' hzero
          have hlt : t₁ < ‖T' h_in ξ'‖ₑ := hξ'.2
          rw [hzero] at hlt
          exact not_lt_zero hlt
        · rw [ae_iff] at hT0; exact hT0
      rw [hnull]; exact zero_le
    · have ht₁_pos : t₁ ≠ 0 := mul_ne_zero hCwk_pos hM₁0
      have hle : t₁ * volume B₁ ≤ t₁ * (volume R / 3) := by
        calc t₁ * volume B₁ ≤ t₁ * volume {ξ' | t₁ < ‖T' h_in ξ'‖ₑ} :=
              mul_le_mul_right (measure_mono inter_subset_right) t₁
          _ ≤ (A_T : ℝ≥0∞) * ∫⁻ y, ‖h_in y‖ₑ := hweak h_in t₁
          _ ≤ ((A_T : ℝ≥0∞) + 1) * ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁) :=
              mul_le_mul' le_self_add hin_L1
          _ = t₁ * (volume R / 3) := by
              dsimp only [t₁, C_wk]
              rw [ENNReal.div_eq_inv_mul]
              have h3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
              calc ((A_T : ℝ≥0∞) + 1) * ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁)
                  = (3 * (3 : ℝ≥0∞)⁻¹) * ((A_T : ℝ≥0∞) + 1) *
                      ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁) := by rw [h3, one_mul]
                _ = 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι * M₁ *
                      ((3 : ℝ≥0∞)⁻¹ * volume R) := by ring
      exact (ENNReal.mul_le_mul_iff_right ht₁_pos ht₁_fin).mp hle
  set B₂ : Set (ι → ℝ) := R ∩ {ξ' | t₂ < ‖T' h ξ'‖ₑ}
  have hB₂ : volume B₂ ≤ volume R / 3 := by
    have havg : ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) ≤ volume R * M₂ := by
      rw [← measure_mul_setLAverage _ hR_fin]
      exact mul_le_mul_right (setLAverage_le_shiftedDyadicMaximal ωg volume _ hxR) _
    rcases eq_or_ne M₂ 0 with hM₂0 | hM₂0
    · rw [hM₂0, mul_zero, nonpos_iff_eq_zero] at havg
      have hae0 : ∀ᵐ y ∂volume.restrict R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) = 0 :=
        (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _).restrict).mp
          havg
      have hnull : volume B₂ = 0 := by
        rw [show volume B₂ = (volume.restrict R) {ξ' | t₂ < ‖T' h ξ'‖ₑ} by
          rw [Measure.restrict_apply' hR_meas, inter_comm]]
        refine measure_mono_null (t := {ξ' | ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2) ≠ 0}) ?_ ?_
        · intro ξ' hξ' hzero
          have h0 : ‖T' h ξ'‖ₑ = 0 :=
            ((ENNReal.rpow_eq_zero_iff.mp hzero).resolve_right (by norm_num)).1
          have hlt : t₂ < ‖T' h ξ'‖ₑ := hξ'
          rw [h0] at hlt
          exact not_lt_zero hlt
        · rw [ae_iff] at hae0; exact hae0
      rw [hnull]; exact zero_le
    · have h3M_pos : 3 * M₂ ≠ 0 := mul_ne_zero (by norm_num) hM₂0
      have h3M_fin : 3 * M₂ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hM₂
      have hsub : B₂ ⊆ {ξ' ∈ R | 3 * M₂ ≤ ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2)} := by
        intro ξ' ⟨hξ'R, hlt⟩
        refine ⟨hξ'R, ?_⟩
        have hsq : (3 * M₂) ^ (2 : ℝ) = t₂ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; norm_num [t₂]
        have hlt2 : (3 * M₂) ^ (2 : ℝ) < ‖T' h ξ'‖ₑ := by rwa [hsq]
        have hr := ENNReal.rpow_le_rpow hlt2.le (show (0 : ℝ) ≤ 1 / 2 by positivity)
        rw [← ENNReal.rpow_mul] at hr
        simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hr
      have hmarkov : (3 * M₂) * volume B₂ ≤ ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) := by
        calc (3 * M₂) * volume B₂
            ≤ (3 * M₂) * (volume.restrict R) {ξ' | 3 * M₂ ≤ ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2)} := by
              rw [Measure.restrict_apply' hR_meas, inter_comm]
              exact mul_le_mul_right (measure_mono hsub) _
          _ ≤ ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) :=
              mul_meas_ge_le_lintegral₀
                ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _).restrict (3 * M₂)
      have hle : (3 * M₂) * volume B₂ ≤ (3 * M₂) * (volume R / 3) := by
        refine hmarkov.trans (havg.trans_eq ?_)
        rw [ENNReal.div_eq_inv_mul]
        have h3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        calc volume R * M₂ = (3 * (3 : ℝ≥0∞)⁻¹) * volume R * M₂ := by rw [h3, one_mul]
          _ = 3 * M₂ * ((3 : ℝ≥0∞)⁻¹ * volume R) := by ring
      exact (ENNReal.mul_le_mul_iff_right h3M_pos h3M_fin).mp hle
  have hosc := ae_dini_oscillation_fiveCube_compl T' hK'_meas hω hsize hsmooth₁ hrep ωg
    hK₀ hh_supp hxR
  refine (essSup_le_of_ae_le (C_osc * M₁ + t₁ + t₂) ?_).trans_eq (by ring)
  filter_upwards [hosc] with ξ hξ_osc
  have hgood_ae : ∀ᵐ ξ' ∂volume.restrict R,
      ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧ T' h_out ξ' = T' h ξ' - T' h_in ξ' :=
    hξ_osc.and hsplit
  set Good : Set (ι → ℝ) :=
    R ∩ {ξ' | ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧ T' h_out ξ' = T' h ξ' - T' h_in ξ'}
  have hGood_eq : volume Good = volume R := by
    have h1 : (volume.restrict R) {ξ' | ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧
        T' h_out ξ' = T' h ξ' - T' h_in ξ'} = (volume.restrict R) univ :=
      measure_congr (ae_eq_univ.mpr hgood_ae)
    rwa [Measure.restrict_apply' hR_meas, inter_comm, Measure.restrict_apply_univ] at h1
  have hne : (Good \ (B₁ ∪ B₂)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hle : volume R ≤ volume R / 3 + volume R / 3 := by
      calc volume R = volume Good := hGood_eq.symm
        _ ≤ volume (B₁ ∪ B₂) := measure_mono hemp
        _ ≤ volume B₁ + volume B₂ := measure_union_le B₁ B₂
        _ ≤ volume R / 3 + volume R / 3 := add_le_add hB₁ hB₂
    have h3 : volume R / 3 + volume R / 3 = (2 / 3 : ℝ≥0∞) * volume R := by
      rw [ENNReal.div_eq_inv_mul, ← add_mul, ENNReal.div_eq_inv_mul]
      have h2 : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ * 2 := by ring
      rw [h2]
    rw [h3] at hle
    have hlt : (2 / 3 : ℝ≥0∞) * volume R < 1 * volume R :=
      ENNReal.mul_lt_mul_left hR_pos.ne' hR_fin
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
    rw [one_mul] at hlt
    exact not_lt_of_ge hle hlt
  obtain ⟨ξ', ⟨hξ'R, hosc_pt, hsp_pt⟩, hnotB⟩ := hne
  have hnotB₁ : ‖T' h_in ξ'‖ₑ ≤ t₁ := not_lt.mp fun hlt => hnotB (Or.inl ⟨hξ'R, hlt⟩)
  have hnotB₂ : ‖T' h ξ'‖ₑ ≤ t₂ := not_lt.mp fun hlt => hnotB (Or.inr ⟨hξ'R, hlt⟩)
  calc ‖T' h_out ξ‖ₑ
      = ‖(T' h_out ξ - T' h_out ξ') + T' h_out ξ'‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖T' h_out ξ - T' h_out ξ'‖ₑ + ‖T' h_out ξ'‖ₑ := eNorm_add_le _ _
    _ ≤ C_osc * M₁ + ‖T' h ξ' - T' h_in ξ'‖ₑ :=
        (add_le_add_left hosc_pt _).trans_eq (by rw [hsp_pt])
    _ ≤ C_osc * M₁ + (‖T' h ξ'‖ₑ + ‖T' h_in ξ'‖ₑ) := add_le_add_right eNorm_sub_le _
    _ ≤ C_osc * M₁ + (t₂ + t₁) := add_le_add_right (add_le_add hnotB₂ hnotB₁) _
    _ = C_osc * M₁ + t₁ + t₂ := by ring

private lemma mul_volume_lt_sq_shiftedDyadicMaximal_le
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {A_T : ℝ≥0}
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ωg : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht_top : t ≠ ∞) :
    t * volume {x | t / 2 < 9 * shiftedDyadicMaximal ωg volume
        (fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)) x ^ (2 : ℝ)} ≤
      72 * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
  set u : (ι → ℝ) → ℝ≥0∞ := fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)
  set t₀ : ℝ := t.toReal
  have ht_eq : t = ENNReal.ofReal t₀ := (ENNReal.ofReal_toReal ht_top).symm
  set s : ℝ := Real.sqrt (t₀ / 18)
  have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos ht0 ht_top
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : 9 * s ^ 2 = t₀ / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have heqS₂ : {x | t / 2 < 9 * shiftedDyadicMaximal ωg volume u x ^ (2 : ℝ)} =
      {x | ENNReal.ofReal s < shiftedDyadicMaximal ωg volume u x} := by
    ext x
    simp only [mem_ofPred_eq]
    have h9s : 9 * ENNReal.ofReal s ^ (2 : ℝ) = t / 2 := by
      rw [ENNReal.ofReal_rpow_of_nonneg hs_pos.le zero_le_two, Real.rpow_two,
        ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num), hs_sq, ht_eq,
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [← h9s, ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)]
    exact ENNReal.rpow_lt_rpow_iff two_pos
  let E : ℕ → Set (ι → ℝ) :=
    fun N => {x | ENNReal.ofReal s < shiftedDyadicMaximalTrunc ωg volume (N : ℤ) u x}
  have hE_mono : Monotone E := fun _ _ hmn _ hx =>
    lt_of_lt_of_le hx (shiftedDyadicMaximalTrunc_mono_level ωg volume u (by omega) _)
  have hS₂_union : {x | t / 2 < 9 * shiftedDyadicMaximal ωg volume u x ^ (2 : ℝ)} =
      ⋃ N : ℕ, E N := by
    rw [heqS₂]
    ext x
    simp only [E, mem_iUnion, mem_ofPred_eq, ← iSup_nat_shiftedDyadicMaximalTrunc ωg volume u x,
      lt_iSup_iff]
  rw [hS₂_union, hE_mono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun N => ?_
  have hEN_lt_top : volume (E N) < ∞ := by
    have hu4 : ∫⁻ x, u x ^ (4 : ℝ) < ∞ := by
      have h4 : ∀ x, u x ^ (4 : ℝ) = ‖T' h x‖ₑ ^ (2 : ℝ) := fun x => by
        dsimp only [u]; rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [h4]
      have hlt := Lp.eLpNorm_lt_top (T' h)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (T' h)), ENNReal.toReal_ofNat] at hlt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    have hM4 : ∫⁻ x, shiftedDyadicMaximal ωg volume u x ^ (4 : ℝ) < ∞ :=
      (lintegral_rpow_shiftedDyadicMaximal_le ωg volume
        ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _) (by norm_num : (1 : ℝ) < 4)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu4)
    have hs4_pos : ENNReal.ofReal s ^ (4 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hs_pos) ENNReal.ofReal_ne_top).ne'
    have hEN_sub : E N ⊆ {x | ENNReal.ofReal s ^ (4 : ℝ) ≤
        shiftedDyadicMaximal ωg volume u x ^ (4 : ℝ)} := fun x hx =>
      ENNReal.rpow_le_rpow
        (hx.le.trans (shiftedDyadicMaximalTrunc_le_shiftedDyadicMaximal ωg volume N u x))
        (by norm_num)
    have hmk := mul_meas_ge_le_lintegral₀ (μ := volume)
      ((measurable_shiftedDyadicMaximal ωg volume u).pow_const (4 : ℝ)).aemeasurable
      (ENNReal.ofReal s ^ (4 : ℝ))
    have hfin_mul : ENNReal.ofReal s ^ (4 : ℝ) * volume (E N) < ∞ :=
      (mul_le_mul_right (measure_mono hEN_sub) _).trans_lt (hmk.trans_lt hM4)
    exact lt_top_iff_ne_top.mpr fun htop =>
      hfin_mul.ne (by rw [htop, ENNReal.mul_top hs4_pos])
  have hwkN := mul_measure_lt_shiftedDyadicMaximalTrunc_le ωg volume N u (ENNReal.ofReal s)
  have hlayer : ∫⁻ x in E N, u x = ENNReal.ofReal (1 / 2) *
      ∫⁻ r in Ioi (0 : ℝ), (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
        ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) :=
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (volume.restrict (E N))
      (Lp.aestronglyMeasurable (T' h)).eNorm.restrict (by norm_num)
  set R : ℝ := s ^ 2 / 4
  have hR_pos : 0 < R := by positivity
  have hIoi_sub : Ioi (0 : ℝ) ⊆ Ioo 0 R ∪ Ici R := fun r hr => by
    rcases lt_or_ge r R with hlt | hge
    · exact Or.inl ⟨hr, hlt⟩
    · exact Or.inr hge
  have hpart1 : ∫⁻ r in Ioo (0 : ℝ) R,
      (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
        ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) ≤ volume (E N) * ENNReal.ofReal s := by
    calc ∫⁻ r in Ioo (0 : ℝ) R,
          (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
            ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))
        ≤ ∫⁻ r in Ioo (0 : ℝ) R, volume (E N) * ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) := by
          refine lintegral_mono fun r => mul_le_mul_left ?_ _
          exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
      _ = volume (E N) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) :=
          lintegral_const_mul'' _ (by fun_prop)
      _ = volume (E N) * ENNReal.ofReal s := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) hR_pos.le]
          congr 2
          rw [show (1 : ℝ) / 2 - 1 + 1 = 1 / 2 by norm_num,
            Real.div_rpow (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 4),
            show (s ^ 2) ^ ((1 : ℝ) / 2) = s by
              rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_num,
            show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
                ← Real.rpow_mul zero_le_two]; norm_num]
          ring
  have hpart2 : ∫⁻ r in Ici R,
      (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
        ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) ≤
      (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s) := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
    calc ∫⁻ r in Ioi R,
          (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
            ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))
        ≤ ∫⁻ r in Ioi R,
            (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (r ^ (-(3 : ℝ) / 2)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_)
          have hr_pos : 0 < r := hR_pos.trans hr
          have hwk_r : (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} ≤
              (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) / ENNReal.ofReal r := by
            refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
            rw [mul_comm]
            exact (mul_le_mul_right (Measure.restrict_le_self _) _).trans
              (hweak h (ENNReal.ofReal r))
          refine (mul_le_mul_left hwk_r _).trans_eq ?_
          rw [ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal r)⁻¹, mul_assoc,
            ← ENNReal.ofReal_inv_of_pos hr_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
          congr 2
          rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
          congr 1; norm_num
      _ = (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) *
            ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-(3 : ℝ) / 2)) :=
          lintegral_const_mul'' _ (by fun_prop)
      _ = (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hR_pos]
          congr 2
          rw [show -(3 : ℝ) / 2 + 1 = -(1 / 2) by norm_num, Real.rpow_neg hR_pos.le,
            Real.div_rpow (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 4),
            show (s ^ 2) ^ ((1 : ℝ) / 2) = s by
              rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_num,
            show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
                ← Real.rpow_mul zero_le_two]; norm_num]
          field_simp [hs_pos.ne']; norm_num
  have hsplit_E : ENNReal.ofReal s * volume (E N) ≤
      ENNReal.ofReal (s / 2) * volume (E N) +
        ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
    calc ENNReal.ofReal s * volume (E N) ≤ ∫⁻ x in E N, u x := hwkN
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ r in Ioi (0 : ℝ),
            (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
              ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) := hlayer
      _ ≤ ENNReal.ofReal (1 / 2) *
            ((∫⁻ r in Ioo (0 : ℝ) R,
                (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
                  ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))) +
              (∫⁻ r in Ici R,
                (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
                  ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)))) :=
          mul_le_mul_right ((lintegral_mono_set hIoi_sub).trans (lintegral_union_le _ _ _)) _
      _ ≤ ENNReal.ofReal (1 / 2) *
            (volume (E N) * ENNReal.ofReal s +
              (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s)) :=
          mul_le_mul_right (add_le_add hpart1 hpart2) _
      _ = ENNReal.ofReal (s / 2) * volume (E N) +
            ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
          rw [mul_add]
          congr 1
          · rw [mul_comm (volume (E N)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
          · rw [show ENNReal.ofReal (1 / 2) *
                  ((A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s)) =
                (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 / s)) * (A_T : ℝ≥0∞) *
                  ∫⁻ x, ‖h x‖ₑ by ring,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 3; ring
  have hhalf : ENNReal.ofReal (s / 2) * volume (E N) ≤
      ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
    have hsum_s : ENNReal.ofReal s * volume (E N) =
        ENNReal.ofReal (s / 2) * volume (E N) + ENNReal.ofReal (s / 2) * volume (E N) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hsum_s] at hsplit_E
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEN_lt_top.ne)).mp hsplit_E
  calc t * volume (E N)
      = ENNReal.ofReal (36 * s) * (ENNReal.ofReal (s / 2) * volume (E N)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ht_eq]
        congr 2; linarith
    _ ≤ ENNReal.ofReal (36 * s) * (ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ) :=
        mul_le_mul_right hhalf _
    _ = 72 * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
        rw [show ENNReal.ofReal (36 * s) *
              (ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ) =
            (ENNReal.ofReal (36 * s) * ENNReal.ofReal (2 / s)) * (A_T : ℝ≥0∞) *
              ∫⁻ x, ‖h x‖ₑ by ring,
          ← ENNReal.ofReal_mul (by positivity)]
        have h72 : 36 * s * (2 / s) = 72 := by field_simp [hs_pos.ne']; ring
        rw [h72, ENNReal.ofReal_ofNat]

/-- **Weak-`(1, 1)` inequality for `grandMaximalOp`** under Dini kernel smoothness on compactly
supported `h ∈ L²(ι → ℝ)`. -/
theorem mul_volume_lt_dini_grandMaximalOp_le
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {ω : ℝ → ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hω : IsDiniModulus ω)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (ω (dist x x' / dist x' y) * dist x' y ^ (-(Fintype.card ι : ℝ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ωg : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0) (t : ℝ≥0∞) :
    t * volume {x | t < grandMaximalOp T' ωg h x} ≤
      (2 * (ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω) +
          3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι) *
          (4 : ℝ≥0∞) ^ Fintype.card ι + 72 * (A_T : ℝ≥0∞)) *
        ∫⁻ x, ‖h x‖ₑ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  set C_hl : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι + 2) * diniIntegral ω) +
      3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι
  have hChl_pos : C_hl ≠ 0 := by
    have h2 : 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by simp)) (pow_ne_zero _ (by norm_num))
    simp [C_hl, h2]
  have hChl_fin : C_hl ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp))
      (ENNReal.pow_ne_top (by norm_num))⟩
  set u : (ι → ℝ) → ℝ≥0∞ := fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)
  set S₁ : Set (ι → ℝ) := {x | t / 2 < C_hl * TauCeti.maximalFunction volume h x}
  set S₂ : Set (ι → ℝ) := {x | t / 2 < 9 * shiftedDyadicMaximal ωg volume u x ^ (2 : ℝ)}
  have hsub : {x | t < grandMaximalOp T' ωg h x} ⊆ S₁ ∪ S₂ := by
    intro x hx
    have hpt := dini_grandMaximalOp_le_maximalFunction_add T' hK'_meas hω hsize hsmooth₁ hrep
      hweak ωg hK₀ hh_supp x
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, S₁, S₂] at hnot
    have hsum : C_hl * TauCeti.maximalFunction volume h x +
        9 * shiftedDyadicMaximal ωg volume u x ^ (2 : ℝ) ≤ t := by
      calc C_hl * TauCeti.maximalFunction volume h x +
              9 * shiftedDyadicMaximal ωg volume u x ^ (2 : ℝ)
          ≤ t / 2 + t / 2 := add_le_add hnot.1 hnot.2
        _ = t := ENNReal.add_halves t
    exact not_lt_of_ge (hpt.trans hsum) hx
  have hS₁ : t * volume S₁ ≤ 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ := by
    have h2C_pos : 2 * C_hl ≠ 0 := mul_ne_zero (by norm_num) hChl_pos
    have h2C_fin : 2 * C_hl ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hChl_fin
    have heqS₁ : S₁ = {x | t / (2 * C_hl) < TauCeti.maximalFunction volume h x} := by
      ext x
      simp only [S₁, mem_ofPred_eq]
      rw [ENNReal.div_lt_iff (Or.inl h2C_pos) (Or.inl h2C_fin),
        ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show C_hl * TauCeti.maximalFunction volume h x * 2 =
          TauCeti.maximalFunction volume h x * (2 * C_hl) by ring]
    have hM := TauCeti.mul_measure_lt_maximalFunction_le volume h (t / (2 * C_hl))
    rw [Module.finrank_fintype_fun_eq_card, ← heqS₁] at hM
    calc t * volume S₁ = (2 * C_hl) * (t / (2 * C_hl) * volume S₁) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel h2C_pos h2C_fin]
      _ ≤ (2 * C_hl) * ((4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ) := mul_le_mul_right hM _
      _ = 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ := by ring
  have hS₂ := mul_volume_lt_sq_shiftedDyadicMaximal_le T' hweak ωg h ht0 ht_top
  calc t * volume {x | t < grandMaximalOp T' ωg h x}
      ≤ t * volume (S₁ ∪ S₂) := mul_le_mul_right (measure_mono hsub) t
    _ ≤ t * (volume S₁ + volume S₂) := mul_le_mul_right (measure_union_le S₁ S₂) t
    _ = t * volume S₁ + t * volume S₂ := mul_add t _ _
    _ ≤ 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * (∫⁻ x, ‖h x‖ₑ) +
          72 * (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) := add_le_add hS₁ hS₂
    _ = (2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι + 72 * (A_T : ℝ≥0∞)) * ∫⁻ x, ‖h x‖ₑ := by ring

end DiniGrandMaximal

end MeasureTheory
