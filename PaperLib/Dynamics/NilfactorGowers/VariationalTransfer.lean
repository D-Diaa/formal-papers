module

public import PaperLib.Dynamics.NilfactorGowers.PolyAverages

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Pointwise Variational Sequence Inequalities

This module provides deterministic pointwise inequalities for `rVariationSeminorm`,
`oscillationOperator`, `jumpCountingFunction`, and the short $2$-variation `shortTwoVar`
used in the proof of `MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`:

1. Monotonicity, triangle inequality, scaling, product rule, $\ell^r$ domination, and $1$-variation
   control by consecutive increments.
2. Triangle inequality and $2$-variation domination for `oscillationOperator`.
3. Subadditivity, monotonicity, and $2$-variation domination for `jumpCountingFunction`.
4. Definition and triangle inequality for `shortTwoVar`, plus dyadic-block $V^2$ interpolation
   `rVariationSeminorm_two_ge_two_le_of_dyadic_pair`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory.VariationalTransfer

section SequenceInequalities

/-- Monotonicity of `rVariationSeminorm` in the index set. -/
theorem rVariationSeminorm_mono_idx {Idx₁ Idx₂ : Set ℕ} (h : Idx₁ ⊆ Idx₂) (r : ℝ)
    (a : ℕ → ℂ) :
    rVariationSeminorm Idx₁ r a ≤ rVariationSeminorm Idx₂ r a := by
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  exact le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
    le_iSup_of_le hs <| le_iSup_of_le (fun j ↦ h (hmem j)) le_rfl

/-- Monotonicity of `rVariationSeminorm` in the exponent: larger `r` gives smaller variation. -/
theorem rVariationSeminorm_mono_exp (Idx : Set ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (a : ℕ → ℂ) :
    rVariationSeminorm Idx r₂ a ≤ rVariationSeminorm Idx r₁ a := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  set c : Fin K → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖
  have hle_lp : (∑ j : Fin K, c j ^ r₂) ^ (1 / r₂) ≤ (∑ j : Fin K, c j ^ r₁) ^ (1 / r₁) := by
    set S : ℝ≥0∞ := (∑ j : Fin K, c j ^ r₁) ^ (1 / r₁)
    rcases eq_or_ne S 0 with hS0 | hS0
    · have hc0 : ∀ j : Fin K, c j = 0 := fun j ↦ by
        have hsum0 : ∑ i : Fin K, c i ^ r₁ = 0 := by
          have := congrArg (· ^ r₁) hS0
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr₁.ne', ENNReal.rpow_one,
            ENNReal.zero_rpow_of_pos hr₁] at this
        have hj0 : c j ^ r₁ = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
        by_contra hne
        exact ((ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hr₁.le).ne') hj0
      have hsum2 : ∑ j : Fin K, c j ^ r₂ = 0 := by
        simp [hc0, ENNReal.zero_rpow_of_pos hr₂]
      rw [hsum2, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr₂)]
      exact bot_le
    · rcases eq_or_ne S ⊤ with hSt | hSt
      · simp [hSt]
      · have hle_each : ∀ j : Fin K, c j ≤ S := fun j ↦ by
          have h1 : c j ^ r₁ ≤ ∑ i : Fin K, c i ^ r₁ :=
            Finset.single_le_sum (f := fun i ↦ c i ^ r₁) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
          calc c j = (c j ^ r₁) ^ (1 / r₁) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₁.ne', ENNReal.rpow_one]
            _ ≤ S := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hr₁.le)
        have hpow : ∑ j : Fin K, c j ^ r₂ ≤ S ^ r₂ := by
          calc ∑ j : Fin K, c j ^ r₂
              = ∑ j : Fin K, c j ^ (r₂ - r₁) * c j ^ r₁ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← ENNReal.rpow_add_of_nonneg (r₂ - r₁) r₁ (sub_nonneg.mpr hr) hr₁.le,
                  sub_add_cancel]
            _ ≤ ∑ j : Fin K, S ^ (r₂ - r₁) * c j ^ r₁ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h := ENNReal.rpow_le_rpow (hle_each j) (sub_nonneg.mpr hr)
                gcongr
            _ = S ^ (r₂ - r₁) * ∑ j : Fin K, c j ^ r₁ := by rw [← Finset.mul_sum]
            _ = S ^ (r₂ - r₁) * S ^ r₁ := by
                congr 1
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hr₁.ne', ENNReal.rpow_one]
            _ = S ^ r₂ := by
                rw [← ENNReal.rpow_add_of_nonneg (r₂ - r₁) r₁ (sub_nonneg.mpr hr) hr₁.le,
                  sub_add_cancel]
        calc (∑ j : Fin K, c j ^ r₂) ^ (1 / r₂)
            ≤ (S ^ r₂) ^ (1 / r₂) := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hr₂.le)
          _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr₂.ne', ENNReal.rpow_one]
  exact hle_lp.trans <| le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
    le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl

/-- Triangle inequality for `rVariationSeminorm` when `1 ≤ r`. -/
theorem rVariationSeminorm_add_le (Idx : Set ℕ) {r : ℝ} (hr : 1 ≤ r) (a b : ℕ → ℂ) :
    rVariationSeminorm Idx r (a + b) ≤
      rVariationSeminorm Idx r a + rVariationSeminorm Idx r b := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  have hstep : ∀ j : Fin K,
      ENNReal.ofReal ‖(a + b) (s j.succ) - (a + b) (s j.castSucc)‖ ≤
        ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ +
          ENNReal.ofReal ‖b (s j.succ) - b (s j.castSucc)‖ := fun j ↦ by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (a + b) (s j.succ) - (a + b) (s j.castSucc) =
        (a (s j.succ) - a (s j.castSucc)) + (b (s j.succ) - b (s j.castSucc)) := by
      simp only [Pi.add_apply]; ring
    rw [heq]; exact norm_add_le _ _
  calc (∑ j : Fin K, ENNReal.ofReal ‖(a + b) (s j.succ) - (a + b) (s j.castSucc)‖ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin K, (ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ +
            ENNReal.ofReal ‖b (s j.succ) - b (s j.castSucc)‖) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦
          ENNReal.rpow_le_rpow (hstep j) hr0.le) (one_div_nonneg.mpr hr0.le)
    _ ≤ (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r) +
          (∑ j : Fin K, ENNReal.ofReal ‖b (s j.succ) - b (s j.castSucc)‖ ^ r) ^ (1 / r) :=
        ENNReal.Lp_add_le Finset.univ _ _ hr
    _ ≤ rVariationSeminorm Idx r a + rVariationSeminorm Idx r b :=
        add_le_add
          (le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
            le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl)
          (le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
            le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl)

/-- Scaling homogeneity of `rVariationSeminorm` for `r > 0`. -/
theorem rVariationSeminorm_smul (Idx : Set ℕ) {r : ℝ} (hr : 0 < r) (c : ℂ) (a : ℕ → ℂ) :
    rVariationSeminorm Idx r (fun n ↦ c * a n) =
      ENNReal.ofReal ‖c‖ * rVariationSeminorm Idx r a := by
  have h1r : 0 < 1 / r := one_div_pos.mpr hr
  have hterm : ∀ K (s : Fin (K + 1) → ℕ),
      (∑ j : Fin K, ENNReal.ofReal ‖c * a (s j.succ) - c * a (s j.castSucc)‖ ^ r) ^ (1 / r) =
        ENNReal.ofReal ‖c‖ *
          (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r) := by
    intro K s
    have hsum : ∑ j : Fin K, ENNReal.ofReal ‖c * a (s j.succ) - c * a (s j.castSucc)‖ ^ r =
        ENNReal.ofReal ‖c‖ ^ r *
          ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, norm_mul, ENNReal.ofReal_mul (norm_nonneg c),
        ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ h1r.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  simp only [rVariationSeminorm_def, hterm, ENNReal.mul_iSup]

/-- Product rule for `rVariationSeminorm` (`1 ≤ r`):
`V^r(c · a) ≤ sup |c| · V^r(a) + sup |a| · V^r(c)`. -/
theorem rVariationSeminorm_mul_le (Idx : Set ℕ) {r : ℝ} (hr : 1 ≤ r) (c a : ℕ → ℂ) :
    rVariationSeminorm Idx r (fun n ↦ c n * a n) ≤
      maximalSupSeminorm Idx c * rVariationSeminorm Idx r a +
        maximalSupSeminorm Idx a * rVariationSeminorm Idx r c := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1r : 0 ≤ 1 / r := one_div_nonneg.mpr hr0.le
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  have hstep : ∀ j : Fin K,
      ENNReal.ofReal ‖c (s j.succ) * a (s j.succ) - c (s j.castSucc) * a (s j.castSucc)‖ ≤
        maximalSupSeminorm Idx c * ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ +
          maximalSupSeminorm Idx a * ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ := fun j ↦ by
    have heq : c (s j.succ) * a (s j.succ) - c (s j.castSucc) * a (s j.castSucc) =
        c (s j.succ) * (a (s j.succ) - a (s j.castSucc)) +
          (c (s j.succ) - c (s j.castSucc)) * a (s j.castSucc) := by ring
    rw [heq]
    have htri : ‖c (s j.succ) * (a (s j.succ) - a (s j.castSucc)) +
        (c (s j.succ) - c (s j.castSucc)) * a (s j.castSucc)‖ ≤
        ‖c (s j.succ)‖ * ‖a (s j.succ) - a (s j.castSucc)‖ +
          ‖a (s j.castSucc)‖ * ‖c (s j.succ) - c (s j.castSucc)‖ := by
      calc _ ≤ ‖c (s j.succ) * (a (s j.succ) - a (s j.castSucc))‖ +
              ‖(c (s j.succ) - c (s j.castSucc)) * a (s j.castSucc)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, mul_comm ‖c (s j.succ) - c (s j.castSucc)‖]
    have hmc : ENNReal.ofReal ‖c (s j.succ)‖ ≤ maximalSupSeminorm Idx c :=
      le_iSup_of_le (s j.succ) <| le_iSup_of_le (hmem j.succ) le_rfl
    have hma : ENNReal.ofReal ‖a (s j.castSucc)‖ ≤ maximalSupSeminorm Idx a :=
      le_iSup_of_le (s j.castSucc) <| le_iSup_of_le (hmem j.castSucc) le_rfl
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (‖c (s j.succ)‖ * ‖a (s j.succ) - a (s j.castSucc)‖ +
            ‖a (s j.castSucc)‖ * ‖c (s j.succ) - c (s j.castSucc)‖) :=
          ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal ‖c (s j.succ)‖ * ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ +
            ENNReal.ofReal ‖a (s j.castSucc)‖ *
              ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ _ := by gcongr
  have hfactor : ∀ (M : ℝ≥0∞) (u : Fin K → ℝ≥0∞),
      (∑ j : Fin K, (M * u j) ^ r) ^ (1 / r) = M * (∑ j : Fin K, u j ^ r) ^ (1 / r) := by
    intro M u
    have hsum : ∑ j : Fin K, (M * u j) ^ r = M ^ r * ∑ j : Fin K, u j ^ r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ h1r, ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hva : (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r) ≤
      rVariationSeminorm Idx r a :=
    le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
      le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
  have hvc : (∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ ^ r) ^ (1 / r) ≤
      rVariationSeminorm Idx r c :=
    le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
      le_iSup_of_le hs <| le_iSup_of_le hmem le_rfl
  calc (∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) * a (s j.succ) -
          c (s j.castSucc) * a (s j.castSucc)‖ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin K, (maximalSupSeminorm Idx c * ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ +
            maximalSupSeminorm Idx a * ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖) ^ r) ^
              (1 / r) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦
          ENNReal.rpow_le_rpow (hstep j) hr0.le) h1r
    _ ≤ (∑ j : Fin K, (maximalSupSeminorm Idx c *
            ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖) ^ r) ^ (1 / r) +
          (∑ j : Fin K, (maximalSupSeminorm Idx a *
            ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖) ^ r) ^ (1 / r) :=
        ENNReal.Lp_add_le Finset.univ _ _ hr
    _ = maximalSupSeminorm Idx c *
          (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r) +
        maximalSupSeminorm Idx a *
          (∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ ^ r) ^ (1 / r) := by
        rw [hfactor, hfactor]
    _ ≤ maximalSupSeminorm Idx c * rVariationSeminorm Idx r a +
          maximalSupSeminorm Idx a * rVariationSeminorm Idx r c := by gcongr

/-- Bounding `rVariationSeminorm` by `2` times the `ℓ^r` norm along `Idx` (`1 ≤ r`). -/
theorem rVariationSeminorm_le_two_mul_lr (Idx : Set ℕ) {r : ℝ} (hr : 1 ≤ r) (a : ℕ → ℂ) :
    rVariationSeminorm Idx r a ≤
      2 * (∑' N : ℕ, @ite ℝ≥0∞ (N ∈ Idx) (Classical.propDecidable _)
        (ENNReal.ofReal ‖a N‖ ^ r) 0) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1r : 0 ≤ 1 / r := one_div_nonneg.mpr hr0.le
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  have hstep : ∀ j : Fin K,
      ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ≤
        ENNReal.ofReal ‖a (s j.succ)‖ + ENNReal.ofReal ‖a (s j.castSucc)‖ := fun j ↦ by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
  have hsum_inj : ∀ (u : Fin K → ℕ), Function.Injective u → (∀ j, u j ∈ Idx) →
      ∑ j : Fin K, ENNReal.ofReal ‖a (u j)‖ ^ r ≤
        ∑' N : ℕ, if N ∈ Idx then ENNReal.ofReal ‖a N‖ ^ r else 0 := fun u hu hmu ↦ by
    let g : ℕ → ℝ≥0∞ := fun N ↦ if N ∈ Idx then ENNReal.ofReal ‖a N‖ ^ r else 0
    calc ∑ j : Fin K, ENNReal.ofReal ‖a (u j)‖ ^ r
        = ∑ j : Fin K, g (u j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [g, hmu j, ↓reduceIte]
      _ = ∑ N ∈ Finset.univ.image u, g N :=
          (Finset.sum_image fun _ _ _ _ h ↦ hu h).symm
      _ ≤ ∑' N : ℕ, g N := sum_le_tsum _
  have hsucc : Function.Injective (fun j : Fin K ↦ s j.succ) := fun _ _ h ↦
    Fin.succ_injective _ (hs.injective h)
  have hcast : Function.Injective (fun j : Fin K ↦ s j.castSucc) := fun _ _ h ↦
    Fin.castSucc_injective _ (hs.injective h)
  calc (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin K, (ENNReal.ofReal ‖a (s j.succ)‖ +
            ENNReal.ofReal ‖a (s j.castSucc)‖) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦
          ENNReal.rpow_le_rpow (hstep j) hr0.le) h1r
    _ ≤ (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ)‖ ^ r) ^ (1 / r) +
          (∑ j : Fin K, ENNReal.ofReal ‖a (s j.castSucc)‖ ^ r) ^ (1 / r) :=
        ENNReal.Lp_add_le Finset.univ _ _ hr
    _ ≤ (∑' N : ℕ, if N ∈ Idx then ENNReal.ofReal ‖a N‖ ^ r else 0) ^ (1 / r) +
          (∑' N : ℕ, if N ∈ Idx then ENNReal.ofReal ‖a N‖ ^ r else 0) ^ (1 / r) :=
        add_le_add
          (ENNReal.rpow_le_rpow (hsum_inj _ hsucc fun j ↦ hmem j.succ) h1r)
          (ENNReal.rpow_le_rpow (hsum_inj _ hcast fun j ↦ hmem j.castSucc) h1r)
    _ = 2 * (∑' N : ℕ, if N ∈ Idx then ENNReal.ofReal ‖a N‖ ^ r else 0) ^ (1 / r) := by
        rw [two_mul]

/-- Bounding `1`-variation on a contiguous interval `[M, N]` by the sum of consecutive steps. -/
theorem rVariationSeminorm_one_Icc_le_sum_succ (M N : ℕ) (a : ℕ → ℂ) :
    rVariationSeminorm (Set.Icc M N) 1 a ≤
      ∑ n ∈ Finset.Ico M N, ENNReal.ofReal ‖a (n + 1) - a n‖ := by
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  simp only [ENNReal.rpow_one, one_div_one]
  have hstep : ∀ j : Fin K,
      ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ≤
        ∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ), ENNReal.ofReal ‖a (n + 1) - a n‖ := by
    intro j
    have hlt : s j.castSucc ≤ s j.succ := (hs j.castSucc_lt_succ).le
    have htel : a (s j.succ) - a (s j.castSucc) =
        ∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ), (a (n + 1) - a n) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun k ↦ a (s j.castSucc + k)) (s j.succ - s j.castSucc)
      simpa [Nat.add_sub_of_le hlt, add_assoc] using h.symm
    calc ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖
        = ENNReal.ofReal ‖∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ), (a (n + 1) - a n)‖ := by
          rw [htel]
      _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ), ‖a (n + 1) - a n‖) :=
          ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ), ENNReal.ofReal ‖a (n + 1) - a n‖ :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K))
      (fun j ↦ Finset.Ico (s j.castSucc) (s j.succ)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_Ico] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : s i.succ ≤ s j.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      omega
    · have hle : s j.succ ≤ s i.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      omega
  have hsub : Finset.univ.biUnion (fun j : Fin K ↦ Finset.Ico (s j.castSucc) (s j.succ)) ⊆
      Finset.Ico M N := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨j, _, hnj⟩ := hn
    rw [Finset.mem_Ico] at hnj ⊢
    exact ⟨(hmem j.castSucc).1.trans hnj.1, hnj.2.trans_le (hmem j.succ).2⟩
  calc ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖
      ≤ ∑ j : Fin K, ∑ n ∈ Finset.Ico (s j.castSucc) (s j.succ),
          ENNReal.ofReal ‖a (n + 1) - a n‖ := Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ∑ n ∈ Finset.univ.biUnion (fun j : Fin K ↦ Finset.Ico (s j.castSucc) (s j.succ)),
          ENNReal.ofReal ‖a (n + 1) - a n‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ n ∈ Finset.Ico M N, ENNReal.ofReal ‖a (n + 1) - a n‖ :=
        Finset.sum_le_sum_of_subset hsub

/-- Bounding `1`-variation on `{N | N₀ ≤ N}` by the infinite sum of consecutive increments. -/
theorem rVariationSeminorm_one_ge_le_tsum_succ (N₀ : ℕ) (a : ℕ → ℂ) :
    rVariationSeminorm {N : ℕ | N₀ ≤ N} 1 a ≤
      ∑' n : ℕ, if N₀ ≤ n then ENNReal.ofReal ‖a (n + 1) - a n‖ else 0 := by
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  have hle : (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (1 : ℝ)) ^
      (1 / 1 : ℝ) ≤ rVariationSeminorm (Set.Icc N₀ (s (Fin.last K))) 1 a :=
    le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <| le_iSup_of_le hs <|
      le_iSup_of_le (fun j ↦ ⟨hmem j, hs.monotone (Fin.le_last j)⟩) le_rfl
  calc _ ≤ ∑ n ∈ Finset.Ico N₀ (s (Fin.last K)), ENNReal.ofReal ‖a (n + 1) - a n‖ :=
        hle.trans (rVariationSeminorm_one_Icc_le_sum_succ N₀ (s (Fin.last K)) a)
    _ = ∑ n ∈ Finset.Ico N₀ (s (Fin.last K)),
          (if N₀ ≤ n then ENNReal.ofReal ‖a (n + 1) - a n‖ else 0) :=
        Finset.sum_congr rfl fun n hn ↦ by simp only [(Finset.mem_Ico.mp hn).1, ↓reduceIte]
    _ ≤ ∑' n : ℕ, if N₀ ≤ n then ENNReal.ofReal ‖a (n + 1) - a n‖ else 0 :=
        sum_le_tsum _

/-- Triangle inequality for `oscillationOperator`. -/
theorem oscillationOperator_add_le (Idx : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (a b : ℕ → ℂ) :
    oscillationOperator Idx J seq (a + b) ≤
      oscillationOperator Idx J seq a + oscillationOperator Idx J seq b := by
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have h20 : (0 : ℝ) ≤ 2 := by norm_num
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  set ua : Fin J → ℝ≥0∞ := fun j ↦
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖a N - a (seq j.castSucc)‖
  set ub : Fin J → ℝ≥0∞ := fun j ↦
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖b N - b (seq j.castSucc)‖
  have hsq : ∀ (f : ℕ → ℂ) (j : Fin J),
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖f N - f (seq j.castSucc)‖ ^ (2 : ℝ)) =
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖f N - f (seq j.castSucc)‖) ^ (2 : ℝ) := fun f j ↦ by
    apply le_antisymm
    · refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ h20
      exact le_iSup_of_le N <| le_iSup_of_le hN le_rfl
    · set M := ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖f N - f (seq j.castSucc)‖ ^ (2 : ℝ)
      have hle : (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
          ENNReal.ofReal ‖f N - f (seq j.castSucc)‖) ≤ M ^ (1 / 2 : ℝ) := by
        refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
        have h1 : ENNReal.ofReal ‖f N - f (seq j.castSucc)‖ ^ (2 : ℝ) ≤ M :=
          le_iSup_of_le N <| le_iSup_of_le hN le_rfl
        calc ENNReal.ofReal ‖f N - f (seq j.castSucc)‖
            = (ENNReal.ofReal ‖f N - f (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ M ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 h12
      calc _ ≤ (M ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle h20
        _ = M := by rw [← ENNReal.rpow_mul]; norm_num
  have hterm : ∀ j : Fin J,
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖(a + b) N - (a + b) (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
      (ua j + ub j) ^ (2 : ℝ) := fun j ↦ by
    refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ h20
    have heq : (a + b) N - (a + b) (seq j.castSucc) =
        (a N - a (seq j.castSucc)) + (b N - b (seq j.castSucc)) := by
      simp only [Pi.add_apply]; ring
    rw [heq]
    calc ENNReal.ofReal ‖(a N - a (seq j.castSucc)) + (b N - b (seq j.castSucc))‖
        ≤ ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ +
            ENNReal.ofReal ‖b N - b (seq j.castSucc)‖ := by
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ ≤ ua j + ub j := add_le_add
          (le_iSup_of_le N <| le_iSup_of_le hN le_rfl)
          (le_iSup_of_le N <| le_iSup_of_le hN le_rfl)
  rw [oscillationOperator_def, oscillationOperator_def, oscillationOperator_def]
  calc (∑ j : Fin J, ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
          ENNReal.ofReal ‖(a + b) N - (a + b) (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j : Fin J, (ua j + ub j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ hterm j) h12
    _ ≤ (∑ j : Fin J, ua j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          (∑ j : Fin J, ub j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.Lp_add_le Finset.univ ua ub h2
    _ = _ := by
        congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ (hsq _ j).symm

/-- Truncated oscillation is dominated by `2`-variation along `Idx`. -/
theorem oscillationOperator_le_rVariationSeminorm_two (Idx : Set ℕ) (J : ℕ)
    {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq) (hmem : ∀ j, seq j ∈ Idx)
    (a : ℕ → ℂ) :
    oscillationOperator Idx J seq a ≤ rVariationSeminorm Idx 2 a := by
  classical
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [oscillationOperator_def]
  suffices h : ∑ j : Fin J,
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
      rVariationSeminorm Idx 2 a ^ (2 : ℝ) by
    calc _ ≤ (rVariationSeminorm Idx 2 a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h h12
      _ = rVariationSeminorm Idx 2 a := by rw [← ENNReal.rpow_mul]; norm_num
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hmax : ∀ j : Fin J, ∃ N : ℕ, (seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx) ∧
        (⨆ (M : ℕ) (_ : seq j.castSucc ≤ M ∧ M < seq j.succ ∧ M ∈ Idx),
          ENNReal.ofReal ‖a M - a (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ) := fun j ↦ by
      set S : Finset ℕ := (Finset.Ico (seq j.castSucc) (seq j.succ)).filter (· ∈ Idx)
      have hSne : S.Nonempty := ⟨seq j.castSucc, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, hseq j.castSucc_lt_succ⟩, hmem j.castSucc⟩⟩
      obtain ⟨N, hNS, hNmax⟩ := Finset.exists_max_image S
        (fun M ↦ ENNReal.ofReal ‖a M - a (seq j.castSucc)‖ ^ (2 : ℝ)) hSne
      obtain ⟨hIco, hNIdx⟩ := Finset.mem_filter.mp hNS
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hIco
      refine ⟨N, ⟨hlo, hhi, hNIdx⟩, iSup_le fun M ↦ iSup_le fun hM ↦ hNmax M ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hM.1, hM.2.1⟩, hM.2.2⟩
    choose N hN_prop hN_le using hmax
    let u : Fin (2 * J) → ℕ := fun k ↦
      if k.1 % 2 = 0 then seq ⟨k.1 / 2, by omega⟩ else N ⟨k.1 / 2, by omega⟩
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp only [u]
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · simp only [hi, hj, ↓reduceIte]
        exact hseq.monotone (Fin.mk_le_mk.mpr (Nat.div_le_div_right hij))
      · simp only [hi, hj, ↓reduceIte]
        have hdiv : i.1 / 2 ≤ j.1 / 2 := Nat.div_le_div_right hij
        exact (hseq.monotone (Fin.mk_le_mk.mpr hdiv)).trans (hN_prop ⟨j.1 / 2, by omega⟩).1
      · simp only [hi, hj, ↓reduceIte]
        have hdiv : i.1 / 2 + 1 ≤ j.1 / 2 := by omega
        exact ((hN_prop ⟨i.1 / 2, by omega⟩).2.1.le).trans
          (hseq.monotone (Fin.mk_le_mk.mpr hdiv))
      · simp only [hi, hj, ↓reduceIte]
        rcases eq_or_lt_of_le (Nat.div_le_div_right (c := 2) hij) with heq | hlt
        · have : (⟨i.1 / 2, by omega⟩ : Fin J) = ⟨j.1 / 2, by omega⟩ := Fin.ext heq
          rw [this]
        · exact ((hN_prop ⟨i.1 / 2, by omega⟩).2.1.le).trans <|
            (hseq.monotone (Fin.mk_le_mk.mpr hlt)).trans (hN_prop ⟨j.1 / 2, by omega⟩).1
    rw [rVariationSeminorm_eq_ePVariationOn_rpow (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    let w : ℕ → ℕ := fun k ↦
      if hk : k < 2 * J then u ⟨k, hk⟩ else u ⟨2 * J - 1, by omega⟩
    have hw_mono : MonotoneOn w (Set.Iic (2 * J - 1)) := fun i hi j hj hij ↦ by
      have hi' : i < 2 * J := by have := Set.mem_Iic.mp hi; omega
      have hj' : j < 2 * J := by have := Set.mem_Iic.mp hj; omega
      simp only [w, hi', hj', ↓reduceDIte]
      exact hu_mono (Fin.mk_le_mk.mpr hij)
    have hw_mem : ∀ k ∈ Set.Iic (2 * J - 1), w k ∈ Idx := fun k hk ↦ by
      have hk' : k < 2 * J := by have := Set.mem_Iic.mp hk; omega
      simp only [w, hk', ↓reduceDIte, u]
      split_ifs
      · exact hmem _
      · exact (hN_prop _).2.2
    calc ∑ j : Fin J,
          (⨆ (M : ℕ) (_ : seq j.castSucc ≤ M ∧ M < seq j.succ ∧ M ∈ Idx),
            ENNReal.ofReal ‖a M - a (seq j.castSucc)‖ ^ (2 : ℝ))
        ≤ ∑ j : Fin J, ENNReal.ofReal ‖a (N j) - a (seq j.castSucc)‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hN_le j
      _ = ∑ j : Fin J, edist (a (w (2 * j.1 + 1))) (a (w (2 * j.1))) ^ (2 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : 2 * j.1 < 2 * J := by omega
          have h2 : 2 * j.1 + 1 < 2 * J := by omega
          have hev : (2 * j.1) % 2 = 0 := by omega
          have hod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          have hd1 : (2 * j.1) / 2 = j.1 := by omega
          have hd2 : (2 * j.1 + 1) / 2 = j.1 := by omega
          simp only [w, u, h1, h2, ↓reduceDIte, hev, hod, ↓reduceIte, hd1, hd2,
            edist_dist, dist_eq_norm, Fin.castSucc, Fin.castAdd, Fin.castLE]
      _ ≤ ∑ k ∈ Finset.range (2 * J - 1), edist (a (w (k + 1))) (a (w k)) ^ (2 : ℝ) := by
          have hinj : Function.Injective (fun j : Fin J ↦ 2 * j.1) := fun i j h ↦ by
            have h' : 2 * i.1 = 2 * j.1 := h
            exact Fin.ext (by omega)
          rw [← Finset.sum_image (f := fun k ↦ edist (a (w (k + 1))) (a (w k)) ^ (2 : ℝ))
            fun _ _ _ _ h ↦ hinj h]
          refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
          rw [Finset.mem_image] at hk
          obtain ⟨j, _, rfl⟩ := hk
          rw [Finset.mem_range]; omega
      _ ≤ ePVariationOn 2 a Idx := ePVariationOn.sum_le_of_monotoneOn_Iic hw_mono hw_mem

/-- Subadditivity of `jumpCountingFunction`: `N_{2λ}(a + b) ≤ N_λ(a) + N_λ(b)`. -/
theorem jumpCountingFunction_add_le (Idx : Set ℕ) {lam : ℝ} (_hlam : 0 < lam)
    (a b : ℕ → ℂ) :
    jumpCountingFunction Idx (2 * lam) (a + b) ≤
      jumpCountingFunction Idx lam a + jumpCountingFunction Idx lam b := by
  classical
  rw [jumpCountingFunction_def]
  refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun s ↦ iSup_le fun t ↦
    iSup_le fun hc ↦ ?_
  set Sa : Finset (Fin J) := Finset.univ.filter fun j ↦ lam < ‖a (t j) - a (s j)‖
  set Sb : Finset (Fin J) := Finset.univ.filter fun j ↦ lam < ‖b (t j) - b (s j)‖
  have hcov : ∀ j : Fin J, j ∈ Sa ∨ j ∈ Sb := fun j ↦ by
    by_contra h
    push Not at h
    have ha : ‖a (t j) - a (s j)‖ ≤ lam := not_lt.mp (by simpa [Sa] using h.1)
    have hb : ‖b (t j) - b (s j)‖ ≤ lam := not_lt.mp (by simpa [Sb] using h.2)
    have htri : ‖(a + b) (t j) - (a + b) (s j)‖ ≤
        ‖a (t j) - a (s j)‖ + ‖b (t j) - b (s j)‖ := by
      have heq : (a + b) (t j) - (a + b) (s j) =
          (a (t j) - a (s j)) + (b (t j) - b (s j)) := by simp only [Pi.add_apply]; ring
      rw [heq]; exact norm_add_le _ _
    linarith [hc.2.2.2 j]
  have hcard : J ≤ Sa.card + Sb.card := by
    calc J = (Finset.univ : Finset (Fin J)).card := by simp
      _ ≤ (Sa ∪ Sb).card := Finset.card_le_card fun j _ ↦ Finset.mem_union.mpr (hcov j)
      _ ≤ Sa.card + Sb.card := Finset.card_union_le Sa Sb
  have hbound : ∀ (c : ℕ → ℂ) (S : Finset (Fin J)),
      (∀ j ∈ S, lam < ‖c (t j) - c (s j)‖) →
      (S.card : ℕ∞) ≤ jumpCountingFunction Idx lam c := fun c S hS ↦ by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let s' : Fin S.card → ℕ := fun i ↦ s (e i).1
      let t' : Fin S.card → ℕ := fun i ↦ t (e i).1
      have hc' : IsJumpChain Idx lam c S.card s' t' := by
        refine ⟨fun i ↦ hc.1 (e i).1, fun i ↦ hc.2.1 (e i).1, fun i j hij ↦ ?_,
          fun i ↦ hS (e i).1 (e i).2⟩
        exact hc.2.2.1 (e i).1 (e j).1 (e.strictMono hij)
      rw [jumpCountingFunction_def]
      exact le_iSup_of_le S.card <| le_iSup_of_le hpos <| le_iSup_of_le s' <|
        le_iSup_of_le t' <| le_iSup_of_le hc' le_rfl
  calc (J : ℕ∞) ≤ ((Sa.card + Sb.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
    _ = (Sa.card : ℕ∞) + (Sb.card : ℕ∞) := Nat.cast_add _ _
    _ ≤ jumpCountingFunction Idx lam a + jumpCountingFunction Idx lam b :=
        add_le_add
          (hbound a Sa fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (hbound b Sb fun j hj ↦ (Finset.mem_filter.mp hj).2)

/-- Monotonicity of `jumpCountingFunction` in `Idx`. -/
theorem jumpCountingFunction_mono_idx {Idx₁ Idx₂ : Set ℕ} (h : Idx₁ ⊆ Idx₂)
    (lam : ℝ) (a : ℕ → ℂ) :
    jumpCountingFunction Idx₁ lam a ≤ jumpCountingFunction Idx₂ lam a := by
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun s ↦ iSup_le fun t ↦
    iSup_le fun hc ↦ ?_
  have hc₂ : IsJumpChain Idx₂ lam a J s t :=
    ⟨fun j ↦ ⟨h (hc.1 j).1, h (hc.1 j).2⟩, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le s <|
    le_iSup_of_le t <| le_iSup_of_le hc₂ le_rfl

/-- Antitonicity of `jumpCountingFunction` in the jump threshold `lam`. -/
theorem jumpCountingFunction_anti_lam (Idx : Set ℕ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂)
    (a : ℕ → ℂ) :
    jumpCountingFunction Idx lam₂ a ≤ jumpCountingFunction Idx lam₁ a := by
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun s ↦ iSup_le fun t ↦
    iSup_le fun hc ↦ ?_
  have hc₁ : IsJumpChain Idx lam₁ a J s t :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun j ↦ h.trans_lt (hc.2.2.2 j)⟩
  exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le s <|
    le_iSup_of_le t <| le_iSup_of_le hc₁ le_rfl

/-- Pointwise domination of `lam * N_lam(a)^{1/2}` by `2`-variation. -/
theorem jump_sqrt_le_rVariationSeminorm_two (Idx : Set ℕ) {lam : ℝ} (hlam : 0 < lam)
    (a : ℕ → ℂ) :
    ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) ≤
      rVariationSeminorm Idx 2 a := by
  have h := rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow Idx
    (r := 2) (by norm_num) hlam a
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ)
      = (ENNReal.ofReal (lam ^ (2 : ℝ))) ^ (1 / 2 : ℝ) *
          (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_rpow_of_pos hlam, ← ENNReal.rpow_mul]; norm_num
    _ = (ENNReal.ofReal (lam ^ (2 : ℝ)) *
          (jumpCountingFunction Idx lam a).toENNReal) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h12]
    _ ≤ (rVariationSeminorm Idx 2 a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h h12
    _ = rVariationSeminorm Idx 2 a := by rw [← ENNReal.rpow_mul]; norm_num

/-- Short $2$-variation functional over dyadic blocks $[2^k, 2^{k+1})$ for $k \ge k_0$. -/
noncomputable def shortTwoVar (k₀ : ℕ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℕ, if k₀ ≤ k then
    rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0) ^ (1 / 2 : ℝ)

theorem shortTwoVar_def (k₀ : ℕ) (a : ℕ → ℂ) :
    shortTwoVar k₀ a =
      (∑' k : ℕ, if k₀ ≤ k then
        rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a ^ (2 : ℝ) else 0) ^ (1 / 2 : ℝ) :=
  rfl

/-- Triangle inequality for `shortTwoVar`. -/
theorem shortTwoVar_add_le (k₀ : ℕ) (a b : ℕ → ℂ) :
    shortTwoVar k₀ (a + b) ≤ shortTwoVar k₀ a + shortTwoVar k₀ b := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have h20 : (0 : ℝ) ≤ 2 := by norm_num
  let fa : ℕ → ℝ≥0∞ := fun k ↦
    if k₀ ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 a else 0
  let fb : ℕ → ℝ≥0∞ := fun k ↦
    if k₀ ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 b else 0
  let fab : ℕ → ℝ≥0∞ := fun k ↦
    if k₀ ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 (a + b) else 0
  have hsq : ∀ (f : ℕ → ℝ≥0∞) (c : ℕ → ℂ),
      (∀ k, f k = if k₀ ≤ k then rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 2 c else 0) →
      shortTwoVar k₀ c = (∑' k : ℕ, f k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun f c hf ↦ by
    simp only [shortTwoVar]; congr 2; ext k; rw [hf k]
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsq fab (a + b) (fun _ ↦ rfl), hsq fa a (fun _ ↦ rfl), hsq fb b (fun _ ↦ rfl)]
  suffices h : ∑' k : ℕ, fab k ^ (2 : ℝ) ≤
      ((∑' k : ℕ, fa k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' k : ℕ, fb k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
        (2 : ℝ) by
    calc (∑' k : ℕ, fab k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (((∑' k : ℕ, fa k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
              (∑' k : ℕ, fb k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h h12
      _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hfin : (∑ k ∈ s, fab k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∑' k : ℕ, fa k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' k : ℕ, fb k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hpt : ∀ k ∈ s, fab k ≤ fa k + fb k := fun k _ ↦ by
      dsimp only [fab, fa, fb]
      split_ifs
      · exact rVariationSeminorm_add_le _ h2 a b
      · simp
    calc (∑ k ∈ s, fab k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ k ∈ s, (fa k + fb k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k hk ↦
            ENNReal.rpow_le_rpow (hpt k hk) h20) h12
      _ ≤ (∑ k ∈ s, fa k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑ k ∈ s, fb k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.Lp_add_le s fa fb h2
      _ ≤ _ := add_le_add (ENNReal.rpow_le_rpow (sum_le_tsum s) h12)
          (ENNReal.rpow_le_rpow (sum_le_tsum s) h12)
  calc ∑ k ∈ s, fab k ^ (2 : ℝ)
      = ((∑ k ∈ s, fab k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow hfin h20

/-- Dyadic-block $V^2$ interpolation for a pair of decay sequences `(u, v)`: if
`‖a N - L‖ ≤ u k * M` and `V^1([2^k, 2^(k+1)), a) ≤ v k * M` on each dyadic block, with
`∑ (u k)^2 < ∞` and `∑ u k * v k < ∞`, then
`V^2({N | 2 ≤ N}, a) ≤ 2 * M * (∑ ((u k)^2 + u k * v k))^(1/2)`. -/
theorem rVariationSeminorm_two_ge_two_le_of_dyadic_pair
    (a : ℕ → ℂ) (L : ℂ) {M : ℝ} (hM : 0 ≤ M) {u v : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hsum_u : Summable fun k : ℕ ↦ (u k) ^ 2)
    (hsum_uv : Summable fun k : ℕ ↦ u k * v k)
    (hsup : ∀ k ≥ 1, ∀ N ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)), ‖a N - L‖ ≤ u k * M)
    (hvar : ∀ k ≥ 1, rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 a ≤
      ENNReal.ofReal (v k * M)) :
    rVariationSeminorm {N : ℕ | 2 ≤ N} 2 a ≤
      2 * ENNReal.ofReal (M * (∑' k : ℕ, ((u k) ^ 2 + u k * v k)) ^ (1 / 2 : ℝ)) := by
  classical
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h20 : (0 : ℝ) < 2 := by norm_num
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦
    iSup_le fun hmem ↦ ?_
  let kj : Fin K → ℕ := fun j ↦ Nat.log 2 (s j.castSucc)
  let mj : Fin K → ℕ := fun j ↦ Nat.log 2 (s j.succ)
  have hkj_ge : ∀ j : Fin K, 1 ≤ kj j := fun j ↦
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hmem j.castSucc)
  have hmj_ge : ∀ j : Fin K, 1 ≤ mj j := fun j ↦
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hmem j.succ)
  have hkm : ∀ j : Fin K, kj j ≤ mj j := fun j ↦
    Nat.log_mono_right (hs j.castSucc_lt_succ).le
  have hs_mem : ∀ j : Fin K, s j.castSucc ∈ Set.Ico (2 ^ kj j) (2 ^ (kj j + 1)) := fun j ↦ by
    have hge : 2 ≤ s j.castSucc := hmem j.castSucc
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (s j.castSucc)⟩
  have ht_mem : ∀ j : Fin K, s j.succ ∈ Set.Ico (2 ^ mj j) (2 ^ (mj j + 1)) := fun j ↦ by
    have hge : 2 ≤ s j.succ := hmem j.succ
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (s j.succ)⟩
  set Ssame : Finset (Fin K) := Finset.univ.filter fun j ↦ kj j = mj j
  set Scross : Finset (Fin K) := Finset.univ.filter fun j ↦ kj j < mj j
  have htsum_u : ∑' k : ℕ, ENNReal.ofReal ((u k) ^ 2 * M ^ 2) =
      ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum_u.mul_right (M ^ 2)),
      tsum_mul_right, mul_comm]
  have htsum_uv : ∑' k : ℕ, ENNReal.ofReal (u k * v k * M ^ 2) =
      ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by have := hu k; have := hv k; positivity)
      (hsum_uv.mul_right (M ^ 2)), tsum_mul_right, mul_comm]
  have hsame : ∑ j ∈ Ssame, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k) := by
    have hfib : ∀ k : ℕ,
        ∑ j ∈ Ssame.filter fun j ↦ kj j = k,
          ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
        2 * ENNReal.ofReal (u k * v k * M ^ 2) := fun k ↦ by
      set Sk := Ssame.filter fun j ↦ kj j = k
      rcases Nat.eq_zero_or_pos Sk.card with h0 | hpos
      · simp [Finset.card_eq_zero.mp h0]
      · obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hpos
        have hk1 : 1 ≤ k := (Finset.mem_filter.mp hj0).2 ▸ hkj_ge j0
        have hstep_le : ∀ j ∈ Sk,
            ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
              ENNReal.ofReal (2 * u k * M) *
                ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ := fun j hj ↦ by
          have hk_eq : kj j = k := (Finset.mem_filter.mp hj).2
          have hm_eq : mj j = k :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.symm.trans hk_eq
          have h1 := hsup k hk1 (s j.castSucc) (by simpa only [hk_eq] using hs_mem j)
          have h2 := hsup k hk1 (s j.succ) (by simpa only [hm_eq] using ht_mem j)
          have hdiff : ‖a (s j.succ) - a (s j.castSucc)‖ ≤ 2 * u k * M := by
            have heq : a (s j.succ) - a (s j.castSucc) =
                (a (s j.succ) - L) - (a (s j.castSucc) - L) := by ring
            rw [heq]; linarith [norm_sub_le (a (s j.succ) - L) (a (s j.castSucc) - L)]
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h20.le,
            Real.rpow_two, sq, ENNReal.ofReal_mul (norm_nonneg _)]
          have hd := ENNReal.ofReal_le_ofReal hdiff
          gcongr
        have hv1 : ∑ j ∈ Sk, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ≤
            rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 a := by
          let eK : Fin Sk.card ≃o Sk := Sk.orderIsoOfFin rfl
          let uSeq : ℕ → ℕ := fun i ↦
            if hi : i < 2 * Sk.card then
              if i % 2 = 0 then s (eK ⟨i / 2, by omega⟩).1.castSucc
              else s (eK ⟨i / 2, by omega⟩).1.succ
            else s (eK ⟨Sk.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1.succ
          have hu_mono : MonotoneOn uSeq (Set.Iic (2 * Sk.card - 1)) := fun i₁ h1 i₂ h2 hle ↦ by
            have hi1 : i₁ < 2 * Sk.card := by have := Set.mem_Iic.mp h1; omega
            have hi2 : i₂ < 2 * Sk.card := by have := Set.mem_Iic.mp h2; omega
            simp only [uSeq, hi1, hi2, ↓reduceDIte]
            by_cases hp1 : i₁ % 2 = 0 <;> by_cases hp2 : i₂ % 2 = 0
            · simp only [hp1, hp2, ↓reduceIte]
              exact hs.monotone (Fin.castSucc_le_castSucc_iff.mpr
                (eK.monotone (Fin.mk_le_mk.mpr (Nat.div_le_div_right hle))))
            · simp only [hp1, hp2, ↓reduceIte]
              exact hs.monotone ((Fin.castSucc_le_castSucc_iff.mpr
                (eK.monotone (Fin.mk_le_mk.mpr (Nat.div_le_div_right hle)))).trans
                (le_of_lt Fin.castSucc_lt_succ))
            · simp only [hp1, hp2, ↓reduceIte]
              have hdiv : i₁ / 2 < i₂ / 2 := by omega
              exact hs.monotone (Fin.succ_le_castSucc_iff.mpr
                (eK.strictMono (Fin.mk_lt_mk.mpr hdiv)))
            · simp only [hp1, hp2, ↓reduceIte]
              exact hs.monotone (Fin.succ_le_succ_iff.mpr
                (eK.monotone (Fin.mk_le_mk.mpr (Nat.div_le_div_right hle))))
          have hu_mem : ∀ i ∈ Set.Iic (2 * Sk.card - 1),
              uSeq i ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) := fun i hi ↦ by
            have hi' : i < 2 * Sk.card := by have := Set.mem_Iic.mp hi; omega
            simp only [uSeq, hi', ↓reduceDIte]
            split_ifs
            · have hk_eq : kj (eK ⟨i / 2, by omega⟩).1 = k :=
                (Finset.mem_filter.mp (eK ⟨i / 2, by omega⟩).2).2
              simpa only [hk_eq] using hs_mem (eK ⟨i / 2, by omega⟩).1
            · have hm := Finset.mem_filter.mp (eK ⟨i / 2, by omega⟩).2
              have hm_eq : mj (eK ⟨i / 2, by omega⟩).1 = k :=
                (Finset.mem_filter.mp hm.1).2.symm.trans hm.2
              simpa only [hm_eq] using ht_mem (eK ⟨i / 2, by omega⟩).1
          rw [rVariationSeminorm_eq_ePVariationOn_rpow one_pos, one_div_one, ENNReal.rpow_one]
          calc ∑ j ∈ Sk, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖
              = ∑ i : Fin Sk.card,
                  edist (a (uSeq (2 * i.1 + 1))) (a (uSeq (2 * i.1))) ^ (1 : ℝ) := by
                rw [← Finset.sum_coe_sort Sk, ← eK.toEquiv.sum_comp]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have h1 : 2 * i.1 < 2 * Sk.card := by omega
                have h2 : 2 * i.1 + 1 < 2 * Sk.card := by omega
                have hev : (2 * i.1) % 2 = 0 := by omega
                have hod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
                have hd1 : (2 * i.1) / 2 = i.1 := by omega
                have hd2 : (2 * i.1 + 1) / 2 = i.1 := by omega
                simp only [uSeq, h1, h2, ↓reduceDIte, hev, hod, ↓reduceIte, hd1, hd2,
                  ENNReal.rpow_one, edist_dist, dist_eq_norm, RelIso.coe_fn_toEquiv]
            _ ≤ ∑ m ∈ Finset.range (2 * Sk.card - 1),
                  edist (a (uSeq (m + 1))) (a (uSeq m)) ^ (1 : ℝ) := by
                have hinj : Function.Injective (fun i : Fin Sk.card ↦ 2 * i.1) := fun i j h ↦ by
                  have h' : 2 * i.1 = 2 * j.1 := h
                  exact Fin.ext (by omega)
                rw [← Finset.sum_image
                  (f := fun m ↦ edist (a (uSeq (m + 1))) (a (uSeq m)) ^ (1 : ℝ))
                  fun _ _ _ _ h ↦ hinj h]
                refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
                rw [Finset.mem_image] at hm; obtain ⟨i, _, rfl⟩ := hm
                rw [Finset.mem_range]; omega
            _ ≤ ePVariationOn 1 a (Set.Ico (2 ^ k) (2 ^ (k + 1))) :=
                ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem
        have huk : 0 ≤ u k := hu k
        have hvk : 0 ≤ v k := hv k
        have hvar_k := hv1.trans (hvar k hk1)
        calc ∑ j ∈ Sk, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)
            ≤ ∑ j ∈ Sk, ENNReal.ofReal (2 * u k * M) *
                ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ :=
              Finset.sum_le_sum fun j hj ↦ hstep_le j hj
          _ = ENNReal.ofReal (2 * u k * M) *
                ∑ j ∈ Sk, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ := by
              rw [← Finset.mul_sum]
          _ ≤ ENNReal.ofReal (2 * u k * M) * ENNReal.ofReal (v k * M) := by gcongr
          _ = 2 * ENNReal.ofReal (u k * v k * M ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                show 2 * u k * M * (v k * M) = 2 * (u k * v k * M ^ 2) by ring,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                show ENNReal.ofReal 2 = 2 by norm_num]
    rw [← Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem kj hj)]
    calc _ ≤ ∑ k ∈ Ssame.image kj, 2 * ENNReal.ofReal (u k * v k * M ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hfib k
      _ = 2 * ∑ k ∈ Ssame.image kj, ENNReal.ofReal (u k * v k * M ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (u k * v k * M ^ 2) := by
          gcongr; exact sum_le_tsum _
      _ = 2 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k) := by rw [htsum_uv]
  have hcross : ∑ j ∈ Scross, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
      4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) := by
    have hinj_k : Set.InjOn kj (Scross : Set (Fin K)) := fun i hi j hj heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : kj i < mj i := (Finset.mem_filter.mp hi).2
        have h2 : mj i ≤ kj j := Nat.log_mono_right (hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        omega
      · have h1 : kj j < mj j := (Finset.mem_filter.mp hj).2
        have h2 : mj j ≤ kj i := Nat.log_mono_right (hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
        omega
    have hinj_m : Set.InjOn mj (Scross : Set (Fin K)) := fun i hi j hj heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : mj i ≤ kj j := Nat.log_mono_right (hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        have h2 : kj j < mj j := (Finset.mem_filter.mp hj).2
        omega
      · have h1 : mj j ≤ kj i := Nat.log_mono_right (hs.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
        have h2 : kj i < mj i := (Finset.mem_filter.mp hi).2
        omega
    have hstep : ∀ j : Fin K,
        ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
          2 * ENNReal.ofReal ((u (mj j)) ^ 2 * M ^ 2) +
            2 * ENNReal.ofReal ((u (kj j)) ^ 2 * M ^ 2) := fun j ↦ by
      have h1 := hsup (mj j) (hmj_ge j) (s j.succ) (ht_mem j)
      have h2 := hsup (kj j) (hkj_ge j) (s j.castSucc) (hs_mem j)
      have hsq : ‖a (s j.succ) - a (s j.castSucc)‖ ^ 2 ≤
          2 * ((u (mj j)) ^ 2 * M ^ 2) + 2 * ((u (kj j)) ^ 2 * M ^ 2) := by
        have htri : ‖a (s j.succ) - a (s j.castSucc)‖ ≤ u (mj j) * M + u (kj j) * M := by
          have heq : a (s j.succ) - a (s j.castSucc) =
              (a (s j.succ) - L) - (a (s j.castSucc) - L) := by ring
          rw [heq]; linarith [norm_sub_le (a (s j.succ) - L) (a (s j.castSucc) - L)]
        have hpos : 0 ≤ u (mj j) * M + u (kj j) * M := by
          have := hu (mj j); have := hu (kj j); positivity
        nlinarith [sq_nonneg (u (mj j) * M - u (kj j) * M),
          norm_nonneg (a (s j.succ) - a (s j.castSucc))]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h20.le, Real.rpow_two]
      calc ENNReal.ofReal (‖a (s j.succ) - a (s j.castSucc)‖ ^ 2)
          ≤ ENNReal.ofReal (2 * ((u (mj j)) ^ 2 * M ^ 2) + 2 * ((u (kj j)) ^ 2 * M ^ 2)) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = 2 * ENNReal.ofReal ((u (mj j)) ^ 2 * M ^ 2) +
              2 * ENNReal.ofReal ((u (kj j)) ^ 2 * M ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := 2) (by norm_num),
              ENNReal.ofReal_mul (p := 2) (by norm_num),
              show ENNReal.ofReal 2 = 2 by norm_num]
    calc ∑ j ∈ Scross, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)
        ≤ ∑ j ∈ Scross, (2 * ENNReal.ofReal ((u (mj j)) ^ 2 * M ^ 2) +
            2 * ENNReal.ofReal ((u (kj j)) ^ 2 * M ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = 2 * ∑ j ∈ Scross, ENNReal.ofReal ((u (mj j)) ^ 2 * M ^ 2) +
            2 * ∑ j ∈ Scross, ENNReal.ofReal ((u (kj j)) ^ 2 * M ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Scross.image mj, ENNReal.ofReal ((u k) ^ 2 * M ^ 2) +
            2 * ∑ k ∈ Scross.image kj, ENNReal.ofReal ((u k) ^ 2 * M ^ 2) := by
          rw [Finset.sum_image fun i hi j hj h ↦ hinj_m hi hj h,
            Finset.sum_image fun i hi j hj h ↦ hinj_k hi hj h]
      _ ≤ 2 * (∑' k : ℕ, ENNReal.ofReal ((u k) ^ 2 * M ^ 2)) +
            2 * (∑' k : ℕ, ENNReal.ofReal ((u k) ^ 2 * M ^ 2)) := by
          gcongr <;> exact sum_le_tsum _
      _ = 4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) := by rw [htsum_u]; ring
  have hunion : (Finset.univ : Finset (Fin K)) = Ssame ∪ Scross := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Ssame, Scross,
      true_and, true_iff]
    exact eq_or_lt_of_le (hkm j)
  have hdisj : Disjoint Ssame Scross := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have htsum_u_nn : 0 ≤ ∑' k : ℕ, (u k) ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (u k)
  have htsum_uv_nn : 0 ≤ ∑' k : ℕ, u k * v k :=
    tsum_nonneg fun k ↦ mul_nonneg (hu k) (hv k)
  have htsum_tot_nn : 0 ≤ ∑' k : ℕ, ((u k) ^ 2 + u k * v k) :=
    tsum_nonneg fun k ↦ add_nonneg (sq_nonneg (u k)) (mul_nonneg (hu k) (hv k))
  have htot : ∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ) ≤
      4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, ((u k) ^ 2 + u k * v k)) := by
    rw [hunion, Finset.sum_union hdisj]
    calc _ ≤ 2 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k) +
              4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) := add_le_add hsame hcross
      _ ≤ 4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k) +
            4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) := by gcongr; norm_num
      _ = 4 * (ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, (u k) ^ 2) +
            ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, u k * v k)) := by ring
      _ = 4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, ((u k) ^ 2 + u k * v k)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
            ← hsum_u.tsum_add hsum_uv]
  calc (∑ j : Fin K, ENNReal.ofReal ‖a (s j.succ) - a (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (4 * ENNReal.ofReal (M ^ 2 * ∑' k : ℕ, ((u k) ^ 2 + u k * v k))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow htot h12
    _ = 2 * ENNReal.ofReal (M * (∑' k : ℕ, ((u k) ^ 2 + u k * v k)) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h12,
          show (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 by
            rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) h12,
          Real.mul_rpow (sq_nonneg M) htsum_tot_nn,
          ← Real.rpow_two, ← Real.rpow_mul hM, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one]

end SequenceInequalities

end MeasureTheory.VariationalTransfer
