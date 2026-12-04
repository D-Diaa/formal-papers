module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Concentration.Cantelli
import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.Integration

/-!
# Fourth-Moment Anti-Concentration and Without-Replacement Exceeds-Mean Inequalities

This module develops fourth-moment anti-concentration bounds for centered random variables,
kurtosis bounds for sums of independent bounded centered random variables, finite-population
subset-sum moments on `Finset.powersetCard`, Hoeffding's convex comparison of fourth-moment
ratios between sampling without replacement and sampling with replacement, and uniform lower
bounds on the probability that a without-replacement subset sum of `[0, 1]`-valued numbers
exceeds its expectation (or expectation minus one):

1. **Scale-invariant fourth-moment anti-concentration and independent-sum kurtosis**:
   - `ProbabilityTheory.measureReal_gt_zero_ge_fourth_moment_ratio`:
     for centered `X ∈ L^4(μ)` with `0 < ∫ ω, X ω ^ 2 ∂μ`,
     `(2 * √3 - 3) / (E[X^4] / E[X^2]^2) ≤ μ.real {ω | 0 < X ω}`.
   - `ProbabilityTheory.integral_sum_pow_four_le_of_iIndepFun_Icc` and
     `ProbabilityTheory.fourth_moment_ratio_iid_sum_le`:
     for mutually independent centered `[-1, 1]`-bounded variables,
     `E[S^4] ≤ 3 * E[S^2]^2 + E[S^2]` and `E[S^4] / E[S^2]^2 ≤ 3 + 1 / E[S^2]`.
2. **Without-replacement finite-population moments and exceeds-mean bounds**:
   - `ProbabilityTheory.powersetCard_sum_mean` and
     `ProbabilityTheory.powersetCard_sum_variance`: exact mean and variance of `A ↦ ∑ i ∈ A, S i`
     under `uniformOn (Finset.univ.powersetCard n)`.
   - `ProbabilityTheory.withoutReplacement_fourth_moment_ratio_le`:
     `E[X^4] / E[X^2]^2 ≤ ((N - 1) / (N - n))^2 * (E[Y^4] / E[Y^2]^2)`.
   - `ProbabilityTheory.withoutReplacement_sum_gt_mean_prob_ge`:
     `(2 * √3 - 3) / (12 + 4 / Var[X]) ≤ P(X > E[X])` for `[0, 1]`-valued `S`, `1 ≤ n < N`,
     and `0 < Var[X]`.
   - `ProbabilityTheory.withoutReplacement_sum_gt_mean_sub_one_prob_ge` and
     `ProbabilityTheory.withoutReplacement_sum_gt_mean_sub_one_prob_gt`:
     unconditional uniform lower bound `(2 * √3 - 3) / 13 > 357 / 10000` on `P(X > E[X] - 1)`
     for all `n ≤ N` and `S : Fin N → [0, 1]`.
3. **Concrete `[Nontrivial]` non-vacuity witnesses**:
   explicit witnesses on `Bool` and `Fin 2`.

## Main declarations

* `ProbabilityTheory.measureReal_gt_zero_ge_fourth_moment_ratio`
* `ProbabilityTheory.integral_sum_pow_four_le_of_iIndepFun_Icc`
* `ProbabilityTheory.fourth_moment_ratio_iid_sum_le`
* `ProbabilityTheory.powersetCard_sum_mean`
* `ProbabilityTheory.powersetCard_sum_variance`
* `ProbabilityTheory.withoutReplacement_fourth_moment_ratio_le`
* `ProbabilityTheory.withoutReplacement_sum_gt_mean_prob_ge`
* `ProbabilityTheory.withoutReplacement_sum_gt_mean_sub_one_prob_ge`
* `ProbabilityTheory.withoutReplacement_sum_gt_mean_sub_one_prob_gt`
* `ProbabilityTheory.exists_fourth_moment_ratio_witness`
* `ProbabilityTheory.exists_withoutReplacement_exceeds_mean_witness`
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Finite-Uniform and Combinatorial Helpers -/

section Helpers

private lemma integral_uniformOn_finset {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (s : Finset Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set Ω) = (∑ x ∈ s, f x) / (s.card : ℝ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.coe_nonempty.mpr hs)
  rw [integral_fintype (Integrable.of_finite (μ := uniformOn (s : Set Ω)))]
  have hval : ∀ x : Ω, (uniformOn (s : Set Ω)).real {x} =
      if x ∈ s then (s.card : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [measureReal_def, show uniformOn (s : Set Ω) ({x} : Set Ω) =
        (#(s ∩ ({x} : Finset Ω)) : ℝ≥0∞) / (#s : ℝ≥0∞) by
      simpa using uniformOn_apply_finset (s := s) (t := ({x} : Finset Ω)), ENNReal.toReal_div]
    by_cases hxs : x ∈ s
    · simp [hxs]
    · have hem : s ∩ ({x} : Finset Ω) = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hys hyx
        exact hxs (hyx ▸ hys)
      rw [hem]
      simp [hxs]
  simp_rw [hval, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, mul_comm, div_eq_mul_inv]

private lemma variance_uniformOn_finset {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (s : Finset Ω) (f : Ω → ℝ) :
    Var[f; uniformOn (s : Set Ω)] =
      (∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.coe_nonempty.mpr hs)
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, ← integral_uniformOn_finset s f]
  exact integral_uniformOn_finset s (fun x ↦ (f x - ∫ y, f y ∂uniformOn (s : Set Ω)) ^ 2)

private lemma nat_sub_mul_choose_eq {n w : ℕ} (hw : w + 1 ≤ n) :
    (n - w) * Nat.choose n w = n * Nat.choose (n - 1) w := by
  have h1 : n - w = (n - w - 1) + 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  have hsub : (n - 1) - w = n - w - 1 := by omega
  calc
    (n - w) * Nat.choose n w
        = Nat.choose ((n - 1) + 1) ((n - w - 1) + 1) * ((n - w - 1) + 1) := by
          rw [← h1, ← h2, mul_comm, Nat.choose_symm (by omega)]
    _ = ((n - 1) + 1) * Nat.choose (n - 1) (n - w - 1) :=
          (Nat.add_one_mul_choose_eq (n - 1) (n - w - 1)).symm
    _ = n * Nat.choose (n - 1) w := by rw [← h2, ← hsub, Nat.choose_symm (by omega)]

private lemma sum_powersetCard_linear_sq {n w : ℕ} (hw1 : 1 ≤ w) (hw : w + 1 ≤ n)
    (α : Fin n → ℝ) (hα : ∑ i : Fin n, α i = 0) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, (∑ i ∈ T, α i) ^ 2 =
      (Nat.choose (n - 2) (w - 1) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard w
  have hexp : ∀ T ∈ P, (∑ i ∈ T, α i) ^ 2 =
      ∑ i ∈ T, α i ^ 2 + ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j := fun T _ ↦ by
    have h1 : (∑ i ∈ T, α i) ^ 2 = ∑ i ∈ T, ∑ j ∈ T, α i * α j := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase T (fun j ↦ α i * α j) hi, sq, add_comm]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  have hdiag : ∑ T ∈ P, ∑ i ∈ T, α i ^ 2 =
      (Nat.choose (n - 1) (w - 1) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
    have hsw : ∑ T ∈ P, ∑ i ∈ T, α i ^ 2 =
        ∑ i : Fin n, ∑ T ∈ P.filter (fun T ↦ ({i} : Finset (Fin n)) ⊆ T), α i ^ 2 := by
      simp_rw [Finset.singleton_subset_iff, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _
      (Finset.subset_univ _) (by simpa using hw1), Finset.card_fin, Finset.card_singleton,
      nsmul_eq_mul]
  rcases eq_or_lt_of_le hw1 with rfl | hw2
  · have hoff : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
      subst hk; simp [Finset.mem_singleton.mp hi]
    rw [hdiag, hoff, add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
  · have hoff_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j =
        -∑ i : Fin n, α i ^ 2 := by
      have htot : (∑ i : Fin n, ∑ j : Fin n, α i * α j) = 0 := by
        simp_rw [← Finset.mul_sum, hα, mul_zero, Finset.sum_const_zero]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, α i * α j =
          ∑ i : Fin n, α i ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ α i * α j) (Finset.mem_univ i), sq]
      linarith
    have hoff : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
        -(Nat.choose (n - 2) (w - 2) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
      have hinner : ∀ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if ({i, j} : Finset (Fin n)) ⊆ T then α i * α j else 0 := fun T _ ↦ by
        have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (if ({i, j} : Finset (Fin n)) ⊆ T then α i * α j else 0) =
            if i ∈ T then ∑ j ∈ T.erase i, α i * α j else 0 := fun i ↦ by
          by_cases hi : i ∈ T
          · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp [Finset.insert_subset_iff, hi]
          · simp only [hi, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [Finset.insert_subset_iff, hi]
        simp_rw [h1, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      have hsw : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j := by
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
      rw [hsw]
      have hconst : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j =
            (Nat.choose (n - 2) (w - 2) : ℝ) * (α i * α j) := fun i j hj ↦ by
        have hpair : ({i, j} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hj).1.symm
        rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _
          (Finset.subset_univ _) (by omega), Finset.card_fin, hpair, nsmul_eq_mul]
      calc
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j
            = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (Nat.choose (n - 2) (w - 2) : ℝ) * (α i * α j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hconst i j hj
        _ = (Nat.choose (n - 2) (w - 2) : ℝ) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j := by
              simp_rw [← Finset.mul_sum]
        _ = -(Nat.choose (n - 2) (w - 2) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
              rw [hoff_sum]; ring
    have hpas : Nat.choose (n - 1) (w - 1) =
        Nat.choose (n - 2) (w - 2) + Nat.choose (n - 2) (w - 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hw1' : w - 1 = (w - 2) + 1 := by omega
      rw [hn1, hw1', Nat.choose_succ_succ]
    have hpasR : (Nat.choose (n - 1) (w - 1) : ℝ) - (Nat.choose (n - 2) (w - 2) : ℝ) =
        (Nat.choose (n - 2) (w - 1) : ℝ) := by
      have : (Nat.choose (n - 1) (w - 1) : ℝ) =
          (Nat.choose (n - 2) (w - 2) : ℝ) + (Nat.choose (n - 2) (w - 1) : ℝ) := by
        exact_mod_cast hpas
      linarith
    rw [hdiag, hoff]
    linear_combination (∑ i : Fin n, α i ^ 2) * hpasR

private lemma measureReal_uniformOn_finset_filter {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (s : Finset Ω) (_hs : s.Nonempty) (p : Ω → Prop) [DecidablePred p] :
    (uniformOn (s : Set Ω)).real {x | p x} = ((s.filter p).card : ℝ) / (s.card : ℝ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  have heq : (uniformOn (s : Set Ω)) {x | p x} =
      ((s.filter p).card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
    have hs_mem : s ∩ (Finset.univ.filter p) = s.filter p := by ext x; simp
    have hset : {x : Ω | p x} = ((Finset.univ.filter p : Finset Ω) : Set Ω) := by ext x; simp
    rw [hset, uniformOn_apply_finset, hs_mem]
  rw [measureReal_def, heq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma sum_perm_eq_sum_powersetCard {N n : ℕ} (hn : n ≤ N) (G : Finset (Fin N) → ℝ) :
    (Nat.factorial N : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin N),
        G (Finset.univ.image fun i : Fin n ↦ p (Fin.castLEEmb hn i)) =
      (Nat.choose N n : ℝ)⁻¹ *
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, G A := by
  classical
  let P := (Finset.univ : Finset (Fin N)).powersetCard n
  let e₀ : Fin n ↪ Fin N := Fin.castLEEmb hn
  let img : Equiv.Perm (Fin N) → Finset (Fin N) :=
    fun p ↦ Finset.univ.image fun i : Fin n ↦ p (e₀ i)
  have himg_mem : ∀ p : Equiv.Perm (Fin N), img p ∈ P := fun p ↦ by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ (p.injective.comp e₀.injective)).trans
        (Finset.card_fin n)⟩
  let A₀ : Finset (Fin N) := img 1
  have hA₀ : A₀ ∈ P := himg_mem 1
  let F : Finset (Fin N) → Finset (Equiv.Perm (Fin N)) := fun A ↦
    Finset.univ.filter fun p ↦ img p = A
  have hcard_eq : ∀ A ∈ P, (F A).card = (F A₀).card := fun A hA ↦ by
    have hcardA : A₀.card = A.card :=
      (Finset.mem_powersetCard.mp hA₀).2.trans (Finset.mem_powersetCard.mp hA).2.symm
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq A₀ A hcardA
    have himg_mul : ∀ p : Equiv.Perm (Fin N), img (σ * p) = (img p).map σ.toEmbedding := fun p ↦ by
      ext x
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.Perm.mul_apply, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨p (e₀ i), ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i, hy⟩⟩
    symm
    refine Finset.card_bij (fun p _ ↦ σ * p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ?_)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [himg_mul, hp, hσ]
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨σ⁻¹ * τ, ?_, by simp⟩
      have hmap : (img (σ⁻¹ * τ)).map σ.toEmbedding = A₀.map σ.toEmbedding := by
        rw [← himg_mul, mul_inv_cancel_left, hτ, hσ]
      exact Finset.map_injective σ.toEmbedding hmap
  have htot : (Nat.factorial N : ℝ) = (Nat.choose N n : ℝ) * ((F A₀).card : ℝ) := by
    have hnat : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = ∑ A ∈ P, (F A).card := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise (f := img)
        (s := Finset.univ) (t := P) fun p _ ↦ himg_mem p
    have hsum_card : ∑ A ∈ P, (F A).card = P.card * (F A₀).card := by
      rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hnat
    exact_mod_cast (by rw [hnat, hsum_card, Finset.card_powersetCard, Finset.card_fin] :
      Nat.factorial N = Nat.choose N n * (F A₀).card)
  have hsum_fib : ∑ p : Equiv.Perm (Fin N), G (img p) =
      ((F A₀).card : ℝ) * ∑ A ∈ P, G A := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := img)
      (fun p _ ↦ himg_mem p) (fun p ↦ G (img p))
    rw [← hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hconst : ∑ p ∈ F A, G (img p) = ∑ _p ∈ F A, G A :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [show Finset.univ.filter (fun p ↦ img p = A) = F A from rfl, hconst, Finset.sum_const,
      hcard_eq A hA, nsmul_eq_mul]
  have hch_pos : (0 : ℝ) < Nat.choose N n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hfac_pos : (0 : ℝ) < Nat.factorial N := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [hsum_fib]
  field_simp [hfac_pos.ne', hch_pos.ne']
  rw [htot]; ring

private lemma integral_pi_uniformOn_univ {N n : ℕ} (hN : 0 < N) (φ : ℝ → ℝ) (S : Fin N → ℝ) :
    ∫ σ : Fin n → Fin N, φ (∑ k : Fin n, S (σ k))
        ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) =
      ((N : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Fin N, φ (∑ k : Fin n, S (σ k)) := by
  have : NeZero N := ⟨hN.ne'⟩
  let μ0 : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have hsing : ∀ a : Fin N, μ0 ({a} : Set (Fin N)) = (Fintype.card (Fin N) : ℝ≥0∞)⁻¹ := fun a ↦ by
    dsimp only [μ0]
    rw [← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset]
    simp
  have hunif0 : IsUniformFintype (id : Fin N → Fin N) μ0 :=
    isUniformFintype_iff.mpr ⟨fun _ ↦ MeasurableSet.of_discrete, hsing⟩
  let μpi : Measure (Fin n → Fin N) := Measure.pi (fun _ : Fin n ↦ μ0)
  have hind : iIndepFun (fun (k : Fin n) (σ : Fin n → Fin N) ↦ σ k) μpi :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ0) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hcoord : ∀ k : Fin n, IsUniformFintype (fun σ : Fin n → Fin N ↦ σ k) μpi := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ0) k
    exact isUniformFintype_iff.mpr ⟨fun _ ↦ MeasurableSet.of_discrete, fun a ↦ by
      rw [show (fun σ : Fin n → Fin N ↦ σ k) ⁻¹' {a} =
          Function.eval k ⁻¹' ((id : Fin N → Fin N) ⁻¹' {a}) from rfl,
        hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
        hunif0.measure_preimage_singleton a]⟩
  have hpi := IsUniformFintype.pi_of_iIndepFun hind hcoord
  have h := hpi.integral_comp (fun f : Fin n → Fin N ↦ φ (∑ k : Fin n, S (f k)))
  simpa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, smul_eq_mul] using h

private lemma pi_uniformOn_sum_moments {N n : ℕ} (hN : 0 < N) (S : Fin N → ℝ)
    (hmean : ∑ i : Fin N, S i = 0) :
    (∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k))
        ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) = 0) ∧
      (∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k)) ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) =
          ((n : ℝ) / N) * ∑ i : Fin N, S i ^ 2) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hS_int (g : Fin N → ℝ) :
      ∫ x : Fin N, g x ∂uniformOn (Set.univ : Set (Fin N)) = (∑ i : Fin N, g i) / N := by
    rw [show (Set.univ : Set (Fin N)) = ((Finset.univ : Finset (Fin N)) : Set _)
        from Finset.coe_univ.symm,
      integral_uniformOn_finset, Finset.card_fin]
  have h1 : ∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k))
      ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_comp_eval (Integrable.of_finite)]
    simp [integral_comp_eval (i := _) Measurable.of_discrete.aestronglyMeasurable, hS_int, hmean]
  have h2 : ∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k)) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) =
        ((n : ℝ) / N) * ∑ i : Fin N, S i ^ 2 := by
    have hvar_sum := variance_sum_pi (μ := fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
      (X := fun _ ↦ S) fun _ ↦ MemLp.of_discrete
    have hsum_eq : (∑ k : Fin n, fun σ : Fin n → Fin N ↦ S (σ k)) =
        fun σ : Fin n → Fin N ↦ ∑ k : Fin n, S (σ k) := by
      ext σ; simp
    rw [hsum_eq, variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable h1] at hvar_sum
    have hvar_S : Var[S; uniformOn (Set.univ : Set (Fin N))] = (∑ i : Fin N, S i ^ 2) / N := by
      rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable
        (by rw [hS_int, hmean, zero_div]), hS_int]
    rw [hvar_sum, hvar_S, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact ⟨h1, h2⟩

end Helpers

/-! ### 2. Fourth-Moment Anti-Concentration and Independent-Sum Kurtosis -/

section FourthMomentAntiConcentration

private lemma sqrt_three_bound_pos : 0 < 2 * Real.sqrt 3 - 3 := by
  have hsq : (3 : ℝ) < 2 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

private lemma sqrt_three_const_gt : (357 : ℝ) / 10000 < (2 * Real.sqrt 3 - 3) / 13 := by
  have hsq : (34641 : ℝ) / 10000 < 2 * Real.sqrt 3 := by
    have hlt : ((34641 : ℝ) / 10000) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- **Scale-invariant fourth-moment anti-concentration bound**: if `X ∈ L^4(μ)` on a probability
space has mean `0` and strictly positive second moment `0 < ∫ ω, X ω ^ 2 ∂μ`, then
`(2 * √3 - 3) / (∫ ω, X ω ^ 4 ∂μ / (∫ ω, X ω ^ 2 ∂μ) ^ 2) ≤ μ.real {ω | 0 < X ω}`. -/
theorem measureReal_gt_zero_ge_fourth_moment_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hvar : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (2 * Real.sqrt 3 - 3) / ((∫ ω, X ω ^ 4 ∂μ) / (∫ ω, X ω ^ 2 ∂μ) ^ 2) ≤
      μ.real {ω | 0 < X ω} := by
  set v : ℝ := ∫ ω, X ω ^ 2 ∂μ
  set m4 : ℝ := ∫ ω, X ω ^ 4 ∂μ
  have hm4_ge : v ^ 2 ≤ m4 := sq_integral_sq_le_integral_pow_four hX
  have hm4_pos : 0 < m4 := lt_of_lt_of_le (sq_pos_of_pos hvar) hm4_ge
  set y : ℝ := Real.sqrt (2 * m4 / (3 * v))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hy_sq : y ^ 2 = 2 * m4 / (3 * v) := Real.sq_sqrt (by positivity)
  have hy_pow4 : y ^ 4 = 4 * m4 ^ 2 / (9 * v ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hy_sq]; ring
  have hdev := measureReal_ge_zero_le_of_memLp_four hX.neg hy_pos
  have hneg1 : ∫ ω, (-X) ω ∂μ = 0 := by
    change ∫ ω, -X ω ∂μ = 0; rw [integral_neg, hmean, neg_zero]
  have hneg2 : ∫ ω, (-X) ω ^ 2 ∂μ = v := by simp [v]
  have hneg4 : ∫ ω, (-X) ω ^ 4 ∂μ = m4 := by
    have heq : (fun ω ↦ (-X) ω ^ 4) = fun ω ↦ X ω ^ 4 := by
      ext ω; simp only [Pi.neg_apply]; ring
    rw [heq]
  have hnull : NullMeasurableSet {ω | 0 < X ω} μ :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hset : {ω | 0 ≤ (-X) ω} = {ω | 0 < X ω}ᶜ := by ext ω; simp [not_lt]
  rw [hneg1, hneg2, hneg4, hset, probReal_compl_eq_one_sub₀ hnull] at hdev
  have halg : (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) *
      (-2 * 0 / y + 3 * v / y ^ 2 - m4 / y ^ 4) =
      (2 * Real.sqrt 3 - 3) / (m4 / v ^ 2) := by
    rw [hy_sq, hy_pow4]; field_simp [hvar.ne', hm4_pos.ne']; ring
  linarith

/-- **Fourth-moment polynomial bound for centered mutually independent `[-1, 1]`-bounded sums**:
for any finite subset `s` of mutually independent a.e. measurable variables `Y i` with mean `0`
and `Y i ω ∈ [-1, 1]` a.e., `∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂μ ≤ 3 * (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) ^ 2
+ ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ`. -/
theorem integral_sum_pow_four_le_of_iIndepFun_Icc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂μ ≤
      3 * (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) ^ 2 + ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hY_bd : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ 1 := fun i ↦ by
    filter_upwards [hb i] with ω hω
    rw [Real.norm_eq_abs, abs_le]; exact hω
  have hY_Lp : ∀ i, MemLp (Y i) 4 μ := fun i ↦
    MemLp.of_bound (hY i).aestronglyMeasurable 1 (hY_bd i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let S : Ω → ℝ := ∑ i ∈ s, Y i
    have hS_app : ∀ ω, S ω = ∑ i ∈ s, Y i ω := fun ω ↦ Finset.sum_apply ω s Y
    have hS_Lp : MemLp S 4 μ := memLp_finsetSum' s fun i _ ↦ hY_Lp i
    have hS_bd : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ (s.card : ℝ) := by
      filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ hY_bd i] with ω hω
      rw [hS_app ω]
      calc
        ‖∑ i ∈ s, Y i ω‖ ≤ ∑ i ∈ s, ‖Y i ω‖ := norm_sum_le s (fun i ↦ Y i ω)
        _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ hω i hi
        _ = s.card := by simp
    have hS_mean : ∫ ω, S ω ∂μ = 0 := by
      simp_rw [hS_app]
      rw [integral_finsetSum s fun i _ ↦ (hY_Lp i).integrable (by norm_num)]
      simp [hmean]
    have h_ind : Y a ⟂ᵢ[μ] S := (h_indep.indepFun_finsetSum_of_notMem₀ hY ha).symm
    have hYa_m : AEStronglyMeasurable (Y a) μ := (hY a).aestronglyMeasurable
    have hS_m : AEStronglyMeasurable S μ := hS_Lp.aestronglyMeasurable
    have hjk_int (j k : ℕ) : Integrable (fun ω ↦ Y a ω ^ j * S ω ^ k) μ := by
      refine Integrable.of_bound
        (((continuous_pow j).comp_aestronglyMeasurable hYa_m).mul
          ((continuous_pow k).comp_aestronglyMeasurable hS_m))
        ((1 : ℝ) ^ j * (s.card : ℝ) ^ k) ?_
      filter_upwards [hY_bd a, hS_bd] with ω hωa hωS
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hωa j)
        (pow_le_pow_left₀ (norm_nonneg _) hωS k) (pow_nonneg (norm_nonneg _) k) (by positivity)
    have hpow_ind (j k : ℕ) :
        ∫ ω, Y a ω ^ j * S ω ^ k ∂μ = (∫ ω, Y a ω ^ j ∂μ) * ∫ ω, S ω ^ k ∂μ := by
      have hjk : (fun ω ↦ Y a ω ^ j) ⟂ᵢ[μ] (fun ω ↦ S ω ^ k) :=
        h_ind.comp (measurable_id.pow_const j) (measurable_id.pow_const k)
      exact hjk.integral_fun_mul_eq_mul_integral
        ((continuous_pow j).comp_aestronglyMeasurable hYa_m)
        ((continuous_pow k).comp_aestronglyMeasurable hS_m)
    have h2_int1 : Integrable (fun ω ↦ Y a ω ^ 2) μ := integrable_sq_of_memLp_four (hY_Lp a)
    have h2_int11 : Integrable (fun ω ↦ 2 * (Y a ω ^ 1 * S ω ^ 1)) μ := (hjk_int 1 1).const_mul 2
    have h2_intS : Integrable (fun ω ↦ S ω ^ 2) μ := integrable_sq_of_memLp_four hS_Lp
    have h2_int12 : Integrable (fun ω ↦ Y a ω ^ 2 + 2 * (Y a ω ^ 1 * S ω ^ 1)) μ :=
      h2_int1.add h2_int11
    have h2_eq : ∫ ω, (Y a ω + S ω) ^ 2 ∂μ = ∫ ω, Y a ω ^ 2 ∂μ + ∫ ω, S ω ^ 2 ∂μ := by
      have hexp : (fun ω ↦ (Y a ω + S ω) ^ 2) =
          fun ω ↦ (Y a ω ^ 2 + 2 * (Y a ω ^ 1 * S ω ^ 1)) + S ω ^ 2 := by ext ω; ring
      rw [hexp, integral_add h2_int12 h2_intS, integral_add h2_int1 h2_int11, integral_const_mul,
        hpow_ind 1 1]
      simp [hmean a, hS_mean]
    have h40 : Integrable (fun ω ↦ Y a ω ^ 4) μ := integrable_pow_four_of_memLp_four (hY_Lp a)
    have h31 : Integrable (fun ω ↦ 4 * (Y a ω ^ 3 * S ω ^ 1)) μ := (hjk_int 3 1).const_mul 4
    have h22 : Integrable (fun ω ↦ 6 * (Y a ω ^ 2 * S ω ^ 2)) μ := (hjk_int 2 2).const_mul 6
    have h13 : Integrable (fun ω ↦ 4 * (Y a ω ^ 1 * S ω ^ 3)) μ := (hjk_int 1 3).const_mul 4
    have h04 : Integrable (fun ω ↦ S ω ^ 4) μ := integrable_pow_four_of_memLp_four hS_Lp
    have h4_eq : ∫ ω, (Y a ω + S ω) ^ 4 ∂μ =
        ∫ ω, Y a ω ^ 4 ∂μ + 6 * (∫ ω, Y a ω ^ 2 ∂μ) * (∫ ω, S ω ^ 2 ∂μ) +
          ∫ ω, S ω ^ 4 ∂μ := by
      have hexp : (fun ω ↦ (Y a ω + S ω) ^ 4) =
          fun ω ↦ (((Y a ω ^ 4 + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
            6 * (Y a ω ^ 2 * S ω ^ 2)) + 4 * (Y a ω ^ 1 * S ω ^ 3)) + S ω ^ 4 := by ext ω; ring
      have hA : Integrable (fun ω ↦ Y a ω ^ 4 + 4 * (Y a ω ^ 3 * S ω ^ 1)) μ := h40.add h31
      have hB : Integrable (fun ω ↦ (Y a ω ^ 4 + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
          6 * (Y a ω ^ 2 * S ω ^ 2)) μ := hA.add h22
      have hC : Integrable (fun ω ↦ ((Y a ω ^ 4 + 4 * (Y a ω ^ 3 * S ω ^ 1)) +
          6 * (Y a ω ^ 2 * S ω ^ 2)) + 4 * (Y a ω ^ 1 * S ω ^ 3)) μ := hB.add h13
      rw [hexp, integral_add hC h04, integral_add hB h13, integral_add hA h22,
        integral_add h40 h31, integral_const_mul, integral_const_mul, integral_const_mul,
        hpow_ind 3 1, hpow_ind 2 2, hpow_ind 1 3]
      simp [hmean a, hS_mean]
      ring
    have hYa4_le : ∫ ω, Y a ω ^ 4 ∂μ ≤ ∫ ω, Y a ω ^ 2 ∂μ := by
      refine integral_mono_ae h40 h2_int1 ?_
      filter_upwards [hb a] with ω hω
      have hsq : Y a ω ^ 2 ≤ 1 := by nlinarith [hω.1, hω.2]
      calc
        Y a ω ^ 4 = Y a ω ^ 2 * Y a ω ^ 2 := by ring
        _ ≤ Y a ω ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = Y a ω ^ 2 := mul_one _
    have hsum_step : ∀ ω, ∑ i ∈ insert a s, Y i ω = Y a ω + S ω := fun ω ↦ by
      rw [Finset.sum_insert ha, hS_app]
    simp_rw [hsum_step]
    rw [h4_eq, h2_eq]
    simp_rw [hS_app]
    nlinarith [ih, hYa4_le, sq_nonneg (∫ ω, Y a ω ^ 2 ∂μ)]

/-- **Fourth-moment ratio bound for independent bounded centered sums**: for mutually independent
a.e. measurable `Y i` with mean `0` and `Y i ω ∈ [-1, 1]` a.e., whenever
`0 < ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ`, one has
`E[(∑ i ∈ s, Y i)^4] / E[(∑ i ∈ s, Y i)^2]^2 ≤ 3 + 1 / E[(∑ i ∈ s, Y i)^2]`. -/
theorem fourth_moment_ratio_iid_sum_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) (s : Finset ι)
    (hvar : 0 < ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) :
    (∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂μ) / (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) ^ 2 ≤
      3 + 1 / (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) := by
  have hpoly := integral_sum_pow_four_le_of_iIndepFun_Icc h_indep hY hmean hb s
  rw [div_le_iff₀ (sq_pos_of_pos hvar)]
  have halg : (3 + 1 / ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) *
      (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) ^ 2 =
      3 * (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ) ^ 2 + ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ := by
    field_simp [hvar.ne']
  linarith

end FourthMomentAntiConcentration

/-! ### 3. Without-Replacement Finite-Population Moments and Exceeds-Mean Bounds -/

section WithoutReplacementExceedsMean

/-- Mean of the size-`n` without-replacement subset sum `A ↦ ∑ i ∈ A, S i` under
`uniformOn (Finset.univ.powersetCard n)`. -/
theorem powersetCard_sum_mean {N n : ℕ} (hn : n ≤ N) (S : Fin N → ℝ) :
    ∫ A, (∑ i ∈ A, S i) ∂uniformOn
        (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _) =
      ((n : ℝ) / N) * ∑ i : Fin N, S i := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard n
  rw [integral_uniformOn_finset]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < Nat.choose N n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hswap : ∑ A ∈ P, ∑ i ∈ A, S i = (Nat.choose (N - 1) (n - 1) : ℝ) * ∑ i : Fin N, S i := by
    have hsw : ∑ A ∈ P, ∑ i ∈ A, S i =
        ∑ i : Fin N, ∑ A ∈ P.filter (fun A ↦ ({i} : Finset (Fin N)) ⊆ A), S i := by
      simp_rw [Finset.singleton_subset_iff, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _
      (Finset.subset_univ _) (by simp [Nat.succ_le_of_lt hn1]), Finset.card_fin,
      Finset.card_singleton, nsmul_eq_mul]
  have hbin : (N : ℝ) * (Nat.choose (N - 1) (n - 1) : ℝ) = (n : ℝ) * (Nat.choose N n : ℝ) := by
    have hn' : n = (n - 1) + 1 := by omega
    have hN' : N = (N - 1) + 1 := by omega
    have hnat := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
    rw [← hn', ← hN', mul_comm (Nat.choose N n) n] at hnat
    exact_mod_cast hnat
  rw [Finset.card_powersetCard, Finset.card_fin, hswap]
  field_simp [hch_pos.ne', hN_pos.ne']
  linear_combination (∑ i : Fin N, S i) * hbin

/-- Variance of the size-`n` without-replacement subset sum `A ↦ ∑ i ∈ A, S i` under
`uniformOn (Finset.univ.powersetCard n)` for `2 ≤ N` and `n ≤ N`. -/
theorem powersetCard_sum_variance {N n : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) (S : Fin N → ℝ) :
    Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i;
        uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)] =
      ((n : ℝ) * ((N : ℝ) - n)) / ((N : ℝ) * ((N : ℝ) - 1)) *
        ∑ i : Fin N, (S i - (∑ j : Fin N, S j) / N) ^ 2 := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard n
  let μS : ℝ := (∑ j : Fin N, S j) / N
  let S0 : Fin N → ℝ := fun i ↦ S i - μS
  have hS0_sum : ∑ i : Fin N, S0 i = 0 := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [S0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, μS]
    rw [mul_div_cancel₀ _ hN_ne, sub_self]
  have hcenter : ∀ A ∈ P,
      (∑ i ∈ A, S i) - (∑ B ∈ P, ∑ i ∈ B, S i) / (P.card : ℝ) = ∑ i ∈ A, S0 i := fun A hA ↦ by
    have hmean : (∑ B ∈ P, ∑ i ∈ B, S i) / (P.card : ℝ) = ((n : ℝ) / N) * ∑ j : Fin N, S j := by
      rw [← integral_uniformOn_finset, powersetCard_sum_mean hn]
    have hcard : (A.card : ℝ) = n := by exact_mod_cast (Finset.mem_powersetCard.mp hA).2
    rw [hmean]
    simp only [S0, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, μS]
    ring
  rw [variance_uniformOn_finset,
    Finset.sum_congr rfl fun A hA ↦ by rw [hcenter A hA],
    Finset.card_powersetCard, Finset.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  rcases eq_or_lt_of_le hn with rfl | hnN
  · have hP : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext A
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card A (by simpa using h), fun h ↦ by simp [h]⟩
    rw [hP, Finset.sum_singleton, hS0_sum]
    simp
  have hlin := sum_powersetCard_linear_sq hn1 hnN S0 hS0_sum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hch_pos : (0 : ℝ) < Nat.choose N n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hbin : (Nat.choose (N - 2) (n - 1) : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) =
      (n : ℝ) * ((N : ℝ) - n) * (Nat.choose N n : ℝ) := by
    have h1 : (N - n) * Nat.choose N n = N * Nat.choose (N - 1) n := nat_sub_mul_choose_eq hnN
    have h2 : n * Nat.choose (N - 1) n = (N - 1) * Nat.choose (N - 2) (n - 1) := by
      have hn' : n = (n - 1) + 1 := by omega
      have hN' : N - 1 = (N - 2) + 1 := by omega
      have hnat := Nat.add_one_mul_choose_eq (N - 2) (n - 1)
      rw [← hn', ← hN'] at hnat; linarith
    have h1R : ((N : ℝ) - n) * (Nat.choose N n : ℝ) = (N : ℝ) * (Nat.choose (N - 1) n : ℝ) := by
      have : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := by rw [Nat.cast_sub hn]
      rw [← this]; exact_mod_cast h1
    have h2R : (n : ℝ) * (Nat.choose (N - 1) n : ℝ) =
        ((N : ℝ) - 1) * (Nat.choose (N - 2) (n - 1) : ℝ) := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← this]; exact_mod_cast h2
    calc
      (Nat.choose (N - 2) (n - 1) : ℝ) * ((N : ℝ) * ((N : ℝ) - 1))
          = (N : ℝ) * (((N : ℝ) - 1) * (Nat.choose (N - 2) (n - 1) : ℝ)) := by ring
      _ = (N : ℝ) * ((n : ℝ) * (Nat.choose (N - 1) n : ℝ)) := by rw [← h2R]
      _ = (n : ℝ) * ((N : ℝ) * (Nat.choose (N - 1) n : ℝ)) := by ring
      _ = (n : ℝ) * (((N : ℝ) - n) * (Nat.choose N n : ℝ)) := by rw [← h1R]
      _ = (n : ℝ) * ((N : ℝ) - n) * (Nat.choose N n : ℝ) := by ring
  rw [hlin]
  change (Nat.choose (N - 2) (n - 1) : ℝ) * (∑ i : Fin N, S0 i ^ 2) / (Nat.choose N n : ℝ) =
    (n : ℝ) * ((N : ℝ) - n) / ((N : ℝ) * ((N : ℝ) - 1)) * ∑ i : Fin N, S0 i ^ 2
  field_simp [hch_pos.ne', hN_pos.ne', hN1_pos.ne']
  linear_combination (∑ i : Fin N, S0 i ^ 2) * hbin

/-- **Hoeffding fourth-moment ratio comparison for without-replacement sums**: for a centered
population `S : Fin N → ℝ` (`∑ i, S i = 0`, `0 < ∑ i, S i ^ 2`) and `1 ≤ n < N`, the normalized
fourth moment of the size-`n` without-replacement subset sum `X` is at most
`((N - 1) / (N - n)) ^ 2` times that of the size-`n` with-replacement i.i.d. sum `Y`. -/
theorem withoutReplacement_fourth_moment_ratio_le {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    (S : Fin N → ℝ) (hmean : ∑ i : Fin N, S i = 0) (hS2 : 0 < ∑ i : Fin N, S i ^ 2) :
    (∫ A, (∑ i ∈ A, S i) ^ 4 ∂uniformOn
        (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)) /
      (∫ A, (∑ i ∈ A, S i) ^ 2 ∂uniformOn
        (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)) ^ 2 ≤
      (((N : ℝ) - 1) / ((N : ℝ) - n)) ^ 2 *
        ((∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k)) ^ 4
            ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))) /
          (∫ σ : Fin n → Fin N, (∑ k : Fin n, S (σ k)) ^ 2
            ∂Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))) ^ 2) := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hNn_pos : (0 : ℝ) < (N : ℝ) - n := by
    have : (n : ℝ) < N := by exact_mod_cast hnN
    linarith
  let μX : Measure (Finset (Fin N)) :=
    uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)
  let μY := Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
  have hX4_le_Y4 : ∫ A, (∑ i ∈ A, S i) ^ 4 ∂μX ≤ ∫ σ, (∑ k : Fin n, S (σ k)) ^ 4 ∂μY := by
    rw [integral_uniformOn_finset, Finset.card_powersetCard, Finset.card_fin,
      div_eq_mul_inv, mul_comm _ ((Nat.choose N n : ℝ)⁻¹),
      ← sum_perm_eq_sum_powersetCard hnN.le (fun A ↦ (∑ i ∈ A, S i) ^ 4)]
    have hsum_img : ∀ p : Equiv.Perm (Fin N),
        (∑ i ∈ Finset.univ.image (fun k : Fin n ↦ p (Fin.castLEEmb hnN.le k)), S i) ^ 4 =
          (∑ k : Fin n, S (p (Fin.castLEEmb hnN.le k))) ^ 4 := fun p ↦ by
      rw [Finset.sum_image (fun a _ b _ h ↦ (Fin.castLEEmb hnN.le).injective (p.injective h))]
    simp_rw [hsum_img]
    dsimp only [μY]
    rw [integral_pi_uniformOn_univ (by omega : 0 < N) (fun x : ℝ ↦ x ^ 4)]
    exact hoeffding_withoutReplacement_le_withReplacement_sum_univ
      (Even.convexOn_pow (n := 4) (by decide)) (Fin.castLEEmb hnN.le) S
  have hX_mean : ∫ A, (∑ i ∈ A, S i) ∂μX = 0 := by
    rw [powersetCard_sum_mean hnN.le, hmean, mul_zero]
  have hX_var : ∫ A, (∑ i ∈ A, S i) ^ 2 ∂μX =
      ((n : ℝ) * ((N : ℝ) - n)) / ((N : ℝ) * ((N : ℝ) - 1)) * ∑ i : Fin N, S i ^ 2 := by
    have := isProbabilityMeasure_uniformOn
      (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) |>.finite_toSet)
      (Finset.coe_nonempty.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hnN.le)))
    have hv := powersetCard_sum_variance hnN.le hN2 S
    rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hX_mean] at hv
    simpa [hmean, sub_zero] using hv
  have hY_m := pi_uniformOn_sum_moments (n := n) (by omega : 0 < N) S hmean
  have hY2_pos : 0 < ∫ σ, (∑ k : Fin n, S (σ k)) ^ 2 ∂μY := by
    rw [hY_m.2]; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; positivity
  have hX2_eq : ∫ A, (∑ i ∈ A, S i) ^ 2 ∂μX =
      (((N : ℝ) - n) / ((N : ℝ) - 1)) * ∫ σ, (∑ k : Fin n, S (σ k)) ^ 2 ∂μY := by
    rw [hX_var, hY_m.2]; field_simp [hN_pos.ne', hN1_pos.ne']
  calc
    (∫ A, (∑ i ∈ A, S i) ^ 4 ∂μX) / (∫ A, (∑ i ∈ A, S i) ^ 2 ∂μX) ^ 2
        ≤ (∫ σ, (∑ k : Fin n, S (σ k)) ^ 4 ∂μY) / (∫ A, (∑ i ∈ A, S i) ^ 2 ∂μX) ^ 2 :=
          div_le_div_of_nonneg_right hX4_le_Y4 (sq_nonneg _)
    _ = (((N : ℝ) - 1) / ((N : ℝ) - n)) ^ 2 *
          ((∫ σ, (∑ k : Fin n, S (σ k)) ^ 4 ∂μY) /
            (∫ σ, (∑ k : Fin n, S (σ k)) ^ 2 ∂μY) ^ 2) := by
          rw [hX2_eq]; field_simp [hNn_pos.ne', hN1_pos.ne', hY2_pos.ne']

private lemma withoutReplacement_sum_gt_mean_prob_ge_half {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    (hle : 2 * n ≤ N) {S : Fin N → ℝ} (hS : ∀ i : Fin N, S i ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i;
      uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)]) :
    (2 * Real.sqrt 3 - 3) /
        (12 + 4 / Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i;
          uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)]) ≤
      (uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)).real
        {A | ∫ B, (∑ i ∈ B, S i) ∂uniformOn
          (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _) <
            ∑ i ∈ A, S i} := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard n
  let μX : Measure (Finset (Fin N)) := uniformOn (P : Set (Finset (Fin N)))
  have : IsProbabilityMeasure μX := isProbabilityMeasure_uniformOn P.finite_toSet
    (Finset.coe_nonempty.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hnN.le)))
  let mS : ℝ := (∑ j : Fin N, S j) / N
  let S0 : Fin N → ℝ := fun i ↦ S i - mS
  have hmS_bd : mS ∈ Set.Icc (0 : ℝ) 1 := by
    have hsum0 : 0 ≤ ∑ j : Fin N, S j := Finset.sum_nonneg fun j _ ↦ (hS j).1
    have hsum1 : ∑ j : Fin N, S j ≤ N := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hS j).2
    exact ⟨div_nonneg hsum0 hN_pos.le, (div_le_one hN_pos).mpr hsum1⟩
  have hS0_bd : ∀ i : Fin N, S0 i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hS i).1, hmS_bd.2], by linarith [(hS i).2, hmS_bd.1]⟩
  have hS0_sum : ∑ i : Fin N, S0 i = 0 := by
    simp only [S0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mS]
    rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
  let X0 : Finset (Fin N) → ℝ := fun A ↦ ∑ i ∈ A, S0 i
  have hX_mean : ∫ B, (∑ i ∈ B, S i) ∂μX = (n : ℝ) * mS := by
    rw [powersetCard_sum_mean hnN.le]; dsimp only [mS]; ring
  have hsupp : ∀ᵐ A ∂μX, A ∈ P := by
    rw [ae_iff]
    exact (uniformOn_eq_zero_iff P.finite_toSet).2 (Set.inter_compl_self _)
  have hX0_ae : X0 =ᵐ[μX] fun A ↦ (∑ i ∈ A, S i) - ∫ B, (∑ i ∈ B, S i) ∂μX := by
    filter_upwards [hsupp] with A hA
    have hcard : (A.card : ℝ) = n := by exact_mod_cast (Finset.mem_powersetCard.mp hA).2
    rw [hX_mean]
    simp only [X0, S0, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hX0_mean : ∫ A, X0 A ∂μX = 0 := by
    rw [powersetCard_sum_mean hnN.le, hS0_sum, mul_zero]
  have hX0_var_eq : ∫ A, X0 A ^ 2 ∂μX =
      Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i; μX] := by
    have hcong := integral_congr_ae (hX0_ae.fun_comp (fun x : ℝ ↦ x ^ 2))
    simp only [Function.comp_def] at hcong
    rw [hcong, ← variance_eq_integral Measurable.of_discrete.aemeasurable]
  have hX0_var_pos : 0 < ∫ A, X0 A ^ 2 ∂μX := hX0_var_eq ▸ hvar
  have hS0_sq_pos : 0 < ∑ i : Fin N, S0 i ^ 2 := by
    have hv := powersetCard_sum_variance hnN.le hN2 S0
    rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hX0_mean] at hv
    simp only [hS0_sum, zero_div, sub_zero] at hv
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hNn_pos : (0 : ℝ) < (N : ℝ) - n := by
      have : (n : ℝ) < N := by exact_mod_cast hnN
      linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hfac_pos : 0 < ((n : ℝ) * ((N : ℝ) - n)) / ((N : ℝ) * ((N : ℝ) - 1)) := by positivity
    rw [hv] at hX0_var_pos
    exact pos_of_mul_pos_right hX0_var_pos hfac_pos.le
  have hprob_eq : μX.real {A | 0 < X0 A} =
      μX.real {A | ∫ B, (∑ i ∈ B, S i) ∂μX < ∑ i ∈ A, S i} := by
    have hset_ae : ({A | 0 < X0 A} : Set (Finset (Fin N))) =ᵐ[μX]
        {A | ∫ B, (∑ i ∈ B, S i) ∂μX < ∑ i ∈ A, S i} := by
      filter_upwards [hX0_ae] with A hA
      simp only [hA, sub_pos]
    rw [measureReal_def, measure_congr hset_ae, ← measureReal_def]
  have hratio_wor := withoutReplacement_fourth_moment_ratio_le hn1 hnN S0 hS0_sum hS0_sq_pos
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let μY := Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Y : Fin n → (Fin n → Fin N) → ℝ := fun k σ ↦ S0 (σ k)
  have hind : iIndepFun Y μY :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
      (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ S0) fun _ ↦ Measurable.of_discrete
  have hY_m := pi_uniformOn_sum_moments (n := n) (by omega : 0 < N) S0 hS0_sum
  have hY_var_pos : 0 < ∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [hY_m.2]; positivity
  have hY_ind_mean : ∀ k : Fin n, ∫ σ, Y k σ ∂μY = 0 := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) k
    have hS0_int : ∫ x : Fin N, S0 x ∂uniformOn (Set.univ : Set (Fin N)) = 0 := by
      rw [show (Set.univ : Set (Fin N)) = ((Finset.univ : Finset (Fin N)) : Set _)
          from Finset.coe_univ.symm,
        integral_uniformOn_finset, Finset.card_fin, hS0_sum, zero_div]
    change ∫ σ, S0 (Function.eval k σ) ∂μY = 0
    rw [← integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hmp.map_eq, hS0_int]
  have hratio_iid := fourth_moment_ratio_iid_sum_le hind
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    hY_ind_mean (fun k ↦ Eventually.of_forall fun σ ↦ hS0_bd (σ k)) Finset.univ hY_var_pos
  have hvar_le : ∫ A, X0 A ^ 2 ∂μX ≤ ∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY := by
    have h1 : ∫ A, X0 A ^ 2 ∂μX =
        (((N : ℝ) - n) / ((N : ℝ) - 1)) * ∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY := by
      have hv := powersetCard_sum_variance hnN.le hN2 S0
      rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hX0_mean] at hv
      simp only [hS0_sum, zero_div, sub_zero] at hv
      rw [hv, hY_m.2]
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        linarith
      field_simp [hN_pos.ne', hN1_pos.ne']
    rw [h1]
    refine mul_le_of_le_one_left hY_var_pos.le ?_
    have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    rw [div_le_one hN1_pos]
    linarith
  have hinv_le : 1 / ∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY ≤ 1 / ∫ A, X0 A ^ 2 ∂μX :=
    one_div_le_one_div_of_le hX0_var_pos hvar_le
  have hfactor_le : (((N : ℝ) - 1) / ((N : ℝ) - n)) ^ 2 ≤ 4 := by
    have hNn_pos : (0 : ℝ) < (N : ℝ) - n := by
      have : (n : ℝ) < N := by exact_mod_cast hnN
      linarith
    have hleR : (N : ℝ) - 1 ≤ 2 * ((N : ℝ) - n) := by
      have h2n : 2 * (n : ℝ) ≤ N := by exact_mod_cast hle
      linarith
    have hdiv : ((N : ℝ) - 1) / ((N : ℝ) - n) ≤ 2 := (div_le_iff₀ hNn_pos).2 hleR
    have hnn : 0 ≤ ((N : ℝ) - 1) / ((N : ℝ) - n) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))) hNn_pos.le
    nlinarith
  have hY_ratio_nn : 0 ≤ (∫ σ, (∑ k : Fin n, Y k σ) ^ 4 ∂μY) /
      (∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY) ^ 2 :=
    div_nonneg (integral_nonneg fun _ ↦ by positivity) (sq_nonneg _)
  have hratio_le : (∫ A, X0 A ^ 4 ∂μX) / (∫ A, X0 A ^ 2 ∂μX) ^ 2 ≤
      12 + 4 / Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i; μX] := by
    calc
      (∫ A, X0 A ^ 4 ∂μX) / (∫ A, X0 A ^ 2 ∂μX) ^ 2
          ≤ (((N : ℝ) - 1) / ((N : ℝ) - n)) ^ 2 *
              ((∫ σ, (∑ k : Fin n, Y k σ) ^ 4 ∂μY) /
                (∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY) ^ 2) := hratio_wor
      _ ≤ 4 * (3 + 1 / ∫ σ, (∑ k : Fin n, Y k σ) ^ 2 ∂μY) :=
            mul_le_mul hfactor_le hratio_iid hY_ratio_nn (by norm_num)
      _ ≤ 4 * (3 + 1 / ∫ A, X0 A ^ 2 ∂μX) := by gcongr
      _ = 12 + 4 / Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i; μX] := by
            rw [hX0_var_eq]; ring
  have hratio_pos : 0 < (∫ A, X0 A ^ 4 ∂μX) / (∫ A, X0 A ^ 2 ∂μX) ^ 2 :=
    div_pos (lt_of_lt_of_le (sq_pos_of_pos hX0_var_pos)
      (sq_integral_sq_le_integral_pow_four MemLp.of_discrete)) (sq_pos_of_pos hX0_var_pos)
  have hanti := measureReal_gt_zero_ge_fourth_moment_ratio
    (MemLp.of_discrete (μ := μX) (f := X0)) hX0_mean hX0_var_pos
  have hdiv := div_le_div_of_nonneg_left sqrt_three_bound_pos.le hratio_pos hratio_le
  rw [hprob_eq] at hanti
  exact hdiv.trans hanti

/-- **Without-replacement exceeds-mean probability lower bound**: for any `[0, 1]`-valued
population `S : Fin N → ℝ` and sample size `1 ≤ n < N`, if the size-`n` subset sum `X` has
strictly positive variance under `uniformOn (Finset.univ.powersetCard n)`, then
`(2 * √3 - 3) / (12 + 4 / Var[X]) ≤ P(X > E[X])`. -/
theorem withoutReplacement_sum_gt_mean_prob_ge {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    {S : Fin N → ℝ} (hS : ∀ i : Fin N, S i ∈ Set.Icc (0 : ℝ) 1)
    (hvar : 0 < Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i;
      uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)]) :
    (2 * Real.sqrt 3 - 3) /
        (12 + 4 / Var[fun A : Finset (Fin N) ↦ ∑ i ∈ A, S i;
          uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)]) ≤
      (uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)).real
        {A | ∫ B, (∑ i ∈ B, S i) ∂uniformOn
          (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _) <
            ∑ i ∈ A, S i} := by
  by_cases hle : 2 * n ≤ N
  · exact withoutReplacement_sum_gt_mean_prob_ge_half hn1 hnN hle hS hvar
  · have hn'1 : 1 ≤ N - n := by omega
    have hn'N : N - n < N := by omega
    have hle' : 2 * (N - n) ≤ N := by omega
    let S' : Fin N → ℝ := fun i ↦ 1 - S i
    have hS' : ∀ i : Fin N, S' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨by linarith [(hS i).2], by linarith [(hS i).1]⟩
    let Pn := (Finset.univ : Finset (Fin N)).powersetCard n
    let Pc := (Finset.univ : Finset (Fin N)).powersetCard (N - n)
    let μn := uniformOn (Pn : Set (Finset (Fin N)))
    let μc := uniformOn (Pc : Set (Finset (Fin N)))
    have hcard_eq : Pc.card = Pn.card := by
      simp only [Pc, Pn, Finset.card_powersetCard, Finset.card_fin]
      exact Nat.choose_symm hnN.le
    have hsum_compl (g : Finset (Fin N) → ℝ) :
        ∑ B ∈ Pc, g B = ∑ A ∈ Pn, g Aᶜ :=
      (Finset.sum_nbij (fun A : Finset (Fin N) ↦ Aᶜ)
        (fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2]⟩)
        (fun _ _ _ _ h ↦ compl_injective h)
        (fun B hB ↦ ⟨Bᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          have hc : (Bᶜ).card = N - (N - n) := by
            rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hB).2]
          omega⟩, compl_compl B⟩)
        (fun _ _ ↦ rfl)).symm
    have hsum_S' (A : Finset (Fin N)) (hA : A ∈ Pn) :
        ∑ i ∈ Aᶜ, S' i = ((N - n : ℕ) : ℝ) - ∑ j : Fin N, S j + ∑ i ∈ A, S i := by
      have hcardA : A.card = n := (Finset.mem_powersetCard.mp hA).2
      have hsplit := Finset.sum_add_sum_compl A S
      have hc : (Aᶜ).card = N - n := by rw [Finset.card_compl, Fintype.card_fin, hcardA]
      simp only [S', Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
      linarith
    have hmean_eq : ∫ B, (∑ i ∈ B, S' i) ∂μc =
        ((N - n : ℕ) : ℝ) - ∑ j : Fin N, S j + ∫ A, (∑ i ∈ A, S i) ∂μn := by
      rw [integral_uniformOn_finset, integral_uniformOn_finset, hsum_compl, hcard_eq]
      have hcong : ∑ A ∈ Pn, ∑ i ∈ Aᶜ, S' i =
          ∑ A ∈ Pn, (((N - n : ℕ) : ℝ) - ∑ j : Fin N, S j + ∑ i ∈ A, S i) :=
        Finset.sum_congr rfl fun A hA ↦ hsum_S' A hA
      rw [hcong, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hPn_pos : (0 : ℝ) < Pn.card := Nat.cast_pos.mpr
        (by rw [Finset.card_powersetCard, Finset.card_fin]; exact Nat.choose_pos hnN.le)
      field_simp [hPn_pos.ne']
    have hdiff_eq : ∀ A ∈ Pn,
        (∑ i ∈ Aᶜ, S' i) - ∫ B, (∑ i ∈ B, S' i) ∂μc =
          (∑ i ∈ A, S i) - ∫ B, (∑ i ∈ B, S i) ∂μn := fun A hA ↦ by
      rw [hsum_S' A hA, hmean_eq]; ring
    have hvar_eq : Var[fun B ↦ ∑ i ∈ B, S' i; μc] = Var[fun A ↦ ∑ i ∈ A, S i; μn] := by
      rw [variance_uniformOn_finset, variance_uniformOn_finset, hsum_compl, hcard_eq]
      congr 1
      refine Finset.sum_congr rfl fun A hA ↦ congrArg (· ^ 2) ?_
      have hc : (∑ y ∈ Pc, ∑ i ∈ y, S' i) / (Pn.card : ℝ) = ∫ B, (∑ i ∈ B, S' i) ∂μc := by
        rw [← hcard_eq, ← integral_uniformOn_finset Pc]
      have hn' : (∑ y ∈ Pn, ∑ i ∈ y, S i) / (Pn.card : ℝ) = ∫ B, (∑ i ∈ B, S i) ∂μn := by
        rw [← integral_uniformOn_finset Pn]
      rw [hc, hn']
      exact hdiff_eq A hA
    have hPc_ne : Pc.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
    have hPn_ne : Pn.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hnN.le)
    have hprob_eq : μc.real {B | ∫ B', (∑ i ∈ B', S' i) ∂μc < ∑ i ∈ B, S' i} =
        μn.real {A | ∫ B', (∑ i ∈ B', S i) ∂μn < ∑ i ∈ A, S i} := by
      classical
      change (uniformOn (Pc : Set (Finset (Fin N)))).real _ =
        (uniformOn (Pn : Set (Finset (Fin N)))).real _
      rw [measureReal_uniformOn_finset_filter Pc hPc_ne,
        measureReal_uniformOn_finset_filter Pn hPn_ne, hcard_eq]
      congr 1
      exact_mod_cast (Finset.card_bij (fun B _ ↦ Bᶜ) (fun B hB ↦ by
          rw [Finset.mem_filter] at hB ⊢
          have hAc : Bᶜ ∈ Pn := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have hc : (Bᶜ).card = N - (N - n) := by
              rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hB.1).2]
            omega⟩
          refine ⟨hAc, ?_⟩
          have hd := hdiff_eq Bᶜ hAc
          rw [compl_compl] at hd
          linarith [hB.2])
        (fun _ _ _ _ h ↦ compl_injective h)
        (fun A hA ↦ by
          rw [Finset.mem_filter] at hA
          have hBc : Aᶜ ∈ Pc := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hA.1).2]⟩
          refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨hBc, ?_⟩, compl_compl A⟩
          linarith [hdiff_eq A hA.1, hA.2]))
    have hres := withoutReplacement_sum_gt_mean_prob_ge_half hn'1 hn'N hle' hS'
      (by simpa [μc, Pc] using hvar_eq ▸ hvar)
    simpa [μc, Pc, μn, Pn, hvar_eq, hprob_eq] using hres

/-- **Unconditional without-replacement exceeds-mean-minus-one bound**: for EVERY `[0, 1]`-valued
population `S : Fin N → ℝ` and EVERY sample size `n ≤ N` (including `n = 0`, `n = N`, and zero
variance), `(2 * √3 - 3) / 13 ≤ P(X > E[X] - 1)` under `uniformOn (Finset.univ.powersetCard n)`. -/
theorem withoutReplacement_sum_gt_mean_sub_one_prob_ge {N n : ℕ} (hn : n ≤ N)
    {S : Fin N → ℝ} (hS : ∀ i : Fin N, S i ∈ Set.Icc (0 : ℝ) 1) :
    (2 * Real.sqrt 3 - 3) / 13 ≤
      (uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)).real
        {A | ∫ B, (∑ i ∈ B, S i) ∂uniformOn
          (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _) - 1 <
            ∑ i ∈ A, S i} := by
  let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard n
  let μ : Measure (Finset (Fin N)) := uniformOn (P : Set (Finset (Fin N)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn P.finite_toSet
    (Finset.coe_nonempty.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hn)))
  let X : Finset (Fin N) → ℝ := fun A ↦ ∑ i ∈ A, S i
  have h13_le : (2 * Real.sqrt 3 - 3) / 13 ≤ 1 / 5 := by
    have hsq : Real.sqrt 3 ≤ 7 / 4 := by
      have : Real.sqrt 3 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  by_cases hvar4 : 4 ≤ Var[X; μ]
  · have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hP : P = {∅} := by simp [P]
        have hv0 : Var[X; μ] = 0 := by
          rw [show μ = uniformOn (({∅} : Finset (Finset (Fin N))) : Set _) by simp [μ, hP],
            variance_uniformOn_finset]
          simp
        linarith
      · exact hn_pos
    have hnN : n < N := by
      rcases eq_or_lt_of_le hn with rfl | hn_lt
      · have hP : P = {Finset.univ} := by
          ext A
          simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun h ↦ Finset.eq_univ_of_card A (by simpa using h), fun h ↦ by simp [h]⟩
        have hv0 : Var[X; μ] = 0 := by
          rw [show μ = uniformOn (({Finset.univ} : Finset (Finset (Fin n))) : Set _)
              by dsimp only [μ]; rw [hP], variance_uniformOn_finset]
          simp
        linarith
      · exact hn_lt
    have hvar_pos : 0 < Var[X; μ] := by linarith
    have hbase := withoutReplacement_sum_gt_mean_prob_ge hn1 hnN hS hvar_pos
    have hden : 12 + 4 / Var[X; μ] ≤ 13 := by
      have : 4 / Var[X; μ] ≤ 1 := (div_le_one hvar_pos).2 hvar4
      linarith
    have hmono : (2 * Real.sqrt 3 - 3) / 13 ≤
        (2 * Real.sqrt 3 - 3) / (12 + 4 / Var[X; μ]) :=
      div_le_div_of_nonneg_left sqrt_three_bound_pos.le (by positivity) hden
    have hsub : μ.real {A | ∫ B, X B ∂μ < X A} ≤ μ.real {A | ∫ B, X B ∂μ - 1 < X A} :=
      measureReal_mono (fun A (hA : A ∈ {A | _}) ↦ by
        change ∫ B, X B ∂μ - 1 < X A; simp only [Set.mem_ofPred_eq] at hA; linarith)
        (measure_ne_top μ _)
    exact hmono.trans (hbase.trans hsub)
  · have hvar_lt : Var[X; μ] < 4 := lt_of_not_ge hvar4
    have hcan := measureReal_sub_integral_ge_le_variance_div (μ := μ) (X := -X)
      MemLp.of_discrete zero_lt_one
    have hset : {A | 1 ≤ (-X) A - ∫ B, (-X) B ∂μ} = {A | ∫ B, X B ∂μ - 1 < X A}ᶜ := by
      ext A
      simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg, Set.mem_compl_iff, not_lt]
      constructor <;> intro h <;> linarith
    rw [hset, variance_neg, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hcan
    have hden : 0 < Var[X; μ] + 1 ^ 2 :=
      add_pos_of_nonneg_of_pos (variance_nonneg X μ) (by norm_num)
    have h5 : (1 / 5 : ℝ) ≤ 1 - Var[X; μ] / (Var[X; μ] + 1 ^ 2) := by
      rw [one_sub_div hden.ne', one_div, le_div_iff₀ hden]
      linarith
    exact h13_le.trans (h5.trans (by linarith))

/-- Concrete numerical corollary of `withoutReplacement_sum_gt_mean_sub_one_prob_ge`: for every
`[0, 1]`-valued population `S : Fin N → ℝ` and `n ≤ N`, `357 / 10000 < P(X > E[X] - 1)`. -/
theorem withoutReplacement_sum_gt_mean_sub_one_prob_gt {N n : ℕ} (hn : n ≤ N)
    {S : Fin N → ℝ} (hS : ∀ i : Fin N, S i ∈ Set.Icc (0 : ℝ) 1) :
    (357 : ℝ) / 10000 <
      (uniformOn (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _)).real
        {A | ∫ B, (∑ i ∈ B, S i) ∂uniformOn
          (((Finset.univ : Finset (Fin N)).powersetCard n : Finset _) : Set _) - 1 <
            ∑ i ∈ A, S i} :=
  sqrt_three_const_gt.trans_le (withoutReplacement_sum_gt_mean_sub_one_prob_ge hn hS)

end WithoutReplacementExceedsMean

/-! ### 4. Concrete `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `measureReal_gt_zero_ge_fourth_moment_ratio` on the nontrivial
probability space `Bool` with uniform measure: the Rademacher variable `X b = ±1` has mean `0`,
second and fourth moments `1`, and `P(X > 0) = 1 / 2 ≥ 2 * √3 - 3`. -/
theorem exists_fourth_moment_ratio_witness :
    let μ : Measure Bool := uniformOn (Set.univ : Set Bool)
    let X : Bool → ℝ := fun b ↦ if b then 1 else -1
    Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      ∫ b, X b ∂μ = 0 ∧
      0 < ∫ b, X b ^ 2 ∂μ ∧
      (2 * Real.sqrt 3 - 3) / ((∫ b, X b ^ 4 ∂μ) / (∫ b, X b ^ 2 ∂μ) ^ 2) ≤
        μ.real {b | 0 < X b} ∧
      μ.real {b | 0 < X b} = 1 / 2 := by
  let μ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h_int (g : Bool → ℝ) : ∫ b, g b ∂μ = (g true + g false) / 2 := by
    dsimp only [μ]
    rw [← Finset.coe_univ, integral_uniformOn_finset, Fintype.sum_bool, Finset.card_univ,
      Fintype.card_bool]
    norm_num
  have hmean : ∫ b, X b ∂μ = 0 := by rw [h_int]; norm_num [X]
  have hsq : ∫ b, X b ^ 2 ∂μ = 1 := by rw [h_int]; norm_num [X]
  have hfour : ∫ b, X b ^ 4 ∂μ = 1 := by rw [h_int]; norm_num [X]
  have hprob : μ.real {b | 0 < X b} = 1 / 2 := by
    dsimp only [μ]
    rw [← Finset.coe_univ, measureReal_uniformOn_finset_filter _ Finset.univ_nonempty]
    have hfilt : (Finset.univ : Finset Bool).filter (fun b ↦ 0 < X b) = {true} := by
      ext b; cases b <;> simp [X]
    rw [hfilt, Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
    norm_num
  have hanti := measureReal_gt_zero_ge_fourth_moment_ratio
    (MemLp.of_discrete (μ := μ) (f := X)) hmean (by rw [hsq]; exact zero_lt_one)
  exact ⟨inferInstance, inferInstance, hmean, by rw [hsq]; exact zero_lt_one, hanti, hprob⟩

/-- Non-vacuity witness for without-replacement exceeds-mean bounds on `Fin 2` (`N = 2, n = 1,
S = ![1, 0]`): `Var[X] = 1 / 4 > 0` and `P(X > E[X]) = 1 / 2`, strictly exceeding both
`(2 * √3 - 3) / (12 + 4 / Var[X])` and `(2 * √3 - 3) / 13`. -/
theorem exists_withoutReplacement_exceeds_mean_witness :
    let S : Fin 2 → ℝ := ![1, 0]
    let μ := uniformOn (((Finset.univ : Finset (Fin 2)).powersetCard 1 : Finset _) : Set _)
    (∀ i : Fin 2, S i ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < Var[fun A ↦ ∑ i ∈ A, S i; μ] ∧
      (2 * Real.sqrt 3 - 3) / (12 + 4 / Var[fun A ↦ ∑ i ∈ A, S i; μ]) <
        μ.real {A | ∫ B, (∑ i ∈ B, S i) ∂μ < ∑ i ∈ A, S i} ∧
      (2 * Real.sqrt 3 - 3) / 13 <
        μ.real {A | ∫ B, (∑ i ∈ B, S i) ∂μ - 1 < ∑ i ∈ A, S i} := by
  let S : Fin 2 → ℝ := ![1, 0]
  let P : Finset (Finset (Fin 2)) := (Finset.univ : Finset (Fin 2)).powersetCard 1
  let μ : Measure (Finset (Fin 2)) := uniformOn (P : Set (Finset (Fin 2)))
  have hS : ∀ i : Fin 2, S i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [S]
  have hmean : ∫ B, (∑ i ∈ B, S i) ∂μ = 1 / 2 := by
    rw [powersetCard_sum_mean (by decide : 1 ≤ 2), Fin.sum_univ_two]; norm_num [S]
  have hvar : Var[fun A ↦ ∑ i ∈ A, S i; μ] = 1 / 4 := by
    rw [powersetCard_sum_variance (by decide : 1 ≤ 2) (by decide : 2 ≤ 2), Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [S]
  have hP_eq : P = {{0}, {1}} := by decide
  have hP_ne : P.Nonempty := by rw [hP_eq]; simp
  have hset1 : P.filter (fun A ↦ (1 / 2 : ℝ) < ∑ i ∈ A, S i) = {{0}} := by
    rw [hP_eq]; ext A
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · simp [S] at h; norm_num at h
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [S]; norm_num⟩
  have hset2 : P.filter (fun A ↦ (1 / 2 : ℝ) - 1 < ∑ i ∈ A, S i) = P := by
    rw [hP_eq]; ext A
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> simp [S] <;> norm_num
  have hprob1 : μ.real {A | ∫ B, (∑ i ∈ B, S i) ∂μ < ∑ i ∈ A, S i} = 1 / 2 := by
    rw [hmean]
    change (uniformOn (P : Set (Finset (Fin 2)))).real {A | (1 / 2 : ℝ) < ∑ i ∈ A, S i} = _
    rw [measureReal_uniformOn_finset_filter P hP_ne, hset1, hP_eq]
    norm_num
  have hprob2 : μ.real {A | ∫ B, (∑ i ∈ B, S i) ∂μ - 1 < ∑ i ∈ A, S i} = 1 := by
    rw [hmean]
    change (uniformOn (P : Set (Finset (Fin 2)))).real {A | (1 / 2 : ℝ) - 1 < ∑ i ∈ A, S i} = _
    rw [measureReal_uniformOn_finset_filter P hP_ne, hset2, hP_eq]
    norm_num
  have hsq : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  refine ⟨hS, by rw [hvar]; norm_num, ?_, ?_⟩
  · rw [hvar, hprob1]; linarith
  · rw [hprob2]; linarith

end Witnesses

end ProbabilityTheory
