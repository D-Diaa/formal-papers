/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.Analysis.BanachLocalTheory.Kahane

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rademacher Type and Cotype of `lp` and `Lp` Spaces

Optimal Rademacher type `min p 2` and cotype `max p 2` for discrete `lp` spaces and
measure-theoretic `MeasureTheory.Lp` spaces (`1 ≤ p < ∞`), together with non-vacuity on
`Lp ℝ p volume` over `unitInterval` and negative sharpness witnesses (`ℓ¹` failing type `2` and
`ℓ^∞` failing cotype `2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Analysis.SequenceSpace.lp_hasRademacherType_min_two`: `lp (fun _ : κ ↦ 𝕜) p` has
  Rademacher type `min p 2` for `1 ≤ p < ∞`.
* `PaperLib.Analysis.SequenceSpace.lp_hasRademacherCotype_max_two`: `lp (fun _ : κ ↦ 𝕜) p` has
  Rademacher cotype `max p 2` for `1 ≤ p < ∞`.
* `PaperLib.Analysis.SequenceSpace.Lp_hasRademacherType_min_two`: `MeasureTheory.Lp 𝕜 p μ` has
  Rademacher type `min p 2` for `1 ≤ p < ∞`.
* `PaperLib.Analysis.SequenceSpace.Lp_hasRademacherCotype_max_two`: `MeasureTheory.Lp 𝕜 p μ` has
  Rademacher cotype `max p 2` for `1 ≤ p < ∞`.
* `PaperLib.Analysis.SequenceSpace.not_hasRademacherType_lp_one_two`: `ℓ¹(ℕ, ℝ)` does not have
  Rademacher type `2`.
* `PaperLib.Analysis.SequenceSpace.not_hasRademacherCotype_lp_top_two`: `ℓ^∞(ℕ, ℝ)` does not have
  Rademacher cotype `2`.

## References

* B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et propriétés
  géométriques des espaces de Banach*, Studia Math. 58 (1976), 45–90, DOI `10.4064/sm-58-1-45-90`.
* U. Haagerup, *The best constants in the Khintchine inequality*, Studia Math. 70 (1981), 231–283,
  DOI `10.4064/sm-70-3-231-283`.
* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), 583–595, DOI `10.4064/sm-44-6-583-595`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Springer (1979),
  DOI `10.1007/978-3-662-35347-9`.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991),
  DOI `10.1007/978-3-642-20212-4`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace PaperLib.Analysis.SequenceSpace

open PaperLib.BanachLocalTheory

section LpAndBochnerTypeCotype

private lemma piLp_norm_le_of_exponent_le' {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {p₁ p₂ : ℝ≥0∞} (hp₁ : p₁ ≠ 0) (hp₁₂ : p₁ ≤ p₂)
    (x : ∀ i, G i) : ‖WithLp.toLp p₂ x‖ ≤ ‖WithLp.toLp p₁ x‖ := by
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [PiLp.norm_nonneg']
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · rw [PiLp.norm_eq_ciSup]
    · have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
      refine ciSup_le fun i ↦ (Real.rpow_le_rpow_iff (norm_nonneg _)
        (PiLp.norm_nonneg' _) hp₁_pos).1 ?_
      rw [PiLp.norm_rpow_eq_sum hp₁_pos]
      exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  · have hp₁_top : p₁ ≠ ∞ := ne_top_of_le_ne_top hp₂_top hp₁₂
    have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
    have hp₁₂' : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂_top hp₁₂
    have hp₂_pos : 0 < p₂.toReal := hp₁_pos.trans_le hp₁₂'
    set N₁ := ‖WithLp.toLp p₁ x‖
    have hN₁_nn : 0 ≤ N₁ := PiLp.norm_nonneg' _
    have hN₁_pow : ∑ i : ι, ‖x i‖ ^ p₁.toReal = N₁ ^ p₁.toReal :=
      (PiLp.norm_rpow_eq_sum hp₁_pos (WithLp.toLp p₁ x)).symm
    have hle_coord (i : ι) : ‖x i‖ ≤ N₁ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hp₁_pos).1
        (hN₁_pow ▸ single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ p₂.toReal = t ^ (p₂.toReal - p₁.toReal) * t ^ p₁.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hp₂_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hN₁_nn hp₂_pos).1 ?_
    rw [PiLp.norm_rpow_eq_sum hp₂_pos]
    calc ∑ i : ι, ‖(WithLp.toLp p₂ x).ofLp i‖ ^ p₂.toReal
        ≤ ∑ i : ι, N₁ ^ (p₂.toReal - p₁.toReal) * ‖x i‖ ^ p₁.toReal := by
          refine sum_le_sum fun i _ ↦ ?_
          change ‖x i‖ ^ p₂.toReal ≤ _; rw [hsplit _ (norm_nonneg _)]; gcongr; exact hle_coord i
      _ = N₁ ^ p₂.toReal := by rw [← mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

private lemma finset_sum_rpow_le_rpow_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℝ) (hu : ∀ i k, 0 ≤ u i k) {r : ℝ} (hr : 1 ≤ r) :
    (∑ k ∈ t, (∑ i ∈ s, u i k) ^ r) ^ (1 / r) ≤ ∑ i ∈ s, (∑ k ∈ t, u i k ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | cons i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_cons]
    have hmink := Real.Lp_add_le_of_nonneg (s := t) (g := fun k ↦ ∑ i ∈ s', u i k) hr
      (fun k _ ↦ hu i₀ k) (fun k _ ↦ sum_nonneg fun i _ ↦ hu i k)
    exact hmink.trans (add_le_add le_rfl ih)

private lemma scalar_rademacherMoment_rpow_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {q : ℝ} (hq : 2 ≤ q) (a : Fin n → 𝕜) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • a i‖ ^ q) ≤
      khintchineUpperConst q ^ q * (∑ i : Fin n, ‖a i‖ ^ 2) ^ (q / 2) := by
  have hq_pos : 0 < q := by linarith
  have hCpos : 0 < khintchineUpperConst q := khintchineUpperConst_pos q
  have hk := (khintchine_rademacher_lpEquivalence (one_le_two.trans hq) a).2.2.2
  have hpow := Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg _ _) hk hq_pos.le
  rw [TauCeti.rademacherMoment_rpow q, Real.mul_rpow hCpos.le (PiLp.norm_nonneg' _),
    PiLp.norm_eq_sum two_pos, ENNReal.toReal_ofNat,
    ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity), one_div_mul_eq_div] at hpow
  simpa [Real.rpow_two] using hpow

private lemma scalar_l2_norm_rpow_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {q : ℝ} (hq : 1 ≤ q) (a : Fin n → 𝕜) :
    ‖WithLp.toLp 2 a‖ ^ q ≤ √3 ^ q * 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • a i‖ ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hsqrt3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h1 := by
    simpa [khintchineLowerConst_of_lt_two (by norm_num : (1 : ℝ) < 2)] using
      (khintchine_rademacher_lpEquivalence (le_rfl : (1 : ℝ) ≤ 1) a).2.2.1
  rw [inv_mul_le_iff₀ hsqrt3] at h1
  have hq1 := h1.trans (mul_le_mul_of_nonneg_left
    (TauCeti.rademacherMoment_mono_exponent zero_lt_one hq _) hsqrt3.le)
  have hpow := Real.rpow_le_rpow (PiLp.norm_nonneg' _) hq1 hq_pos.le
  rwa [Real.mul_rpow hsqrt3.le (TauCeti.rademacherMoment_nonneg _ _),
    TauCeti.rademacherMoment_rpow q] at hpow

private def lpTruncAdd {κ 𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} (s : Finset κ) :
    lp (fun _ : κ ↦ 𝕜) p →+ PiLp p (fun _ : s ↦ 𝕜) where
  toFun x := WithLp.toLp p (fun j : s ↦ x j.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma lpTruncAdd_sum_units_apply {κ 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (s : Finset κ) {n : ℕ} (y : Fin n → lp (fun _ : κ ↦ 𝕜) p) (ε : Fin n → ℤˣ) (k : s) :
    (∑ i : Fin n, ε i • lpTruncAdd s (y i)).ofLp k = ∑ i : Fin n, ε i • (y i) k.1 := by
  have hmap : ∑ i : Fin n, ε i • lpTruncAdd s (y i) = lpTruncAdd s (∑ i : Fin n, ε i • y i) := by
    simp [map_sum, Units.smul_def, map_zsmul]
  rw [hmap]
  change (∑ i : Fin n, ε i • y i) k.1 = ∑ i : Fin n, ε i • (y i) k.1
  let evalK : lp (fun _ : κ ↦ 𝕜) p →+ 𝕜 :=
    { toFun := fun f ↦ f k.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change evalK (∑ i : Fin n, ε i • y i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]; rfl

private lemma lpTrunc_norm_rpow {κ 𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (s : Finset κ) (x : lp (fun _ : κ ↦ 𝕜) p) :
    ‖lpTruncAdd s x‖ ^ p.toReal = ∑ k ∈ s, ‖x k‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  exact (PiLp.norm_rpow_eq_sum hp_pos _).trans (Finset.sum_attach s fun k ↦ ‖x k‖ ^ p.toReal)

private lemma lpTrunc_norm_le {κ 𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (s : Finset κ) (x : lp (fun _ : κ ↦ 𝕜) p) :
    ‖lpTruncAdd s x‖ ≤ ‖x‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).1 ?_
  rw [lpTrunc_norm_rpow hp]; exact lp.sum_rpow_le_norm_rpow hp_pos x s

private lemma tendsto_lpTrunc_norm {κ 𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (x : lp (fun _ : κ ↦ 𝕜) p) :
    Tendsto (fun s : Finset κ ↦ ‖lpTruncAdd s x‖) atTop (𝓝 ‖x‖) := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsum : Tendsto (fun s : Finset κ ↦ ∑ k ∈ s,
    ‖x k‖ ^ p.toReal) atTop (𝓝 (‖x‖ ^ p.toReal)) := by
    rw [lp.norm_rpow_eq_tsum hp_pos]; exact (lp.memℓp x).summable hp_pos |>.hasSum
  have htend : Tendsto (fun s : Finset κ ↦ ‖lpTruncAdd s x‖ ^ p.toReal)
      atTop (𝓝 (‖x‖ ^ p.toReal)) := hsum.congr fun s ↦ (lpTrunc_norm_rpow hp s x).symm
  have hcont := (Real.continuousAt_rpow_const (‖x‖ ^ p.toReal) (1 / p.toReal)
    (Or.inr (one_div_nonneg.2 hp_pos.le))).tendsto.comp htend
  have h1 : (‖x‖ ^ p.toReal) ^ (1 / p.toReal) = ‖x‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine (h1 ▸ hcont).congr fun s ↦ ?_
  dsimp; rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma tendsto_rademacherSecondMoment_lpTrunc {κ 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {n : ℕ} (y : Fin n → lp (fun _ : κ ↦ 𝕜) p) :
    Tendsto (fun s : Finset κ ↦ TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)))
      atTop (𝓝 (TauCeti.rademacherSecondMoment y)) := by
  have hsq : Tendsto (fun s : Finset κ ↦
      TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ^ 2)
      atTop (𝓝 (TauCeti.rademacherSecondMoment y ^ 2)) := by
    simp_rw [TauCeti.rademacherSecondMoment_sq, Fintype.expect_eq_sum_div_card]
    refine Tendsto.div_const (tendsto_finsetSum univ fun ε _ ↦ ?_) _
    have hmap (s : Finset κ) :
        ∑ i : Fin n, ε i • lpTruncAdd s (y i) =
          lpTruncAdd s (∑ i : Fin n, ε i • y i) := by
      simp [map_sum, Units.smul_def, map_zsmul]
    simp_rw [hmap]; exact (tendsto_lpTrunc_norm hp_top (∑ i : Fin n, ε i • y i)).pow 2
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_sq (TauCeti.rademacherSecondMoment_nonneg _)] at h
  exact h.congr fun s ↦ Real.sqrt_sq (TauCeti.rademacherSecondMoment_nonneg _)

/-- **Rademacher type `min p 2` for `lp (fun _ : κ ↦ 𝕜) p` (`1 ≤ p < ∞`)**. -/
theorem lp_hasRademacherType_min_two {κ 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : HasRademacherType (lp (fun _ : κ ↦ 𝕜) p) (min p 2) := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
  by_cases hp2 : p ≤ 2
  · -- Step 1: Regime `1 ≤ p ≤ 2` (type `p` with constant `1`).
    rw [min_eq_left hp2]; refine ⟨1, TauCeti.hasType_iff.2 fun n y ↦ ?_⟩
    rw [NNReal.coe_one, one_mul]
    have hle2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    have hs : 1 ≤ 2 / p.toReal := (one_le_div hp_pos).2 hle2
    have hpi (s : Finset κ) :
        TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ≤ ‖WithLp.toLp p y‖ := by
      refine (Real.rpow_le_rpow_iff (TauCeti.rademacherSecondMoment_nonneg _)
        (PiLp.norm_nonneg' _) hp_pos).1 ?_
      have hrpow (k : s) :
          TauCeti.rademacherSecondMoment (fun i ↦ (y i) k.1) ^ p.toReal ≤
            ∑ i : Fin n, ‖(y i) k.1‖ ^ p.toReal := by
        have h2 : TauCeti.rademacherSecondMoment (fun i ↦ (y i) k.1) ≤
            ‖WithLp.toLp 2 (fun i ↦ (y i) k.1)‖ := by
          simpa using TauCeti.hasType_iff.1 (TauCeti.hasType_two_of_innerProductSpace 𝕜 𝕜) n
            (fun i ↦ (y i) k.1)
        have ht : TauCeti.rademacherSecondMoment (fun i ↦ (y i) k.1) ≤
            ‖WithLp.toLp p (fun i ↦ (y i) k.1)‖ :=
          h2.trans (piLp_norm_le_of_exponent_le' hp_ne0 hp2 _)
        exact (Real.rpow_le_rpow (TauCeti.rademacherSecondMoment_nonneg _) ht hp_pos.le).trans_eq
          (PiLp.norm_rpow_eq_sum hp_pos _)
      have hlhs : TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ^ p.toReal =
          (𝔼 ε : Fin n → ℤˣ, (∑ k : s, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^
            (1 / (2 / p.toReal)) := by
        rw [TauCeti.rademacherSecondMoment_def, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (expect_nonneg fun _ _ ↦ sq_nonneg _),
          show (1 / 2 : ℝ) * p.toReal = 1 / (2 / p.toReal) by field_simp [hp_pos.ne']]
        congr 1; refine expect_congr rfl fun ε _ ↦ ?_
        calc ‖∑ i, ε i • lpTruncAdd s (y i)‖ ^ 2
            = (‖∑ i, ε i • lpTruncAdd s (y i)‖ ^ p.toReal) ^ (2 / p.toReal) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
          _ = (∑ k : s, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal) := by
              rw [PiLp.norm_rpow_eq_sum hp_pos]; simp_rw [lpTruncAdd_sum_units_apply]
      have hmink : (𝔼 ε : Fin n → ℤˣ,
          (∑ k : s, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ≤
          ∑ k : s, (𝔼 ε : Fin n → ℤˣ,
            (‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
        have hN : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
          Real.mul_rpow (inv_nonneg.2 hN.le) (sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
        have hrhs : ∑ k : s, (𝔼 ε : Fin n → ℤˣ,
              (‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) =
            ((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹) ^ (1 / (2 / p.toReal)) *
              ∑ k : s, (∑ ε : Fin n → ℤˣ,
                (‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
          rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
            Real.mul_rpow (inv_nonneg.2 hN.le) (sum_nonneg fun _ _ ↦ by positivity)]
        rw [hrhs]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact finset_sum_rpow_le_rpow_sum (univ : Finset s) (univ : Finset (Fin n → ℤˣ))
          (fun k ε ↦ ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) (fun _ _ ↦ by positivity) hs
      refine (hlhs ▸ hmink).trans ?_
      have hfib (k : s) : (𝔼 ε : Fin n → ℤˣ,
          (‖∑ i, ε i • (y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) =
          TauCeti.rademacherSecondMoment (fun i ↦ (y i) k.1) ^ p.toReal := by
        rw [TauCeti.rademacherSecondMoment_def, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (expect_nonneg fun _ _ ↦ sq_nonneg _),
          show 1 / (2 / p.toReal) = (1 / 2 : ℝ) * p.toReal by field_simp [hp_pos.ne']]
        congr 1; refine expect_congr rfl fun ε _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
      calc ∑ k : s, _ = ∑ k : s, TauCeti.rademacherSecondMoment (fun i ↦ (y i) k.1) ^ p.toReal :=
            sum_congr rfl fun k _ ↦ hfib k
        _ ≤ ∑ k : s, ∑ i : Fin n, ‖(y i) k.1‖ ^ p.toReal := sum_le_sum fun k _ ↦ hrpow k
        _ = ∑ i : Fin n, ∑ k : s, ‖(y i) k.1‖ ^ p.toReal := sum_comm
        _ = ∑ i : Fin n, ‖lpTruncAdd s (y i)‖ ^ p.toReal :=
            sum_congr rfl fun i _ ↦ (PiLp.norm_rpow_eq_sum hp_pos (lpTruncAdd s (y i))).symm
        _ ≤ ∑ i : Fin n, ‖y i‖ ^ p.toReal :=
            sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (lpTrunc_norm_le hp_top s (y i))
              hp_pos.le
        _ = ‖WithLp.toLp p y‖ ^ p.toReal := (PiLp.norm_rpow_eq_sum hp_pos (WithLp.toLp p y)).symm
    exact le_of_tendsto (tendsto_rademacherSecondMoment_lpTrunc hp_top y) (Eventually.of_forall hpi)
  · -- Step 2: Regime `2 < p < ∞` (type `2` with constant `khintchineUpperConst p.toReal`).
    push Not at hp2
    rw [min_eq_right hp2.le]
    have hge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    set C : ℝ := khintchineUpperConst p.toReal
    have hCpos : 0 < C := khintchineUpperConst_pos _
    refine ⟨Real.toNNReal C, TauCeti.hasType_iff.2 fun n y ↦ ?_⟩
    rw [Real.coe_toNNReal C hCpos.le]
    have hpi (s : Finset κ) :
        TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ≤ C * ‖WithLp.toLp 2 y‖ := by
      have hmono : TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ≤
          TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) := by
        rw [← TauCeti.rademacherMoment_two]
        exact TauCeti.rademacherMoment_mono_exponent two_pos hge2 _
      refine hmono.trans ((Real.rpow_le_rpow_iff (TauCeti.rademacherMoment_nonneg _ _)
        (mul_nonneg hCpos.le (PiLp.norm_nonneg' _)) hp_pos).1 ?_)
      have hlhs : TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ^ p.toReal =
          ∑ k : s, 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal := by
        rw [TauCeti.rademacherMoment_rpow p.toReal, ← expect_sum_comm]
        refine expect_congr rfl fun ε _ ↦ ?_
        rw [PiLp.norm_rpow_eq_sum hp_pos]; simp_rw [lpTruncAdd_sum_units_apply]
      have hmink : (∑ k : s, (∑ i : Fin n, ‖(y i) k.1‖ ^ 2) ^ (p.toReal / 2)) ^
          (1 / (p.toReal / 2)) ≤ ∑ i : Fin n, ‖y i‖ ^ 2 := by
        have hs : 1 ≤ p.toReal / 2 := (one_le_div two_pos).2 hge2
        refine (finset_sum_rpow_le_rpow_sum (univ : Finset (Fin n)) (univ : Finset s)
          (fun i k ↦ ‖(y i) k.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hs).trans (sum_le_sum fun i _ ↦ ?_)
        have hrpow : (∑ k : s, (‖(y i) k.1‖ ^ 2) ^ (p.toReal / 2)) ^ (1 / (p.toReal / 2)) =
            ‖lpTruncAdd s (y i)‖ ^ 2 := by
          have heq : ∑ k : s, (‖(y i) k.1‖ ^ 2) ^ (p.toReal / 2) =
              ‖lpTruncAdd s (y i)‖ ^ p.toReal := by
            rw [PiLp.norm_rpow_eq_sum hp_pos]; refine sum_congr rfl fun k _ ↦ ?_
            rw [← Real.rpow_natCast ‖(y i) k.1‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
              mul_div_cancel₀ _ two_ne_zero]; rfl
          rw [heq, ← Real.rpow_mul (norm_nonneg _),
            show p.toReal * (1 / (p.toReal / 2)) = 2 by field_simp [hp_pos.ne'], Real.rpow_two]
        rw [hrpow]; exact pow_le_pow_left₀ (norm_nonneg _) (lpTrunc_norm_le hp_top s (y i)) 2
      have hsum_nn : 0 ≤ ∑ k : s, (∑ i : Fin n, ‖(y i) k.1‖ ^ 2) ^ (p.toReal / 2) :=
        sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
      have hpow_mink := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmink
        (div_nonneg hp_pos.le zero_le_two)
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel (div_pos hp_pos two_pos).ne',
        Real.rpow_one] at hpow_mink
      calc TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ^ p.toReal
          ≤ C ^ p.toReal * ∑ k : s, (∑ i : Fin n, ‖(y i) k.1‖ ^ 2) ^ (p.toReal / 2) := by
            rw [hlhs, mul_sum]
            exact sum_le_sum fun k _ ↦ scalar_rademacherMoment_rpow_le hge2 (fun i ↦ (y i) k.1)
        _ ≤ C ^ p.toReal * (∑ i : Fin n, ‖y i‖ ^ 2) ^ (p.toReal / 2) :=
            mul_le_mul_of_nonneg_left hpow_mink (by positivity)
        _ = (C * ‖WithLp.toLp 2 y‖) ^ p.toReal := by
            rw [Real.mul_rpow hCpos.le (PiLp.norm_nonneg' _), PiLp.norm_eq_sum two_pos,
              ENNReal.toReal_ofNat, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
              one_div_mul_eq_div]; simp
    exact le_of_tendsto (tendsto_rademacherSecondMoment_lpTrunc hp_top y) (Eventually.of_forall hpi)

/-- **Rademacher cotype `max p 2` for `lp (fun _ : κ ↦ 𝕜) p` (`1 ≤ p < ∞`)**. -/
theorem lp_hasRademacherCotype_max_two {κ 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : HasRademacherCotype (lp (fun _ : κ ↦ 𝕜) p) (max p 2) := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
  have hR2_le (s : Finset κ) {n : ℕ} (y : Fin n → lp (fun _ : κ ↦ 𝕜) p) :
      TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) ≤
        TauCeti.rademacherSecondMoment y := by
    simpa [one_mul] using TauCeti.rademacherSecondMoment_map_le (lpTruncAdd s) (M := 1)
      (fun x ↦ by simpa [one_mul] using lpTrunc_norm_le hp_top s x) y
  by_cases hp2 : p ≤ 2
  · -- Step 1: Regime `1 ≤ p ≤ 2` (cotype `2` with constant `√3`).
    rw [max_eq_right hp2]
    refine ⟨Real.toNNReal √3, TauCeti.hasCotype_iff.2 fun n y ↦ ?_⟩
    rw [Real.coe_toNNReal √3 (Real.sqrt_nonneg _)]
    have htend : Tendsto (fun s : Finset κ ↦ ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖)
        atTop (𝓝 ‖WithLp.toLp 2 y‖) := by
      have hsq : Tendsto (fun s : Finset κ ↦ ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖ ^ 2)
          atTop (𝓝 (‖WithLp.toLp 2 y‖ ^ 2)) := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ lp (fun _ : κ ↦ 𝕜) p) (WithLp.toLp 2 y)]
        refine (tendsto_finsetSum univ fun i _ ↦ (tendsto_lpTrunc_norm hp_top (y i)).pow 2).congr
          fun s ↦ ?_
        exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ PiLp p (fun _ : s ↦ 𝕜))
          (WithLp.toLp 2 fun i ↦ lpTruncAdd s (y i))).symm
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      rw [Real.sqrt_sq (PiLp.norm_nonneg' _)] at h
      exact h.congr fun s ↦ Real.sqrt_sq (PiLp.norm_nonneg' _)
    have hpi (s : Finset κ) :
        ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖ ≤ √3 * TauCeti.rademacherSecondMoment y := by
      refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
        (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg _)) hp_pos).1 ?_
      have hle2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
      have hge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
      have hmink : ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖ ^ p.toReal ≤
          ∑ k : s, ‖WithLp.toLp 2 (fun i ↦ (y i) k.1)‖ ^ p.toReal := by
        have hlhs : ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖ ^ p.toReal =
            (∑ i : Fin n, (∑ k : s, ‖(y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^
              (1 / (2 / p.toReal)) := by
          rw [PiLp.norm_eq_sum two_pos, ENNReal.toReal_ofNat,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            show (1 / 2 : ℝ) * p.toReal = 1 / (2 / p.toReal) by field_simp [hp_pos.ne']]
          congr 1; refine sum_congr rfl fun i _ ↦ ?_
          rw [WithLp.ofLp_toLp]
          conv_lhs => rw [show (2 : ℝ) = p.toReal * (2 / p.toReal) by field_simp [hp_pos.ne']]
          rw [Real.rpow_mul (norm_nonneg _), PiLp.norm_rpow_eq_sum hp_pos]; rfl
        have hrhs : ∑ k : s, ‖WithLp.toLp 2 (fun i ↦ (y i) k.1)‖ ^ p.toReal =
            ∑ k : s, (∑ i : Fin n, (‖(y i) k.1‖ ^ p.toReal) ^ (2 / p.toReal)) ^
              (1 / (2 / p.toReal)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.norm_eq_sum two_pos, ENNReal.toReal_ofNat,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            show (1 / 2 : ℝ) * p.toReal = 1 / (2 / p.toReal) by field_simp [hp_pos.ne']]
          congr 1; refine sum_congr rfl fun i _ ↦ ?_
          rw [WithLp.ofLp_toLp, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
        rw [hlhs, hrhs]
        exact finset_sum_rpow_le_rpow_sum (univ : Finset s) (univ : Finset (Fin n))
          (fun k i ↦ ‖(y i) k.1‖ ^ p.toReal) (fun _ _ ↦ by positivity)
          ((one_le_div hp_pos).2 hle2)
      have hrp_sum : ∑ k : s, 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal =
          TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ^ p.toReal := by
        rw [TauCeti.rademacherMoment_rpow p.toReal, ← expect_sum_comm]
        refine expect_congr rfl fun ε _ ↦ ?_
        rw [PiLp.norm_rpow_eq_sum hp_pos]; simp_rw [lpTruncAdd_sum_units_apply]
      have hRp_R2 : TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ≤
          TauCeti.rademacherSecondMoment y :=
        ((TauCeti.rademacherMoment_mono_exponent hp_pos hle2 _).trans_eq
          (TauCeti.rademacherMoment_two _)).trans (hR2_le s y)
      calc ‖WithLp.toLp 2 (fun i ↦ lpTruncAdd s (y i))‖ ^ p.toReal
          ≤ ∑ k : s, ‖WithLp.toLp 2 (fun i ↦ (y i) k.1)‖ ^ p.toReal := hmink
        _ ≤ √3 ^ p.toReal * ∑ k : s, 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal := by
            rw [mul_sum]; exact sum_le_sum fun k _ ↦ scalar_l2_norm_rpow_le hge1 (fun i ↦ (y i) k.1)
        _ = √3 ^ p.toReal *
              TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ^ p.toReal := by
            rw [hrp_sum]
        _ ≤ (√3 * TauCeti.rademacherSecondMoment y) ^ p.toReal := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg _ _) hRp_R2 hp_pos.le)
              (by positivity)
    exact le_of_tendsto htend (Eventually.of_forall hpi)
  · -- Step 2: Regime `2 < p < ∞` (cotype `p` with constant `√3 * khintchineUpperConst p.toReal`).
    push Not at hp2
    rw [max_eq_left hp2.le]
    have hge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    set C : ℝ := √3 * khintchineUpperConst p.toReal
    have hCpos : 0 < C := mul_pos (Real.sqrt_pos.2 (by norm_num)) (khintchineUpperConst_pos _)
    refine ⟨Real.toNNReal C, TauCeti.hasCotype_iff.2 fun n y ↦ ?_⟩
    rw [Real.coe_toNNReal C hCpos.le]
    have htend : Tendsto (fun s : Finset κ ↦ ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖)
        atTop (𝓝 ‖WithLp.toLp p y‖) := by
      have hpow :
          Tendsto (fun s : Finset κ ↦ ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖ ^ p.toReal)
          atTop (𝓝 (‖WithLp.toLp p y‖ ^ p.toReal)) := by
        rw [PiLp.norm_rpow_eq_sum hp_pos]
        refine (tendsto_finsetSum univ fun i _ ↦
          ((Real.continuousAt_rpow_const ‖y i‖ p.toReal (Or.inr hp_pos.le)).tendsto).comp
            (tendsto_lpTrunc_norm hp_top (y i))).congr fun s ↦ ?_
        exact (PiLp.norm_rpow_eq_sum hp_pos (WithLp.toLp p fun i ↦ lpTruncAdd s (y i))).symm
      have h := ((Real.continuousAt_rpow_const (‖WithLp.toLp p y‖ ^ p.toReal) (1 / p.toReal)
        (Or.inr (one_div_nonneg.2 hp_pos.le))).tendsto).comp hpow
      have h1 : (‖WithLp.toLp p y‖ ^ p.toReal) ^ (1 / p.toReal) = ‖WithLp.toLp p y‖ := by
        rw [← Real.rpow_mul (PiLp.norm_nonneg' _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      refine (h1 ▸ h).congr fun s ↦ ?_
      dsimp; rw [← Real.rpow_mul (PiLp.norm_nonneg' _), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]
    have hpi (s : Finset κ) :
        ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖ ≤ C * TauCeti.rademacherSecondMoment y := by
      have hRp : ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖ ≤
          √3 * TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) := by
        refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
          (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg _ _)) hp_pos).1 ?_
        have hcoord (k : s) : ∑ i : Fin n, ‖(y i) k.1‖ ^ p.toReal ≤
            √3 ^ p.toReal * 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal := by
          have h2p := piLp_norm_le_of_exponent_le' two_ne_zero hp2.le (fun i ↦ (y i) k.1)
          have hpow := (Real.rpow_le_rpow (PiLp.norm_nonneg' _) h2p hp_pos.le).trans
            (scalar_l2_norm_rpow_le (one_le_two.trans hge2) (fun i ↦ (y i) k.1))
          rwa [PiLp.norm_rpow_eq_sum hp_pos] at hpow
        have hlhs : ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖ ^ p.toReal =
            ∑ k : s, ∑ i : Fin n, ‖(y i) k.1‖ ^ p.toReal := by
          rw [PiLp.norm_rpow_eq_sum hp_pos, sum_comm]
          exact sum_congr rfl fun i _ ↦ PiLp.norm_rpow_eq_sum hp_pos _
        have hrhs :
            (√3 * TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i))) ^ p.toReal =
            √3 ^ p.toReal * ∑ k : s, 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i) k.1‖ ^ p.toReal := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg _ _),
            TauCeti.rademacherMoment_rpow p.toReal, ← expect_sum_comm]
          congr 1; refine expect_congr rfl fun ε _ ↦ ?_
          rw [PiLp.norm_rpow_eq_sum hp_pos]; simp_rw [lpTruncAdd_sum_units_apply]
        rw [hlhs, hrhs, mul_sum]; exact sum_le_sum fun k _ ↦ hcoord k
      have hRp_hi : TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) ≤
          khintchineUpperConst p.toReal *
            TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i)) := by
        have hp_lt : (2 : ℝ) < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).2 hp2
        have h1_le : 1 ≤ p.toReal := by linarith
        have hmR : (1 : ℝ) ≤ (⌈p.toReal / 2⌉₊ : ℝ) :=
          Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
        have hbound := (kahane_rademacherMoment_bounds h1_le (fun i ↦ lpTruncAdd s (y i))).2
        rw [khintchineUpperConst_of_two_lt hp_lt, rademacherMoment_eq_rademacherMomentKhintchine]
        rwa [max_eq_right (by linarith : (1 : ℝ) ≤ 2 * (⌈p.toReal / 2⌉₊ : ℝ) - 1)] at hbound
      calc ‖WithLp.toLp p (fun i ↦ lpTruncAdd s (y i))‖
          ≤ √3 * TauCeti.rademacherMoment p.toReal (fun i ↦ lpTruncAdd s (y i)) := hRp
        _ ≤ √3 * (khintchineUpperConst p.toReal *
              TauCeti.rademacherSecondMoment (fun i ↦ lpTruncAdd s (y i))) :=
            mul_le_mul_of_nonneg_left hRp_hi (Real.sqrt_nonneg _)
        _ ≤ C * TauCeti.rademacherSecondMoment y := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR2_le s y)
              (khintchineUpperConst_pos _).le) (Real.sqrt_nonneg _)
    exact le_of_tendsto htend (Eventually.of_forall hpi)

private lemma lintegral_enorm_rpow_eq_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : Lp E p μ) :
    ∫⁻ x, ‖(f : α → E) x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) hp_pos.le,
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma coeFn_sum_units_smul_lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (f : ι → Lp E p μ) :
    (⇑(∑ i : ι, ε i • f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i : ι, ε i • (f i : α → E) x := by
  classical
  have hterm (i : ι) : (⇑(ε i • f i) : α → E) =ᵐ[μ] fun x ↦ ε i • (f i : α → E) x := by
    rcases Int.units_eq_one_or (ε i) with h | h
    · exact Eventually.of_forall fun x ↦ by simp [h]
    · filter_upwards [Lp.coeFn_neg (f i)] with x hx
      rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
        Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, hx, Pi.neg_apply]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (ε a • f a) (∑ i ∈ s, ε i • f i), hterm a, ih] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert ha]

private lemma lintegral_sum_rpow_le {α Y : Type*} [MeasurableSpace α] (μ : Measure α)
    (t : Finset Y) (u : Y → α → ℝ≥0∞) (hu : ∀ y, AEMeasurable (u y) μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, (∑ y ∈ t, u y x) ^ r ∂μ) ^ (1 / r) ≤ ∑ y ∈ t, (∫⁻ x, u y x ^ r ∂μ) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  induction t using Finset.cons_induction with
  | empty => simp [hr0]
  | cons y₀ s hy₀ ih =>
    simp_rw [Finset.sum_cons]
    have hmink := ENNReal.lintegral_Lp_add_le (hu y₀)
      (Finset.aemeasurable_fun_sum s fun y _ ↦ hu y) hr
    have hsum_fn : (u y₀ + fun x ↦ ∑ y ∈ s, u y x) = fun x ↦ u y₀ x + ∑ y ∈ s, u y x := rfl
    rw [hsum_fn] at hmink
    exact hmink.trans (add_le_add le_rfl ih)

private lemma finset_sum_lintegral_rpow_le {α Y : Type*} [MeasurableSpace α] [Fintype Y]
    (μ : Measure α) {u : Y → α → ℝ≥0∞} (hu_meas : ∀ y, AEMeasurable (u y) μ)
    (hu_fin : ∀ y, ∫⁻ x, u y x ∂μ < ∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑ y : Y, (∫⁻ x, u y x ∂μ) ^ r) ^ (1 / r) ≤ ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp [lintegral_finsetSum' Finset.univ fun y _ ↦ hu_meas y]
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let A : Y → ℝ≥0∞ := fun y ↦ ∫⁻ x, u y x ∂μ
  set S : ℝ≥0∞ := ∑ y : Y, A y ^ r
  have hS_fin : S < ∞ :=
    ENNReal.sum_lt_top.2 fun y _ ↦ ENNReal.rpow_lt_top_of_nonneg hr_pos.le (hu_fin y).ne
  rcases eq_or_ne S 0 with hS0 | hS_ne0
  · simp only [one_div]; rw [hS0, ENNReal.zero_rpow_of_pos (inv_pos.2 hr_pos)]; exact zero_le
  set q : ℝ := r / (r - 1)
  have hpq : r.HolderConjugate q := .conjExponent hr_gt
  have hq_inv : 1 / q = 1 - 1 / r := by have h := hpq.inv_add_inv_eq_one; simp at h ⊢; linarith
  have hrq : (r - 1) * q = r := by dsimp only [q]; field_simp [(sub_pos.2 hr_gt).ne']
  have hpt (x : α) :
      ∑ y : Y, u y x * A y ^ (r - 1) ≤ (∑ y : Y, u y x ^ r) ^ (1 / r) * S ^ (1 - 1 / r) := by
    have hm₁ : Measurable (fun y : Y ↦ u y x) := fun _ _ ↦ trivial
    have hm₂ : Measurable (fun y : Y ↦ A y ^ (r - 1)) := fun _ _ ↦ trivial
    simpa [lintegral_count, tsum_fintype, ← ENNReal.rpow_mul, hrq, hq_inv] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure Y) hpq
        hm₁.aemeasurable hm₂.aemeasurable
  have hS_lhs : S = ∫⁻ x, ∑ y : Y, u y x * A y ^ (r - 1) ∂μ := by
    rw [lintegral_finsetSum' Finset.univ fun y _ ↦ (hu_meas y).mul_const _]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [lintegral_mul_const'' _ (hu_meas y)]
    calc A y ^ r = (∫⁻ x, u y x ∂μ) ^ ((1 : ℝ) + (r - 1)) := by dsimp [A]; rw [add_sub_cancel]
      _ = (∫⁻ x, u y x ∂μ) ^ (1 : ℝ) * (∫⁻ x, u y x ∂μ) ^ (r - 1) :=
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.2 hr_gt.le)
      _ = (∫⁻ x, u y x ∂μ) * A y ^ (r - 1) := by rw [ENNReal.rpow_one]
  have hint :
      S ^ (1 - 1 / r) * S ^ (1 / r) ≤ S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ :=
    calc S ^ (1 - 1 / r) * S ^ (1 / r) = S := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 (div_le_self zero_le_one hr))
            (one_div_nonneg.2 hr_pos.le), sub_add_cancel, ENNReal.rpow_one]
      _ = ∫⁻ x, ∑ y : Y, u y x * A y ^ (r - 1) ∂μ := hS_lhs
      _ ≤ ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) * S ^ (1 - 1 / r) ∂μ := lintegral_mono hpt
      _ = S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
          rw [lintegral_mul_const'' _ ((Finset.aemeasurable_fun_sum Finset.univ fun y _ ↦
            (hu_meas y).pow_const r).pow_const _), mul_comm]
  have hS1_ne0 : S ^ (1 - 1 / r) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hS_ne0, hS_fin.ne]
  have hS1_top : S ^ (1 - 1 / r) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_self zero_le_one hr)) hS_fin.ne
  calc S ^ (1 / r) = (S ^ (1 - 1 / r))⁻¹ * (S ^ (1 - 1 / r) * S ^ (1 / r)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hS1_ne0 hS1_top, one_mul]
    _ ≤ (S ^ (1 - 1 / r))⁻¹ * (S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ) :=
        mul_le_mul_right hint _
    _ = ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hS1_ne0 hS1_top, one_mul]

private lemma ofReal_rademacherSecondMoment_rpow {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (y : Fin n → E) :
    ENNReal.ofReal (TauCeti.rademacherSecondMoment y ^ p.toReal) =
      ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹) ^ (p.toReal / 2) *
        (∑ ε : Fin n → ℤˣ, (‖∑ i : Fin n, ε i • y i‖ₑ ^ p.toReal) ^ (2 / p.toReal)) ^
          (1 / (2 / p.toReal)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  rw [TauCeti.rademacherSecondMoment_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ sq_nonneg _), Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, Real.mul_rpow (inv_nonneg.2 hcard.le) (sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * p.toReal = p.toReal / 2 by ring, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hcard.le) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
    ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    show p.toReal / 2 = 1 / (2 / p.toReal) by field_simp [hp_pos.ne']]
  congr 2; refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', ENNReal.rpow_two, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

private lemma ofReal_rademacherMoment_rpow_Lp {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {n : ℕ}
    (f : Fin n → Lp 𝕜 p μ) :
    ∫⁻ x, (Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
        ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ =
      ENNReal.ofReal (TauCeti.rademacherMoment p.toReal f ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have haemeas (ε : Fin n → ℤˣ) :
      AEMeasurable (fun x ↦ ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal) μ :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (continuous_const_smul (ε i)).comp_stronglyMeasurable
        (Lp.stronglyMeasurable (f i))).eNorm.aemeasurable.pow_const p.toReal
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum Finset.univ fun ε _ ↦ haemeas ε),
    lintegral_finsetSum' Finset.univ fun ε _ ↦ haemeas ε,
    TauCeti.rademacherMoment_rpow p.toReal, Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ENNReal.div_eq_inv_mul]
  congr 1; refine sum_congr rfl fun ε _ ↦ ?_
  rw [lintegral_congr_ae ((coeFn_sum_units_smul_lp ε f).symm.mono fun x hx ↦
      congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) hx), lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]

/-- **Rademacher type `min p 2` for `MeasureTheory.Lp 𝕜 p μ` (`1 ≤ p < ∞`)**. -/
theorem Lp_hasRademacherType_min_two {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    HasRademacherType (Lp 𝕜 p μ) (min p 2) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have haemeas {n : ℕ} (f : Fin n → Lp 𝕜 p μ) (q : ℝ) (ε : Fin n → ℤˣ) :
      AEMeasurable (fun x ↦ ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ q) μ :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (continuous_const_smul (ε i)).comp_stronglyMeasurable
        (Lp.stronglyMeasurable (f i))).eNorm.aemeasurable.pow_const q
  by_cases hp2 : p ≤ 2
  · -- Step 1: Regime `1 ≤ p ≤ 2` (type `p` with constant `1`).
    rw [min_eq_left hp2]; refine ⟨1, TauCeti.hasType_iff.2 fun n f ↦ ?_⟩
    rw [NNReal.coe_one, one_mul]
    have hr : 1 ≤ 2 / p.toReal :=
      (one_le_div hp_pos).2 (by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2)
    refine (Real.rpow_le_rpow_iff (TauCeti.rademacherSecondMoment_nonneg _) (PiLp.norm_nonneg' _)
      hp_pos).1 ?_
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)).1 ?_
    let u : (Fin n → ℤˣ) → α → ℝ≥0∞ := fun ε x ↦ ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal
    have hu_int (ε : Fin n → ℤˣ) :
        ∫⁻ x, u ε x ∂μ = ENNReal.ofReal (‖∑ i : Fin n, ε i • f i‖ ^ p.toReal) := by
      rw [lintegral_congr_ae ((coeFn_sum_units_smul_lp ε f).symm.mono fun x hx ↦
          congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) hx),
        lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top]
    have hmink := finset_sum_lintegral_rpow_le μ (haemeas f p.toReal)
      (fun ε ↦ by rw [hu_int]; exact ENNReal.ofReal_lt_top) hr
    set K : ℝ≥0∞ := ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹) ^ (p.toReal / 2)
    have hK_top : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    have hlhs : ENNReal.ofReal (TauCeti.rademacherSecondMoment f ^ p.toReal) =
        K * (∑ ε : Fin n → ℤˣ, (∫⁻ x, u ε x ∂μ) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
      rw [ofReal_rademacherSecondMoment_rpow hp₀ hp_top f]; congr 2
      refine sum_congr rfl fun ε _ ↦ ?_
      rw [hu_int ε, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    have hpt (x : α) :
        ENNReal.ofReal (TauCeti.rademacherSecondMoment (fun i ↦ (f i : α → 𝕜) x) ^ p.toReal) ≤
          ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal := by
      have h1 : TauCeti.rademacherSecondMoment (fun i ↦ (f i : α → 𝕜) x) ≤
          ‖WithLp.toLp p (fun i ↦ (f i : α → 𝕜) x)‖ := by
        have h2 : TauCeti.rademacherSecondMoment (fun i ↦ (f i : α → 𝕜) x) ≤
            ‖WithLp.toLp 2 (fun i ↦ (f i : α → 𝕜) x)‖ := by
          simpa using TauCeti.hasType_iff.1 (TauCeti.hasType_two_of_innerProductSpace 𝕜 𝕜) n
            (fun i ↦ (f i : α → 𝕜) x)
        exact h2.trans (piLp_norm_le_of_exponent_le' hp₀ hp2 _)
      have hpow :=
        (Real.rpow_le_rpow (TauCeti.rademacherSecondMoment_nonneg _) h1 hp_pos.le).trans_eq
        (PiLp.norm_rpow_eq_sum hp_pos _)
      refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact sum_congr rfl fun i _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    have hm (i : Fin n) : AEMeasurable (fun x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal) μ :=
      (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal
    calc ENNReal.ofReal (TauCeti.rademacherSecondMoment f ^ p.toReal)
        ≤ K * ∫⁻ x, (∑ ε : Fin n → ℤˣ, u ε x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ∂μ :=
          hlhs ▸ mul_le_mul_right hmink K
      _ = ∫⁻ x, ENNReal.ofReal (TauCeti.rademacherSecondMoment
            (fun i ↦ (f i : α → 𝕜) x) ^ p.toReal) ∂μ := by
          rw [← lintegral_const_mul' _ _ hK_top]
          exact lintegral_congr fun x ↦
            (ofReal_rademacherSecondMoment_rpow hp₀ hp_top (fun i ↦ (f i : α → 𝕜) x)).symm
      _ ≤ ∫⁻ x, ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := lintegral_mono hpt
      _ = ∑ i : Fin n, ∫⁻ x, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ :=
          lintegral_finsetSum' Finset.univ fun i _ ↦ hm i
      _ = ENNReal.ofReal (‖WithLp.toLp p f‖ ^ p.toReal) := by
          rw [PiLp.norm_rpow_eq_sum hp_pos, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          exact sum_congr rfl fun i _ ↦ lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i)
  · -- Step 2: Regime `2 < p < ∞` (type `2` with constant `khintchineUpperConst p.toReal`).
    push Not at hp2
    rw [min_eq_right hp2.le]
    have hge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    set B : ℝ := khintchineUpperConst p.toReal
    have hBpos : 0 < B := khintchineUpperConst_pos _
    refine ⟨Real.toNNReal B, TauCeti.hasType_iff.2 fun n f ↦ ?_⟩
    rw [Real.coe_toNNReal B hBpos.le]
    have hR2_Rp : TauCeti.rademacherSecondMoment f ≤ TauCeti.rademacherMoment p.toReal f := by
      rw [← TauCeti.rademacherMoment_two]
      exact TauCeti.rademacherMoment_mono_exponent two_pos hge2 f
    refine hR2_Rp.trans ((Real.rpow_le_rpow_iff (TauCeti.rademacherMoment_nonneg _ _)
      (mul_nonneg hBpos.le (PiLp.norm_nonneg' _)) two_pos).1 ?_)
    rw [Real.rpow_two, Real.rpow_two]
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 ?_
    have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
    have hpt (x : α) :
        (Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
          ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal ≤
            ENNReal.ofReal (B ^ p.toReal) *
              (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal / 2) := by
      have hen := ENNReal.ofReal_le_ofReal
        (scalar_rademacherMoment_rpow_le hge2 (fun i ↦ (f i : α → 𝕜) x))
      rw [Fintype.expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hen
      refine le_trans (le_of_eq ?_) (hen.trans (le_of_eq ?_))
      · congr 1; exact sum_congr rfl fun ε _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
      · congr 2; exact sum_congr rfl fun i _ ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hr : 1 ≤ p.toReal / 2 := (one_le_div two_pos).2 hge2
    have hm2 (i : Fin n) : AEMeasurable (fun x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ 2) μ :=
      (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const 2
    have hRp_int : ENNReal.ofReal (TauCeti.rademacherMoment p.toReal f ^ p.toReal) ≤
        ENNReal.ofReal (B ^ p.toReal) *
          ∫⁻ x, (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal / 2) ∂μ := by
      rw [← ofReal_rademacherMoment_rpow_Lp hp₀ hp_top f,
        ← lintegral_const_mul'' _ ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          hm2 i).pow_const _)]
      exact lintegral_mono hpt
    have hpow2p := ENNReal.rpow_le_rpow hRp_int (by positivity : 0 ≤ 2 / p.toReal)
    rw [ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (TauCeti.rademacherMoment_nonneg _ _) _) (by positivity),
      ← Real.rpow_mul (TauCeti.rademacherMoment_nonneg _ _),
      mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hBpos.le _) (by positivity),
      ← Real.rpow_mul hBpos.le, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two,
      show (2 : ℝ) / p.toReal = 1 / (p.toReal / 2) by field_simp [hp_pos.ne']] at hpow2p
    refine hpow2p.trans ?_
    have hmink := lintegral_sum_rpow_le μ Finset.univ (fun i x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ 2) hm2 hr
    have hrhs_eq : ∑ i : Fin n, (∫⁻ x, (‖(f i : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal / 2) ∂μ) ^
        (1 / (p.toReal / 2)) = ENNReal.ofReal (‖WithLp.toLp 2 f‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ Lp 𝕜 p μ) (WithLp.toLp 2 f),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine sum_congr rfl fun i _ ↦ ?_
      have heq : (fun x ↦ (‖(f i : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal / 2)) =
          fun x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal := by
        ext x; rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_div_cancel₀ _ two_ne_zero]
      rw [heq, lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg),
        show p.toReal * (1 / (p.toReal / 2)) = 2 by field_simp [hp_pos.ne'], Real.rpow_two]
    rw [hrhs_eq] at hmink
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg B)]
    exact mul_le_mul_right hmink _

/-- **Rademacher cotype `max p 2` for `MeasureTheory.Lp 𝕜 p μ` (`1 ≤ p < ∞`)**. -/
theorem Lp_hasRademacherCotype_max_two {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    HasRademacherCotype (Lp 𝕜 p μ) (max p 2) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  by_cases hp2 : p ≤ 2
  · -- Step 1: Regime `1 ≤ p ≤ 2` (cotype `2` with constant `√3`).
    rw [max_eq_right hp2]; refine ⟨Real.toNNReal √3, TauCeti.hasCotype_iff.2 fun n f ↦ ?_⟩
    rw [Real.coe_toNNReal √3 (Real.sqrt_nonneg _)]
    have hp_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    have hr : 1 ≤ 2 / p.toReal := (one_le_div hp_pos).2 hp_le2
    have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
      (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg _)) hp_pos).1 ?_
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg _)) _)).1 ?_
    let u : Fin n → α → ℝ≥0∞ := fun i x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal
    have hu_int (i : Fin n) : ∫⁻ x, u i x ∂μ = ENNReal.ofReal (‖f i‖ ^ p.toReal) :=
      lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i)
    have hmink := finset_sum_lintegral_rpow_le μ
      (fun i ↦ (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal)
      (fun i ↦ by rw [hu_int]; exact ENNReal.ofReal_lt_top) hr
    have h1r : 1 / (2 / p.toReal) = p.toReal / 2 := by field_simp [hp_pos.ne']
    have hlhs : ENNReal.ofReal (‖WithLp.toLp 2 f‖ ^ p.toReal) =
        (∑ i : Fin n, (∫⁻ x, u i x ∂μ) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
      rw [PiLp.norm_eq_sum two_pos, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_eq_div, h1r, ENNReal.toReal_ofNat,
        ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [hu_int i, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg),
        mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
    have hpt (x : α) : (∑ i : Fin n, u i x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ≤
        ENNReal.ofReal (√3 ^ p.toReal) * ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
          ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal) := by
      have hpow := scalar_l2_norm_rpow_le hp_ge1 (fun i ↦ (f i : α → 𝕜) x)
      rw [PiLp.norm_eq_sum two_pos, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_eq_div, ENNReal.toReal_ofNat, Fintype.expect_eq_sum_div_card] at hpow
      have hen := ENNReal.ofReal_le_ofReal hpow
      have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hcard,
        ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
        ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← h1r] at hen
      refine le_trans (le_of_eq ?_) (hen.trans (le_of_eq ?_))
      · congr 1; exact sum_congr rfl fun i _ ↦ by
          dsimp only [u]
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', ENNReal.rpow_two,
            Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · congr 2; exact sum_congr rfl fun ε _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    have hRp_R2 : TauCeti.rademacherMoment p.toReal f ≤ TauCeti.rademacherSecondMoment f := by
      rw [← TauCeti.rademacherMoment_two]
      exact TauCeti.rademacherMoment_mono_exponent hp_pos hp_le2 f
    calc ENNReal.ofReal (‖WithLp.toLp 2 f‖ ^ p.toReal)
        ≤ ∫⁻ x, (∑ i : Fin n, u i x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ∂μ := hlhs ▸ hmink
      _ ≤ ∫⁻ x, ENNReal.ofReal (√3 ^ p.toReal) * ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
            ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (√3 ^ p.toReal) *
            ENNReal.ofReal (TauCeti.rademacherMoment p.toReal f ^ p.toReal) := by
          rw [lintegral_const_mul'' _ (AEMeasurable.const_mul (Finset.aemeasurable_fun_sum
              Finset.univ fun ε _ ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
                (continuous_const_smul (ε i)).comp_stronglyMeasurable
                  (Lp.stronglyMeasurable (f i))).eNorm.aemeasurable.pow_const p.toReal) _),
            ofReal_rademacherMoment_rpow_Lp hp₀ hp_top f]
      _ ≤ ENNReal.ofReal ((√3 * TauCeti.rademacherSecondMoment f) ^ p.toReal) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg _ _) hRp_R2 hp_pos.le)
            (by positivity))
  · -- Step 2: Regime `2 < p < ∞` (cotype `p` with constant `√3 * khintchineUpperConst p.toReal`).
    push Not at hp2
    rw [max_eq_left hp2.le]
    have hge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2.le
    set C : ℝ := √3 * khintchineUpperConst p.toReal
    have hCpos : 0 < C := mul_pos (Real.sqrt_pos.2 (by norm_num)) (khintchineUpperConst_pos _)
    refine ⟨Real.toNNReal C, TauCeti.hasCotype_iff.2 fun n f ↦ ?_⟩
    rw [Real.coe_toNNReal C hCpos.le]
    have h1 : ‖WithLp.toLp p f‖ ≤ √3 * TauCeti.rademacherMoment p.toReal f := by
      refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
        (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg _ _)) hp_pos).1 ?_
      refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (TauCeti.rademacherMoment_nonneg _ _)) _)).1 ?_
      have hpt (x : α) : ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (√3 ^ p.toReal) * ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
            ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal) := by
        have h2p := piLp_norm_le_of_exponent_le' two_ne_zero hp2.le (fun i ↦ (f i : α → 𝕜) x)
        have hpow := (Real.rpow_le_rpow (PiLp.norm_nonneg' _) h2p hp_pos.le).trans
          (scalar_l2_norm_rpow_le (one_le_two.trans hge2) (fun i ↦ (f i : α → 𝕜) x))
        rw [PiLp.norm_rpow_eq_sum hp_pos, Fintype.expect_eq_sum_div_card] at hpow
        have hen := ENNReal.ofReal_le_ofReal hpow
        have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hcard,
          ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hen
        refine le_trans (le_of_eq ?_) (hen.trans (le_of_eq ?_))
        · exact sum_congr rfl fun i _ ↦ by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
        · congr 2; exact sum_congr rfl fun ε _ ↦ by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
      calc ENNReal.ofReal (‖WithLp.toLp p f‖ ^ p.toReal)
          = ∑ i : Fin n, ∫⁻ x, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := by
            rw [PiLp.norm_rpow_eq_sum hp_pos, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            exact sum_congr rfl fun i _ ↦ (lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top _).symm
        _ = ∫⁻ x, ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ :=
            (lintegral_finsetSum' Finset.univ fun i _ ↦
              (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (√3 ^ p.toReal) * ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
              ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (f i : α → 𝕜) x‖ₑ ^ p.toReal) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ((√3 * TauCeti.rademacherMoment p.toReal f) ^ p.toReal) := by
            rw [lintegral_const_mul'' _ (AEMeasurable.const_mul (Finset.aemeasurable_fun_sum
                Finset.univ fun ε _ ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
                  (continuous_const_smul (ε i)).comp_stronglyMeasurable
                    (Lp.stronglyMeasurable (f i))).eNorm.aemeasurable.pow_const p.toReal) _),
              ofReal_rademacherMoment_rpow_Lp hp₀ hp_top f,
              ← ENNReal.ofReal_mul (by positivity),
              Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg _ _)]
    have hRp_hi : TauCeti.rademacherMoment p.toReal f ≤
        khintchineUpperConst p.toReal * TauCeti.rademacherSecondMoment f := by
      have hp_lt : (2 : ℝ) < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).2 hp2
      have h1_le : 1 ≤ p.toReal := by linarith
      have hmR : (1 : ℝ) ≤ (⌈p.toReal / 2⌉₊ : ℝ) :=
        Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
      have hbound := (kahane_rademacherMoment_bounds h1_le f).2
      rw [khintchineUpperConst_of_two_lt hp_lt, rademacherMoment_eq_rademacherMomentKhintchine]
      rwa [max_eq_right (by linarith : (1 : ℝ) ≤ 2 * (⌈p.toReal / 2⌉₊ : ℝ) - 1)] at hbound
    exact h1.trans ((mul_le_mul_of_nonneg_left hRp_hi (Real.sqrt_nonneg _)).trans_eq (by ring))

-- Non-vacuity witness for `Lp ℝ p (volume : Measure unitInterval)` (`1 ≤ p < ∞`).
section UnitIntervalWitness
open scoped unitInterval

example {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Nontrivial (Lp ℝ p (volume : Measure unitInterval)) ∧
    HasRademacherType (Lp ℝ p (volume : Measure unitInterval)) (min p 2) ∧
    HasRademacherCotype (Lp ℝ p (volume : Measure unitInterval)) (max p 2) := by
  have hmem : MemLp (fun _ : unitInterval ↦ (1 : ℝ)) p (volume : Measure unitInterval) :=
    memLp_const 1
  have hne : hmem.toLp (fun _ : unitInterval ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have hae : (fun _ : unitInterval ↦ (1 : ℝ)) =ᵐ[volume] 0 :=
      (MemLp.coeFn_toLp hmem).symm.trans (h0 ▸ Lp.coeFn_zero ℝ p volume)
    rw [Filter.EventuallyEq, ae_iff] at hae
    simp [Set.ofPred_true] at hae
  exact ⟨⟨⟨hmem.toLp _, 0, hne⟩⟩, Lp_hasRademacherType_min_two hp_top,
    Lp_hasRademacherCotype_max_two hp_top⟩

end UnitIntervalWitness

private lemma norm_toLp_two_lp_single_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p) (n : ℕ) :
    ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p (i : ℕ) 1)‖ =
      ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
  have hcongr :
      ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p (i : ℕ) 1)‖ =
        ‖WithLp.toLp 2 (Function.const (Fin (n + 1)) (1 : ℝ))‖ := by
    refine le_antisymm (PiLp.norm_mono fun i ↦ ?_) (PiLp.norm_mono fun i ↦ ?_) <;>
      simp [lp.norm_single hp]
  rw [hcongr, PiLp.norm_toLp_const', norm_one, mul_one, Fintype.card_fin]
  simp

/-- Negative sharpness witness: `ℓ¹(ℕ, ℝ)` does not have Rademacher type `2`. -/
theorem not_hasRademacherType_lp_one_two : ¬ HasRademacherType (lp (fun _ : ℕ ↦ ℝ) 1) 2 := by
  rintro ⟨C, hC⟩
  have key : (1 : ℝ) ≤ 1 / 2 := TauCeti.le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
    let y : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 1 :=
      fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) 1
    have hnorm (ε : Fin (n + 1) → ℤˣ) : ‖∑ i : Fin (n + 1), ε i • y i‖ = (n : ℝ) + 1 := by
      let g : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then (ε ⟨k, hk⟩ : ℝ) else 0
      have hsum_eq : ∑ i : Fin (n + 1), ε i • y i =
          ∑ k ∈ range (n + 1), lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (g k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ lp.single 1 k (g k)) (n + 1)]
        refine sum_congr rfl fun i _ ↦ ?_
        have hg : g (i : ℕ) = (ε i : ℝ) := by simp [g]; omega
        rw [hg, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
          ← lp.single_smul (E := fun _ : ℕ ↦ ℝ), smul_eq_mul, mul_one]
      have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) one_pos g (range (n + 1))
      have hrhs : ∑ k ∈ range (n + 1), ‖g k‖ ^ (1 : ℝ≥0∞).toReal = (n : ℝ) + 1 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖g k‖ ^ (1 : ℝ≥0∞).toReal) (n + 1)]
        have hterm (i : Fin (n + 1)) : ‖g (i : ℕ)‖ ^ (1 : ℝ≥0∞).toReal = 1 := by
          have hg : g (i : ℕ) = (ε i : ℝ) := by simp [g]; omega
          rw [hg]; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        simp_rw [hterm]; simp [Nat.cast_add]
      rw [hsum_eq]; rw [hrhs, ENNReal.toReal_one, Real.rpow_one] at hpow; exact hpow
    have hR2 : TauCeti.rademacherSecondMoment y = (n : ℝ) + 1 := by
      rw [TauCeti.rademacherSecondMoment_def]; simp_rw [hnorm]
      rw [expect_const univ_nonempty, Real.sqrt_sq (by positivity)]
    have hn := TauCeti.hasType_iff.1 hC (n + 1) y
    rw [hR2, norm_toLp_two_lp_single_one 1 zero_lt_one n] at hn
    simpa only [Real.rpow_one] using hn
  norm_num at key

/-- Negative sharpness witness: `ℓ^∞(ℕ, ℝ)` does not have Rademacher cotype `2`. -/
theorem not_hasRademacherCotype_lp_top_two : ¬ HasRademacherCotype (lp (fun _ : ℕ ↦ ℝ) ∞) 2 := by
  rintro ⟨C, hC⟩
  have key : (1 / 2 : ℝ) ≤ 0 := TauCeti.le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
    let y : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) ∞ :=
      fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (i : ℕ) 1
    have hnorm_sum_le (ε : Fin (n + 1) → ℤˣ) : ‖∑ i : Fin (n + 1), ε i • y i‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      let evalK : lp (fun _ : ℕ ↦ ℝ) ∞ →+ ℝ :=
        { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have happly : (∑ i : Fin (n + 1), ε i • y i) k =
          ∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0) := by
        change evalK (∑ i : Fin (n + 1), ε i • y i) = _; rw [map_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
        change (ε i : ℝ) * (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (i : ℕ) (1 : ℝ) k) = _
        simp [Pi.single_apply, eq_comm]
      rw [Real.norm_eq_abs, happly]
      by_cases hk : k < n + 1
      · let i₀ : Fin (n + 1) := ⟨k, hk⟩
        have hsingle : (∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0)) =
            (ε i₀ : ℝ) := by
          rw [sum_eq_single i₀]
          · simp [i₀]
          · intro j _ hj; simp [show (j : ℕ) ≠ k from fun hjk ↦ hj (Fin.ext hjk)]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        rw [hsingle]; rcases Int.units_eq_one_or (ε i₀) with hε | hε <;> simp [hε]
      · have hzero : (∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0)) = 0 :=
          sum_eq_zero fun i _ ↦ by simp [show (i : ℕ) ≠ k from fun hik ↦ hk (hik ▸ i.isLt)]
        rw [hzero, abs_zero]; exact zero_le_one
    have hR2_le : TauCeti.rademacherSecondMoment y ≤ 1 := by
      rw [TauCeti.rademacherSecondMoment_def]
      refine Real.sqrt_le_one.2 (expect_le univ_nonempty fun ε _ ↦ ?_)
      nlinarith [norm_nonneg (∑ i, ε i • y i), hnorm_sum_le ε]
    have hn := (TauCeti.hasCotype_iff.1 hC (n + 1) y).trans
      (mul_le_mul_of_nonneg_left hR2_le C.coe_nonneg)
    rw [norm_toLp_two_lp_single_one ∞ ENNReal.zero_lt_top n, mul_one] at hn
    simpa using hn
  norm_num at key

end LpAndBochnerTypeCotype

end PaperLib.Analysis.SequenceSpace
