module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Union-Closed Entropy Amplification for Smooth Set-Family Distributions

This module establishes the information-theoretic **union-entropy amplification** inequality for
$p$-smooth probability distributions on finite set families (Gilmer 2022, Sawin 2023,
Chase–Lovett 2022, Boppana 2023, and Brakensiek–Guruswami, STOC 2025), proved completely under
standard Lean axioms.

## Main declarations

- `Finset.pmfElementProb`, `Finset.pmfElementProb_def`, `Finset.pmfElementProb_eq_sum_filter`,
  `Finset.pmfElementProb_nonneg`, `Finset.pmfElementProb_le_one`,
  `Finset.pmfElementProb_eq_zero_of_notMem_biUnion`: marginal element-inclusion probability
  $\Pr_{S \sim D}[x \in S]$ for a distribution `D : PMF ↥ℱ` supported on `ℱ`.
- `Finset.IsSmoothPMF`, `Finset.isSmoothPMF_def`, `Finset.isSmoothPMF_iff`: $p$-smoothness
  predicate requiring `ℱ.pmfElementProb D x ≤ p` for every `x : α`.
- `Finset.pmfShannonEntropyReal_le_mul_log_unionClosure_of_isSmoothPMF`,
  `Finset.pmfShannonEntropyReal_le_of_isSmoothPMF`: natural-log entropy amplification bound
  $H(D) \le 256 \, p \log_2(2 / p) \log |\mathcal{U}(\mathcal{F})|$ for all $p \in (0, 1)$.
- `Finset.pmfShannonEntropyReal_div_log_two_le_unionClosure`: base-2 entropy amplification bound
  $H_2(D) \le 256 \, p \log_2(2 / p) \log_2 |\mathcal{U}(\mathcal{F})|$ for $p \in (0, 1)$.
- `Finset.pmfShannonEntropyReal_div_log_two_le_inv_unionClosure`: base-2 specialization
  $H_2(D) \le 512 \, p \log_2(1 / p) \log_2 |\mathcal{U}(\mathcal{F})|$ for $p \in (0, 1/2]$.
- `Finset.exists_fin_two_isSmoothPMF_pos_entropy`,
  `Finset.not_exists_const_pmfShannonEntropyReal_le_log_inv_on_Ioo`: base-case attainment on
  `{{0}, {1}}` over `Fin 2` and sharpness showing `p * logb 2 (1 / p)` fails as `p → 1⁻`.
-/

public section

open scoped BigOperators

namespace Finset

open InformationTheory

section SmoothPMF

variable {α : Type*} [DecidableEq α]

/-- The marginal probability that a random set drawn from `D : PMF ↥ℱ` contains `x : α`. -/
noncomputable def pmfElementProb (ℱ : Finset (Finset α)) (D : PMF ↥ℱ) (x : α) : ℝ :=
  ∑ S : ↥ℱ, if x ∈ (S : Finset α) then (D S).toReal else 0

/-- Definitional unfolding of `Finset.pmfElementProb`. -/
theorem pmfElementProb_def (ℱ : Finset (Finset α)) (D : PMF ↥ℱ) (x : α) :
    ℱ.pmfElementProb D x =
      ∑ S : ↥ℱ, if x ∈ (S : Finset α) then (D S).toReal else 0 := by rfl

/-- Filtered-sum representation of `Finset.pmfElementProb`. -/
theorem pmfElementProb_eq_sum_filter (ℱ : Finset (Finset α)) (D : PMF ↥ℱ) (x : α) :
    ℱ.pmfElementProb D x =
      ∑ S ∈ (Finset.univ : Finset ↥ℱ).filter (fun S ↦ x ∈ S.1), (D S).toReal := by
  rw [pmfElementProb_def, Finset.sum_filter]

/-- Every element inclusion probability `ℱ.pmfElementProb D x` is nonnegative. -/
theorem pmfElementProb_nonneg (ℱ : Finset (Finset α)) (D : PMF ↥ℱ) (x : α) :
    0 ≤ ℱ.pmfElementProb D x := by
  rw [pmfElementProb_def]
  exact Finset.sum_nonneg fun S _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma pmf_sum_toReal_eq_one {X : Type*} [Fintype X] (D : PMF X) :
    ∑ s : X, (D s).toReal = 1 := by
  have h := D.tsum_coe
  rw [tsum_fintype] at h
  have h2 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_sum fun s _ ↦ D.apply_ne_top s, ENNReal.toReal_one] at h2

/-- Every element inclusion probability `ℱ.pmfElementProb D x` is at most `1`. -/
theorem pmfElementProb_le_one (ℱ : Finset (Finset α)) (D : PMF ↥ℱ) (x : α) :
    ℱ.pmfElementProb D x ≤ 1 := by
  rw [pmfElementProb_def]
  calc
    ∑ S : ↥ℱ, (if x ∈ (S : Finset α) then (D S).toReal else 0)
        ≤ ∑ S : ↥ℱ, (D S).toReal :=
      Finset.sum_le_sum fun S _ ↦ by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := pmf_sum_toReal_eq_one D

/-- Any element outside `ℱ.biUnion id` has marginal inclusion probability `0`. -/
theorem pmfElementProb_eq_zero_of_notMem_biUnion {ℱ : Finset (Finset α)} (D : PMF ↥ℱ)
    {x : α} (hx : x ∉ ℱ.biUnion id) : ℱ.pmfElementProb D x = 0 := by
  rw [pmfElementProb_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hxS : x ∉ (S : Finset α) := fun h ↦ hx (Finset.mem_biUnion.mpr ⟨S.1, S.2, h⟩)
  simp [hxS]

/-- A probability mass function `D : PMF ↥ℱ` is `p`-smooth if every element `x : α` belongs to
a random set drawn from `D` with probability at most `p`. -/
def IsSmoothPMF (ℱ : Finset (Finset α)) (p : ℝ) (D : PMF ↥ℱ) : Prop :=
  ∀ x : α, ℱ.pmfElementProb D x ≤ p

/-- Definitional unfolding of `Finset.IsSmoothPMF`. -/
theorem isSmoothPMF_def (ℱ : Finset (Finset α)) (p : ℝ) (D : PMF ↥ℱ) :
    ℱ.IsSmoothPMF p D ↔ ∀ x : α, ℱ.pmfElementProb D x ≤ p := by rfl

/-- Characterization of `Finset.IsSmoothPMF` via pointwise marginal bounds. -/
theorem isSmoothPMF_iff {ℱ : Finset (Finset α)} {p : ℝ} {D : PMF ↥ℱ} :
    ℱ.IsSmoothPMF p D ↔ ∀ x : α, ℱ.pmfElementProb D x ≤ p := Iff.rfl

end SmoothPMF

section ElementaryHelpers

private lemma binEntropy_monoOn : MonotoneOn Real.binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  simpa [one_div] using Real.binEntropy_strictMonoOn.monotoneOn

private lemma binEntropy_mul_ge_mul_binEntropy {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : b * Real.binEntropy a ≤ Real.binEntropy (a * b) := by
  have hconc := Real.strictConcave_binEntropy.concaveOn
  have h := hconc.2 ⟨ha₀, ha₁⟩ ⟨le_rfl, zero_le_one⟩ hb₀ (sub_nonneg.mpr hb₁)
    (add_sub_cancel b 1)
  simpa [smul_eq_mul, mul_comm a b] using h

private lemma prod_le_one_of_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hf₁ : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha₀ : 0 ≤ f a := hf₀ a (Finset.mem_insert_self a s)
    have ha₁ : f a ≤ 1 := hf₁ a (Finset.mem_insert_self a s)
    have hs_prod_le : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf₁ i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_left hs_prod_le ha₀).trans (by simpa using ha₁)

private lemma prod_one_sub_ge_one_sub_sum :
    ∀ {r : ℕ} {y : Fin r → ℝ}, (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) →
      1 - ∑ j : Fin r, y j ≤ ∏ j : Fin r, (1 - y j)
  | 0, _, _, _ => by simp
  | r + 1, y, hy₀, hy₁ => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := prod_one_sub_ge_one_sub_sum (fun j : Fin r ↦ hy₀ j.castSucc)
      (fun j : Fin r ↦ hy₁ j.castSucc)
    set S := ∑ j : Fin r, y j.castSucc
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hy₀ j.castSucc
    have hz₀ : 0 ≤ y (Fin.last r) := hy₀ (Fin.last r)
    have hz₁ : 0 ≤ 1 - y (Fin.last r) := sub_nonneg.mpr (hy₁ (Fin.last r))
    calc
      1 - (S + y (Fin.last r)) ≤ (1 - S) * (1 - y (Fin.last r)) := by
        nlinarith [mul_nonneg hS hz₀]
      _ ≤ (∏ j : Fin r, (1 - y j.castSucc)) * (1 - y (Fin.last r)) :=
        mul_le_mul_of_nonneg_right ih hz₁

private lemma prod_one_sub_le_one_sub_sum_div_two :
    ∀ {r : ℕ} {y : Fin r → ℝ}, (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) →
      ∑ j : Fin r, y j ≤ 1 → ∏ j : Fin r, (1 - y j) ≤ 1 - (∑ j : Fin r, y j) / 2
  | 0, _, _, _, _ => by simp
  | r + 1, y, hy₀, hy₁, hsum => by
    rw [Fin.sum_univ_castSucc] at hsum
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    set S := ∑ j : Fin r, y j.castSucc
    have hz₀ : 0 ≤ y (Fin.last r) := hy₀ (Fin.last r)
    have hS₁ : S ≤ 1 := by linarith
    have ih := prod_one_sub_le_one_sub_sum_div_two (fun j : Fin r ↦ hy₀ j.castSucc)
      (fun j : Fin r ↦ hy₁ j.castSucc) hS₁
    have hz₁ : 0 ≤ 1 - y (Fin.last r) := sub_nonneg.mpr (hy₁ (Fin.last r))
    calc
      (∏ j : Fin r, (1 - y j.castSucc)) * (1 - y (Fin.last r))
          ≤ (1 - S / 2) * (1 - y (Fin.last r)) := mul_le_mul_of_nonneg_right ih hz₁
      _ ≤ 1 - (S + y (Fin.last r)) / 2 := by
        nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hS₁)]

private lemma prod_one_sub_le_one_sub {r : ℕ} {y : Fin r → ℝ}
    (hy₀ : ∀ j, 0 ≤ y j) (hy₁ : ∀ j, y j ≤ 1) (k : Fin r) :
    ∏ j : Fin r, (1 - y j) ≤ 1 - y k := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - y j) (Finset.mem_univ k)]
  refine mul_le_of_le_one_right (sub_nonneg.mpr (hy₁ k)) ?_
  exact prod_le_one_of_Icc (Finset.univ.erase k)
    (fun j _ ↦ sub_nonneg.mpr (hy₁ j)) (fun j _ ↦ sub_le_self 1 (hy₀ j))

private lemma two_le_logb_two_mul {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ Real.logb 2 (2 * (r : ℝ)) := by
  have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hlog : 2 * Real.log 2 ≤ Real.log (2 * (r : ℝ)) := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow]
    exact Real.log_le_log (by norm_num) (by norm_num; exact h4)
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith

private lemma mul_binEntropy_div_le {r : ℕ} (hr : 2 ≤ r) {S : ℝ}
    (hS₀ : 0 ≤ S) (hS₁ : S ≤ 1 / 2) :
    (r : ℝ) * Real.binEntropy (S / r) ≤
      2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (S / 2) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hSr_le : S / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
  have h1Sr_nn : 0 ≤ 1 - S / r := sub_nonneg.mpr hSr_le
  have hmul1 : (r : ℝ) * Real.negMulLog (S / r) = Real.negMulLog S + S * Real.log r := by
    have h := Real.negMulLog_mul (r : ℝ) (S / r)
    have hr_neg : Real.negMulLog (r : ℝ) = -(r : ℝ) * Real.log r :=
      congrFun Real.negMulLog_def (r : ℝ)
    rw [mul_div_cancel₀ S hr_pos.ne', hr_neg] at h
    have hsimp : S / r * (-r * Real.log r) = -(S * Real.log r) := by field_simp
    linarith
  have hmul2 : (r : ℝ) * Real.negMulLog (1 - S / r) ≤ S := by
    calc
      (r : ℝ) * Real.negMulLog (1 - S / r)
          ≤ (r : ℝ) * (1 - (1 - S / r)) :=
        mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self h1Sr_nn) hr_pos.le
      _ = S := by field_simp; ring
  have hlhs : (r : ℝ) * Real.binEntropy (S / r) ≤ Real.negMulLog S + S * (Real.log r + 1) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_add, hmul1]
    linarith
  have hhalf1 : 2 * Real.negMulLog (S / 2) = Real.negMulLog S + S * Real.log 2 := by
    have h := Real.negMulLog_mul (2 : ℝ) (S / 2)
    have h2_neg : Real.negMulLog (2 : ℝ) = -(2 : ℝ) * Real.log 2 :=
      congrFun Real.negMulLog_def (2 : ℝ)
    rw [show (2 : ℝ) * (S / 2) = S by ring, h2_neg] at h
    linarith
  have h1S2_pos : 0 < 1 - S / 2 := by linarith
  have h1S2_ge : 3 / 4 ≤ 1 - S / 2 := by linarith
  have hlog_sub : S / 2 ≤ -Real.log (1 - S / 2) := by
    have h := Real.log_le_sub_one_of_pos h1S2_pos
    linarith
  have hhalf2 : 3 / 4 * S ≤ 2 * Real.negMulLog (1 - S / 2) := by
    rw [Real.negMulLog]
    have hmul : (3 / 4 : ℝ) * (S / 2) ≤ (1 - S / 2) * (-Real.log (1 - S / 2)) :=
      mul_le_mul h1S2_ge hlog_sub (by positivity) h1S2_pos.le
    linarith
  have hrhs_base : Real.negMulLog S + S * (Real.log 2 + 3 / 4) ≤ 2 * Real.binEntropy (S / 2) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_add]
    linarith
  set L : ℝ := Real.logb 2 (2 * (r : ℝ))
  have hL : 2 ≤ L := two_le_logb_two_mul hr
  have hL_nn : 0 ≤ L := by linarith
  have hneg_nn : 0 ≤ Real.negMulLog S := Real.negMulLog_nonneg hS₀ (by linarith)
  have hL_log2 : L * Real.log 2 = Real.log 2 + Real.log r := by
    dsimp [L]
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.log_mul (by norm_num) hr_pos.ne']
  have hL_coeff : Real.log r + 1 ≤ L * (Real.log 2 + 3 / 4) := by
    rw [mul_add, hL_log2]
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    nlinarith
  calc
    (r : ℝ) * Real.binEntropy (S / r)
        ≤ Real.negMulLog S + S * (Real.log r + 1) := hlhs
    _ ≤ L * Real.negMulLog S + S * (L * (Real.log 2 + 3 / 4)) := by
      have h1 : Real.negMulLog S ≤ L * Real.negMulLog S := by nlinarith
      have h2 : S * (Real.log r + 1) ≤ S * (L * (Real.log 2 + 3 / 4)) :=
        mul_le_mul_of_nonneg_left hL_coeff hS₀
      linarith
    _ = L * (Real.negMulLog S + S * (Real.log 2 + 3 / 4)) := by ring
    _ ≤ L * (2 * Real.binEntropy (S / 2)) := mul_le_mul_of_nonneg_left hrhs_base hL_nn
    _ = 2 * L * Real.binEntropy (S / 2) := by ring

private lemma concave_log_two_div_bound {p : ℝ} (hp₀ : 1 / 32 ≤ p) (hp₁ : p ≤ 1) :
    3 / 16 ≤ p * Real.logb 2 (2 / p) := by
  have hp_pos : 0 < p := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let f : ℝ → ℝ := fun t ↦ Real.negMulLog t + t * Real.log 2
  have hf_conc : ConcaveOn ℝ (Set.Ici 0) f := by
    refine Real.concaveOn_negMulLog.add ?_
    refine concaveOn_iff_div.mpr ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  have hmem1 : (1 / 32 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hmem2 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  let t : ℝ := (p - 1 / 32) / (31 / 32)
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have hcomb : (1 - t) * (1 / 32 : ℝ) + t * 1 = p := by
    dsimp [t]; field_simp; ring
  have hj := hf_conc.2 hmem1 hmem2 (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  simp only [smul_eq_mul, hcomb] at hj
  have hf132 : f (1 / 32) = 3 / 16 * Real.log 2 := by
    dsimp [f, Real.negMulLog]
    rw [show (1 / 32 : ℝ) = 2 ^ (-5 : ℤ) by norm_num, Real.log_zpow]
    push_cast; ring
  have hf1 : f 1 = Real.log 2 := by simp [f]
  have hfp : 3 / 16 * Real.log 2 ≤ f p := by
    rw [hf132, hf1] at hj
    have hmin : 3 / 16 * Real.log 2 ≤ (1 - t) * (3 / 16 * Real.log 2) + t * Real.log 2 := by
      nlinarith
    exact hmin.trans hj
  have hfp_eq : f p = p * Real.log (2 / p) := by
    dsimp [f, Real.negMulLog]
    rw [Real.log_div (by norm_num) hp_pos.ne']
    ring
  rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos, ← hfp_eq]
  exact hfp

end ElementaryHelpers

section OneDCoupling

private def splitCoordEquiv {r' : ℕ} (k : Fin (r' + 1)) (β : Type*) :
    β × (Fin r' → β) ≃ (Fin (r' + 1) → β) where
  toFun p := Fin.insertNth (α := fun _ ↦ β) k p.1 p.2
  invFun f := (f k, fun j ↦ f (k.succAbove j))
  left_inv p := by
    rcases p with ⟨b, g⟩
    exact Prod.ext (Fin.insertNth_apply_same (α := fun _ ↦ β) k b g)
      (funext fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ β) k b g j)
  right_inv f := funext fun i ↦ by
    by_cases hi : i = k
    · rw [hi]; exact Fin.insertNth_apply_same (α := fun _ ↦ β) k _ _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ β) k _ _ j

private lemma sum_prod_weight_eq_one {β : Type*} [Fintype β] {w : β → ℝ}
    (hw₁ : ∑ b, w b = 1) (m : ℕ) :
    ∑ f : Fin m → β, ∏ j : Fin m, w (f j) = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin m) (b : β) ↦ w b)).symm
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw₁, one_pow] at h
  exact h

private lemma sum_prod_weight_mul_coord {β : Type*} [Fintype β] {w : β → ℝ}
    (hw₁ : ∑ b, w b = 1) (m : ℕ) (k : Fin m) (g : β → ℝ) :
    ∑ f : Fin m → β, (∏ j : Fin m, w (f j)) * g (f k) = ∑ b : β, w b * g b := by
  let φ : Fin m → β → ℝ := fun j b ↦ if j = k then w b * g b else w b
  have h1 : ∀ f : Fin m → β, (∏ j : Fin m, φ j (f j)) = (∏ j : Fin m, w (f j)) * g (f k) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ φ j (f j)) (Finset.mem_univ k)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w (f j)) (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k, φ j (f j) =
        ∏ j ∈ Finset.univ.erase k, w (f j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [φ, Finset.ne_of_mem_erase hj]
    simp only [φ, ↓reduceIte, hrest]
    ring
  simp_rw [← h1]
  rw [(Fintype.prod_sum φ).symm]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ b : β, φ j b) (Finset.mem_univ k)]
  have hrest : ∏ j ∈ Finset.univ.erase k, ∑ b : β, φ j b = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [φ, Finset.ne_of_mem_erase hj, hw₁]
  rw [hrest, mul_one]
  simp [φ]

private lemma sum_prod_splitCoord {β : Type*} [Fintype β] {r' : ℕ} (k : Fin (r' + 1))
    (w : β → ℝ) (P : β → Prop) [DecidablePred P] (h : β → ℝ)
    (Q : (Fin r' → β) → Prop) [DecidablePred Q] :
    ∑ f : Fin (r' + 1) → β, (∏ j : Fin (r' + 1), w (f j)) *
        (if P (f k) ∧ Q (fun j : Fin r' ↦ f (k.succAbove j)) then h (f k) else 0) =
      (∑ b : β, if P b then w b * h b else 0) *
        (∑ g : Fin r' → β, if Q g then ∏ j : Fin r', w (g j) else 0) := by
  rw [← (splitCoordEquiv k β).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ b : β, ∀ g : Fin r' → β,
      (∏ j : Fin (r' + 1), w (splitCoordEquiv k β (b, g) j)) *
          (if P (splitCoordEquiv k β (b, g) k) ∧
              Q (fun j : Fin r' ↦ splitCoordEquiv k β (b, g) (k.succAbove j))
            then h (splitCoordEquiv k β (b, g) k) else 0) =
        (if P b then w b * h b else 0) * (if Q g then ∏ j : Fin r', w (g j) else 0) := by
    intro b g
    have hfk : splitCoordEquiv k β (b, g) k = b :=
      Fin.insertNth_apply_same (α := fun _ ↦ β) k b g
    have hfg : (fun j : Fin r' ↦ splitCoordEquiv k β (b, g) (k.succAbove j)) = g :=
      funext fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ β) k b g j
    have hprod : ∏ j : Fin (r' + 1), w (splitCoordEquiv k β (b, g) j) =
        w b * ∏ j : Fin r', w (g j) := by
      rw [Fin.prod_univ_succAbove _ k, hfk]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [congrFun hfg j]
    rw [hprod, hfk, hfg]
    by_cases hPb : P b <;> by_cases hQg : Q g <;> simp [hPb, hQg]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum]

private lemma coupling_1d_ineq {β : Type*} [Fintype β]
    {w x : β → ℝ} (hw₀ : ∀ b, 0 ≤ w b) (hw₁ : ∑ b, w b = 1)
    (hx₀ : ∀ b, 0 ≤ x b) (hx₁ : ∀ b, x b ≤ 1)
    {r' : ℕ} (hr' : 1 ≤ r') (hp : ∑ b, w b * x b ≤ 1 / (16 * ((r' + 1 : ℕ) : ℝ))) :
    ∑ b : β, w b * Real.binEntropy (x b) ≤
      (4 * Real.logb 2 (2 * ((r' + 1 : ℕ) : ℝ)) / ((r' + 1 : ℕ) : ℝ)) *
        ∑ f : Fin (r' + 1) → β, (∏ j : Fin (r' + 1), w (f j)) *
          Real.binEntropy (1 - ∏ j : Fin (r' + 1), (1 - x (f j))) := by
  classical
  let r : ℕ := r' + 1
  have hr2 : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  let W : (Fin r → β) → ℝ := fun f ↦ ∏ j : Fin r, w (f j)
  let W' : (Fin r' → β) → ℝ := fun g ↦ ∏ j : Fin r', w (g j)
  let U : (Fin r → β) → ℝ := fun f ↦ 1 - ∏ j : Fin r, (1 - x (f j))
  let S : (Fin r → β) → ℝ := fun f ↦ ∑ j : Fin r, x (f j)
  let S' : (Fin r' → β) → ℝ := fun g ↦ ∑ j : Fin r', x (g j)
  let Som : Fin r → (Fin r → β) → ℝ := fun k f ↦ ∑ j : Fin r', x (f (k.succAbove j))
  have hW_nn : ∀ f, 0 ≤ W f := fun f ↦ Finset.prod_nonneg fun j _ ↦ hw₀ (f j)
  have hW'_nn : ∀ g, 0 ≤ W' g := fun g ↦ Finset.prod_nonneg fun j _ ↦ hw₀ (g j)
  have hU_mem : ∀ f, U f ∈ Set.Icc (0 : ℝ) 1 := by
    intro f
    have hprod_nn : 0 ≤ ∏ j : Fin r, (1 - x (f j)) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx₁ (f j))
    have hprod_le : ∏ j : Fin r, (1 - x (f j)) ≤ 1 :=
      prod_le_one_of_Icc Finset.univ (fun j _ ↦ sub_nonneg.mpr (hx₁ (f j)))
        (fun j _ ↦ sub_le_self 1 (hx₀ (f j)))
    exact ⟨sub_nonneg.mpr hprod_le, sub_le_self 1 hprod_nn⟩
  have hbinU_nn : ∀ f, 0 ≤ Real.binEntropy (U f) :=
    fun f ↦ Real.binEntropy_nonneg (hU_mem f).1 (hU_mem f).2
  have hS'_exp : ∑ g : Fin r' → β, W' g * S' g ≤ 1 / 16 := by
    have hswap : ∑ g : Fin r' → β, W' g * S' g =
        ∑ j : Fin r', ∑ g : Fin r' → β, W' g * x (g j) := by
      simp_rw [S', Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hcoord : ∀ j : Fin r', ∑ g : Fin r' → β, W' g * x (g j) = ∑ b : β, w b * x b :=
      fun j ↦ sum_prod_weight_mul_coord hw₁ r' j x
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr'_le : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_succ r'
    calc
      (r' : ℝ) * ∑ b : β, w b * x b ≤ (r : ℝ) * (1 / (16 * (r : ℝ))) :=
        mul_le_mul hr'_le hp (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw₀ b) (hx₀ b)) hr_pos.le
      _ = 1 / 16 := by field_simp
  have hS'_good : 3 / 4 ≤ ∑ g : Fin r' → β, if S' g ≤ 1 / 4 then W' g else 0 := by
    have hmarkov : (1 / 4 : ℝ) * ∑ g : Fin r' → β, (if 1 / 4 < S' g then W' g else 0) ≤
        ∑ g : Fin r' → β, W' g * S' g := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      split_ifs with hg
      · calc
          (1 / 4 : ℝ) * W' g = W' g * (1 / 4) := by ring
          _ ≤ W' g * S' g := mul_le_mul_of_nonneg_left hg.le (hW'_nn g)
      · rw [mul_zero]
        exact mul_nonneg (hW'_nn g) (Finset.sum_nonneg fun j _ ↦ hx₀ (g j))
    have hbad : (∑ g : Fin r' → β, if 1 / 4 < S' g then W' g else 0) ≤ 1 / 4 := by linarith
    have htot : (∑ g : Fin r' → β, if S' g ≤ 1 / 4 then W' g else 0) +
        (∑ g : Fin r' → β, if 1 / 4 < S' g then W' g else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert sum_prod_weight_eq_one hw₁ r' using 2 with g _
      dsimp [W']
      split_ifs <;> linarith
    linarith
  let A := ∑ b : β, if x b ≤ 1 / 4 then w b * Real.binEntropy (x b) else 0
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun b _ ↦ by
    split_ifs
    · exact mul_nonneg (hw₀ b) (Real.binEntropy_nonneg (hx₀ b) (hx₁ b))
    · exact le_rfl
  let TA : (Fin r → β) → ℝ := fun f ↦
    ∑ k : Fin r, if x (f k) ≤ 1 / 4 ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0
  have hTA_pt : ∀ f, TA f ≤ 2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (U f) := by
    intro f
    have hL_nn : 0 ≤ 2 * Real.logb 2 (2 * (r : ℝ)) := by linarith [two_le_logb_two_mul hr2]
    by_cases hS : S f ≤ 1 / 2
    · have hTA_le_sum : TA f ≤ ∑ k : Fin r, Real.binEntropy (x (f k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact Real.binEntropy_nonneg (hx₀ (f k)) (hx₁ (f k))
      have hjensen :
          ∑ k : Fin r, Real.binEntropy (x (f k)) ≤ (r : ℝ) * Real.binEntropy (S f / r) := by
        have hconc := Real.strictConcave_binEntropy.concaveOn
        have hj := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin r ↦ (r : ℝ)⁻¹)
          (p := fun k : Fin r ↦ x (f k)) (fun _ _ ↦ by positivity)
          (by simp [hr_pos.ne']) (fun k _ ↦ ⟨hx₀ (f k), hx₁ (f k)⟩)
        simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
        have hj' := mul_le_mul_of_nonneg_left hj hr_pos.le
        rwa [mul_div_cancel₀ _ hr_pos.ne'] at hj'
      have hdiv : (r : ℝ) * Real.binEntropy (S f / r) ≤
          2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (S f / 2) :=
        mul_binEntropy_div_le hr2 (Finset.sum_nonneg fun j _ ↦ hx₀ (f j)) hS
      have hU_lo : S f / 2 ≤ U f := by
        have h := prod_one_sub_le_one_sub_sum_div_two
          (fun j ↦ hx₀ (f j)) (fun j ↦ hx₁ (f j)) (by linarith)
        dsimp [U, S]; linarith
      have hU_hi : U f ≤ 1 / 2 := by
        have h := prod_one_sub_ge_one_sub_sum (fun j ↦ hx₀ (f j)) (fun j ↦ hx₁ (f j))
        dsimp [U, S] at *; linarith
      have hS2_mem : S f / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ hx₀ (f j)) (by norm_num), by linarith⟩
      have hmono : Real.binEntropy (S f / 2) ≤ Real.binEntropy (U f) :=
        binEntropy_monoOn hS2_mem ⟨(hU_mem f).1, hU_hi⟩ hU_lo
      calc
        TA f ≤ ∑ k : Fin r, Real.binEntropy (x (f k)) := hTA_le_sum
        _ ≤ (r : ℝ) * Real.binEntropy (S f / r) := hjensen
        _ ≤ 2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (S f / 2) := hdiv
        _ ≤ 2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (U f) :=
          mul_le_mul_of_nonneg_left hmono hL_nn
    · have hTA_zero : TA f = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hsum_k : S f = x (f k) + Som k f := by
          dsimp [S, Som]
          rw [Fin.sum_univ_succAbove _ k]
        split_ifs with hk
        · exfalso; linarith [hk.1, hk.2]
        · rfl
      rw [hTA_zero]
      exact mul_nonneg hL_nn (hbinU_nn f)
  have hTA_exp_lo : (r : ℝ) * (3 / 4) * A ≤ ∑ f : Fin r → β, W f * TA f := by
    have hswap : ∑ f : Fin r → β, W f * TA f =
        ∑ k : Fin r, ∑ f : Fin r → β,
          W f * (if x (f k) ≤ 1 / 4 ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0) := by
      simp_rw [TA, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ k : Fin r, (3 / 4 : ℝ) * A ≤ ∑ f : Fin r → β,
        W f * (if x (f k) ≤ 1 / 4 ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0) := by
      intro k
      rw [sum_prod_splitCoord k w (fun b ↦ x b ≤ 1 / 4) (fun b ↦ Real.binEntropy (x b))
        (fun g ↦ S' g ≤ 1 / 4)]
      calc
        (3 / 4 : ℝ) * A = A * (3 / 4) := by ring
        _ ≤ A * (∑ g : Fin r' → β, if S' g ≤ 1 / 4 then W' g else 0) :=
          mul_le_mul_of_nonneg_left hS'_good hA_nn
    calc
      (r : ℝ) * (3 / 4) * A = ∑ _k : Fin r, (3 / 4 : ℝ) * A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hterm k
  have hA_bound : A ≤ (8 / 3 : ℝ) * (Real.logb 2 (2 * (r : ℝ)) / r) *
      ∑ f : Fin r → β, W f * Real.binEntropy (U f) := by
    have hTA_exp_hi : ∑ f : Fin r → β, W f * TA f ≤
        2 * Real.logb 2 (2 * (r : ℝ)) * ∑ f : Fin r → β, W f * Real.binEntropy (U f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      calc
        W f * TA f ≤ W f * (2 * Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (U f)) :=
          mul_le_mul_of_nonneg_left (hTA_pt f) (hW_nn f)
        _ = 2 * Real.logb 2 (2 * (r : ℝ)) * (W f * Real.binEntropy (U f)) := by ring
    have hcomb : (r : ℝ) * (3 / 4) * A ≤
        2 * Real.logb 2 (2 * (r : ℝ)) * ∑ f : Fin r → β, W f * Real.binEntropy (U f) :=
      hTA_exp_lo.trans hTA_exp_hi
    have hsum_nn : 0 ≤ ∑ f : Fin r → β, W f * Real.binEntropy (U f) :=
      Finset.sum_nonneg fun f _ ↦ mul_nonneg (hW_nn f) (hbinU_nn f)
    nlinarith [div_mul_cancel₀ (Real.logb 2 (2 * (r : ℝ))) hr_pos.ne']
  let B := ∑ b : β, if 1 / 4 < x b then w b * Real.binEntropy (x b) else 0
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun b _ ↦ by
    split_ifs
    · exact mul_nonneg (hw₀ b) (Real.binEntropy_nonneg (hx₀ b) (hx₁ b))
    · exact le_rfl
  let TB : (Fin r → β) → ℝ := fun f ↦
    ∑ k : Fin r, if 1 / 4 < x (f k) ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0
  have hTB_pt : ∀ f, TB f ≤ 2 * Real.binEntropy (U f) := by
    intro f
    by_cases hex : ∃ k : Fin r, 1 / 4 < x (f k) ∧ Som k f ≤ 1 / 4
    · obtain ⟨k₀, hk₀_gt, hk₀_som⟩ := hex
      have huniq : ∀ k : Fin r, k ≠ k₀ → ¬ (1 / 4 < x (f k) ∧ Som k f ≤ 1 / 4) := by
        intro k hne hbad
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
        have hle : x (f k₀) ≤ Som k f := by
          dsimp [Som]
          calc
            x (f k₀) = x (f (k.succAbove j)) := by rw [hj]
            _ ≤ ∑ i : Fin r', x (f (k.succAbove i)) :=
              Finset.single_le_sum (fun i _ ↦ hx₀ (f (k.succAbove i))) (Finset.mem_univ j)
        linarith [hk₀_gt, hbad.2]
      have hTB_eq : TB f = Real.binEntropy (x (f k₀)) := by
        dsimp [TB]
        rw [Finset.sum_eq_single k₀]
        · exact ite_eq_left ⟨hk₀_gt, hk₀_som⟩
        · intro k _ hk
          exact ite_eq_right (huniq k hk)
        · intro hk₀
          exact False.elim (hk₀ (Finset.mem_univ k₀))
      rw [hTB_eq]
      by_cases hUhalf : U f ≤ 1 / 2
      · have hxk_le : x (f k₀) ≤ U f := by
          have h := prod_one_sub_le_one_sub (fun j ↦ hx₀ (f j)) (fun j ↦ hx₁ (f j)) k₀
          dsimp [U]; linarith
        have hmono := binEntropy_monoOn
          ⟨hx₀ (f k₀), hxk_le.trans hUhalf⟩ ⟨(hU_mem f).1, hUhalf⟩ hxk_le
        linarith [hbinU_nn f]
      · have hU_gt : 1 / 2 < U f := not_le.mp hUhalf
        have h1U_le : 1 - U f ≤ 1 / 2 := by linarith
        have h1U_nn : 0 ≤ 1 - U f := sub_nonneg.mpr (hU_mem f).2
        have hprod_om : (3 / 4 : ℝ) ≤ ∏ j : Fin r', (1 - x (f (k₀.succAbove j))) := by
          have h := prod_one_sub_ge_one_sub_sum
            (fun j : Fin r' ↦ hx₀ (f (k₀.succAbove j)))
            (fun j : Fin r' ↦ hx₁ (f (k₀.succAbove j)))
          dsimp [Som] at hk₀_som; linarith
        have h1U_ge : (1 - x (f k₀)) / 2 ≤ 1 - U f := by
          have hsplit : ∏ j : Fin r, (1 - x (f j)) =
              (1 - x (f k₀)) * ∏ j : Fin r', (1 - x (f (k₀.succAbove j))) :=
            Fin.prod_univ_succAbove (fun j ↦ 1 - x (f j)) k₀
          have h1x_nn : 0 ≤ 1 - x (f k₀) := sub_nonneg.mpr (hx₁ (f k₀))
          calc
            (1 - x (f k₀)) / 2 ≤ (1 - x (f k₀)) * (3 / 4) := by linarith
            _ ≤ (1 - x (f k₀)) * ∏ j : Fin r', (1 - x (f (k₀.succAbove j))) :=
              mul_le_mul_of_nonneg_left hprod_om h1x_nn
            _ = 1 - U f := by dsimp [U]; rw [← hsplit]; ring
        have hhalf_mem : (1 - x (f k₀)) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨by linarith [hx₁ (f k₀)], by linarith [hx₀ (f k₀)]⟩
        have hmono : Real.binEntropy ((1 - x (f k₀)) / 2) ≤ Real.binEntropy (1 - U f) :=
          binEntropy_monoOn hhalf_mem ⟨h1U_nn, h1U_le⟩ h1U_ge
        have hscale : (1 / 2 : ℝ) * Real.binEntropy (1 - x (f k₀)) ≤
            Real.binEntropy ((1 - x (f k₀)) / 2) := by
          have h := binEntropy_mul_ge_mul_binEntropy (sub_nonneg.mpr (hx₁ (f k₀)))
            (sub_le_self 1 (hx₀ (f k₀))) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa [div_eq_mul_inv] using h
        rw [← Real.binEntropy_one_sub (x (f k₀)), ← Real.binEntropy_one_sub (U f)]
        linarith
    · push Not at hex
      have hTB_zero : TB f = 0 := Finset.sum_eq_zero fun k _ ↦
        ite_eq_right fun h ↦ by linarith [hex k h.1]
      rw [hTB_zero]
      exact mul_nonneg (by norm_num) (hbinU_nn f)
  have hTB_exp_lo : (r : ℝ) * (3 / 4) * B ≤ ∑ f : Fin r → β, W f * TB f := by
    have hswap : ∑ f : Fin r → β, W f * TB f =
        ∑ k : Fin r, ∑ f : Fin r → β,
          W f * (if 1 / 4 < x (f k) ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0) := by
      simp_rw [TB, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ k : Fin r, (3 / 4 : ℝ) * B ≤ ∑ f : Fin r → β,
        W f * (if 1 / 4 < x (f k) ∧ Som k f ≤ 1 / 4 then Real.binEntropy (x (f k)) else 0) := by
      intro k
      rw [sum_prod_splitCoord k w (fun b ↦ 1 / 4 < x b) (fun b ↦ Real.binEntropy (x b))
        (fun g ↦ S' g ≤ 1 / 4)]
      calc
        (3 / 4 : ℝ) * B = B * (3 / 4) := by ring
        _ ≤ B * (∑ g : Fin r' → β, if S' g ≤ 1 / 4 then W' g else 0) :=
          mul_le_mul_of_nonneg_left hS'_good hB_nn
    calc
      (r : ℝ) * (3 / 4) * B = ∑ _k : Fin r, (3 / 4 : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hterm k
  have hB_bound : B ≤ (4 / 3 : ℝ) * (Real.logb 2 (2 * (r : ℝ)) / r) *
      ∑ f : Fin r → β, W f * Real.binEntropy (U f) := by
    have hL2 : 2 ≤ Real.logb 2 (2 * (r : ℝ)) := two_le_logb_two_mul hr2
    have hTB_exp_hi : ∑ f : Fin r → β, W f * TB f ≤
        Real.logb 2 (2 * (r : ℝ)) * ∑ f : Fin r → β, W f * Real.binEntropy (U f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      calc
        W f * TB f ≤ W f * (2 * Real.binEntropy (U f)) :=
          mul_le_mul_of_nonneg_left (hTB_pt f) (hW_nn f)
        _ ≤ W f * (Real.logb 2 (2 * (r : ℝ)) * Real.binEntropy (U f)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hL2 (hbinU_nn f)) (hW_nn f)
        _ = Real.logb 2 (2 * (r : ℝ)) * (W f * Real.binEntropy (U f)) := by ring
    have hcomb : (r : ℝ) * (3 / 4) * B ≤
        Real.logb 2 (2 * (r : ℝ)) * ∑ f : Fin r → β, W f * Real.binEntropy (U f) :=
      hTB_exp_lo.trans hTB_exp_hi
    have hsum_nn : 0 ≤ ∑ f : Fin r → β, W f * Real.binEntropy (U f) :=
      Finset.sum_nonneg fun f _ ↦ mul_nonneg (hW_nn f) (hbinU_nn f)
    nlinarith [div_mul_cancel₀ (Real.logb 2 (2 * (r : ℝ))) hr_pos.ne']
  have hAB : ∑ b : β, w b * Real.binEntropy (x b) = A + B := by
    dsimp [A, B]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> linarith
  rw [hAB]
  calc
    A + B ≤ (8 / 3 : ℝ) * (Real.logb 2 (2 * (r : ℝ)) / r) *
          ∑ f : Fin r → β, W f * Real.binEntropy (U f) +
        (4 / 3 : ℝ) * (Real.logb 2 (2 * (r : ℝ)) / r) *
          ∑ f : Fin r → β, W f * Real.binEntropy (U f) := add_le_add hA_bound hB_bound
    _ = (4 * Real.logb 2 (2 * ((r' + 1 : ℕ) : ℝ)) / ((r' + 1 : ℕ) : ℝ)) *
          ∑ f : Fin (r' + 1) → β, (∏ j : Fin (r' + 1), w (f j)) *
            Real.binEntropy (1 - ∏ j : Fin (r' + 1), (1 - x (f j))) := by
      dsimp [r, W, U]; ring

end OneDCoupling

section ProductEntropyBridge

private lemma measureReal_snd_singleton_bool {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : MeasureTheory.Measure (Bool × Y))
    [MeasureTheory.IsFiniteMeasure ρ] (y : Y) :
    ρ.real {(true, y)} + ρ.real {(false, y)} = ρ.snd.real {y} := by
  classical
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real, MeasureTheory.Measure.real,
    MeasureTheory.Measure.snd_apply (measurableSet_singleton y)]
  have hpre : Prod.snd ⁻¹' ({y} : Set Y) =
      (({(true, y), (false, y)} : Finset (Bool × Y)) : Set (Bool × Y)) := by
    ext ⟨b, y'⟩; cases b <;> simp [eq_comm]
  rw [hpre, ← MeasureTheory.sum_measure_singleton]
  have hne : ((true, y) : Bool × Y) ≠ (false, y) := by simp
  rw [Finset.sum_pair hne, ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)]

private lemma condEntropyReal_bool_eq_sum_binEntropy {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : MeasureTheory.Measure (Bool × Y))
    [MeasureTheory.IsFiniteMeasure ρ] (W u : Y → ℝ)
    (hW : ∀ y, ρ.snd.real {y} = W y)
    (hfalse : ∀ y, ρ.real {(false, y)} = W y * (1 - u y))
    (hW₀ : ∀ y, 0 ≤ W y) (hu₀ : ∀ y, 0 ≤ u y) (hu₁ : ∀ y, u y ≤ 1) :
    condEntropyReal ρ = ∑ y : Y, W y * Real.binEntropy (u y) := by
  have htrue : ∀ y, ρ.real {(true, y)} = W y * u y := fun y ↦ by
    have hsum := measureReal_snd_singleton_bool ρ y
    rw [hW y, hfalse y] at hsum
    linarith
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, hW y, htrue y, hfalse y]
  rcases (hW₀ y).eq_or_lt with hW0 | hW_pos
  · simp [← hW0]
  · rcases (hu₀ y).eq_or_lt with hu0 | hu_pos
    · simp [← hu0, div_self hW_pos.ne']
    · rcases (hu₁ y).eq_or_lt with hu1 | hu_lt1
      · simp [hu1, div_self hW_pos.ne']
      · have h1u_pos : 0 < 1 - u y := sub_pos.mpr hu_lt1
        have hlog_f : Real.log (W y / (W y * (1 - u y))) = -Real.log (1 - u y) := by
          rw [show W y / (W y * (1 - u y)) = (1 - u y)⁻¹ by field_simp, Real.log_inv]
        have hlog_t : Real.log (W y / (W y * u y)) = -Real.log (u y) := by
          rw [show W y / (W y * u y) = (u y)⁻¹ by field_simp, Real.log_inv]
        rw [hlog_f, hlog_t, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          congrFun Real.negMulLog_def _, congrFun Real.negMulLog_def _]
        ring

private noncomputable def prodPMF {X : Type*} [Fintype X] (D : PMF X) (r : ℕ) :
    PMF (Fin r → X) :=
  PMF.ofFintype (fun ω ↦ ∏ j : Fin r, D (ω j)) (by
    have h := (Fintype.prod_sum (fun (_ : Fin r) (s : X) ↦ D s)).symm
    have hD1 : ∑ s : X, D s = 1 := by
      have hts := D.tsum_coe
      rwa [tsum_fintype] at hts
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hD1, one_pow] at h)

private lemma prodPMF_apply_toReal {X : Type*} [Fintype X] (D : PMF X) (r : ℕ)
    (ω : Fin r → X) :
    (prodPMF D r ω).toReal = ∏ j : Fin r, (D (ω j)).toReal := by
  rw [prodPMF, PMF.ofFintype_apply, ENNReal.toReal_prod]

private lemma map_prodPMF_real_singleton {X Z : Type*} [Fintype X] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (D : PMF X) (r : ℕ) (M : (Fin r → X) → Z) (z : Z) :
    ((prodPMF D r).toMeasure.map M).real {z} =
      ∑ ω : Fin r → X with M ω = z, ∏ j : Fin r, (D (ω j)).toReal := by
  classical
  have hM : Measurable M := Measurable.of_discrete
  rw [MeasureTheory.Measure.real,
    MeasureTheory.Measure.map_apply hM (measurableSet_singleton z)]
  have hpre : M ⁻¹' ({z} : Set Z) =
      ((Finset.univ.filter (fun ω : Fin r → X ↦ M ω = z) : Finset (Fin r → X)) :
        Set (Fin r → X)) := by
    ext ω; simp
  rw [hpre, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top _ _]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [(prodPMF D r).toMeasure_apply_singleton ω (measurableSet_singleton ω),
    prodPMF_apply_toReal]

private lemma map_prodPMF_coord_zero_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (D : PMF X) {r' : ℕ} :
    (prodPMF D (r' + 1)).toMeasure.map (fun ω ↦ ω 0) = D.toMeasure := by
  classical
  rw [← (D.toMeasure).toPMF_toMeasure,
    ← ((prodPMF D (r' + 1)).toMeasure.map (fun ω ↦ ω 0)).toPMF_toMeasure]
  congr 1
  ext s
  rw [MeasureTheory.Measure.toPMF_apply, MeasureTheory.Measure.toPMF_apply]
  have hreal : ((prodPMF D (r' + 1)).toMeasure.map (fun ω ↦ ω 0)).real {s} =
      D.toMeasure.real {s} := by
    rw [map_prodPMF_real_singleton, MeasureTheory.Measure.real,
      D.toMeasure_apply_singleton s (measurableSet_singleton s), Finset.sum_filter,
      ← (splitCoordEquiv (0 : Fin (r' + 1)) X).sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ a : X, ∑ g : Fin r' → X,
        (if splitCoordEquiv (0 : Fin (r' + 1)) X (a, g) 0 = s then
          ∏ j : Fin (r' + 1), (D (splitCoordEquiv (0 : Fin (r' + 1)) X (a, g) j)).toReal
        else 0) = if a = s then (D s).toReal else 0 := by
      intro a
      have h0 : ∀ g : Fin r' → X, splitCoordEquiv (0 : Fin (r' + 1)) X (a, g) 0 = a :=
        fun g ↦ Fin.insertNth_apply_same (α := fun _ ↦ X) 0 a g
      simp_rw [h0]
      by_cases ha : a = s
      · subst ha
        simp only [↓reduceIte]
        have hprod : ∀ g : Fin r' → X,
            ∏ j : Fin (r' + 1), (D (splitCoordEquiv (0 : Fin (r' + 1)) X (a, g) j)).toReal =
              (D a).toReal * ∏ j : Fin r', (D (g j)).toReal := fun g ↦ by
          rw [Fin.prod_univ_succAbove _ 0, h0 g]
          rfl
        simp_rw [hprod, ← Finset.mul_sum, sum_prod_weight_eq_one (pmf_sum_toReal_eq_one D) r',
          mul_one]
      · simp [ha]
    simp_rw [hinner]
    simp
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)).mp hreal

private noncomputable def condWeight {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (pref : X → β) (b : β) : ℝ :=
  ∑ s : X with pref s = b, (D s).toReal

private noncomputable def condProb {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (bit : X → Bool) (pref : X → β) (b : β) : ℝ :=
  if condWeight D pref b = 0 then 0 else
    (∑ s : X with pref s = b ∧ bit s = true, (D s).toReal) / condWeight D pref b

private lemma condWeight_nonneg {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (pref : X → β) (b : β) : 0 ≤ condWeight D pref b :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma condWeight_sum {X β : Type*} [Fintype X] [Fintype β] [DecidableEq β]
    (D : PMF X) (pref : X → β) : ∑ b : β, condWeight D pref b = 1 := by
  dsimp [condWeight]
  rw [Finset.sum_fiberwise_of_maps_to (g := pref) (fun _ _ ↦ Finset.mem_univ _)]
  exact pmf_sum_toReal_eq_one D

private lemma condProb_nonneg {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (bit : X → Bool) (pref : X → β) (b : β) : 0 ≤ condProb D bit pref b := by
  dsimp [condProb]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (condWeight_nonneg D pref b)

private lemma condProb_le_one {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (bit : X → Bool) (pref : X → β) (b : β) : condProb D bit pref b ≤ 1 := by
  dsimp [condProb]
  split_ifs with hb
  · exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (condWeight_nonneg D pref b) (Ne.symm hb))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.1⟩

private lemma condWeight_mul_condProb {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (bit : X → Bool) (pref : X → β) (b : β) :
    condWeight D pref b * condProb D bit pref b =
      ∑ s : X with pref s = b ∧ bit s = true, (D s).toReal := by
  dsimp [condProb]
  split_ifs with hb
  · rw [hb, zero_mul]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hle : (D s).toReal ≤ condWeight D pref b :=
      Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1⟩)
    exact le_antisymm (hle.trans_eq hb) ENNReal.toReal_nonneg
  · exact mul_div_cancel₀ _ hb

private lemma condWeight_mul_one_sub_condProb {X β : Type*} [Fintype X] [DecidableEq β]
    (D : PMF X) (bit : X → Bool) (pref : X → β) (b : β) :
    condWeight D pref b * (1 - condProb D bit pref b) =
      ∑ s : X with pref s = b ∧ bit s = false, (D s).toReal := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s : X ↦ pref s = b)) (fun s ↦ bit s = true) (fun s ↦ (D s).toReal)
  have h1 : (Finset.univ.filter (fun s : X ↦ pref s = b)).filter (fun s ↦ bit s = true) =
      Finset.univ.filter (fun s ↦ pref s = b ∧ bit s = true) := by ext s; simp
  have h2 : (Finset.univ.filter (fun s : X ↦ pref s = b)).filter (fun s ↦ ¬ (bit s = true)) =
      Finset.univ.filter (fun s ↦ pref s = b ∧ bit s = false) := by
    ext s; simp [Bool.not_eq_true]
  rw [h1, h2] at hsplit
  change _ = condWeight D pref b at hsplit
  rw [mul_sub, mul_one, condWeight_mul_condProb]
  linarith

private lemma prodPMF_coord_condEntropyReal {X β : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (D : PMF X) (r' : ℕ) (bit : X → Bool) (pref : X → β) :
    condEntropyRVReal (fun ω : Fin (r' + 1) → X ↦ bit (ω 0))
      (fun ω ↦ pref (ω 0)) (prodPMF D (r' + 1)).toMeasure =
      ∑ b : β, condWeight D pref b * Real.binEntropy (condProb D bit pref b) := by
  classical
  have hmap_eq :
      (prodPMF D (r' + 1)).toMeasure.map (fun ω ↦ (bit (ω 0), pref (ω 0))) =
        D.toMeasure.map (fun s ↦ (bit s, pref s)) := by
    have hcomp : (fun ω : Fin (r' + 1) → X ↦ (bit (ω 0), pref (ω 0))) =
        (fun s ↦ (bit s, pref s)) ∘ (fun ω ↦ ω 0) := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      map_prodPMF_coord_zero_eq D]
  rw [condEntropyRVReal_def, hmap_eq]
  refine condEntropyReal_bool_eq_sum_binEntropy _
    (condWeight D pref) (condProb D bit pref) ?_ ?_
    (condWeight_nonneg D pref) (condProb_nonneg D bit pref) (condProb_le_one D bit pref)
  · intro b
    have hsnd : (D.toMeasure.map (fun s ↦ (bit s, pref s))).snd = D.toMeasure.map pref := by
      rw [MeasureTheory.Measure.snd, MeasureTheory.Measure.map_map measurable_snd
        Measurable.of_discrete]
      rfl
    rw [hsnd, MeasureTheory.Measure.real,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
    have hpre : pref ⁻¹' ({b} : Set β) =
        ((Finset.univ.filter (fun s : X ↦ pref s = b) : Finset X) : Set X) := by
      ext s; simp
    rw [hpre, ← MeasureTheory.sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top _ _]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [D.toMeasure_apply_singleton s (measurableSet_singleton s)]
  · intro b
    rw [MeasureTheory.Measure.real,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton (false, b))]
    have hpre : (fun s : X ↦ (bit s, pref s)) ⁻¹' ({(false, b)} : Set (Bool × β)) =
        ((Finset.univ.filter (fun s : X ↦ pref s = b ∧ bit s = false) : Finset X) : Set X) := by
      ext s; simp [Prod.ext_iff, and_comm]
    rw [hpre, ← MeasureTheory.sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top _ _,
      condWeight_mul_one_sub_condProb]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [D.toMeasure_apply_singleton s (measurableSet_singleton s)]

private lemma prodPMF_or_condEntropyReal {X β : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (D : PMF X) (r' : ℕ) (bit : X → Bool) (pref : X → β) :
    condEntropyRVReal (fun ω : Fin (r' + 1) → X ↦ decide (∃ j, bit (ω j) = true))
      (fun ω j ↦ pref (ω j)) (prodPMF D (r' + 1)).toMeasure =
      ∑ f : Fin (r' + 1) → β, (∏ j : Fin (r' + 1), condWeight D pref (f j)) *
        Real.binEntropy (1 - ∏ j : Fin (r' + 1), (1 - condProb D bit pref (f j))) := by
  classical
  let P : MeasureTheory.Measure (Fin (r' + 1) → X) := (prodPMF D (r' + 1)).toMeasure
  have _ : MeasureTheory.IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  let M : (Fin (r' + 1) → X) → Bool × (Fin (r' + 1) → β) :=
    fun ω ↦ (decide (∃ j, bit (ω j) = true), fun j ↦ pref (ω j))
  let ρ : MeasureTheory.Measure (Bool × (Fin (r' + 1) → β)) := P.map M
  have _ : MeasureTheory.IsFiniteMeasure ρ := inferInstance
  let W : (Fin (r' + 1) → β) → ℝ := fun f ↦ ∏ j : Fin (r' + 1), condWeight D pref (f j)
  let u : (Fin (r' + 1) → β) → ℝ :=
    fun f ↦ 1 - ∏ j : Fin (r' + 1), (1 - condProb D bit pref (f j))
  change condEntropyRVReal (fun ω : Fin (r' + 1) → X ↦ decide (∃ j, bit (ω j) = true))
    (fun ω j ↦ pref (ω j)) P = ∑ f : Fin (r' + 1) → β, W f * Real.binEntropy (u f)
  rw [condEntropyRVReal_def]
  change condEntropyReal ρ = ∑ f : Fin (r' + 1) → β, W f * Real.binEntropy (u f)
  refine condEntropyReal_bool_eq_sum_binEntropy ρ W u ?_ ?_
    (fun f ↦ Finset.prod_nonneg fun j _ ↦ condWeight_nonneg D pref (f j))
    (fun f ↦ sub_nonneg.mpr (prod_le_one_of_Icc Finset.univ
      (fun j _ ↦ sub_nonneg.mpr (condProb_le_one D bit pref (f j)))
      (fun j _ ↦ sub_le_self 1 (condProb_nonneg D bit pref (f j)))))
    (fun f ↦ sub_le_self 1 (Finset.prod_nonneg fun j _ ↦
      sub_nonneg.mpr (condProb_le_one D bit pref (f j))))
  · intro f
    have hsnd : ρ.snd = P.map (fun ω j ↦ pref (ω j)) := by
      dsimp [ρ, M]
      rw [MeasureTheory.Measure.snd, MeasureTheory.Measure.map_map measurable_snd
        Measurable.of_discrete]
      rfl
    rw [hsnd]
    dsimp [P, W]
    rw [map_prodPMF_real_singleton, Finset.sum_filter]
    have hsum_eq :
        (∑ ω : Fin (r' + 1) → X,
            if (fun j ↦ pref (ω j)) = f then ∏ j : Fin (r' + 1), (D (ω j)).toReal else 0) =
          ∑ ω : Fin (r' + 1) → X,
            ∏ j : Fin (r' + 1), (if pref (ω j) = f j then (D (ω j)).toReal else 0) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : (fun j ↦ pref (ω j)) = f
      · simp [congr_fun h]
      · have hj : ∃ j₀, pref (ω j₀) ≠ f j₀ := not_forall.mp (fun ha ↦ h (funext ha))
        obtain ⟨j₀, hj₀⟩ := hj
        have h0 : ∏ j : Fin (r' + 1),
            (if pref (ω j) = f j then (D (ω j)).toReal else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        simp [h, h0]
    rw [hsum_eq, ← Fintype.prod_sum (fun j s ↦ if pref s = f j then (D s).toReal else 0)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [condWeight, Finset.sum_filter]
  · intro f
    rw [map_prodPMF_real_singleton, Finset.sum_filter]
    have hsum_eq :
        (∑ ω : Fin (r' + 1) → X,
            if (decide (∃ j, bit (ω j) = true), fun j ↦ pref (ω j)) = (false, f) then
              ∏ j : Fin (r' + 1), (D (ω j)).toReal
            else 0) =
          ∑ ω : Fin (r' + 1) → X,
            ∏ j : Fin (r' + 1),
              (if pref (ω j) = f j ∧ bit (ω j) = false then (D (ω j)).toReal else 0) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : (decide (∃ j, bit (ω j) = true), fun j ↦ pref (ω j)) = (false, f)
      · have hp : ∀ j, pref (ω j) = f j ∧ bit (ω j) = false := by
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp at h1 h2
          rw [decide_eq_false_iff_not, not_exists] at h1
          intro j
          exact ⟨congr_fun h2 j, Bool.eq_false_iff.mpr (h1 j)⟩
        simp [hp]
      · have hnot : ¬ ∀ j, pref (ω j) = f j ∧ bit (ω j) = false := by
          intro hp
          apply h
          ext
          · simp [fun j ↦ (hp j).2]
          · exact (hp _).1
        obtain ⟨j₀, hj₀⟩ := not_forall.mp hnot
        have h0 : ∏ j : Fin (r' + 1),
            (if pref (ω j) = f j ∧ bit (ω j) = false then (D (ω j)).toReal else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        simp [h, h0]
    rw [hsum_eq,
      ← Fintype.prod_sum (fun j s ↦ if pref s = f j ∧ bit s = false then (D s).toReal else 0)]
    have hprod_eq :
        (∏ j : Fin (r' + 1), ∑ s : X,
            if pref s = f j ∧ bit s = false then (D s).toReal else 0) =
          ∏ j : Fin (r' + 1), condWeight D pref (f j) * (1 - condProb D bit pref (f j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, condWeight_mul_one_sub_condProb]
    rw [hprod_eq, Finset.prod_mul_distrib]
    ring

private lemma pmfShannonEntropyReal_le_of_lt {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) {p : ℝ} (hp₀ : 0 < p) (hp_lt : p < 1 / 32)
    (D : PMF ↥ℱ) (hD : ℱ.IsSmoothPMF p D) :
    pmfShannonEntropyReal D ≤
      256 * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ) := by
  classical
  let U₀ : Finset α := ℱ.biUnion id
  let m : ℕ := #U₀
  by_cases hm0 : m = 0
  · have hU₀ : U₀ = ∅ := Finset.card_eq_zero.mp hm0
    have hcard_le : #ℱ ≤ 1 := by
      refine Finset.card_le_one.mpr fun A hA B hB ↦ ?_
      have hA0 : A = ∅ := Finset.subset_empty.mp (hU₀ ▸ Finset.subset_biUnion_of_mem id hA)
      have hB0 : B = ∅ := Finset.subset_empty.mp (hU₀ ▸ Finset.subset_biUnion_of_mem id hB)
      exact hA0.trans hB0.symm
    have hlog_card : Real.log (Fintype.card ↥ℱ : ℝ) ≤ 0 := by
      rw [Fintype.card_coe]
      have h1 : (#ℱ : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      have hpos : (0 : ℝ) < (#ℱ : ℝ) := by
        have _ : Nonempty ↥ℱ := D.support_nonempty.nonempty
        exact_mod_cast (by rw [← Fintype.card_coe]; exact Fintype.card_pos (α := ↥ℱ) : 0 < #ℱ)
      exact Real.log_nonpos hpos.le h1
    have h1uc : (1 : ℝ) ≤ (#(ℱ.unionClosure) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_unionClosure ℱ⟩
    have hlog_uc : 0 ≤ Real.log (#(ℱ.unionClosure) : ℝ) := Real.log_nonneg h1uc
    have h2p : 1 ≤ 2 / p := by rw [one_le_div hp₀]; linarith
    have hlogb_nn : 0 ≤ Real.logb 2 (2 / p) := Real.logb_nonneg one_lt_two h2p
    have hEnt : pmfShannonEntropyReal D ≤ 0 :=
      (pmfShannonEntropyReal_le_log_card D).trans hlog_card
    exact hEnt.trans (by positivity)
  · let r₀ : ℕ := Nat.floor (1 / (16 * p))
    have h2_le_inv16p : (2 : ℝ) ≤ 1 / (16 * p) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hr₀_ge2 : 2 ≤ r₀ := Nat.le_floor h2_le_inv16p
    let r' : ℕ := r₀ - 1
    let r : ℕ := r' + 1
    have hr_eq : r = r₀ := by dsimp [r, r']; omega
    have hr_ge2 : 2 ≤ r := by omega
    have hr'_ge1 : 1 ≤ r' := by omega
    have hr_le : (r : ℝ) ≤ 1 / (16 * p) := by
      rw [hr_eq]; exact Nat.floor_le (by positivity)
    have hr_gt : 1 / (16 * p) < (r : ℝ) + 1 := by
      rw [hr_eq]; exact Nat.lt_floor_add_one _
    have hr_pos : (0 : ℝ) < r := by positivity
    have hp_le_inv16r : p ≤ 1 / (16 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * p)).mp hr_le
      linarith
    have hinv_r_lt : 1 / (r : ℝ) < 32 * p := by
      have h1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      have h2 : 1 / (16 * p) < 2 * (r : ℝ) := hr_gt.trans_le h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * p)] at h2
      rw [div_lt_iff₀ hr_pos]
      linarith
    have hr2_le_2p : 2 * (r : ℝ) ≤ 2 / p := by
      calc
        2 * (r : ℝ) ≤ 2 * (1 / (16 * p)) := by linarith
        _ = 1 / (8 * p) := by ring
        _ ≤ 2 / p := by rw [div_le_div_iff₀ (by positivity) hp₀]; linarith
    let e : ↥U₀ ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe U₀)
    let vec : ↥ℱ → (Fin m → Bool) := fun S i ↦ decide ((e.symm i).1 ∈ (S : Finset α))
    have hvec_inj : Function.Injective vec := by
      intro S₁ S₂ hEq
      ext x
      constructor
      · intro hx₁
        have hxU : x ∈ U₀ := Finset.mem_biUnion.mpr ⟨S₁.1, S₁.2, hx₁⟩
        have hbit := congr_fun hEq (e ⟨x, hxU⟩)
        dsimp [vec] at hbit
        rw [e.symm_apply_apply] at hbit
        exact decide_eq_true_iff.mp (hbit.symm.trans (decide_eq_true hx₁))
      · intro hx₂
        have hxU : x ∈ U₀ := Finset.mem_biUnion.mpr ⟨S₂.1, S₂.2, hx₂⟩
        have hbit := congr_fun hEq (e ⟨x, hxU⟩)
        dsimp [vec] at hbit
        rw [e.symm_apply_apply] at hbit
        exact decide_eq_true_iff.mp (hbit.trans (decide_eq_true hx₂))
    let _ : MeasurableSpace ↥ℱ := ⊤
    have _ : MeasurableSingletonClass ↥ℱ := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace ↥(ℱ.unionClosure) := ⊤
    have _ : MeasurableSingletonClass ↥(ℱ.unionClosure) := ⟨fun _ ↦ trivial⟩
    let P : MeasureTheory.Measure (Fin r → ↥ℱ) := (prodPMF D r).toMeasure
    have _ : MeasureTheory.IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
    let X : Fin r → (Fin r → ↥ℱ) → (Fin m → Bool) := fun j ω ↦ vec (ω j)
    let U : (Fin r → ↥ℱ) → (Fin m → Bool) := fun ω i ↦ decide (∃ j : Fin r, X j ω i = true)
    let unionSet : (Fin r → ↥ℱ) → ↥(ℱ.unionClosure) := fun ω ↦
      ⟨Finset.univ.biUnion (fun j : Fin r ↦ (ω j : Finset α)),
        Finset.mem_unionClosure_iff.mpr
          ⟨Finset.univ.image (fun j : Fin r ↦ (ω j : Finset α)),
            fun A hA ↦ by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
              exact (ω j).2,
            by ext x; simp⟩⟩
    let gUc : ↥(ℱ.unionClosure) → (Fin m → Bool) :=
      fun S i ↦ decide ((e.symm i).1 ∈ (S : Finset α))
    have hU_factor : U = gUc ∘ unionSet := by
      funext ω i
      dsimp [U, gUc, unionSet, X, vec]
      simp [Finset.mem_biUnion]
    have hU_ent_le : shannonEntropyRVReal U P ≤ Real.log (#(ℱ.unionClosure) : ℝ) := by
      rw [hU_factor]
      calc
        shannonEntropyRVReal (gUc ∘ unionSet) P
            ≤ shannonEntropyRVReal unionSet P :=
          shannonEntropyRVReal_comp_le Measurable.of_discrete.aemeasurable
            Measurable.of_discrete
        _ ≤ Real.log (Fintype.card ↥(ℱ.unionClosure) : ℝ) :=
          shannonEntropyReal_le_log_card (P.map unionSet)
        _ = Real.log (#(ℱ.unionClosure) : ℝ) := by rw [Fintype.card_coe]
    have hmap0 : P.map (fun ω ↦ ω 0) = D.toMeasure := map_prodPMF_coord_zero_eq D
    have hD_ent_eq : pmfShannonEntropyReal D = shannonEntropyRVReal (X 0) P := by
      have hX0 : X 0 = vec ∘ (fun ω ↦ ω 0) := rfl
      rw [shannonEntropyRVReal_def, hX0,
        ← MeasureTheory.Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        hmap0, PMF.toMeasure_map vec D Measurable.of_discrete,
        shannonEntropyReal_toMeasure (D.map vec),
        pmfShannonEntropyReal_map_of_injective D hvec_inj]
    have hX0_chain : shannonEntropyRVReal (X 0) P =
        ∑ i : Fin m, condEntropyRVReal (fun ω ↦ X 0 ω i)
          (fun ω (k : Fin i.val) ↦ X 0 ω ⟨k.val, k.isLt.trans i.isLt⟩) P :=
      shannonEntropyRVReal_pi_fin (U := fun i ω ↦ X 0 ω i)
        fun _ ↦ Measurable.of_discrete.aemeasurable
    have hU_chain : shannonEntropyRVReal U P =
        ∑ i : Fin m, condEntropyRVReal (fun ω ↦ U ω i)
          (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) P :=
      shannonEntropyRVReal_pi_fin (U := fun i ω ↦ U ω i)
        fun _ ↦ Measurable.of_discrete.aemeasurable
    have hcoord_le : ∀ i : Fin m,
        condEntropyRVReal (fun ω ↦ X 0 ω i)
            (fun ω (k : Fin i.val) ↦ X 0 ω ⟨k.val, k.isLt.trans i.isLt⟩) P ≤
          (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) *
            condEntropyRVReal (fun ω ↦ U ω i)
              (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) P := by
      intro i
      let β := Fin i.val → Bool
      let pref : ↥ℱ → β := fun S k ↦ vec S ⟨k.val, k.isLt.trans i.isLt⟩
      let bit : ↥ℱ → Bool := fun S ↦ vec S i
      have hwx_avg :
          ∑ b : β, condWeight D pref b * condProb D bit pref b ≤ 1 / (16 * (r : ℝ)) := by
        simp_rw [condWeight_mul_condProb]
        have hsum_true : ∑ b : β, ∑ S : ↥ℱ with pref S = b ∧ bit S = true, (D S).toReal =
            ℱ.pmfElementProb D (e.symm i).1 := by
          rw [pmfElementProb_eq_sum_filter]
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun S : ↥ℱ ↦ bit S = true)) (t := (Finset.univ : Finset β))
            (g := pref) (fun _ _ ↦ Finset.mem_univ _) (fun S ↦ (D S).toReal)
          have hcongr : ∀ b : β,
              (∑ S : ↥ℱ with pref S = b ∧ bit S = true, (D S).toReal) =
                ∑ S ∈ (Finset.univ.filter (fun S : ↥ℱ ↦ bit S = true)) with pref S = b,
                  (D S).toReal := fun b ↦
            Finset.sum_congr (by ext S; simp [and_comm]) fun _ _ ↦ rfl
          simp_rw [hcongr]
          rw [hfib]
          exact Finset.sum_congr (by ext S; simp [bit, vec]) fun _ _ ↦ rfl
        rw [hsum_true]
        exact (hD (e.symm i).1).trans hp_le_inv16r
      have h1d := coupling_1d_ineq (condWeight_nonneg D pref) (condWeight_sum D pref)
        (condProb_nonneg D bit pref) (condProb_le_one D bit pref) hr'_ge1 hwx_avg
      have hX0_cond : condEntropyRVReal (fun ω ↦ X 0 ω i)
          (fun ω (k : Fin i.val) ↦ X 0 ω ⟨k.val, k.isLt.trans i.isLt⟩) P =
          ∑ b : β, condWeight D pref b * Real.binEntropy (condProb D bit pref b) :=
        prodPMF_coord_condEntropyReal D r' bit pref
      have hU_cond : condEntropyRVReal (fun ω ↦ U ω i)
          (fun ω (j : Fin r) (k : Fin i.val) ↦ X j ω ⟨k.val, k.isLt.trans i.isLt⟩) P =
          ∑ f : Fin r → β, (∏ j : Fin r, condWeight D pref (f j)) *
            Real.binEntropy (1 - ∏ j : Fin r, (1 - condProb D bit pref (f j))) :=
        prodPMF_or_condEntropyReal D r' bit pref
      have hdpi :
          condEntropyRVReal (fun ω ↦ U ω i)
              (fun ω (j : Fin r) (k : Fin i.val) ↦ X j ω ⟨k.val, k.isLt.trans i.isLt⟩) P ≤
            condEntropyRVReal (fun ω ↦ U ω i)
              (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) P := by
        let h_agg : (Fin r → Fin i.val → Bool) → (Fin i.val → Bool) :=
          fun y k ↦ decide (∃ j : Fin r, y j k = true)
        have hcomp : (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) =
            h_agg ∘ (fun ω (j : Fin r) (k : Fin i.val) ↦ X j ω ⟨k.val, k.isLt.trans i.isLt⟩) :=
          rfl
        rw [hcomp]
        exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable Measurable.of_discrete
      have hc_nn : 0 ≤ 4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) (by linarith [two_le_logb_two_mul hr_ge2])) hr_pos.le
      calc
        condEntropyRVReal (fun ω ↦ X 0 ω i)
            (fun ω (k : Fin i.val) ↦ X 0 ω ⟨k.val, k.isLt.trans i.isLt⟩) P
            = ∑ b : β, condWeight D pref b * Real.binEntropy (condProb D bit pref b) := hX0_cond
        _ ≤ (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) *
              condEntropyRVReal (fun ω ↦ U ω i)
                (fun ω (j : Fin r) (k : Fin i.val) ↦ X j ω ⟨k.val, k.isLt.trans i.isLt⟩) P := by
          rw [hU_cond]; exact h1d
        _ ≤ (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) *
              condEntropyRVReal (fun ω ↦ U ω i)
                (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) P :=
          mul_le_mul_of_nonneg_left hdpi hc_nn
    have h2p : 1 ≤ 2 / p := by rw [one_le_div hp₀]; linarith
    have hlog2p_nn : 0 ≤ Real.logb 2 (2 / p) := Real.logb_nonneg one_lt_two h2p
    have hc_le_256 :
        4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ) ≤ 256 * (p * Real.logb 2 (2 / p)) := by
      have hlog_le : Real.logb 2 (2 * (r : ℝ)) ≤ Real.logb 2 (2 / p) := by
        rw [Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hr2_le_2p)
          (Real.log_pos one_lt_two).le
      calc
        4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)
            = 4 * Real.logb 2 (2 * (r : ℝ)) * (1 / (r : ℝ)) := by ring
        _ ≤ 4 * Real.logb 2 (2 / p) * (32 * p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hinv_r_lt.le
            (by positivity) (mul_nonneg (by norm_num) hlog2p_nn)
        _ = 128 * (p * Real.logb 2 (2 / p)) := by ring
        _ ≤ 256 * (p * Real.logb 2 (2 / p)) := by
          linarith [mul_nonneg hp₀.le hlog2p_nn]
    have h1uc : (1 : ℝ) ≤ (#(ℱ.unionClosure) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_unionClosure ℱ⟩
    have hlog_uc_nn : 0 ≤ Real.log (#(ℱ.unionClosure) : ℝ) := Real.log_nonneg h1uc
    have hc_nn : 0 ≤ 4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (by linarith [two_le_logb_two_mul hr_ge2])) hr_pos.le
    calc
      pmfShannonEntropyReal D = shannonEntropyRVReal (X 0) P := hD_ent_eq
      _ = ∑ i : Fin m, condEntropyRVReal (fun ω ↦ X 0 ω i)
            (fun ω (k : Fin i.val) ↦ X 0 ω ⟨k.val, k.isLt.trans i.isLt⟩) P := hX0_chain
      _ ≤ ∑ i : Fin m, (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) *
            condEntropyRVReal (fun ω ↦ U ω i)
              (fun ω (k : Fin i.val) ↦ U ω ⟨k.val, k.isLt.trans i.isLt⟩) P :=
        Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) * shannonEntropyRVReal U P := by
        rw [← Finset.mul_sum, hU_chain]
      _ ≤ (4 * Real.logb 2 (2 * (r : ℝ)) / (r : ℝ)) * Real.log (#(ℱ.unionClosure) : ℝ) :=
        mul_le_mul_of_nonneg_left hU_ent_le hc_nn
      _ ≤ 256 * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ) :=
        mul_le_mul_of_nonneg_right hc_le_256 hlog_uc_nn

end ProductEntropyBridge

section AmplificationTheorems

variable {α : Type*} [DecidableEq α]

/-- **Union-entropy amplification (explicit constant `C = 256`, natural logarithms)**:
for every `p`-smooth distribution `D : PMF ↥ℱ` with `0 < p < 1`,
`H(D) ≤ 256 * (p * log₂ (2 / p)) * log |𝒰(ℱ)|`. -/
theorem pmfShannonEntropyReal_le_mul_log_unionClosure_of_isSmoothPMF
    (ℱ : Finset (Finset α)) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (D : PMF ↥ℱ) (hD : ℱ.IsSmoothPMF p D) :
    pmfShannonEntropyReal D ≤
      256 * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ) := by
  by_cases hp_lt : p < 1 / 32
  · exact pmfShannonEntropyReal_le_of_lt ℱ hp₀ hp_lt D hD
  · have hp_ge : 1 / 32 ≤ p := not_lt.mp hp_lt
    have hcard_le : #ℱ ≤ #(ℱ.unionClosure) := Finset.card_le_card (Finset.subset_unionClosure ℱ)
    have hcard_pos : 0 < #ℱ := by
      have _ : Nonempty ↥ℱ := D.support_nonempty.nonempty
      rw [← Fintype.card_coe]
      exact Fintype.card_pos (α := ↥ℱ)
    have hlog_le : Real.log (Fintype.card ↥ℱ : ℝ) ≤ Real.log (#(ℱ.unionClosure) : ℝ) := by
      rw [Fintype.card_coe]
      exact Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le)
    have h1uc : (1 : ℝ) ≤ (#(ℱ.unionClosure) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_unionClosure ℱ⟩
    have hlog_uc_nn : 0 ≤ Real.log (#(ℱ.unionClosure) : ℝ) := Real.log_nonneg h1uc
    have hcoeff : 1 ≤ 256 * (p * Real.logb 2 (2 / p)) := by
      linarith [concave_log_two_div_bound hp_ge hp₁.le]
    calc
      pmfShannonEntropyReal D ≤ Real.log (Fintype.card ↥ℱ : ℝ) :=
        pmfShannonEntropyReal_le_log_card D
      _ ≤ Real.log (#(ℱ.unionClosure) : ℝ) := hlog_le
      _ ≤ 256 * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ) :=
        le_mul_of_one_le_left hlog_uc_nn hcoeff

/-- **Union-entropy amplification (existential constant)**: there exists an absolute constant
`C > 0` such that for every ground type `α : Type u`, every finite family `ℱ : Finset (Finset α)`,
every `p ∈ (0, 1)`, and every `p`-smooth `D : PMF ↥ℱ`,
`H(D) ≤ C * (p * log₂ (2 / p)) * log |𝒰(ℱ)|`. -/
theorem pmfShannonEntropyReal_le_of_isSmoothPMF.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)) {p : ℝ},
        0 < p → p < 1 → ∀ (D : PMF ↥ℱ), ℱ.IsSmoothPMF p D →
          pmfShannonEntropyReal D ≤
            C * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ) :=
  ⟨256, by norm_num, fun {α} _ ℱ {p} hp₀ hp₁ D hD ↦
    pmfShannonEntropyReal_le_mul_log_unionClosure_of_isSmoothPMF ℱ hp₀ hp₁ D hD⟩

/-- **Union-entropy amplification (base-2 logarithms, `p ∈ (0, 1)`)**:
for every `p`-smooth distribution `D : PMF ↥ℱ` with `0 < p < 1`,
`H₂(D) ≤ 256 * (p * log₂ (2 / p)) * log₂ |𝒰(ℱ)|`. -/
theorem pmfShannonEntropyReal_div_log_two_le_unionClosure
    (ℱ : Finset (Finset α)) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (D : PMF ↥ℱ) (hD : ℱ.IsSmoothPMF p D) :
    pmfShannonEntropyReal D / Real.log 2 ≤
      256 * (p * Real.logb 2 (2 / p)) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := pmfShannonEntropyReal_le_mul_log_unionClosure_of_isSmoothPMF ℱ hp₀ hp₁ D hD
  rw [Real.logb]
  calc
    pmfShannonEntropyReal D / Real.log 2
        ≤ (256 * (p * Real.logb 2 (2 / p)) * Real.log (#(ℱ.unionClosure) : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_right h hlog2_pos.le
    _ = 256 * (p * Real.logb 2 (2 / p)) * (Real.log (#(ℱ.unionClosure) : ℝ) / Real.log 2) := by
      ring

/-- **Union-entropy amplification (base-2 logarithms, `p ∈ (0, 1/2]`)**:
for every `p`-smooth distribution `D : PMF ↥ℱ` with `0 < p ≤ 1 / 2`,
`H₂(D) ≤ 512 * (p * log₂ (1 / p)) * log₂ |𝒰(ℱ)|`. -/
theorem pmfShannonEntropyReal_div_log_two_le_inv_unionClosure
    (ℱ : Finset (Finset α)) {p : ℝ} (hp₀ : 0 < p) (hp_half : p ≤ 1 / 2)
    (D : PMF ↥ℱ) (hD : ℱ.IsSmoothPMF p D) :
    pmfShannonEntropyReal D / Real.log 2 ≤
      512 * (p * Real.logb 2 (1 / p)) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := by
  have hp₁ : p < 1 := by linarith
  have hbase := pmfShannonEntropyReal_div_log_two_le_unionClosure ℱ hp₀ hp₁ D hD
  have h2_le_inv : 2 ≤ 1 / p := by rw [le_div_iff₀ hp₀]; linarith
  have h2p_le_sq : 2 / p ≤ (1 / p) ^ 2 := by
    calc
      2 / p = 2 * (1 / p) := by ring
      _ ≤ (1 / p) * (1 / p) := mul_le_mul_of_nonneg_right h2_le_inv (one_div_pos.mpr hp₀).le
      _ = (1 / p) ^ 2 := (sq (1 / p)).symm
  have hlogb_le : Real.logb 2 (2 / p) ≤ 2 * Real.logb 2 (1 / p) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, Real.logb, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos,
      show (2 : ℝ) * Real.log (1 / p) = ((2 : ℕ) : ℝ) * Real.log (1 / p) by norm_num,
      ← Real.log_pow]
    exact Real.log_le_log (div_pos (by norm_num) hp₀) h2p_le_sq
  have h1uc : (1 : ℝ) ≤ (#(ℱ.unionClosure) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_unionClosure ℱ⟩
  have hlogb_uc_nn : 0 ≤ Real.logb 2 (#(ℱ.unionClosure) : ℝ) :=
    Real.logb_nonneg one_lt_two h1uc
  calc
    pmfShannonEntropyReal D / Real.log 2
        ≤ 256 * (p * Real.logb 2 (2 / p)) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := hbase
    _ ≤ 256 * (p * (2 * Real.logb 2 (1 / p))) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := by
      gcongr
    _ = 512 * (p * Real.logb 2 (1 / p)) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := by ring

end AmplificationTheorems

section Witnesses

private lemma card_pair_singleton_fin_two :
    #({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) = 2 := by
  decide

private lemma card_unionClosure_pair_singleton_fin_two :
    #(({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).unionClosure) = 4 := by
  decide

private lemma isSmoothPMF_of_pair_singleton_fin_two {p : ℝ} (hp : 1 / 2 ≤ p)
    (D : PMF ↥({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))))
    (hterm : ∀ S, (D S).toReal = 1 / 2) :
    ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).IsSmoothPMF p D := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
  intro x
  rw [pmfElementProb_def]
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  let S0 : ↥ℱ := ⟨{0}, by simp [ℱ]⟩
  let S1 : ↥ℱ := ⟨{1}, by simp [ℱ]⟩
  have hS01 : S0 ≠ S1 := fun h ↦ h01 (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ↥ℱ) = {S0, S1} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp S.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  rw [huniv, Finset.sum_pair hS01]
  fin_cases x
  · rw [hterm S0, hterm S1]; simp [S0, S1]; linarith
  · rw [hterm S0, hterm S1]; simp [S0, S1]; linarith

/-- **Base-case positive-entropy witness**: on `ℱ = {{0}, {1}}` over `Fin 2`, the uniform
distribution is `(1 / 2)`-smooth, attains `H₂(D) = 1 > 0`, and has `|𝒰(ℱ)| = 4`. -/
theorem exists_fin_two_isSmoothPMF_pos_entropy :
    ∃ D : PMF ↥({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))),
      ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).IsSmoothPMF (1 / 2) D ∧
        0 < pmfShannonEntropyReal D ∧
        pmfShannonEntropyReal D / Real.log 2 = 1 ∧
        #(({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).unionClosure) = 4 := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
  have _ : Nonempty ↥ℱ := ⟨⟨{0}, by simp [ℱ]⟩⟩
  let D : PMF ↥ℱ := PMF.uniformFintype ↥ℱ
  have hcard : Fintype.card ↥ℱ = 2 := by
    rw [Fintype.card_coe]; exact card_pair_singleton_fin_two
  have hterm : ∀ S : ↥ℱ, (D S).toReal = 1 / 2 := fun S ↦ by
    simp [D, hcard]
  have hent : pmfShannonEntropyReal D = Real.log 2 := by
    have h := (pmfShannonEntropyReal_eq_log_card_iff D).mpr rfl
    rwa [hcard, Nat.cast_ofNat] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨D, isSmoothPMF_of_pair_singleton_fin_two le_rfl D hterm, ?_, ?_, ?_⟩
  · rwa [hent]
  · rw [hent, div_self hlog2_pos.ne']
  · exact card_unionClosure_pair_singleton_fin_two

/-- **Boundary sharpness as `p → 1⁻`**: there exists no constant `C : ℝ` for which the
unguarded `p * log₂(1 / p)` bound `H₂(D) ≤ C * (p * log₂(1 / p)) * log₂ |𝒰(ℱ)|` holds across
all `p ∈ (0, 1)`. -/
theorem not_exists_const_pmfShannonEntropyReal_le_log_inv_on_Ioo :
    ¬ ∃ C : ℝ, ∀ (ℱ : Finset (Finset (Fin 2))) {p : ℝ},
      0 < p → p < 1 → ∀ (D : PMF ↥ℱ), ℱ.IsSmoothPMF p D →
        pmfShannonEntropyReal D / Real.log 2 ≤
          C * (p * Real.logb 2 (1 / p)) * Real.logb 2 (#(ℱ.unionClosure) : ℝ) := by
  rintro ⟨C, hC⟩
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
  have _ : Nonempty ↥ℱ := ⟨⟨{0}, by simp [ℱ]⟩⟩
  let D : PMF ↥ℱ := PMF.uniformFintype ↥ℱ
  have hcard : Fintype.card ↥ℱ = 2 := by
    rw [Fintype.card_coe]; exact card_pair_singleton_fin_two
  have hterm : ∀ S : ↥ℱ, (D S).toReal = 1 / 2 := fun S ↦ by
    simp [D, hcard]
  have hent : pmfShannonEntropyReal D / Real.log 2 = 1 := by
    have h := (pmfShannonEntropyReal_eq_log_card_iff D).mpr rfl
    rw [hcard, Nat.cast_ofNat] at h
    rw [h, div_self (Real.log_pos one_lt_two).ne']
  have huc : Real.logb 2 (#(ℱ.unionClosure) : ℝ) = 2 := by
    rw [card_unionClosure_pair_singleton_fin_two]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Nat.cast_ofNat, h4, Real.logb, Real.log_pow]
    push_cast
    rw [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max (|C| * 2 / Real.log 2) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMC : |C| * 2 / Real.log 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let p : ℝ := 1 - 1 / (2 * M)
  have hp_ge : 1 / 2 ≤ p := by
    dsimp [p]
    have : 1 / (2 * M) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by
    dsimp [p]
    linarith [show (0 : ℝ) < 1 / (2 * M) by positivity]
  have hbound := hC ℱ hp₀ hp₁ D (isSmoothPMF_of_pair_singleton_fin_two hp_ge D hterm)
  rw [hent, huc] at hbound
  have hlogb_bound : p * Real.logb 2 (1 / p) ≤ (1 - p) / Real.log 2 := by
    rw [Real.logb, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp₀)
    have h2 := mul_le_mul_of_nonneg_left h1 hp₀.le
    have hmul : p * (1 / p - 1) = 1 - p := by field_simp
    linarith
  have hlogb_nn : 0 ≤ p * Real.logb 2 (1 / p) := by
    have h1p : 1 ≤ 1 / p := by rw [one_le_div hp₀]; exact hp₁.le
    exact mul_nonneg hp₀.le (Real.logb_nonneg one_lt_two h1p)
  have habs : C * (p * Real.logb 2 (1 / p)) * 2 ≤ |C| * ((1 - p) / Real.log 2) * 2 := by
    calc
      C * (p * Real.logb 2 (1 / p)) * 2
          ≤ |C| * (p * Real.logb 2 (1 / p)) * 2 := by
        gcongr; exact le_abs_self C
      _ ≤ |C| * ((1 - p) / Real.log 2) * 2 := by gcongr
  have h1p_val : 1 - p = 1 / (2 * M) := by dsimp [p]; ring
  have hfinal : |C| * ((1 - p) / Real.log 2) * 2 ≤ 1 / 2 := by
    rw [h1p_val]
    calc
      |C| * (1 / (2 * M) / Real.log 2) * 2
          = (|C| * 2 / Real.log 2) * (1 / (2 * M)) := by ring
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_right hMC (by positivity)
      _ = 1 / 2 := by field_simp
  linarith

end Witnesses

end Finset
