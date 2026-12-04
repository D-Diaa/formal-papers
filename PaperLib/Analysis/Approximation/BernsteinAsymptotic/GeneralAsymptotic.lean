/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BernsteinAsymptotic.RiemannApprox
public import PaperLib.Analysis.Approximation.BernsteinAsymptotic.SzegoLog
public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic

import PaperLib.Analysis.Approximation.BernsteinAsymptotic.ContinuousWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Bernstein's General Asymptotic Theorem (1931)

Establishes Bernstein's 1931 general asymptotic theorem for uniform monic polynomial approximation
on `[-1, 1]` against weights `w(x) = w₀(x) * ∏ k, |x - b k| ^ s k` with bounded positive
Riemann-integrable `w₀`, nodes `b k ∈ [-1, 1]`, and arbitrary real exponents `s k : ℝ` (including
negative exponents producing unbounded poles). Using the extended-real (`ℝ≥0∞`) weighted supremum
and weighted Chebyshev constant, we bridge monic polynomial approximation on `[-1, 1]` to real
nodal products `∏ k, (x - a k)`, establish the nonnegative-exponent `ℝ` limit and Jacobi-weight
corollary, and prove Bernstein's full 1931 theorem together with pole-unboundedness (`n = 0`) and
exact-limit (`2 * √2`) witnesses on a discontinuous step weight with mixed-sign interior exponents.

## Main declarations

* `Polynomial.generalBernsteinWeight`, `Polynomial.generalBernsteinWeight_def`,
  `Polynomial.generalBernsteinWeight_zero_nodes`, `Polynomial.generalBernsteinWeight_nonneg`,
  `Polynomial.generalBernsteinWeight_eq_jacobiWeight`:
  the general Bernstein weight `w₀(x) * ∏ k, |x - b k| ^ s k` and its Jacobi specialization.
* `Polynomial.eWeightedSupNorm`, `Polynomial.eWeightedChebyshevNorm`,
  `Polynomial.eWeightedSupNorm_eq_ofReal`, `Polynomial.eWeightedChebyshevNorm_eq_ofReal`:
  extended-real (`ℝ≥0∞`) weighted supremum and Chebyshev constant and their `ℝ` bridges.
* `Polynomial.exists_nodal_Icc_le_abs_eval`,
  `Polynomial.eWeightedChebyshevNorm_Icc_eq_iInf_nodal`,
  `Polynomial.eWeightedChebyshevNorm_Icc_eq_iInf_nodal_of_nonneg`,
  `Polynomial.weightedChebyshevNorm_Icc_eq_iInf_nodal`:
  reduction of monic polynomial approximation on `[-1, 1]` to real nodal products `∏ k, (x - a k)`.
* `Polynomial.tendsto_two_pow_mul_weightedChebyshevNorm_generalBernsteinWeight`,
  `Polynomial.tendsto_two_pow_mul_sInf_generalBernsteinWeight`,
  `Polynomial.tendsto_two_pow_mul_weightedChebyshevNorm_jacobiWeight_of_general`:
  Bernstein's asymptotic theorem in `ℝ` for nonnegative exponents and its Jacobi-weight corollary.
* `Polynomial.tendsto_two_pow_mul_eWeightedChebyshevNorm_generalBernsteinWeight`,
  `Polynomial.eventually_exists_nodal_min_generalBernsteinWeight`,
  `Polynomial.tendsto_two_pow_mul_generalBernsteinWeight_nodal`,
  `Polynomial.isEquivalent_generalBernsteinWeight_nodal`,
  `Polynomial.eWeightedChebyshevNorm_step_witness_zero`,
  `Polynomial.tendsto_generalBernsteinWeight_step_witness`:
  Bernstein's full 1931 theorem for arbitrary real exponents and discontinuous step witnesses.
-/

public section

noncomputable section

open scoped ENNReal Polynomial Real

namespace Polynomial

open Filter MeasureTheory Real Set

/-! ### 1. General Bernstein Weights -/

/-- The general Bernstein weight `w₀(x) * ∏ k : Fin m, |x - b k| ^ s k` on `ℝ`, combining a base
weight `w₀ : ℝ → ℝ` with algebraic singularities or zeros at nodes `b : Fin m → ℝ` of real
exponents `s : Fin m → ℝ`. -/
def generalBernsteinWeight (w₀ : ℝ → ℝ) {m : ℕ} (b s : Fin m → ℝ) (x : ℝ) : ℝ :=
  w₀ x * ∏ k : Fin m, |x - b k| ^ s k

/-- Definitional unfolding of `Polynomial.generalBernsteinWeight`. -/
theorem generalBernsteinWeight_def (w₀ : ℝ → ℝ) {m : ℕ} (b s : Fin m → ℝ) (x : ℝ) :
    generalBernsteinWeight w₀ b s x = w₀ x * ∏ k : Fin m, |x - b k| ^ s k := by rfl

/-- With zero singular nodes (`m = 0`), `generalBernsteinWeight w₀ b s` equals `w₀`. -/
@[simp, grind =]
theorem generalBernsteinWeight_zero_nodes (w₀ : ℝ → ℝ) (b s : Fin 0 → ℝ) (x : ℝ) :
    generalBernsteinWeight w₀ b s x = w₀ x := by simp [generalBernsteinWeight_def]

/-- Whenever `0 ≤ w₀ x`, `generalBernsteinWeight w₀ b s x` is nonnegative. -/
theorem generalBernsteinWeight_nonneg {w₀ : ℝ → ℝ} {m : ℕ} (b s : Fin m → ℝ) {x : ℝ}
    (hw₀ : 0 ≤ w₀ x) : 0 ≤ generalBernsteinWeight w₀ b s x :=
  mul_nonneg hw₀ (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- On `[-1, 1]`, the general Bernstein weight with unit base weight `w₀ = 1`, endpoint nodes
`![1, -1]`, and exponents `![ρ_α, ρ_β]` coincides with `jacobiWeight ρ_α ρ_β`. -/
theorem generalBernsteinWeight_eq_jacobiWeight (ρ_α ρ_β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    generalBernsteinWeight (fun _ ↦ 1) ![1, -1] ![ρ_α, ρ_β] x = jacobiWeight ρ_α ρ_β x := by
  rw [generalBernsteinWeight_def, one_mul, Fin.prod_univ_two, jacobiWeight_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.mpr hx.2),
    show x - -1 = 1 + x by ring, abs_of_nonneg (by linarith [hx.1])]

/-! ### 2. Extended-Real Weighted Supremum, Chebyshev Constant, and Nodal Bridge -/

/-- Extended-real (`ℝ≥0∞`) weighted supremum norm `⨆ x ∈ K, ENNReal.ofReal |w x * P.eval x|` of a
real polynomial `P` on `K : Set ℝ`, taking value `⊤` whenever `w * P` is unbounded on `K`. -/
def eWeightedSupNorm (w : ℝ → ℝ) (K : Set ℝ) (P : ℝ[X]) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal |w x * P.eval x|

/-- Definitional unfolding of `Polynomial.eWeightedSupNorm`. -/
theorem eWeightedSupNorm_def (w : ℝ → ℝ) (K : Set ℝ) (P : ℝ[X]) :
    eWeightedSupNorm w K P = ⨆ x ∈ K, ENNReal.ofReal |w x * P.eval x| := by rfl

/-- On the empty set, `eWeightedSupNorm` vanishes. -/
@[simp, grind =]
theorem eWeightedSupNorm_empty (w : ℝ → ℝ) (P : ℝ[X]) : eWeightedSupNorm w ∅ P = 0 := by
  simp [eWeightedSupNorm_def]

/-- For the zero polynomial, `eWeightedSupNorm` vanishes. -/
@[simp, grind =]
theorem eWeightedSupNorm_zero_poly (w : ℝ → ℝ) (K : Set ℝ) : eWeightedSupNorm w K 0 = 0 := by
  simp [eWeightedSupNorm_def]

/-- For the identically zero weight, `eWeightedSupNorm` vanishes. -/
@[simp, grind =]
theorem eWeightedSupNorm_zero_weight (K : Set ℝ) (P : ℝ[X]) :
    eWeightedSupNorm (fun _ ↦ 0) K P = 0 := by simp [eWeightedSupNorm_def]

/-- Extended-real (`ℝ≥0∞`) degree-`n` weighted Chebyshev constant on `K : Set ℝ`, defined as the
infimum of `eWeightedSupNorm w K P` over monic real polynomials `P` of `natDegree = n`. -/
def eWeightedChebyshevNorm (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ P ∈ {P : ℝ[X] | P.Monic ∧ P.natDegree = n}, eWeightedSupNorm w K P

/-- Definitional unfolding of `Polynomial.eWeightedChebyshevNorm`. -/
theorem eWeightedChebyshevNorm_def (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    eWeightedChebyshevNorm w K n =
      ⨅ P ∈ {P : ℝ[X] | P.Monic ∧ P.natDegree = n}, eWeightedSupNorm w K P := by rfl

/-- On the empty set, `eWeightedChebyshevNorm` vanishes for every degree `n`. -/
@[simp, grind =]
theorem eWeightedChebyshevNorm_empty (w : ℝ → ℝ) (n : ℕ) :
    eWeightedChebyshevNorm w ∅ n = 0 :=
  le_antisymm ((iInf₂_le (X ^ n) ⟨monic_X_pow n, natDegree_X_pow n⟩).trans_eq
    (eWeightedSupNorm_empty _ _)) zero_le

/-- For the identically zero weight, `eWeightedChebyshevNorm` vanishes for every degree `n`. -/
@[simp, grind =]
theorem eWeightedChebyshevNorm_zero_weight (K : Set ℝ) (n : ℕ) :
    eWeightedChebyshevNorm (fun _ ↦ 0) K n = 0 :=
  le_antisymm ((iInf₂_le (X ^ n) ⟨monic_X_pow n, natDegree_X_pow n⟩).trans_eq
    (eWeightedSupNorm_zero_weight _ _)) zero_le

/-- At degree `0`, `eWeightedChebyshevNorm` equals `eWeightedSupNorm w K 1`. -/
@[simp, grind =]
theorem eWeightedChebyshevNorm_zero_degree (w : ℝ → ℝ) (K : Set ℝ) :
    eWeightedChebyshevNorm w K 0 = eWeightedSupNorm w K 1 :=
  le_antisymm (iInf₂_le 1 ⟨monic_one, natDegree_one⟩) (le_iInf₂ fun P ⟨hPm, hPn⟩ ↦ by
    rw [eq_one_of_monic_natDegree_zero hPm hPn])

/-- When `K` is nonempty and `x ↦ |w x * P.eval x|` is bounded above on `K`, `eWeightedSupNorm`
coincides with `ENNReal.ofReal (weightedSupNorm w K P)`. -/
theorem eWeightedSupNorm_eq_ofReal {w : ℝ → ℝ} {K : Set ℝ} (hK : K.Nonempty) {P : ℝ[X]}
    (hbdd : BddAbove ((fun x ↦ |w x * P.eval x|) '' K)) :
    eWeightedSupNorm w K P = ENNReal.ofReal (weightedSupNorm w K P) := by
  have hle : eWeightedSupNorm w K P ≤ ENNReal.ofReal (weightedSupNorm w K P) :=
    iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (le_weightedSupNorm hbdd hx)
  refine le_antisymm hle ?_
  have hne_top : eWeightedSupNorm w K P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsup : weightedSupNorm w K P ≤ (eWeightedSupNorm w K P).toReal :=
    weightedSupNorm_le_of_nonempty hK fun x hx ↦
      (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (le_iSup₂_of_le x hx le_rfl)
  exact (ENNReal.ofReal_le_ofReal hsup).trans_eq (ENNReal.ofReal_toReal hne_top)

private lemma bddAbove_abs_mul_eval_of_isCompact {w : ℝ → ℝ} {K : Set ℝ} (hcpt : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x ∈ K, |w x| ≤ B) (P : ℝ[X]) :
    BddAbove ((fun x ↦ |w x * P.eval x|) '' K) := by
  obtain ⟨C, hC⟩ := (hcpt.image_of_continuousOn P.continuous.continuousOn.abs).bddAbove
  refine ⟨B * max C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [abs_mul]
  exact mul_le_mul (hw x hx) ((hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)) (abs_nonneg _) hB

/-- On a nonempty compact set `K` where `|w|` is uniformly bounded, `eWeightedChebyshevNorm`
coincides with `ENNReal.ofReal (weightedChebyshevNorm w K n)`. -/
theorem eWeightedChebyshevNorm_eq_ofReal {w : ℝ → ℝ} {K : Set ℝ} (hK : K.Nonempty)
    (hcpt : IsCompact K) (hw : ∃ B ≥ 0, ∀ x ∈ K, |w x| ≤ B) (n : ℕ) :
    eWeightedChebyshevNorm w K n = ENNReal.ofReal (weightedChebyshevNorm w K n) := by
  obtain ⟨B, hB, hwB⟩ := hw
  have hsup_eq : ∀ P : ℝ[X], eWeightedSupNorm w K P = ENNReal.ofReal (weightedSupNorm w K P) :=
    fun P ↦ eWeightedSupNorm_eq_ofReal hK (bddAbove_abs_mul_eval_of_isCompact hcpt hB hwB P)
  refine le_antisymm ?_ (le_iInf₂ fun P ⟨hPm, hPn⟩ ↦ ?_)
  · have hne_top : eWeightedChebyshevNorm w K n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((iInf₂_le (X ^ n) ⟨monic_X_pow n, natDegree_X_pow n⟩).trans_eq (hsup_eq (X ^ n)))
    have hcheb : (eWeightedChebyshevNorm w K n).toReal ≤ weightedChebyshevNorm w K n :=
      le_weightedChebyshevNorm fun P hPm hPn ↦
        ENNReal.toReal_le_of_le_ofReal (weightedSupNorm_nonneg w K P)
          ((iInf₂_le P ⟨hPm, hPn⟩).trans_eq (hsup_eq P))
    exact (ENNReal.ofReal_toReal hne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hcheb)
  · rw [hsup_eq P]; exact ENNReal.ofReal_le_ofReal (weightedChebyshevNorm_le hPm hPn)

private lemma abs_sub_clamp_Icc_le {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x - max (-1) (min 1 t)| ≤ |x - t| := by
  rcases lt_trichotomy t (-1) with ht_lt | rfl | ht_gt
  · rw [min_eq_right (by linarith : t ≤ 1), max_eq_left ht_lt.le,
      abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1])]; linarith
  · simp
  · rcases le_or_gt t 1 with ht_le | ht_gt1
    · rw [min_eq_right ht_le, max_eq_right ht_gt.le]
    · rw [min_eq_left ht_gt1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_sub_comm, abs_of_nonneg (by linarith [hx.2]),
        abs_sub_comm x t, abs_of_nonneg (by linarith [hx.2])]; linarith

private lemma clamp_mem_Icc (t : ℝ) : max (-1 : ℝ) (min 1 t) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Every monic real polynomial `P` of `natDegree = n` admits `n` real nodes `a k ∈ [-1, 1]` such
that `|∏ k, (x - a k)| ≤ |P.eval x|` for all `x ∈ [-1, 1]`. -/
theorem exists_nodal_Icc_le_abs_eval {P : ℝ[X]} (hPm : P.Monic) {n : ℕ} (hPn : P.natDegree = n) :
    ∃ a : Fin n → ℝ, (∀ k, a k ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |∏ k : Fin n, (x - a k)| ≤ |P.eval x| := by
  have hcard : (P.aroots ℂ).card = n := by
    change (P.map (algebraMap ℝ ℂ)).roots.card = n
    rw [IsAlgClosed.card_roots_map_eq_natDegree_of_injective P (algebraMap ℝ ℂ).injective, hPn]
  obtain ⟨L, hL⟩ : ∃ L : List ℂ, (L : Multiset ℂ) = P.aroots ℂ := Quotient.mk_surjective _
  have hlen : L.length = n := by simpa [← hL] using hcard
  let a : Fin n → ℝ := fun k ↦ max (-1) (min 1 (L.get (k.cast hlen.symm)).re)
  refine ⟨a, fun k ↦ clamp_mem_Icc _, fun x hx ↦ ?_⟩
  have haeval : P.aeval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
    rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.coe_algebraMap]
  have hsplit := (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))).aeval_eq_prod_aroots_of_monic
    hPm (x : ℂ)
  have hnorm_eval : |P.eval x| = ‖(L.map fun z : ℂ ↦ (x : ℂ) - z).prod‖ := by
    have h1 : ‖P.aeval (x : ℂ)‖ = |P.eval x| := by rw [haeval, Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, hsplit, ← hL]; rfl
  have hlist_eq : (∏ k : Fin n, |x - a k|) =
      (L.map fun z : ℂ ↦ |x - max (-1) (min 1 z.re)|).prod := by
    have hofFn : List.ofFn (fun i : Fin L.length ↦ |x - max (-1) (min 1 (L.get i).re)|) =
        L.map fun z : ℂ ↦ |x - max (-1) (min 1 z.re)| := by
      conv_rhs => rw [← List.ofFn_get L]
      rw [List.map_ofFn]; rfl
    rw [← Fin.prod_ofFn, ← hofFn]
    have hcast : List.ofFn (fun k : Fin n ↦ |x - a k|) =
        List.ofFn (fun i : Fin L.length ↦ |x - max (-1) (min 1 (L.get i).re)|) := by
      subst hlen; rfl
    rw [hcast, List.prod_ofFn]
  rw [Finset.abs_prod, hlist_eq, hnorm_eval, List.norm_prod]
  have hmap_le : ∀ z : ℂ, |x - max (-1) (min 1 z.re)| ≤ ‖(x : ℂ) - z‖ := fun z ↦
    (abs_sub_clamp_Icc_le hx).trans
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm ((x : ℂ) - z))
  clear haeval hsplit hnorm_eval hlist_eq hL hlen a hcard
  induction L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hmap_le z) ih (List.prod_nonneg (by simp)) (norm_nonneg _)

private lemma nodalPoly_monic_and_natDegree {n : ℕ} (a : Fin n → ℝ) :
    (∏ k : Fin n, (X - C (a k))).Monic ∧ (∏ k : Fin n, (X - C (a k))).natDegree = n ∧
      ∀ x : ℝ, (∏ k : Fin n, (X - C (a k))).eval x = ∏ k : Fin n, (x - a k) := by
  refine ⟨monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k), ?_, fun x ↦ by simp [eval_prod]⟩
  rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k)]; simp

/-- On `[-1, 1]`, `eWeightedChebyshevNorm` equals the infimum over real node tuples `a : Fin n → ℝ`
of `⨆ x ∈ [-1, 1], ENNReal.ofReal (|w x| * |∏ k, (x - a k)|)`. -/
theorem eWeightedChebyshevNorm_Icc_eq_iInf_nodal (w : ℝ → ℝ) (n : ℕ) :
    eWeightedChebyshevNorm w (Set.Icc (-1 : ℝ) 1) n =
      ⨅ a : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (|w x| * |∏ k : Fin n, (x - a k)|) := by
  refine le_antisymm (le_iInf fun a ↦ ?_) (le_iInf₂ fun P ⟨hPm, hPn⟩ ↦ ?_)
  · obtain ⟨hmon, hdeg, heval⟩ := nodalPoly_monic_and_natDegree a
    refine (iInf₂_le _ ⟨hmon, hdeg⟩).trans ?_
    simp_rw [eWeightedSupNorm_def, heval, abs_mul]; exact le_rfl
  · obtain ⟨a, _, ha_le⟩ := exists_nodal_Icc_le_abs_eval hPm hPn
    refine iInf_le_of_le a (iSup₂_mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha_le x hx) (abs_nonneg _)

/-- When `w` is nonnegative on `[-1, 1]`, `eWeightedChebyshevNorm w [-1, 1] n` equals the nodal
infimum `⨅ a : Fin n → ℝ, ⨆ x ∈ [-1, 1], ENNReal.ofReal (w x * |∏ k, (x - a k)|)`. -/
theorem eWeightedChebyshevNorm_Icc_eq_iInf_nodal_of_nonneg {w : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w x) (n : ℕ) :
    eWeightedChebyshevNorm w (Set.Icc (-1 : ℝ) 1) n =
      ⨅ a : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (w x * |∏ k : Fin n, (x - a k)|) := by
  rw [eWeightedChebyshevNorm_Icc_eq_iInf_nodal]
  exact iInf_congr fun _ ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [abs_of_nonneg (hw x hx)]

/-- When `w` is nonnegative and bounded above on `[-1, 1]`, `weightedChebyshevNorm w [-1, 1] n`
equals `⨅ a : Fin n → ℝ, sSup ((fun x ↦ w x * |∏ k, (x - a k)|) '' [-1, 1])`. -/
theorem weightedChebyshevNorm_Icc_eq_iInf_nodal {w : ℝ → ℝ}
    (hw_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w x)
    (hw_bdd : ∃ B ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, w x ≤ B) (n : ℕ) :
    weightedChebyshevNorm w (Set.Icc (-1 : ℝ) 1) n =
      ⨅ a : Fin n → ℝ,
        sSup ((fun x : ℝ ↦ w x * |∏ k : Fin n, (x - a k)|) '' Set.Icc (-1 : ℝ) 1) := by
  have hsup_nodal : ∀ a : Fin n → ℝ,
      weightedSupNorm w (Set.Icc (-1 : ℝ) 1) (∏ k : Fin n, (X - C (a k))) =
        sSup ((fun x : ℝ ↦ w x * |∏ k : Fin n, (x - a k)|) '' Set.Icc (-1 : ℝ) 1) := fun a ↦ by
    rw [weightedSupNorm_def]
    exact congrArg sSup (Set.image_congr fun x hx ↦ by
      rw [(nodalPoly_monic_and_natDegree a).2.2 x, abs_mul, abs_of_nonneg (hw_nn x hx)])
  have hbdd_inf : BddBelow (Set.range fun a : Fin n → ℝ ↦
      sSup ((fun x : ℝ ↦ w x * |∏ k : Fin n, (x - a k)|) '' Set.Icc (-1 : ℝ) 1)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨a, rfl⟩
    dsimp only; rw [← hsup_nodal a]; exact weightedSupNorm_nonneg _ _ _
  refine le_antisymm (le_ciInf fun a ↦ ?_) (le_weightedChebyshevNorm fun P hPm hPn ↦ ?_)
  · rw [← hsup_nodal a]
    exact weightedChebyshevNorm_le (nodalPoly_monic_and_natDegree a).1
      (nodalPoly_monic_and_natDegree a).2.1
  · obtain ⟨B, hB, hwB⟩ := hw_bdd
    obtain ⟨a, _, ha_le⟩ := exists_nodal_Icc_le_abs_eval hPm hPn
    refine (ciInf_le hbdd_inf a).trans ?_
    rw [← hsup_nodal a]
    refine weightedSupNorm_le (weightedSupNorm_nonneg w _ P) fun x hx ↦ ?_
    rw [(nodalPoly_monic_and_natDegree a).2.2 x, abs_mul]
    have hle_P := le_weightedSupNorm (bddAbove_abs_mul_eval_of_isCompact isCompact_Icc hB
      (fun y hy ↦ by rw [abs_of_nonneg (hw_nn y hy)]; exact hwB y hy) P) hx
    rw [abs_mul] at hle_P
    exact (mul_le_mul_of_nonneg_left (ha_le x hx) (abs_nonneg _)).trans hle_P

private lemma exists_nodal_Icc_min {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w x) (n : ℕ) :
    ∃ a : Fin n → ℝ, (∀ k, a k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (⨆ x ∈ Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (w x * |∏ k : Fin n, (x - a k)|)) =
        ⨅ b' : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal (w x * |∏ k : Fin n, (x - b' k)|) := by
  let Φ : (Fin n → ℝ) → ℝ≥0∞ := fun a ↦
    ⨆ x ∈ Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (w x * |∏ k : Fin n, (x - a k)|)
  let C : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hlsc : LowerSemicontinuous Φ := by
    refine lowerSemicontinuous_biSup fun x _ ↦ Continuous.lowerSemicontinuous ?_
    have hp : Continuous (fun a : Fin n → ℝ ↦ ∏ k : Fin n, (x - a k)) := by fun_prop
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul hp.abs)
  obtain ⟨a, haC, ha_min⟩ := (hlsc.lowerSemicontinuousOn C).exists_isMinOn hC_ne
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine ⟨a, fun k ↦ haC k (Set.mem_univ k), le_antisymm (le_iInf fun b' ↦ ?_) (iInf_le Φ a)⟩
  refine (ha_min (fun k _ ↦ clamp_mem_Icc (b' k))).trans
    (iSup₂_mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.abs_prod, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ abs_sub_clamp_Icc_le hx) (hw x hx)

/-! ### 3. Pole Cancellation and Continuous Envelope Sandwich -/

private lemma exists_mem_Icc_diff_finset_near (F : Finset ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, x ∉ F ∧ 0 < |x - x₀| ∧ |x - x₀| < δ := by
  let σ : ℝ := if x₀ ≤ 0 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hσ_abs; norm_num at hσ_abs
  let f : ℝ → ℝ := fun t ↦ x₀ + σ * t
  have hf_inj : Function.Injective f := fun _ _ h ↦
    mul_left_cancel₀ hσ_ne (by dsimp [f] at h; linarith)
  obtain ⟨t, ht_oo, ht_not⟩ := ((Set.Ioo_infinite (lt_min one_pos hδ)).sdiff
    (F.finite_toSet.preimage hf_inj.injOn)).nonempty
  have hdiff : |f t - x₀| = t := by
    rw [show f t - x₀ = σ * t by dsimp [f]; ring, abs_mul, hσ_abs, one_mul, abs_of_pos ht_oo.1]
  refine ⟨f t, ?_, ht_not, by rw [hdiff]; exact ht_oo.1,
    by rw [hdiff]; exact ht_oo.2.trans_le (min_le_right 1 δ)⟩
  dsimp [f, σ]; split_ifs
  · exact ⟨by linarith [hx₀.1, ht_oo.1], by linarith [ht_oo.2, min_le_left 1 δ]⟩
  · exact ⟨by linarith [ht_oo.2, min_le_left 1 δ], by linarith [hx₀.2, ht_oo.1]⟩

private lemma prod_rpow_of_pos_base {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (f : ι → ℝ) : (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma intervalIntegrable_div_sqrt_of_continuousOn_Icc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x : ℝ ↦ f x / Real.sqrt (1 - x ^ 2)) MeasureTheory.volume (-1) 1 := by
  have hf_uIcc : ContinuousOn f (Set.uIcc (-1 : ℝ) 1) := by rwa [Set.uIcc_of_le (by norm_num)]
  have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hf_uIcc
  rwa [show (fun x : ℝ ↦ f x * Real.sqrt ((1 - x ^ 2)⁻¹)) = fun x : ℝ ↦ f x / Real.sqrt (1 - x ^ 2)
    from _root_.funext fun _ ↦ by rw [Real.sqrt_inv, div_eq_mul_inv]] at h

private lemma weightedChebyshevNorm_congr_on {u₁ u₂ : ℝ → ℝ} {K : Set ℝ}
    (h : ∀ x ∈ K, u₁ x = u₂ x) (n : ℕ) :
    weightedChebyshevNorm u₁ K n = weightedChebyshevNorm u₂ K n := by
  simp only [weightedChebyshevNorm_def, weightedSupNorm_def]
  exact congrArg sInf (Set.image_congr fun P _ ↦
    congrArg sSup (Set.image_congr fun x hx ↦ by rw [h x hx]))

section PoleCancellation

variable [DecidableEq ℝ]

private def nodeSet {m : ℕ} (b : Fin m → ℝ) : Finset ℝ := Finset.univ.image b

private def netExp {m : ℕ} (b s : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ b k = y), s k

private def poleMult {m : ℕ} (b s : Fin m → ℝ) (y : ℝ) : ℕ :=
  if netExp b s y < 0 then Nat.ceil (-netExp b s y) else 0

private def regExp {m : ℕ} (b s : Fin m → ℝ) (y : ℝ) : ℝ :=
  netExp b s y + (poleMult b s y : ℝ)

private def polePoly {m : ℕ} (b s : Fin m → ℝ) : ℝ[X] :=
  ∏ y ∈ nodeSet b, (X - C y) ^ poleMult b s y

private def poleDeg {m : ℕ} (b s : Fin m → ℝ) : ℕ :=
  ∑ y ∈ nodeSet b, poleMult b s y

private lemma regExp_nonneg {m : ℕ} (b s : Fin m → ℝ) (y : ℝ) : 0 ≤ regExp b s y := by
  dsimp [regExp, poleMult]
  split_ifs with hlt
  · linarith [Nat.le_ceil (-netExp b s y)]
  · simp only [Nat.cast_zero, add_zero]; linarith

private lemma sum_regExp {m : ℕ} (b s : Fin m → ℝ) :
    (∑ y ∈ nodeSet b, regExp b s y) = (∑ k : Fin m, s k) + (poleDeg b s : ℝ) := by
  have hnet : (∑ y ∈ nodeSet b, netExp b s y) = ∑ k : Fin m, s k :=
    Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ k)) s
  simp only [regExp, Finset.sum_add_distrib, hnet, poleDeg, Nat.cast_sum]

private lemma polePoly_monic_and_natDegree {m : ℕ} (b s : Fin m → ℝ) :
    (polePoly b s).Monic ∧ (polePoly b s).natDegree = poleDeg b s := by
  refine ⟨monic_prod_of_monic _ _ fun y _ ↦ (monic_X_sub_C y).pow _, ?_⟩
  dsimp [polePoly, poleDeg]
  rw [natDegree_prod_of_monic _ _ fun y _ ↦ (monic_X_sub_C y).pow _]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [(monic_X_sub_C y).natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma mem_Icc_of_mem_nodeSet {m : ℕ} {b : Fin m → ℝ}
    (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {y : ℝ} (hy : y ∈ nodeSet b) :
    y ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact hb k

private lemma prod_fiber_eq_rpow {m : ℕ} (b s : Fin m → ℝ) {x y : ℝ} (hxy : x ≠ y) :
    (∏ k ∈ Finset.univ.filter (fun k ↦ b k = y), |x - b k| ^ s k) = |x - y| ^ netExp b s y := by
  have hc : (∏ k ∈ Finset.univ.filter (fun k ↦ b k = y), |x - b k| ^ s k) =
      ∏ k ∈ Finset.univ.filter (fun k ↦ b k = y), |x - y| ^ s k :=
    Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hc, prod_rpow_of_pos_base _ (abs_pos.mpr (sub_ne_zero.mpr hxy))]; rfl

private lemma generalBernsteinWeight_eq_outside_nodeSet (w₀ : ℝ → ℝ) {m : ℕ} (b s : Fin m → ℝ)
    {x : ℝ} (hx : x ∉ nodeSet b) :
    generalBernsteinWeight w₀ b s x = w₀ x * ∏ y ∈ nodeSet b, |x - y| ^ netExp b s y := by
  rw [generalBernsteinWeight_def]; congr 1
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun k _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ k)) (fun k ↦ |x - b k| ^ s k)]
  exact Finset.prod_congr rfl fun y hy ↦ prod_fiber_eq_rpow b s fun hEq ↦ hx (hEq ▸ hy)

private lemma eWeightedSupNorm_eq_top_of_not_dvd {w₀ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x) {m : ℕ} {b s : Fin m → ℝ}
    (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {P : ℝ[X]} (hPm : P.Monic)
    (hndvd : ¬ polePoly b s ∣ P) :
    eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) P = ⊤ := by
  have hex_node : ∃ y₀ ∈ nodeSet b, ¬ (X - C y₀) ^ poleMult b s y₀ ∣ P := by
    by_contra! hall
    refine hndvd (Finset.prod_dvd_of_coprime ?_ hall)
    intro y₁ _ y₂ _ hne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  obtain ⟨y₀, hy₀_mem, hy₀_ndvd⟩ := hex_node
  have hy₀_Icc : y₀ ∈ Set.Icc (-1 : ℝ) 1 := mem_Icc_of_mem_nodeSet hb hy₀_mem
  have hr_ne : poleMult b s y₀ ≠ 0 := fun h0 ↦ hy₀_ndvd (by simp [h0])
  have hS_neg : netExp b s y₀ < 0 := by by_contra hge; exact hr_ne (by simp [poleMult, hge])
  have hr_eq : poleMult b s y₀ = Nat.ceil (-netExp b s y₀) := by simp [poleMult, hS_neg]
  let k : ℕ := P.rootMultiplicity y₀
  have hk_lt : k < Nat.ceil (-netExp b s y₀) := by
    rw [← hr_eq]; by_contra! hle
    exact hy₀_ndvd ((pow_dvd_pow _ hle).trans (P.pow_rootMultiplicity_dvd y₀))
  set β : ℝ := -(netExp b s y₀ + (k : ℝ))
  have hβ_pos : 0 < β := by dsimp [β]; linarith [Nat.lt_ceil.mp hk_lt]
  obtain ⟨Q, hPQ, hQ_ndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hPm.ne_zero y₀
  have hQ_ne : Q.eval y₀ ≠ 0 := fun h0 ↦ hQ_ndvd (dvd_iff_isRoot.mpr h0)
  let G : ℝ → ℝ := fun x ↦ |Q.eval x| * ∏ y ∈ (nodeSet b).erase y₀, |x - y| ^ netExp b s y
  have hG_cont : ContinuousAt G y₀ := by
    refine Q.continuous.abs.continuousAt.mul ?_
    rw [← Finset.prod_fn]
    exact Finset.prod_induction (s := (nodeSet b).erase y₀)
      (fun y (x : ℝ) ↦ |x - y| ^ netExp b s y) (fun f ↦ ContinuousAt f y₀)
      (fun _ _ ha hb ↦ ha.mul hb) continuousAt_const fun y hy ↦
        ((continuousAt_id.sub continuousAt_const).abs).rpow_const
          (Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)))
  have hG_pos : 0 < G y₀ := mul_pos (abs_pos.mpr hQ_ne) (Finset.prod_pos fun y hy ↦
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)) _)
  set c_G : ℝ := G y₀ / 2
  have hcG_pos : 0 < c_G := half_pos hG_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hG_cont c_G hcG_pos
  by_contra hne_top
  let B : ℝ := (eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) P).toReal + 1
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let K : ℝ := B / (c * c_G) + 1
  have hK_pos : 0 < K := by positivity
  let δ₂ : ℝ := K ^ (-1 / β)
  obtain ⟨x, hx_Icc, hx_not, hx_pos, hx_lt⟩ := exists_mem_Icc_diff_finset_near (nodeSet b)
    hy₀_Icc (lt_min hδ₁_pos (Real.rpow_pos_of_pos hK_pos _))
  have hGx_ge : c_G ≤ G x := by
    have hdist := hδ₁ (by rw [Real.dist_eq]; exact hx_lt.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1, show G y₀ - c_G = c_G by dsimp [c_G]; ring]
  have hrpow_gt : K < |x - y₀| ^ (netExp b s y₀ + (k : ℝ)) := by
    have hlt1 : |x - y₀| ^ β < δ₂ ^ β :=
      Real.rpow_lt_rpow hx_pos.le (hx_lt.trans_le (min_le_right _ _)) hβ_pos
    rw [show δ₂ = K ^ (-1 / β) from rfl, ← Real.rpow_mul hK_pos.le,
      div_mul_cancel₀ (-1) hβ_pos.ne', Real.rpow_neg_one] at hlt1
    have hinv := (lt_inv_comm₀ (Real.rpow_pos_of_pos hx_pos β) hK_pos).mp hlt1
    rwa [← Real.rpow_neg hx_pos.le, show -β = netExp b s y₀ + (k : ℝ) by dsimp [β]; ring] at hinv
  have hprod_eq : |generalBernsteinWeight w₀ b s x * P.eval x| =
      w₀ x * G x * |x - y₀| ^ (netExp b s y₀ + (k : ℝ)) := by
    have hw_nn : 0 ≤ w₀ x := hc.le.trans (hw_lo x hx_Icc)
    have hP_eval : |P.eval x| = |x - y₀| ^ (k : ℝ) * |Q.eval x| := by
      conv_lhs => rw [hPQ]
      rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, abs_mul, abs_pow, Real.rpow_natCast]
    rw [abs_mul, generalBernsteinWeight_eq_outside_nodeSet w₀ b s hx_not,
      abs_of_nonneg (mul_nonneg hw_nn (Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)),
      ← Finset.mul_prod_erase (nodeSet b) _ hy₀_mem, hP_eval]; dsimp [G]
    rw [show w₀ x * (|x - y₀| ^ netExp b s y₀ *
          ∏ y ∈ (nodeSet b).erase y₀, |x - y| ^ netExp b s y) *
          (|x - y₀| ^ (k : ℝ) * |Q.eval x|) =
        w₀ x * (|Q.eval x| * ∏ y ∈ (nodeSet b).erase y₀, |x - y| ^ netExp b s y) *
          (|x - y₀| ^ netExp b s y₀ * |x - y₀| ^ (k : ℝ)) by ring,
      ← Real.rpow_add hx_pos]
  have hval_gt : B < |generalBernsteinWeight w₀ b s x * P.eval x| := by
    rw [hprod_eq]
    have h1 : c * c_G * K ≤ w₀ x * G x * |x - y₀| ^ (netExp b s y₀ + (k : ℝ)) :=
      mul_le_mul (mul_le_mul (hw_lo x hx_Icc) hGx_ge hcG_pos.le (hc.le.trans (hw_lo x hx_Icc)))
        hrpow_gt.le hK_pos.le (mul_nonneg (hc.le.trans (hw_lo x hx_Icc)) (hcG_pos.le.trans hGx_ge))
    have h2 : c * c_G * K = B + c * c_G := by
      dsimp [K]; have := (mul_pos hc hcG_pos).ne'; field_simp
    linarith [mul_pos hc hcG_pos]
  have hle_sup : |generalBernsteinWeight w₀ b s x * P.eval x| ≤
      (eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (le_iSup₂_of_le x hx_Icc le_rfl)
  linarith [show B = (eWeightedSupNorm (generalBernsteinWeight w₀ b s)
    (Set.Icc (-1 : ℝ) 1) P).toReal + 1 from rfl]

private lemma regWeight_continuousOn {W : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc (-1 : ℝ) 1))
    {m : ℕ} (b s : Fin m → ℝ) :
    ContinuousOn (fun x : ℝ ↦ W x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
      (Set.Icc (-1 : ℝ) 1) := by
  refine hW.mul (Continuous.continuousOn ?_)
  rw [← Finset.prod_fn]
  exact Finset.prod_induction (s := nodeSet b) (fun y (x : ℝ) ↦ |x - y| ^ regExp b s y) Continuous
    (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun y _ ↦
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (regExp_nonneg b s y)

private lemma sandwich_eWeightedSupNorm_polePoly_mul {w₀ w_low w_high : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw_low_cont : ContinuousOn w_low (Set.Icc (-1 : ℝ) 1))
    (hw_high_cont : ContinuousOn w_high (Set.Icc (-1 : ℝ) 1))
    (hsand : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w_low x ∧ w_low x ≤ w₀ x ∧ w₀ x ≤ w_high x)
    {m : ℕ} (b s : Fin m → ℝ) (P₁ : ℝ[X]) :
    ENNReal.ofReal (weightedSupNorm (fun x ↦ w_low x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) P₁) ≤
      eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) (polePoly b s * P₁) ∧
    eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) (polePoly b s * P₁) ≤
      ENNReal.ofReal (weightedSupNorm (fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) P₁) := by
  let w'_low : ℝ → ℝ := fun x ↦ w_low x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y
  let w'_high : ℝ → ℝ := fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y
  have houtside : ∀ x ∈ Set.Icc (-1 : ℝ) 1, x ∉ nodeSet b →
      w'_low x * |P₁.eval x| ≤
        |generalBernsteinWeight w₀ b s x * (polePoly b s * P₁).eval x| ∧
      |generalBernsteinWeight w₀ b s x * (polePoly b s * P₁).eval x| ≤
        w'_high x * |P₁.eval x| := by
    intro x hx hx_not
    have hband := hsand x hx
    have hw₀_nn : 0 ≤ w₀ x := hc.le.trans (hband.1.trans hband.2.1)
    have hD_abs : |(polePoly b s).eval x| = ∏ y ∈ nodeSet b, |x - y| ^ (poleMult b s y : ℝ) := by
      dsimp [polePoly]; rw [eval_prod, Finset.abs_prod]
      exact Finset.prod_congr rfl fun y _ ↦ by
        rw [eval_pow, eval_sub, eval_X, eval_C, abs_pow, Real.rpow_natCast]
    have hcomb : (∏ y ∈ nodeSet b, |x - y| ^ netExp b s y) * |(polePoly b s).eval x| =
        ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y := by
      rw [hD_abs, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun y hy ↦ by
        have hpos : 0 < |x - y| :=
          abs_pos.mpr (sub_ne_zero.mpr fun hEq : x = y ↦ hx_not (hEq ▸ hy))
        rw [← Real.rpow_add hpos]; rfl
    have heq : |generalBernsteinWeight w₀ b s x * (polePoly b s * P₁).eval x| =
        (w₀ x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y) * |P₁.eval x| := by
      rw [eval_mul, abs_mul, abs_mul, generalBernsteinWeight_eq_outside_nodeSet w₀ b s hx_not,
        abs_of_nonneg (mul_nonneg hw₀_nn (Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)),
        mul_assoc (w₀ x), ← mul_assoc (∏ y ∈ nodeSet b, _), hcomb, ← mul_assoc]
    rw [heq]; dsimp only [w'_low, w'_high]
    exact ⟨by gcongr; exact hband.2.1, by gcongr; exact hband.2.2⟩
  have hall_upper : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |generalBernsteinWeight w₀ b s x * (polePoly b s * P₁).eval x| ≤
        w'_high x * |P₁.eval x| := by
    intro x hx
    by_cases hx_mem : x ∈ nodeSet b
    · have hw_high_nn : 0 ≤ w'_high x * |P₁.eval x| := mul_nonneg
        (mul_nonneg (hc.le.trans ((hsand x hx).1.trans ((hsand x hx).2.1.trans (hsand x hx).2.2)))
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (abs_nonneg _)
      by_cases hS_lt : netExp b s x < 0
      · have hr_pos : poleMult b s x ≠ 0 := by
          have hp : poleMult b s x = Nat.ceil (-netExp b s x) := by simp [poleMult, hS_lt]
          rw [hp]; exact (Nat.ceil_pos.mpr (by linarith)).ne'
        have hD0 : (polePoly b s).eval x = 0 := by
          dsimp [polePoly]; rw [eval_prod]
          exact Finset.prod_eq_zero hx_mem (by simp [zero_pow hr_pos])
        simp [eval_mul, hD0, hw_high_nn]
      · by_cases hex_nz : ∃ k : Fin m, b k = x ∧ s k ≠ 0
        · obtain ⟨k, hbk, hsk⟩ := hex_nz
          have hw0 : generalBernsteinWeight w₀ b s x = 0 := by
            rw [generalBernsteinWeight_def, mul_eq_zero]; right
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hbk, Real.zero_rpow hsk])
          simp [hw0, hw_high_nn]
        · push Not at hex_nz
          have hnet0 : netExp b s x = 0 :=
            Finset.sum_eq_zero fun k hk ↦ hex_nz k (Finset.mem_filter.mp hk).2
          have hpole0 : poleMult b s x = 0 := by simp [poleMult, hnet0]
          have hreg0 : regExp b s x = 0 := by simp [regExp, hnet0, hpole0]
          have hw_val : generalBernsteinWeight w₀ b s x =
              w₀ x * ∏ y ∈ (nodeSet b).erase x, |x - y| ^ netExp b s y := by
            rw [generalBernsteinWeight_def]; congr 1
            rw [← Finset.prod_fiberwise_of_maps_to
              (fun k _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ k))
              (fun k ↦ |x - b k| ^ s k),
              show Finset.univ.image b = nodeSet b from rfl,
              ← Finset.mul_prod_erase (nodeSet b) _ hx_mem]
            have hfib_x : (∏ k ∈ Finset.univ.filter (fun k ↦ b k = x), |x - b k| ^ s k) = 1 :=
              Finset.prod_eq_one fun k hk ↦ by simp [hex_nz k (Finset.mem_filter.mp hk).2]
            rw [hfib_x, one_mul]
            exact Finset.prod_congr rfl fun y hy ↦
              prod_fiber_eq_rpow b s (Finset.ne_of_mem_erase hy).symm
          have hD_val : |(polePoly b s).eval x| =
              ∏ y ∈ (nodeSet b).erase x, |x - y| ^ (poleMult b s y : ℝ) := by
            dsimp [polePoly]; rw [eval_prod, Finset.abs_prod,
              ← Finset.mul_prod_erase (nodeSet b) _ hx_mem, hpole0]
            simp only [pow_zero, eval_one, abs_one, one_mul]
            exact Finset.prod_congr rfl fun y _ ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, abs_pow, Real.rpow_natCast]
          have hw'_val : w'_high x =
              w_high x * ∏ y ∈ (nodeSet b).erase x, |x - y| ^ regExp b s y := by
            dsimp [w'_high]
            rw [← Finset.mul_prod_erase (nodeSet b) _ hx_mem, hreg0, Real.rpow_zero, one_mul]
          have hcomb_er : (∏ y ∈ (nodeSet b).erase x, |x - y| ^ netExp b s y) *
              (∏ y ∈ (nodeSet b).erase x, |x - y| ^ (poleMult b s y : ℝ)) =
              ∏ y ∈ (nodeSet b).erase x, |x - y| ^ regExp b s y := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun y hy ↦ by
              rw [← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm))]
              rfl
          have hw₀_nn : 0 ≤ w₀ x := hc.le.trans ((hsand x hx).1.trans (hsand x hx).2.1)
          rw [eval_mul, abs_mul, abs_mul, hw_val, hD_val,
            abs_of_nonneg (mul_nonneg hw₀_nn (Finset.prod_nonneg fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)),
            mul_assoc (w₀ x), ← mul_assoc (∏ y ∈ (nodeSet b).erase x, _), hcomb_er,
            ← mul_assoc (w₀ x), hw'_val]
          gcongr; exact (hsand x hx).2.2
    · exact (houtside x hx hx_mem).2
  have hup : eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1)
      (polePoly b s * P₁) ≤ ENNReal.ofReal (weightedSupNorm w'_high (Set.Icc (-1 : ℝ) 1) P₁) := by
    refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ((hall_upper x hx).trans ?_)
    have hw'_nn : 0 ≤ w'_high x := mul_nonneg
      (hc.le.trans ((hsand x hx).1.trans ((hsand x hx).2.1.trans (hsand x hx).2.2)))
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [← abs_of_nonneg hw'_nn, ← abs_mul]
    exact le_weightedSupNorm_of_continuousOn isCompact_Icc
      (regWeight_continuousOn hw_high_cont b s) P₁ hx
  refine ⟨?_, hup⟩
  have hne_top : eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1)
      (polePoly b s * P₁) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hsup_lo : weightedSupNorm w'_low (Set.Icc (-1 : ℝ) 1) P₁ ≤
      (eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1)
        (polePoly b s * P₁)).toReal := by
    refine weightedSupNorm_le ENNReal.toReal_nonneg fun x₀ hx₀ ↦ ?_
    have hw'_nn : 0 ≤ w'_low x₀ := mul_nonneg (hc.le.trans (hsand x₀ hx₀).1)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [abs_mul, abs_of_nonneg hw'_nn]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hcont_g : ContinuousOn (fun x : ℝ ↦ w'_low x * |P₁.eval x|) (Set.Icc (-1 : ℝ) 1) :=
      (regWeight_continuousOn hw_low_cont b s).mul P₁.continuous.abs.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont_g x₀ hx₀) η hη
    obtain ⟨x, hx_Icc, hx_not, _, hx_lt⟩ :=
      exists_mem_Icc_diff_finset_near (nodeSet b) hx₀ hδ_pos
    have hnear := hδ hx_Icc (by rwa [Real.dist_eq]); rw [Real.dist_eq] at hnear
    have hpt_le : |generalBernsteinWeight w₀ b s x * (polePoly b s * P₁).eval x| ≤
        (eWeightedSupNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1)
          (polePoly b s * P₁)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (le_iSup₂_of_le x hx_Icc le_rfl)
    linarith [(abs_lt.mp hnear).1, (houtside x hx_Icc hx_not).1, hpt_le]
  exact (ENNReal.ofReal_le_ofReal hsup_lo).trans_eq (ENNReal.ofReal_toReal hne_top)

private lemma sandwich_eWeightedChebyshevNorm_of_ge {w₀ w_low w_high : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw_low_cont : ContinuousOn w_low (Set.Icc (-1 : ℝ) 1))
    (hw_high_cont : ContinuousOn w_high (Set.Icc (-1 : ℝ) 1))
    (hsand : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w_low x ∧ w_low x ≤ w₀ x ∧ w₀ x ≤ w_high x)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1)
    {n : ℕ} (hn : poleDeg b s ≤ n) :
    ENNReal.ofReal (weightedChebyshevNorm
        (fun x ↦ w_low x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s)) ≤
      eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n ∧
    eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n ≤
      ENNReal.ofReal (weightedChebyshevNorm
        (fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s)) := by
  obtain ⟨hD_mon, hD_deg⟩ := polePoly_monic_and_natDegree b s
  have hw₀_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x :=
    fun x hx ↦ (hsand x hx).1.trans (hsand x hx).2.1
  have hup_P₁ : ∀ P₁ : ℝ[X], P₁.Monic → P₁.natDegree = n - poleDeg b s →
      eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n ≤
        ENNReal.ofReal (weightedSupNorm
          (fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
          (Set.Icc (-1 : ℝ) 1) P₁) := fun P₁ hP₁_mon hP₁_deg ↦ by
    have hDP₁_deg : (polePoly b s * P₁).natDegree = n := by
      rw [hD_mon.natDegree_mul hP₁_mon, hD_deg, hP₁_deg]; omega
    exact (iInf₂_le (polePoly b s * P₁) ⟨hD_mon.mul hP₁_mon, hDP₁_deg⟩).trans
      (sandwich_eWeightedSupNorm_polePoly_mul hc hw_low_cont hw_high_cont hsand b s P₁).2
  have hne_top : eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s)
      (Set.Icc (-1 : ℝ) 1) n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hup_P₁ (X ^ (n - poleDeg b s)) (monic_X_pow _) (natDegree_X_pow _))
  refine ⟨le_iInf₂ fun P ⟨hPm, hPn⟩ ↦ ?_, ?_⟩
  · by_cases hdvd : polePoly b s ∣ P
    · rcases hdvd with ⟨P₁, rfl⟩
      have hP₁_mon : P₁.Monic := hD_mon.of_mul_monic_left hPm
      have hP₁_deg : P₁.natDegree = n - poleDeg b s := by
        have := hD_mon.natDegree_mul hP₁_mon; rw [hPn, hD_deg] at this; omega
      exact (ENNReal.ofReal_le_ofReal (weightedChebyshevNorm_le hP₁_mon hP₁_deg)).trans
        (sandwich_eWeightedSupNorm_polePoly_mul hc hw_low_cont hw_high_cont hsand b s P₁).1
    · rw [eWeightedSupNorm_eq_top_of_not_dvd hc hw₀_lo hb hPm hdvd]; exact le_top
  · exact (ENNReal.ofReal_toReal hne_top).symm.trans_le (ENNReal.ofReal_le_ofReal
      (le_weightedChebyshevNorm fun P₁ hP₁_mon hP₁_deg ↦
        ENNReal.toReal_le_of_le_ofReal (weightedSupNorm_nonneg _ _ P₁)
          (hup_P₁ P₁ hP₁_mon hP₁_deg)))

private lemma tendsto_scaled_regWeight_chebyshev {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1)) (hW_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ poleDeg b s * ((2 : ℝ) ^ (n - poleDeg b s) *
      weightedChebyshevNorm (fun x ↦ W x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s)))
      Filter.atTop
      (nhds (2 * Real.exp ((1 / Real.pi) *
          ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
        (2 : ℝ) ^ (-∑ k : Fin m, s k))) := by
  let m' : ℕ := (nodeSet b).card
  let e : Fin m' ≃ nodeSet b := (nodeSet b).equivFin.symm
  let b' : Fin m' → ℝ := fun j ↦ (e j : ℝ)
  let s' : Fin m' → ℝ := fun j ↦ regExp b s (e j)
  have hb' : ∀ j : Fin m', b' j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ mem_Icc_of_mem_nodeSet hb (e j).2
  have hs' : ∀ j : Fin m', 0 ≤ s' j := fun j ↦ regExp_nonneg b s (e j)
  have hprod_eq : ∀ x : ℝ, (∏ j : Fin m', |x - b' j| ^ s' j) =
      ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y := fun x ↦
    (Fintype.prod_equiv e (fun j : Fin m' ↦ |x - b' j| ^ s' j)
      (fun y : nodeSet b ↦ |x - (y : ℝ)| ^ regExp b s (y : ℝ)) (fun _ ↦ rfl)).trans
      (Finset.prod_coe_sort (nodeSet b) fun y ↦ |x - y| ^ regExp b s y)
  have hsum_eq : (∑ j : Fin m', s' j) = (∑ k : Fin m, s k) + (poleDeg b s : ℝ) :=
    (Fintype.sum_equiv e s' (fun y : nodeSet b ↦ regExp b s (y : ℝ)) (fun _ ↦ rfl)).trans
      ((Finset.sum_coe_sort (nodeSet b) (regExp b s)).trans (sum_regExp b s))
  have hbase := tendsto_two_pow_mul_sInf_continuous_mul_prod hW_cont hW_pos hb' hs'
  have hcheb_eq : ∀ k : ℕ,
      sInf ((fun P : ℝ[X] ↦ sSup ((fun x : ℝ ↦ |W x * ∏ j : Fin m', |x - b' j| ^ s' j| *
        |P.eval x|) '' Set.Icc (-1 : ℝ) 1)) '' {P : ℝ[X] | P.Monic ∧ P.natDegree = k}) =
      weightedChebyshevNorm (fun x ↦ W x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) k := fun k ↦ by
    simp only [weightedChebyshevNorm_def, weightedSupNorm_def, abs_mul, hprod_eq]
  simp_rw [hcheb_eq, hsum_eq] at hbase
  have hmul := (hbase.comp (tendsto_sub_atTop_nat (poleDeg b s))).const_mul ((2 : ℝ) ^ poleDeg b s)
  have hlim_eq : (2 : ℝ) ^ poleDeg b s * (2 * Real.exp ((1 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
      (2 : ℝ) ^ (-((∑ k : Fin m, s k) + (poleDeg b s : ℝ)))) =
      2 * Real.exp ((1 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, Real.log (W x) / Real.sqrt (1 - x ^ 2)) *
      (2 : ℝ) ^ (-∑ k : Fin m, s k) := by
    rw [show (2 : ℝ) ^ poleDeg b s = (2 : ℝ) ^ (poleDeg b s : ℝ) by rw [Real.rpow_natCast],
      mul_left_comm ((2 : ℝ) ^ (poleDeg b s : ℝ)), ← Real.rpow_add two_pos,
      show (poleDeg b s : ℝ) + -((∑ k : Fin m, s k) + (poleDeg b s : ℝ)) =
        -∑ k : Fin m, s k by ring]
  rwa [hlim_eq] at hmul

end PoleCancellation

private lemma tendsto_two_pow_mul_toReal_eWeightedChebyshevNorm {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume)
    {m : ℕ} (b s : Fin m → ℝ) (hb : ∀ k : Fin m, b k ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ᶠ n : ℕ in Filter.atTop,
      eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n ≠ ⊤) ∧
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n).toReal)
      Filter.atTop
      (nhds (2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)))) := by
  classical
  have hne_top : ∀ᶠ n : ℕ in Filter.atTop,
      eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n ≠ ⊤ := by
    obtain ⟨w_low, w_high, hwl_cont, hwh_cont, hsand, _⟩ :=
      exists_continuousOn_sandwich_of_riemannIntegrable hc hw_bdd hw_riem one_pos
    filter_upwards [Filter.eventually_ge_atTop (poleDeg b s)] with n hn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (sandwich_eWeightedChebyshevNorm_of_ge hc hwl_cont hwh_cont
        (fun x hx ↦ ⟨(hsand x hx).1, (hsand x hx).2.1, (hsand x hx).2.2.1⟩) hb hn).2
  refine ⟨hne_top, ?_⟩
  let I₀ : ℝ := (1 / Real.pi) * ∫ x in (-1 : ℝ)..1, Real.log (w₀ x) / Real.sqrt (1 - x ^ 2)
  let S_tot : ℝ := ∑ k : Fin m, s k
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.exp t * (2 : ℝ) ^ (-S_tot)
  have hφ_lim : φ I₀ = 2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
      Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)) := by
    simp_rw [generalBernsteinWeight_def]
    rw [integral_log_generalBernsteinWeight_div_sqrt b s hb hc hw_bdd hw_riem]
    dsimp [φ, I₀, S_tot]
    rw [Real.exp_sub, mul_assoc, Real.rpow_def_of_pos two_pos,
      show Real.log 2 * -∑ k : Fin m, s k = -((∑ k : Fin m, s k) * Real.log 2) by ring,
      Real.exp_neg, ← div_eq_mul_inv]
  rw [← hφ_lim, Metric.tendsto_atTop]
  intro ε hε
  have hφ_cont : ContinuousAt φ I₀ := by dsimp [φ]; fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  obtain ⟨w_low, w_high, hwl_cont, hwh_cont, hsand, hgap⟩ :=
    exists_continuousOn_sandwich_of_riemannIntegrable hc hw_bdd hw_riem
      (mul_pos Real.pi_pos (half_pos hδ_pos))
  let I_low : ℝ := (1 / Real.pi) * ∫ x in (-1 : ℝ)..1, Real.log (w_low x) / Real.sqrt (1 - x ^ 2)
  let I_high : ℝ := (1 / Real.pi) * ∫ x in (-1 : ℝ)..1, Real.log (w_high x) / Real.sqrt (1 - x ^ 2)
  have hint_w₀ := intervalIntegrable_log_div_sqrt_of_riemannIntegrable hc hw_bdd hw_riem
  have hint_lo := intervalIntegrable_div_sqrt_of_continuousOn_Icc
    (hwl_cont.log fun x hx ↦ (hc.trans_le (hsand x hx).1).ne')
  have hint_hi := intervalIntegrable_div_sqrt_of_continuousOn_Icc
    (hwh_cont.log fun x hx ↦
      (hc.trans_le ((hsand x hx).1.trans ((hsand x hx).2.1.trans (hsand x hx).2.2.1))).ne')
  have hI_lo_le : I_low ≤ I₀ := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by norm_num) hint_lo hint_w₀ fun x hx ↦
      div_le_div_of_nonneg_right
        (Real.log_le_log (hc.trans_le (hsand x hx).1) (hsand x hx).2.1) (Real.sqrt_nonneg _))
    (by positivity)
  have hI_hi_ge : I₀ ≤ I_high := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by norm_num) hint_w₀ hint_hi fun x hx ↦
      div_le_div_of_nonneg_right
        (Real.log_le_log (hc.trans_le ((hsand x hx).1.trans (hsand x hx).2.1))
          (hsand x hx).2.2.1) (Real.sqrt_nonneg _))
    (by positivity)
  have hI_diff : I_high - I_low ≤ δ / 2 := by
    have : I_high - I_low = (1 / Real.pi) * ((∫ x in (-1 : ℝ)..1,
        Real.log (w_high x) / Real.sqrt (1 - x ^ 2)) -
        ∫ x in (-1 : ℝ)..1, Real.log (w_low x) / Real.sqrt (1 - x ^ 2)) := by
      dsimp [I_low, I_high]; ring
    rw [this, one_div_mul_eq_div, div_le_iff₀' Real.pi_pos]; exact hgap
  have hφ_lo : φ I₀ - ε / 2 < φ I_low := by
    have hd := @hδ I_low (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hφ_hi : φ I_high < φ I₀ + ε / 2 := by
    have hd := @hδ I_high (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_scaled_regWeight_chebyshev (s := s) hwl_cont
    (fun x hx ↦ hc.trans_le (hsand x hx).1) hb) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_scaled_regWeight_chebyshev (s := s) hwh_cont
    (fun x hx ↦ hc.trans_le ((hsand x hx).1.trans
      ((hsand x hx).2.1.trans (hsand x hx).2.2.1))) hb) (ε / 2) (half_pos hε)
  refine ⟨max (poleDeg b s) (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn_R : poleDeg b s ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn)
  obtain ⟨hcheb_lo, hcheb_hi⟩ := sandwich_eWeightedChebyshevNorm_of_ge hc hwl_cont hwh_cont
    (fun x hx ↦ ⟨(hsand x hx).1, (hsand x hx).2.1, (hsand x hx).2.2.1⟩) hb hn_R
  have hn_ne_top : eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s)
      (Set.Icc (-1 : ℝ) 1) n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcheb_hi
  have hreal_lo : weightedChebyshevNorm
      (fun x ↦ w_low x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
      (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s) ≤
      (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hn_ne_top).mp hcheb_lo
  have hreal_hi : (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s)
      (Set.Icc (-1 : ℝ) 1) n).toReal ≤
      weightedChebyshevNorm
        (fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s) :=
    ENNReal.toReal_le_of_le_ofReal (weightedChebyshevNorm_nonneg _ _ _) hcheb_hi
  have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ poleDeg b s * (2 : ℝ) ^ (n - poleDeg b s) := by
    rw [← pow_add, Nat.add_sub_of_le hn_R]
  have hd₁ := hN₁ n hn₁; rw [Real.dist_eq] at hd₁
  have hd₂ := hN₂ n hn₂; rw [Real.dist_eq] at hd₂
  have hsc_lo : (2 : ℝ) ^ poleDeg b s * ((2 : ℝ) ^ (n - poleDeg b s) *
      weightedChebyshevNorm (fun x ↦ w_low x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s)) ≤
      (2 : ℝ) ^ n * (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s)
        (Set.Icc (-1 : ℝ) 1) n).toReal := by rw [hpow_split, mul_assoc]; gcongr
  have hsc_hi : (2 : ℝ) ^ n * (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s)
        (Set.Icc (-1 : ℝ) 1) n).toReal ≤
      (2 : ℝ) ^ poleDeg b s * ((2 : ℝ) ^ (n - poleDeg b s) *
      weightedChebyshevNorm (fun x ↦ w_high x * ∏ y ∈ nodeSet b, |x - y| ^ regExp b s y)
        (Set.Icc (-1 : ℝ) 1) (n - poleDeg b s)) := by rw [hpow_split, mul_assoc]; gcongr
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hd₁).1], by linarith [(abs_lt.mp hd₂).2]⟩

/-! ### 4. Nonnegative-Exponent Bernstein Theorem in `ℝ` and Jacobi Corollary -/

/-- **Bernstein's asymptotic theorem for nonnegative singular exponents in `ℝ`**:
when `w₀` is bounded between `0 < c` and `M` on `[-1, 1]` and Riemann integrable on `[-1, 1]`,
`b k ∈ [-1, 1]`, and `0 ≤ s k`, the scaled degree-`n` weighted Chebyshev constant
`2 ^ n * weightedChebyshevNorm (generalBernsteinWeight w₀ b s) [-1, 1] n` converges to
`2 * exp ((1 / π) * ∫ x in (-1)..1, log (generalBernsteinWeight w₀ b s x) / √(1 - x ^ 2))`. -/
theorem tendsto_two_pow_mul_weightedChebyshevNorm_generalBernsteinWeight {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k : Fin m, b k ∈ Set.Icc (-1 : ℝ) 1)
    (hs : ∀ k : Fin m, 0 ≤ s k) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      weightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n)
      Filter.atTop
      (nhds (2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)))) := by
  have hM_nn : 0 ≤ M := hc.le.trans ((hw_bdd 0 ⟨by norm_num, by norm_num⟩).1.trans
    (hw_bdd 0 ⟨by norm_num, by norm_num⟩).2)
  have hw_ub : ∃ B ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |generalBernsteinWeight w₀ b s x| ≤ B := by
    refine ⟨M * ∏ k : Fin m, (2 : ℝ) ^ s k,
      mul_nonneg hM_nn (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _), fun x hx ↦ ?_⟩
    rw [abs_of_nonneg (generalBernsteinWeight_nonneg b s (hc.le.trans (hw_bdd x hx).1)),
      generalBernsteinWeight_def]
    refine mul_le_mul (hw_bdd x hx).2
      (Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun k _ ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hM_nn
    exact Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1, (hb k).2], by linarith [hx.2, (hb k).1]⟩) (hs k)
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have htoReal_eq : ∀ n : ℕ,
      (eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n).toReal =
        weightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n := fun n ↦ by
    rw [eWeightedChebyshevNorm_eq_ofReal hne isCompact_Icc hw_ub n,
      ENNReal.toReal_ofReal (weightedChebyshevNorm_nonneg _ _ _)]
  simpa only [htoReal_eq] using
    (tendsto_two_pow_mul_toReal_eWeightedChebyshevNorm hc hw_bdd hw_riem b s hb).2

/-- Explicit `sInf`/`sSup` form of Bernstein's asymptotic theorem for nonnegative singular
exponents in `ℝ`. -/
theorem tendsto_two_pow_mul_sInf_generalBernsteinWeight {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k : Fin m, b k ∈ Set.Icc (-1 : ℝ) 1)
    (hs : ∀ k : Fin m, 0 ≤ s k) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      sInf ((fun P : ℝ[X] ↦
        sSup ((fun x : ℝ ↦ |generalBernsteinWeight w₀ b s x| * |P.eval x|) ''
          Set.Icc (-1 : ℝ) 1)) '' {P : ℝ[X] | P.Monic ∧ P.natDegree = n}))
      Filter.atTop
      (nhds (2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)))) := by
  have heq : ∀ n : ℕ,
      sInf ((fun P : ℝ[X] ↦ sSup ((fun x : ℝ ↦ |generalBernsteinWeight w₀ b s x| * |P.eval x|) ''
          Set.Icc (-1 : ℝ) 1)) '' {P : ℝ[X] | P.Monic ∧ P.natDegree = n}) =
        weightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n := fun n ↦ by
    simp only [weightedChebyshevNorm_def, weightedSupNorm_def, abs_mul]
  simpa only [heq] using
    tendsto_two_pow_mul_weightedChebyshevNorm_generalBernsteinWeight hc hw_bdd hw_riem hb hs

/-- Specializing `tendsto_two_pow_mul_weightedChebyshevNorm_generalBernsteinWeight` to `w₀ = 1`,
`b = ![1, -1]`, and `s = ![ρ_α, ρ_β]` recovers Bernstein's Jacobi-weight limit `2 ^ (1 - ρ_α - ρ_β)`
for all `ρ_α, ρ_β ≥ 0`. -/
theorem tendsto_two_pow_mul_weightedChebyshevNorm_jacobiWeight_of_general {ρ_α ρ_β : ℝ}
    (hα : 0 ≤ ρ_α) (hβ : 0 ≤ ρ_β) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      weightedChebyshevNorm (jacobiWeight ρ_α ρ_β) (Set.Icc (-1 : ℝ) 1) n)
      Filter.atTop (nhds ((2 : ℝ) ^ (1 - ρ_α - ρ_β))) := by
  have hb : ∀ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k ∈ Set.Icc (-1 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  have hs : ∀ k : Fin 2, 0 ≤ (![ρ_α, ρ_β] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨hα, hβ⟩
  have hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun _ : Fin 1 → ℝ ↦ (1 : ℝ))
      BoxIntegral.BoxAdditiveMap.volume := by simpa using riemannIntegrable_step_zero 1 1
  have ht := tendsto_two_pow_mul_weightedChebyshevNorm_generalBernsteinWeight
    (w₀ := fun _ ↦ 1) (c := 1) (M := 1) one_pos (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hw_riem hb hs
  have hcheb_eq : ∀ n : ℕ,
      weightedChebyshevNorm (generalBernsteinWeight (fun _ ↦ 1) ![1, -1] ![ρ_α, ρ_β])
        (Set.Icc (-1 : ℝ) 1) n =
      weightedChebyshevNorm (jacobiWeight ρ_α ρ_β) (Set.Icc (-1 : ℝ) 1) n :=
    weightedChebyshevNorm_congr_on fun _ hx ↦ generalBernsteinWeight_eq_jacobiWeight ρ_α ρ_β hx
  have hint_eq : (∫ x in (-1 : ℝ)..1,
      Real.log (generalBernsteinWeight (fun _ ↦ 1) ![1, -1] ![ρ_α, ρ_β] x) /
        Real.sqrt (1 - x ^ 2)) =
      ∫ x in (-1 : ℝ)..1, Real.log (jacobiWeight ρ_α ρ_β x) / Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [generalBernsteinWeight_eq_jacobiWeight ρ_α ρ_β hx]
  have hlim_eq : 2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
      Real.log (jacobiWeight ρ_α ρ_β x) / Real.sqrt (1 - x ^ 2)) =
      (2 : ℝ) ^ (1 - ρ_α - ρ_β) := by
    rw [exp_integral_log_jacobiWeight_div_sqrt,
      show (1 : ℝ) - ρ_α - ρ_β = 1 + (-ρ_α - ρ_β) by ring, Real.rpow_add two_pos, Real.rpow_one]
  simpa only [hcheb_eq, hint_eq, hlim_eq] using ht

/-! ### 5. Bernstein's Full 1931 General Asymptotic Theorem (Arbitrary Real Exponents) -/

/-- **Bernstein's 1931 general asymptotic theorem in `ℝ≥0∞`**:
for any `w₀` bounded between `0 < c` and `M` on `[-1, 1]` and Riemann integrable on `[-1, 1]`,
arbitrary nodes `b k ∈ [-1, 1]`, and arbitrary real exponents `s k : ℝ` (of any signs),
`(2 : ℝ≥0∞) ^ n * eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) [-1, 1] n` converges to
`ENNReal.ofReal (2 * exp ((1 / π) * ∫ x in (-1)..1, log (generalBernsteinWeight w₀ b s x) /
√(1 - x ^ 2)))`. -/
theorem tendsto_two_pow_mul_eWeightedChebyshevNorm_generalBernsteinWeight {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume)
    {m : ℕ} {b s : Fin m → ℝ} (hb : ∀ k : Fin m, b k ∈ Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
      eWeightedChebyshevNorm (generalBernsteinWeight w₀ b s) (Set.Icc (-1 : ℝ) 1) n)
      Filter.atTop
      (nhds (ENNReal.ofReal (2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2))))) := by
  obtain ⟨hne_top, ht_real⟩ :=
    tendsto_two_pow_mul_toReal_eWeightedChebyshevNorm hc hw_bdd hw_riem b s hb
  refine ((ENNReal.continuous_ofReal.tendsto _).comp ht_real).congr' ?_
  filter_upwards [hne_top] with n hn
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hn]

/-- **Eventual finiteness and attainment of optimal real nodes in `[-1, 1]` (Bernstein 1931)**:
under `b k ∈ [-1, 1]`, `1 / M < w₀ x < M` (`M > 1`), and Riemann integrability of `w₀`, for all
sufficiently large `n` the nodal Chebyshev infimum is finite (`≠ ⊤`) and is attained at some tuple
`a : Fin n → ℝ` with `a k ∈ [-1, 1]`. -/
theorem eventually_exists_nodal_min_generalBernsteinWeight {m : ℕ} {b s : Fin m → ℝ}
    (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {w₀ : ℝ → ℝ}
    (hM : ∃ M : ℝ, 1 < M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M < w₀ x ∧ w₀ x < M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Fin n → ℝ, (∀ k, a k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (generalBernsteinWeight w₀ b s x * |∏ k : Fin n, (x - a k)|)) =
        (⨅ b' : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal (generalBernsteinWeight w₀ b s x * |∏ k : Fin n, (x - b' k)|)) ∧
      (⨅ b' : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (generalBernsteinWeight w₀ b s x * |∏ k : Fin n, (x - b' k)|)) ≠ ⊤ := by
  obtain ⟨M, hM1, hM_bdd⟩ := hM
  have hc : 0 < 1 / M := div_pos one_pos (one_pos.trans hM1)
  have hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M ≤ w₀ x ∧ w₀ x ≤ M :=
    fun x hx ↦ ⟨(hM_bdd x hx).1.le, (hM_bdd x hx).2.le⟩
  have hw_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ generalBernsteinWeight w₀ b s x :=
    fun x hx ↦ generalBernsteinWeight_nonneg b s (hc.le.trans (hw_bdd x hx).1)
  filter_upwards [(tendsto_two_pow_mul_toReal_eWeightedChebyshevNorm hc hw_bdd hw_riem b s hb).1]
    with n hn
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_nodal_Icc_min hw_nn n
  exact ⟨a, ha_mem, ha_eq, eWeightedChebyshevNorm_Icc_eq_iInf_nodal_of_nonneg hw_nn n ▸ hn⟩

/-- **Nodal limit form of Bernstein's 1931 general asymptotic theorem**:
under `b k ∈ [-1, 1]`, `1 / M < w₀ x < M` (`M > 1`), and Riemann integrability of `w₀`, the scaled
nodal Chebyshev deviation `2 ^ n * (⨅ a : Fin n → ℝ, ⨆ x ∈ [-1, 1], ...).toReal` converges to
`2 * exp ((1 / π) * ∫ x in (-1)..1, log (generalBernsteinWeight w₀ b s x) / √(1 - x ^ 2))`. -/
theorem tendsto_two_pow_mul_generalBernsteinWeight_nodal {m : ℕ} {b s : Fin m → ℝ}
    (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {w₀ : ℝ → ℝ}
    (hM : ∃ M : ℝ, 1 < M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M < w₀ x ∧ w₀ x < M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      (⨅ a : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (generalBernsteinWeight w₀ b s x * |∏ k : Fin n, (x - a k)|)).toReal)
      Filter.atTop
      (nhds (2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)))) := by
  obtain ⟨M, hM1, hM_bdd⟩ := hM
  have hc : 0 < 1 / M := div_pos one_pos (one_pos.trans hM1)
  have hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M ≤ w₀ x ∧ w₀ x ≤ M :=
    fun x hx ↦ ⟨(hM_bdd x hx).1.le, (hM_bdd x hx).2.le⟩
  have hw_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ generalBernsteinWeight w₀ b s x :=
    fun x hx ↦ generalBernsteinWeight_nonneg b s (hc.le.trans (hw_bdd x hx).1)
  simp_rw [← eWeightedChebyshevNorm_Icc_eq_iInf_nodal_of_nonneg hw_nn]
  exact (tendsto_two_pow_mul_toReal_eWeightedChebyshevNorm hc hw_bdd hw_riem b s hb).2

/-- **Asymptotic equivalence form of Bernstein's 1931 general theorem**:
under `b k ∈ [-1, 1]`, `1 / M < w₀ x < M` (`M > 1`), and Riemann integrability of `w₀`,
`(⨅ a : Fin n → ℝ, ⨆ x ∈ [-1, 1], ENNReal.ofReal (w(x) * |∏ k, (x - a k)|)).toReal` is
asymptotically equivalent (`~[atTop]`) to
`2 ^ (1 - n) * exp ((1 / π) * ∫ x in (-1)..1, log w(x) / √(1 - x ^ 2))`. -/
theorem isEquivalent_generalBernsteinWeight_nodal {m : ℕ} {b s : Fin m → ℝ}
    (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {w₀ : ℝ → ℝ}
    (hM : ∃ M : ℝ, 1 < M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M < w₀ x ∧ w₀ x < M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (⨅ a : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (generalBernsteinWeight w₀ b s x * |∏ k : Fin n, (x - a k)|)).toReal)
      (fun n : ℕ ↦ (2 : ℝ) ^ (1 - (n : ℝ)) * Real.exp ((1 / Real.pi) *
        ∫ x in (-1 : ℝ)..1,
          Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2))) := by
  set E : ℝ := Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
    Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2))
  have h2E_ne : 2 * E ≠ 0 := mul_ne_zero two_ne_zero (Real.exp_pos _).ne'
  have ht :=
    (tendsto_two_pow_mul_generalBernsteinWeight_nodal (s := s) hb hM hw_riem).div_const (2 * E)
  rw [div_self h2E_ne] at ht
  refine Asymptotics.isEquivalent_of_tendsto_one (ht.congr fun n ↦ ?_)
  have hpow : (2 : ℝ) ^ (1 - (n : ℝ)) = 2 / (2 : ℝ) ^ n := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_neg two_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  dsimp only [Pi.div_apply]; rw [hpow]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp

/-! ### 6. Discontinuous Step-Weight Sharpness and Non-Vacuity Witnesses -/

/-- At `n = 0`, the discontinuous step weight `(if x ≤ 0 then 1 else 2) * |x + 1/2| ^ (1/2) *
|x - 1/2| ^ (-1/2)` has `eWeightedChebyshevNorm = ⊤` on `[-1, 1]` because degree-`0` monic
polynomials cannot cancel the negative-exponent interior pole at `x = 1 / 2`. -/
theorem eWeightedChebyshevNorm_step_witness_zero :
    eWeightedChebyshevNorm
      (generalBernsteinWeight (fun x : ℝ ↦ if x ≤ 0 then 1 else 2)
        ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2])
      (Set.Icc (-1 : ℝ) 1) 0 = ⊤ := by
  classical
  rw [eWeightedChebyshevNorm_zero_degree]
  have hb : ∀ k : Fin 2, (![-1 / 2, 1 / 2] : Fin 2 → ℝ) k ∈ Set.Icc (-1 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hw_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℝ) ≤ (if x ≤ 0 then 1 else 2) :=
    fun x _ ↦ by split_ifs <;> norm_num
  refine eWeightedSupNorm_eq_top_of_not_dvd one_pos hw_lo hb monic_one fun hdvd ↦ ?_
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  rw [(polePoly_monic_and_natDegree ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2]).2, natDegree_one] at hdeg_le
  have hmem : (1 / 2 : ℝ) ∈ nodeSet ![-1 / 2, 1 / 2] :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have hnet : netExp ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2] (1 / 2) = -1 / 2 := by
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ (![-1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1 / 2) =
        {1} := by ext k; fin_cases k <;> simp; norm_num
    rw [netExp, hfilt]; simp
  have hpole : 1 ≤ poleMult ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2] (1 / 2) := by
    have hp : poleMult ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2] (1 / 2) = Nat.ceil (-(-1 / 2 : ℝ)) := by
      rw [poleMult, hnet]; norm_num
    rw [hp]; exact Nat.ceil_pos.mpr (by norm_num)
  have hsum_ge : 1 ≤ poleDeg ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2] :=
    hpole.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  omega

private lemma mono_subinterval_Icc {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1)
    {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha hb)

/-- **Discontinuous step-weight witness with interior zero and pole**:
for `w₀(x) = if x ≤ 0 then 1 else 2` (`1 / 3 < w₀(x) < 3`), nodes `![-1 / 2, 1 / 2]`, and mixed
exponents `![1 / 2, -1 / 2]`, all hypotheses of Bernstein's 1931 theorem hold simultaneously and
`2 ^ n * (⨅ a : Fin n → ℝ, ...).toReal` converges to the exact closed-form value `2 * √2`. -/
theorem tendsto_generalBernsteinWeight_step_witness :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      (⨅ a : Fin n → ℝ, ⨆ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (generalBernsteinWeight (fun x : ℝ ↦ if x ≤ 0 then 1 else 2)
          ![-1 / 2, 1 / 2] ![1 / 2, -1 / 2] x * |∏ k : Fin n, (x - a k)|)).toReal)
      Filter.atTop (nhds (2 * Real.sqrt 2)) := by
  let w₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 2
  let b : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  let s : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  have hb : ∀ k : Fin 2, b k ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [b]; exact Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hM : ∃ M : ℝ, 1 < M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / M < w₀ x ∧ w₀ x < M :=
    ⟨3, by norm_num, fun x _ ↦ by dsimp [w₀]; split_ifs <;> constructor <;> norm_num⟩
  have hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume := riemannIntegrable_step_zero 1 2
  have ht := tendsto_two_pow_mul_generalBernsteinWeight_nodal (s := s) hb hM hw_riem
  have hint_w₀ : (∫ x in (-1 : ℝ)..1, Real.log (w₀ x) / Real.sqrt (1 - x ^ 2)) =
      (Real.pi / 2) * Real.log 2 := by
    have hfull := intervalIntegrable_log_div_sqrt_of_riemannIntegrable (c := 1) (M := 2)
      one_pos (fun x _ ↦ by dsimp [w₀]; split_ifs <;> constructor <;> norm_num) hw_riem
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mono_subinterval_Icc hfull le_rfl zero_le_one (by norm_num))
      (mono_subinterval_Icc hfull (by norm_num) le_rfl zero_le_one)]
    have hL0 : (∫ x in (-1 : ℝ)..0, Real.log (w₀ x) / Real.sqrt (1 - x ^ 2)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards with x hx; rw [uIoc_of_le (by norm_num)] at hx; simp [w₀, hx.2]
    have hR_eq : (∫ x in (0 : ℝ)..1, Real.log (w₀ x) / Real.sqrt (1 - x ^ 2)) =
        Real.log 2 * ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx; rw [uIoc_of_le (by norm_num)] at hx
      simp [w₀, not_le.mpr hx.1, div_eq_mul_inv]
    have hinv_full := intervalIntegrable_div_sqrt_of_continuousOn_Icc (continuousOn_const (c := 1))
    have hsymm : (∫ x in (-1 : ℝ)..0, 1 / Real.sqrt (1 - x ^ 2)) =
        ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg (a := -1) (b := (0 : ℝ))
        (f := fun x : ℝ ↦ 1 / Real.sqrt (1 - x ^ 2))
      simp only [neg_neg, neg_zero, neg_sq] at hc; exact hc
    have htot : (∫ x in (-1 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 2)) = Real.pi := by
      have hdiv : (fun x : ℝ ↦ 1 / Real.sqrt (1 - x ^ 2)) =
          fun x : ℝ ↦ (1 : ℝ) * Real.sqrt ((1 - x ^ 2)⁻¹) :=
        _root_.funext fun _ ↦ by rw [Real.sqrt_inv, one_mul, one_div]
      rw [hdiv, ← Polynomial.Chebyshev.integral_measureT,
        Polynomial.Chebyshev.integral_measureT_eq_integral_cos]; simp
    have hhalf : (∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 2)) = Real.pi / 2 := by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (mono_subinterval_Icc hinv_full le_rfl zero_le_one (by norm_num))
        (mono_subinterval_Icc hinv_full (by norm_num) le_rfl zero_le_one)]
    rw [hL0, zero_add, hR_eq, hhalf]; ring
  have hlim : 2 * Real.exp ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1,
      Real.log (generalBernsteinWeight w₀ b s x) / Real.sqrt (1 - x ^ 2)) =
      2 * Real.sqrt 2 := by
    simp_rw [generalBernsteinWeight_def]
    rw [integral_log_generalBernsteinWeight_div_sqrt b s hb (c := 1) (M := 2) one_pos
      (fun x _ ↦ by dsimp [w₀]; split_ifs <;> constructor <;> norm_num) hw_riem, hint_w₀]
    have hsum0 : (∑ k : Fin 2, s k) = 0 := by dsimp [s]; rw [Fin.sum_univ_two]; norm_num
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp : (1 / Real.pi) * (Real.pi / 2 * Real.log 2) - (∑ k : Fin 2, s k) * Real.log 2 =
        Real.log 2 * (1 / 2 : ℝ) := by rw [hsum0]; field_simp; ring
    rw [hexp, ← Real.rpow_def_of_pos two_pos, Real.sqrt_eq_rpow]
  rwa [hlim] at ht

end Polynomial

end
