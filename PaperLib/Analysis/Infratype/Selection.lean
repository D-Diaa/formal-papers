module

public import PaperLib.Analysis.Infratype.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kadets' Convex-Hull Sign-Cancellation Selection Theorem and $\ell^1$ Sharpness

This module establishes Vladimir Kadets' quantitative convex-hull selection theorem for real
seminormed spaces of Pisier infratype `p > 1`, together with its two-point converse and concrete
sharpness on the sequence space `lp (fun _ : ℕ ↦ ℝ) 1`:

1. **Kadets' selection constant (`PaperLib.Infratype.kadetsSelectionConst`)**: the explicit
   constant `2 * C / (2 ^ (1 - 1 / p) - 1)` governing iterated dyadic halving under infratype
   `p > 1` with constant `C > 0`, along with strict positivity and nonnegativity.
2. **Kadets' convex-hull selection theorem
   (`PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le`,
   `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le_kadetsSelectionConst`,
   `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le_fintype`)**: given bounded sets
   `A i ⊆ E` and convex-hull points `b i ∈ convexHull ℝ (A i)` in a real seminormed space `E`
   satisfying `HasInfratypeWith E p C` (`1 < p`), there exist representatives `a i ∈ A i` with
   `‖∑ i, (a i - b i)‖ ≤ (2 * C / (2 ^ (1 - 1 / p) - 1)) * (∑ i, Metric.diam (A i) ^ p) ^ (1 / p)`,
   proved without completeness or reflexivity via finite convex-combination reduction, iterated
   dyadic halving of `2 ^ M`-averages, dyadic weight rounding, and infinite-fiber pigeonhole
   stabilization.
3. **Two-point converse and $\ell^1(\mathbb{N}, \mathbb{R})$ sharpness
   (`PaperLib.Infratype.hasInfratypeWith_of_twoPoint_selection`,
   `PaperLib.Infratype.lpOneAntipodalSet`,
   `PaperLib.Infratype.zero_mem_convexHull_lpOneAntipodalSet`,
   `PaperLib.Infratype.diam_lpOneAntipodalSet_le_two`,
   `PaperLib.Infratype.norm_sum_mem_lpOneAntipodalSet_eq`,
   `PaperLib.Infratype.not_exists_sublinear_selection_lp_one`)**: recovering
   `HasInfratypeWith E p (2 * K)` from power-law selection on two-point bounded sets, and refuting
   any `p > 1` power-law selection bound on the coordinate antipodal pairs `{-e_i, e_i}` in
   `lp (fun _ : ℕ ↦ ℝ) 1`.

## Main definitions

- `PaperLib.Infratype.kadetsSelectionConst`, `PaperLib.Infratype.lpOneAntipodalSet`.

## Main results

- `PaperLib.Infratype.kadetsSelectionConst_def`,
  `PaperLib.Infratype.kadetsSelectionConst_zero_right`,
  `PaperLib.Infratype.kadetsSelectionConst_pos`,
  `PaperLib.Infratype.kadetsSelectionConst_nonneg`.
- `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le`,
  `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le_kadetsSelectionConst`,
  `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le_fintype`,
  `PaperLib.Infratype.HasInfratype.exists_mem_sum_sub_le`,
  `PaperLib.Infratype.exists_mem_sum_sub_le_of_innerProductSpace`.
- `PaperLib.Infratype.hasInfratypeWith_of_twoPoint_selection`.
- `PaperLib.Infratype.lpOneAntipodalSet_def`, `PaperLib.Infratype.mem_lpOneAntipodalSet_iff`,
  `PaperLib.Infratype.isBounded_lpOneAntipodalSet`,
  `PaperLib.Infratype.zero_mem_convexHull_lpOneAntipodalSet`,
  `PaperLib.Infratype.diam_lpOneAntipodalSet_eq_two`,
  `PaperLib.Infratype.diam_lpOneAntipodalSet_le_two`,
  `PaperLib.Infratype.norm_sum_mem_lpOneAntipodalSet_eq`,
  `PaperLib.Infratype.not_exists_sublinear_selection_lp_one`.

## References

- Gilles Pisier, *Martingales with values in uniformly convex spaces*, Israel J. Math. **20**
  (1975), 326--350, DOI `10.1007/BF02760337`.
- Bernard Maurey and Gilles Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. **58** (1976), 45--90,
  DOI `10.4064/sm-58-1-45-90`.
- V. M. Kadets and M. I. Kadets, *Conditions for the convexity of the limit set of Riemann sums of
  a vector-valued function*, Math. Notes Acad. Sci. USSR **35** (1984), 85--88,
  DOI `10.1007/BF01139857`.
- S. A. Chobanyan, *Structure of the set of sums of a conditionally convergent series in a normed
  space*, Math. USSR-Sb. **56** (1987), 49--62, DOI `10.1070/SM1987v056n01ABEH003023`.
- Mikhail I. Kadets and Vladimir M. Kadets, *Series in Banach Spaces*, Birkhäuser, Basel, 1996,
  DOI `10.1007/978-3-0348-9196-7`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Infratype

/-! ### Kadets' selection constant -/

section KadetsConst

/-- Kadets' quantitative convex-hull selection constant `2 * C / (2 ^ (1 - 1 / p) - 1)` associated
to an infratype exponent `p` and constant `C`. -/
def kadetsSelectionConst (p C : ℝ) : ℝ :=
  2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)

/-- Definitional expansion of `PaperLib.Infratype.kadetsSelectionConst`. -/
theorem kadetsSelectionConst_def (p C : ℝ) :
    kadetsSelectionConst p C = 2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1) := by
  rfl

/-- At `C = 0`, `PaperLib.Infratype.kadetsSelectionConst` vanishes. -/
@[simp, grind =]
theorem kadetsSelectionConst_zero_right (p : ℝ) : kadetsSelectionConst p 0 = 0 := by
  simp [kadetsSelectionConst]

private lemma one_lt_two_rpow_one_sub_one_div {p : ℝ} (hp : 1 < p) :
    1 < (2 : ℝ) ^ (1 - 1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hdiv : 1 / p < 1 := (div_lt_one hp₀).2 hp
  exact Real.one_lt_rpow one_lt_two (sub_pos.2 hdiv)

/-- When `1 < p` and `0 < C`, Kadets' selection constant `kadetsSelectionConst p C` is strictly
positive. -/
theorem kadetsSelectionConst_pos {p C : ℝ} (hp : 1 < p) (hC : 0 < C) :
    0 < kadetsSelectionConst p C :=
  div_pos (mul_pos zero_lt_two hC) (sub_pos.2 (one_lt_two_rpow_one_sub_one_div hp))

/-- When `1 < p` and `0 ≤ C`, Kadets' selection constant `kadetsSelectionConst p C` is
nonnegative. -/
theorem kadetsSelectionConst_nonneg {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) :
    0 ≤ kadetsSelectionConst p C :=
  div_nonneg (mul_nonneg zero_le_two hC) (sub_pos.2 (one_lt_two_rpow_one_sub_one_div hp)).le

end KadetsConst

/-! ### Kadets' convex-hull sign-cancellation selection theorem -/

section KadetsSelection

private lemma exists_fin_convex_combination {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {b : E} (hb : b ∈ convexHull ℝ s) :
    ∃ (m : ℕ) (_ : 0 < m) (w : Fin m → ℝ) (x : Fin m → E),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, x j ∈ s) ∧ ∑ j, w j • x j = b := by
  obtain ⟨ι, hι, w₀, x₀, hw₀, hw₁, hx₀, hbx⟩ :=
    (mem_convexHull_iff_exists_fintype (R := ℝ)).1 hb
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero : (∑ j : ι, w₀ j) = 0 := by simp
    linarith
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, Fintype.card_pos, fun j ↦ w₀ (e.symm j), fun j ↦ x₀ (e.symm j),
    fun j ↦ hw₀ (e.symm j), ?_, fun j ↦ hx₀ (e.symm j), ?_⟩
  · rw [e.symm.sum_comp w₀, hw₁]
  · rw [e.symm.sum_comp (fun i ↦ w₀ i • x₀ i), hbx]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.range (2 * K), g k = ∑ s ∈ Finset.range K, (g (2 * s) + g (2 * s + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hlen : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private def dyadicAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (m : ℕ) (u : ℕ → E) : E :=
  ((2 : ℝ) ^ m)⁻¹ • ∑ r ∈ Finset.range (2 ^ m), u r

private lemma dyadicAvg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) :
    dyadicAvg 0 u = u 0 := by
  simp [dyadicAvg]

private lemma dyadic_halving_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p C : ℝ} (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (F : Fin n → Set E) (d : Fin n → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hF_diam : ∀ i, ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ d i)
    (m : ℕ) (u : Fin n → ℕ → E) (hu : ∀ i, ∀ r < 2 ^ (m + 1), u i r ∈ F i) :
    ∃ v : Fin n → ℕ → E, (∀ i, ∀ s < 2 ^ m, v i s ∈ F i) ∧
      ‖∑ i : Fin n, (dyadicAvg m (v i) - dyadicAvg (m + 1) (u i))‖ ≤
        (C / 2) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  set c : ℝ := ((2 : ℝ) ^ (m + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  let z : Fin n × Fin (2 ^ m) → E := fun q ↦ c • (u q.1 (2 * q.2.1) - u q.1 (2 * q.2.1 + 1))
  have hz_norm (q : Fin n × Fin (2 ^ m)) : ‖z q‖ ≤ c * d q.1 := by
    have hr₀ : 2 * q.2.1 < 2 ^ (m + 1) := by have := q.2.2; omega
    have hr₁ : 2 * q.2.1 + 1 < 2 ^ (m + 1) := by have := q.2.2; omega
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact mul_le_mul_of_nonneg_left
      (hF_diam q.1 _ (hu q.1 _ hr₀) _ (hu q.1 _ hr₁)) hc_pos.le
  obtain ⟨α, hα⟩ := h.exists_units_norm_sum_le hp₀ z
  let v : Fin n → ℕ → E := fun i s ↦
    if hs : s < 2 ^ m then
      if α (i, ⟨s, hs⟩) = 1 then u i (2 * s) else u i (2 * s + 1)
    else u i 0
  refine ⟨v, ?_, ?_⟩
  · intro i s hs
    have hr₀ : 2 * s < 2 ^ (m + 1) := by omega
    have hr₁ : 2 * s + 1 < 2 ^ (m + 1) := by omega
    simp only [v, dite_eq_left hs]
    split_ifs
    · exact hu i (2 * s) hr₀
    · exact hu i (2 * s + 1) hr₁
  · have hc_two : ((2 : ℝ) ^ m)⁻¹ = c + c := by
      dsimp [c]
      rw [pow_succ]
      ring
    have hterm (i : Fin n) (s : Fin (2 ^ m)) :
        ((2 : ℝ) ^ m)⁻¹ • v i s.1 - c • (u i (2 * s.1) + u i (2 * s.1 + 1)) =
          α (i, s) • z (i, s) := by
      simp only [v, dite_eq_left s.2, z, hc_two]
      rcases Int.units_eq_one_or (α (i, s)) with hsign | hsign
      · rw [hsign, ite_eq_left rfl, one_smul, add_smul, smul_add, smul_sub]
        abel
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        have hneg_z : (-1 : ℤˣ) • (c • (u i (2 * s.1) - u i (2 * s.1 + 1))) =
            -(c • (u i (2 * s.1) - u i (2 * s.1 + 1))) := by simp
        rw [hsign, ite_eq_right hne, hneg_z, add_smul, smul_add, smul_sub]
        abel
    have hdiff_eq : ∑ i : Fin n, (dyadicAvg m (v i) - dyadicAvg (m + 1) (u i)) =
        ∑ q : Fin n × Fin (2 ^ m), α q • z q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_sum : dyadicAvg m (v i) = ∑ s : Fin (2 ^ m), ((2 : ℝ) ^ m)⁻¹ • v i s.1 := by
        rw [dyadicAvg, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
      have hu_sum : dyadicAvg (m + 1) (u i) =
          ∑ s : Fin (2 ^ m), c • (u i (2 * s.1) + u i (2 * s.1 + 1)) := by
        have hlen : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [dyadicAvg, hlen, sum_range_two_mul, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
      rw [hv_sum, hu_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hterm i s
    have hsum_z : (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p) ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
      have hsum_d_nn : 0 ≤ ∑ i : Fin n, d i ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd_nn i) _
      have hle : ∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p ≤
          ((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p := by
        calc ∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p
            ≤ ∑ q : Fin n × Fin (2 ^ m), (c * d q.1) ^ p :=
              Finset.sum_le_sum fun q _ ↦
                Real.rpow_le_rpow (norm_nonneg _) (hz_norm q) hp₀.le
          _ = ((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p := by
              rw [Fintype.sum_prod_type]
              simp_rw [Real.mul_rpow hc_pos.le (hd_nn _), Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
                ← Finset.mul_sum]
      have hfactor : ((2 : ℝ) ^ m * c ^ p) ^ (1 / p) =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m := by
        have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
        have hcp_nn : 0 ≤ c ^ p := Real.rpow_nonneg hc_pos.le _
        rw [Real.mul_rpow h2m_nn hcp_nn, ← Real.rpow_mul hc_pos.le,
          mul_one_div_cancel hp₀.ne', Real.rpow_one]
        have hc_split : c = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          dsimp [c]
          rw [pow_succ]
          ring
        rw [hc_split]
        have hpow : ((2 : ℝ) ^ m) ^ (1 / p) * ((2 : ℝ) ^ m)⁻¹ =
            ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - 1 / p))) m, ← Real.rpow_mul zero_le_two]
          congr 1
          ring
        calc ((2 : ℝ) ^ m) ^ (1 / p) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹)
            = (1 / 2 : ℝ) * (((2 : ℝ) ^ m) ^ (1 / p) * ((2 : ℝ) ^ m)⁻¹) := by ring
          _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m := by rw [hpow]
      calc (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p)
          ≤ (((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hle (one_div_nonneg.2 hp₀.le)
        _ = ((2 : ℝ) ^ m * c ^ p) ^ (1 / p) * (∑ i : Fin n, d i ^ p) ^ (1 / p) :=
            Real.mul_rpow (by positivity) hsum_d_nn
        _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
            rw [hfactor]
    rw [hdiff_eq]
    calc ‖∑ q : Fin n × Fin (2 ^ m), α q • z q‖
        ≤ C * (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p) := hα
      _ ≤ C * (((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) *
            (∑ i : Fin n, d i ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hsum_z h.pos.le
      _ = (C / 2) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by ring

private lemma exists_mem_norm_sum_sub_dyadicAvg_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p C : ℝ} (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (F : Fin n → Set E) (d : Fin n → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hF_diam : ∀ i, ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ d i)
    (M : ℕ) (u : Fin n → ℕ → E) (hu : ∀ i, ∀ r < 2 ^ M, u i r ∈ F i) :
    ∃ a : Fin n → E, (∀ i, a i ∈ F i) ∧
      ‖∑ i : Fin n, (a i - dyadicAvg M (u i))‖ ≤
        (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 - 1 / p))
  set D : ℝ := (∑ i : Fin n, d i ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd_nn i) _) _
  have htelescope : ∀ (k : ℕ) (uk : Fin n → ℕ → E), (∀ i, ∀ r < 2 ^ k, uk i r ∈ F i) →
      ∃ a : Fin n → E, (∀ i, a i ∈ F i) ∧
        ‖∑ i : Fin n, (a i - dyadicAvg k (uk i))‖ ≤
          (C / 2) * (∑ m ∈ Finset.range k, q ^ m) * D := by
    intro k
    induction k with
    | zero =>
      intro uk huk
      refine ⟨fun i ↦ uk i 0, fun i ↦ huk i 0 (by simp), ?_⟩
      simp [dyadicAvg_zero]
    | succ k ih =>
      intro uk huk
      obtain ⟨v, hv_mem, hv_bound⟩ := dyadic_halving_step hp h F d hd_nn hF_diam k uk huk
      obtain ⟨a, ha_mem, ha_bound⟩ := ih v hv_mem
      refine ⟨a, ha_mem, ?_⟩
      have hsplit : ∑ i : Fin n, (a i - dyadicAvg (k + 1) (uk i)) =
          (∑ i : Fin n, (a i - dyadicAvg k (v i))) +
            ∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (sub_add_sub_cancel _ _ _).symm
      rw [hsplit, Finset.sum_range_succ]
      calc ‖(∑ i : Fin n, (a i - dyadicAvg k (v i))) +
              ∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i))‖
          ≤ ‖∑ i : Fin n, (a i - dyadicAvg k (v i))‖ +
              ‖∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i))‖ := norm_add_le _ _
        _ ≤ (C / 2) * (∑ m ∈ Finset.range k, q ^ m) * D + (C / 2) * q ^ k * D :=
            add_le_add ha_bound hv_bound
        _ = (C / 2) * ((∑ m ∈ Finset.range k, q ^ m) + q ^ k) * D := by ring
  obtain ⟨a, ha_mem, ha_bound⟩ := htelescope M u hu
  refine ⟨a, ha_mem, ha_bound.trans ?_⟩
  set s : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  have hs_gt_one : 1 < s := one_lt_two_rpow_one_sub_one_div hp
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hs_le_two : s ≤ 2 := by
    have hexp : 1 - 1 / p ≤ 1 := by linarith [one_div_nonneg.2 hp₀.le]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq (Real.rpow_one 2)
  have hsq : s * q = 1 := by
    dsimp [s, q]
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt_one : q < 1 := by
    nlinarith
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ 1 / (1 - q) := by
    have hmul : (1 - q) * ∑ m ∈ Finset.range M, q ^ m ≤ 1 := by
      have hid : (1 - q) * ∑ m ∈ Finset.range M, q ^ m = 1 - q ^ M := by
        simpa [ mul_comm ] using geom_sum_mul_neg q M
      linarith [pow_nonneg hq_nn M]
    exact (le_div_iff₀' (sub_pos.2 hq_lt_one)).2 hmul
  have hconst : (C / 2) * (1 / (1 - q)) ≤ 2 * C / (s - 1) := by
    have h1mq_pos : 0 < 1 - q := sub_pos.2 hq_lt_one
    have hs1_pos : 0 < s - 1 := sub_pos.2 hs_gt_one
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hs1_pos]
    have hs_eq : s - 1 = s * (1 - q) := by nlinarith [hsq]
    have hs4 : s ≤ 4 := by linarith [hs_le_two]
    rw [hs_eq]
    calc C * (s * (1 - q))
        ≤ C * (4 * (1 - q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs4 h1mq_pos.le) h.pos.le
      _ = 2 * C * (2 * (1 - q)) := by ring
  calc (C / 2) * (∑ m ∈ Finset.range M, q ^ m) * D
      ≤ (C / 2) * (1 / (1 - q)) * D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom (by linarith [h.pos])) hD_nn
    _ ≤ (2 * C / (s - 1)) * D := mul_le_mul_of_nonneg_right hconst hD_nn

private lemma exists_nat_tuple_sum_eq_nsmul {E : Type*} [AddCommMonoid E]
    {m : ℕ} (x : Fin m → E) (c : Fin m → ℕ) :
    ∃ u : ℕ → E, (∀ r < ∑ j, c j, u r ∈ Set.range x) ∧
      ∑ r ∈ Finset.range (∑ j, c j), u r = ∑ j, c j • x j := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ hr ↦ by simp at hr, by simp⟩
  | succ m ih =>
    obtain ⟨u₀, hu₀_mem, hu₀_sum⟩ :=
      ih (fun j : Fin m ↦ x j.castSucc) (fun j : Fin m ↦ c j.castSucc)
    set S : ℕ := ∑ j : Fin m, c j.castSucc
    let u : ℕ → E := fun r ↦ if r < S then u₀ r else x (Fin.last m)
    refine ⟨u, ?_, ?_⟩
    · intro r _hr
      dsimp [u]
      split_ifs with hlt
      · obtain ⟨j, hj⟩ := hu₀_mem r hlt
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last m, rfl⟩
    · rw [Fin.sum_univ_castSucc, Finset.sum_range_add,
        Fin.sum_univ_castSucc (f := fun j ↦ c j • x j)]
      have hleft : ∑ r ∈ Finset.range S, u r = ∑ j : Fin m, c j.castSucc • x j.castSucc := by
        rw [← hu₀_sum]
        exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left (Finset.mem_range.1 hr)
      have hright : ∑ k ∈ Finset.range (c (Fin.last m)), u (S + k) =
          c (Fin.last m) • x (Fin.last m) := by
        have hconst : ∀ k ∈ Finset.range (c (Fin.last m)), u (S + k) = x (Fin.last m) :=
          fun k _ ↦ ite_eq_right (by omega)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
      rw [hleft, hright]

private lemma exists_dyadic_convex_approx {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (x : Fin m → E) (M : ℕ) :
    ∃ u : ℕ → E, (∀ r < 2 ^ M, u r ∈ Set.range x) ∧
      ‖dyadicAvg M u - ∑ j, w j • x j‖ ≤
        ((m : ℝ) * ∑ j, ‖x j‖) * ((2 : ℝ) ^ M)⁻¹ := by
  classical
  let j₀ : Fin m := ⟨0, hm⟩
  let k : Fin m → ℕ := fun j ↦ ⌊(2 : ℝ) ^ M * w j⌋₊
  have hk_le (j : Fin m) : (k j : ℝ) ≤ (2 : ℝ) ^ M * w j :=
    Nat.floor_le (mul_nonneg (by positivity) (hw₀ j))
  have hk_gt (j : Fin m) : (2 : ℝ) ^ M * w j - (k j : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ M * w j)]
  set K : ℕ := ∑ j, k j
  have hK_le_real : (K : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
    calc (K : ℝ) = ∑ j, (k j : ℝ) := by simp [K]
      _ ≤ ∑ j, (2 : ℝ) ^ M * w j := Finset.sum_le_sum fun j _ ↦ hk_le j
      _ = (2 : ℝ) ^ M * ∑ j, w j := (Finset.mul_sum _ _ _).symm
      _ = ((2 ^ M : ℕ) : ℝ) := by simp [hw₁]
  have hK_le : K ≤ 2 ^ M := Nat.cast_le.1 hK_le_real
  let c : Fin m → ℕ := fun j ↦ if j = j₀ then k j + (2 ^ M - K) else k j
  have hc_sum : ∑ j, c j = 2 ^ M := by
    have hc_add (j : Fin m) : c j = k j + (if j = j₀ then 2 ^ M - K else 0) := by
      dsimp [c]
      split_ifs <;> omega
    calc ∑ j, c j
        = ∑ j, (k j + (if j = j₀ then 2 ^ M - K else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hc_add j
      _ = K + (2 ^ M - K) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (by simp)]
      _ = 2 ^ M := Nat.add_sub_of_le hK_le
  have hc_err (j : Fin m) : |(c j : ℝ) - (2 : ℝ) ^ M * w j| ≤ (m : ℝ) := by
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    by_cases hj : j = j₀
    · subst hj
      simp only [c, ite_eq_left rfl, Nat.cast_add, Nat.cast_sub hK_le, Nat.cast_pow,
        Nat.cast_ofNat]
      let δ : Fin m → ℝ := fun l ↦ (2 : ℝ) ^ M * w l - (k l : ℝ)
      have hδ_nn (l : Fin m) : 0 ≤ δ l := sub_nonneg.2 (hk_le l)
      have hδ_sum : ∑ l, δ l = (2 : ℝ) ^ M - (K : ℝ) := by
        simp [δ, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁, K]
      have hval : (k j₀ : ℝ) + ((2 : ℝ) ^ M - (K : ℝ)) - (2 : ℝ) ^ M * w j₀ =
          (∑ l, δ l) - δ j₀ := by
        rw [hδ_sum]
        dsimp [δ]
        ring
      have hlow : 0 ≤ (∑ l, δ l) - δ j₀ :=
        sub_nonneg.2 (Finset.single_le_sum (fun l _ ↦ hδ_nn l) (Finset.mem_univ j₀))
      have hup : (∑ l, δ l) - δ j₀ ≤ (m : ℝ) := by
        have hsum_le : ∑ l, δ l ≤ (m : ℝ) := by
          calc ∑ l : Fin m, δ l
              ≤ ∑ _l : Fin m, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ hk_gt l
            _ = (m : ℝ) := by simp
        linarith [hδ_nn j₀]
      rw [hval, abs_of_nonneg hlow]
      exact hup
    · simp only [c, ite_eq_right hj]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hk_le j))]
      exact (hk_gt j).trans hm_one
  obtain ⟨u, hu_mem, hu_sum⟩ := exists_nat_tuple_sum_eq_nsmul x c
  rw [hc_sum] at hu_mem hu_sum
  refine ⟨u, hu_mem, ?_⟩
  have havg_eq : dyadicAvg M u - ∑ j, w j • x j =
      ∑ j, (((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j) := by
    rw [dyadicAvg, hu_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ (c j) (x j), smul_smul, mul_comm, sub_smul]
  rw [havg_eq]
  calc ‖∑ j, (((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j)‖
      ≤ ∑ j, ‖((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j‖ := norm_sum_le _ _
    _ = ∑ j, |(c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j| * ‖x j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, ((m : ℝ) * ((2 : ℝ) ^ M)⁻¹) * ‖x j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hinv_pos : 0 < ((2 : ℝ) ^ M)⁻¹ := by positivity
        have hid : (c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j =
            ((c j : ℝ) - (2 : ℝ) ^ M * w j) * ((2 : ℝ) ^ M)⁻¹ := by
          field_simp
        rw [hid, abs_mul, abs_of_pos hinv_pos]
        exact mul_le_mul_of_nonneg_right (hc_err j) hinv_pos.le
    _ = ((m : ℝ) * ∑ j, ‖x j‖) * ((2 : ℝ) ^ M)⁻¹ := by
        rw [← Finset.mul_sum]
        ring

private lemma exists_gt_of_infinite_nat_set {s : Set ℕ} [Infinite s] (N : ℕ) :
    ∃ k ∈ s, N < k := by
  by_contra hle
  push Not at hle
  let f : s → Fin (N + 1) := fun x ↦ ⟨x.1, Nat.lt_succ_of_le (hle x.1 x.2)⟩
  have hf : Function.Injective f := fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)
  exact not_injective_infinite_finite f hf

/-- **Kadets' convex-hull sign-cancellation selection theorem.** If `E` is a real seminormed space
satisfying `HasInfratypeWith E p C` with `1 < p`, `A : Fin n → Set E` is a finite family of bounded
subsets, and `b i ∈ convexHull ℝ (A i)` for every `i`, then there exist points `a i ∈ A i` such
that
`‖∑ i, (a i - b i)‖ ≤ (2 * C / (2 ^ (1 - 1 / p) - 1)) * (∑ i, Metric.diam (A i) ^ p) ^ (1 / p)`. -/
theorem HasInfratypeWith.exists_mem_sum_sub_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (A : Fin n → Set E) (hA : ∀ i, Bornology.IsBounded (A i))
    (b : Fin n → E) (hb : ∀ i, b i ∈ convexHull ℝ (A i)) :
    ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
      ‖∑ i : Fin n, (a i - b i)‖ ≤
        (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) *
          (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, Finset.sum_empty,
      Real.zero_rpow (one_div_ne_zero hp₀.ne'), mul_zero]
  · have hconv := fun i ↦ exists_fin_convex_combination (hb i)
    choose m hm w x hw₀ hw₁ hx hbx using hconv
    set R : ℝ :=
      (2 * C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p)
    let F : Fin n → Set E := fun i ↦ Set.range (x i)
    have hF_diam (i : Fin n) : ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ Metric.diam (A i) := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (hA i) (hx i j₁) (hx i j₂)
    set S_tot : ℝ := ∑ i : Fin n, (m i : ℝ) * ∑ j : Fin (m i), ‖x i j‖
    have happrox (η : ℝ) (hη : 0 < η) :
        ∃ idx : ∀ i : Fin n, Fin (m i),
          ‖∑ i : Fin n, (x i (idx i) - b i)‖ ≤ R + η := by
      obtain ⟨M, hM⟩ := exists_nat_gt (S_tot / η)
      have hM_pow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have hS_lt : S_tot * ((2 : ℝ) ^ M)⁻¹ ≤ η := by
        have hlt : S_tot / η < (2 : ℝ) ^ M := hM.trans hM_pow
        have hmul : S_tot < (2 : ℝ) ^ M * η := (div_lt_iff₀ hη).1 hlt
        have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
        calc S_tot * ((2 : ℝ) ^ M)⁻¹
            ≤ ((2 : ℝ) ^ M * η) * ((2 : ℝ) ^ M)⁻¹ :=
              mul_le_mul_of_nonneg_right hmul.le hinv_pos.le
          _ = η := by field_simp
      have hdyad := fun i ↦ exists_dyadic_convex_approx (hm i) (hw₀ i) (hw₁ i) (x i) M
      choose u hu_mem hu_err using hdyad
      obtain ⟨a₀, ha₀_mem, ha₀_bound⟩ := exists_mem_norm_sum_sub_dyadicAvg_le hp h F
        (fun i ↦ Metric.diam (A i)) (fun _ ↦ Metric.diam_nonneg) hF_diam M u hu_mem
      choose idx hidx using ha₀_mem
      refine ⟨idx, ?_⟩
      have hsplit : ∑ i : Fin n, (x i (idx i) - b i) =
          (∑ i : Fin n, (a₀ i - dyadicAvg M (u i))) +
            ∑ i : Fin n, (dyadicAvg M (u i) - b i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hidx i, sub_add_sub_cancel]
      have herr_sum : ‖∑ i : Fin n, (dyadicAvg M (u i) - b i)‖ ≤ η := by
        calc ‖∑ i : Fin n, (dyadicAvg M (u i) - b i)‖
            ≤ ∑ i : Fin n, ‖dyadicAvg M (u i) - b i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, ((m i : ℝ) * ∑ j : Fin (m i), ‖x i j‖) * ((2 : ℝ) ^ M)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ by simpa [hbx i] using hu_err i
          _ = S_tot * ((2 : ℝ) ^ M)⁻¹ := (Finset.sum_mul _ _ _).symm
          _ ≤ η := hS_lt
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add ha₀_bound herr_sum)
    have hseq (k : ℕ) : ∃ idx : ∀ i : Fin n, Fin (m i),
        ‖∑ i : Fin n, (x i (idx i) - b i)‖ ≤ R + 1 / ((k : ℝ) + 1) :=
      happrox (1 / ((k : ℝ) + 1)) (by positivity)
    choose sel hsel using hseq
    obtain ⟨idx_star, hinf⟩ := Finite.exists_infinite_fiber sel
    refine ⟨fun i ↦ x i (idx_star i), fun i ↦ hx i (idx_star i), ?_⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨k, hk_mem, hk_gt⟩ := @exists_gt_of_infinite_nat_set (sel ⁻¹' {idx_star}) hinf N
    have hsel_k : sel k = idx_star := by simpa using hk_mem
    have hN_lt : 1 / δ < (k : ℝ) + 1 := by
      have hk_real : (N : ℝ) < (k : ℝ) := Nat.cast_lt.2 hk_gt
      linarith
    have hinv_lt : 1 / ((k : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity)).2 (by nlinarith [(div_lt_iff₀ hδ).1 hN_lt])
    have hk_bound := hsel k
    rw [hsel_k] at hk_bound
    linarith

/-- Companion form of `PaperLib.Infratype.HasInfratypeWith.exists_mem_sum_sub_le` expressed with
`PaperLib.Infratype.kadetsSelectionConst p C`. -/
theorem HasInfratypeWith.exists_mem_sum_sub_le_kadetsSelectionConst
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (A : Fin n → Set E) (hA : ∀ i, Bornology.IsBounded (A i))
    (b : Fin n → E) (hb : ∀ i, b i ∈ convexHull ℝ (A i)) :
    ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
      ‖∑ i : Fin n, (a i - b i)‖ ≤
        kadetsSelectionConst p C * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) := by
  rw [kadetsSelectionConst_def]
  exact h.exists_mem_sum_sub_le hp A hA b hb

/-- Finite-index generalization of Kadets' convex-hull selection theorem over any `Fintype ι`. -/
theorem HasInfratypeWith.exists_mem_sum_sub_le_fintype
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 1 < p) (h : HasInfratypeWith E p C) {ι : Type*} [Fintype ι]
    (A : ι → Set E) (hA : ∀ i, Bornology.IsBounded (A i))
    (b : ι → E) (hb : ∀ i, b i ∈ convexHull ℝ (A i)) :
    ∃ a : ι → E, (∀ i, a i ∈ A i) ∧
      ‖∑ i : ι, (a i - b i)‖ ≤
        kadetsSelectionConst p C * (∑ i : ι, Metric.diam (A i) ^ p) ^ (1 / p) := by
  let e := Fintype.equivFin ι
  obtain ⟨a₀, ha₀_mem, ha₀_bound⟩ := h.exists_mem_sum_sub_le_kadetsSelectionConst hp
    (fun j ↦ A (e.symm j)) (fun j ↦ hA (e.symm j))
    (fun j ↦ b (e.symm j)) (fun j ↦ hb (e.symm j))
  refine ⟨fun i ↦ a₀ (e i), fun i ↦ by simpa using ha₀_mem (e i), ?_⟩
  have hsum_vec : ∑ i : ι, (a₀ (e i) - b i) =
      ∑ j : Fin (Fintype.card ι), (a₀ j - b (e.symm j)) :=
    Fintype.sum_equiv e _ _ fun i ↦ by simp
  have hsum_diam : ∑ i : ι, Metric.diam (A i) ^ p =
      ∑ j : Fin (Fintype.card ι), Metric.diam (A (e.symm j)) ^ p :=
    Fintype.sum_equiv e _ _ fun i ↦ by simp
  rw [hsum_vec, hsum_diam]
  exact ha₀_bound

/-- Existential-constant form of Kadets' convex-hull selection theorem under `HasInfratype E p`
(`1 < p`). -/
theorem HasInfratype.exists_mem_sum_sub_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    (hp : 1 < p) (h : HasInfratype E p) :
    ∃ K > 0, ∀ {n : ℕ} (A : Fin n → Set E), (∀ i, Bornology.IsBounded (A i)) →
      ∀ (b : Fin n → E), (∀ i, b i ∈ convexHull ℝ (A i)) →
        ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
          ‖∑ i : Fin n, (a i - b i)‖ ≤ K * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) := by
  obtain ⟨C, hC⟩ := hasInfratype_iff.1 h
  exact ⟨kadetsSelectionConst p C, kadetsSelectionConst_pos hp hC.pos,
    fun A hA b hb ↦ hC.exists_mem_sum_sub_le_kadetsSelectionConst hp A hA b hb⟩

/-- Every real inner product space (including infinite-dimensional Hilbert spaces such as
`lp (fun _ : ℕ ↦ ℝ) 2`) satisfies Kadets' convex-hull selection bound with exponent `2` and
constant `kadetsSelectionConst 2 1`. -/
theorem exists_mem_sum_sub_le_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (A : Fin n → Set E) (hA : ∀ i, Bornology.IsBounded (A i))
    (b : Fin n → E) (hb : ∀ i, b i ∈ convexHull ℝ (A i)) :
    ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
      ‖∑ i : Fin n, (a i - b i)‖ ≤
        kadetsSelectionConst 2 1 * (∑ i : Fin n, Metric.diam (A i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
  (hasInfratypeWith_two_of_innerProductSpace ℝ E).exists_mem_sum_sub_le_kadetsSelectionConst
    one_lt_two A hA b hb

end KadetsSelection

/-! ### Converse on two-point sets and $\ell^1(\mathbb{N}, \mathbb{R})$ sharpness -/

section ConverseAndSharpness

private lemma zero_mem_convexHull_neg_pair {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    (0 : E) ∈ convexHull ℝ ({-v, v} : Set E) := by
  have hneg : -v ∈ convexHull ℝ ({-v, v} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hpos : v ∈ convexHull ℝ ({-v, v} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmid := (convex_convexHull ℝ ({-v, v} : Set E)) hneg hpos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • (-v) + (1 / 2 : ℝ) • v = 0 := by
    rw [smul_neg, neg_add_cancel]
  rwa [hzero] at hmid

private lemma diam_neg_pair_le_two_mul_norm {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    Metric.diam ({-v, v} : Set E) ≤ 2 * ‖v‖ := by
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two (norm_nonneg v)) ?_
  intro y₁ hy₁ y₂ hy₂
  have hn₁ : ‖y₁‖ = ‖v‖ := by rcases hy₁ with rfl | rfl <;> simp
  have hn₂ : ‖y₂‖ = ‖v‖ := by rcases hy₂ with rfl | rfl <;> simp
  calc dist y₁ y₂ = ‖y₁ - y₂‖ := dist_eq_norm y₁ y₂
    _ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le y₁ y₂
    _ = 2 * ‖v‖ := by rw [hn₁, hn₂]; ring

/-- **Two-point converse to Kadets' selection theorem.** If `0 < p`, `0 < K`, and every nonempty
finite family of two-point bounded sets `A : Fin n → Set E` (`0 < n`) and convex-hull points
`b i ∈ convexHull ℝ (A i)` admits selections `a i ∈ A i` satisfying
`‖∑ i, (a i - b i)‖ ≤ K * (∑ i, Metric.diam (A i) ^ p) ^ (1 / p)`, then `E` has Pisier infratype
`p` with constant `2 * K`. -/
theorem hasInfratypeWith_of_twoPoint_selection
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p K : ℝ}
    (hp : 0 < p) (hK : 0 < K)
    (hsel : ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Set E),
      (∀ i, ∃ u v : E, A i = {u, v}) → (∀ i, Bornology.IsBounded (A i)) →
      ∀ (b : Fin n → E), (∀ i, b i ∈ convexHull ℝ (A i)) →
        ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
          ‖∑ i : Fin n, (a i - b i)‖ ≤
            K * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p)) :
    HasInfratypeWith E p (2 * K) := by
  rw [hasInfratypeWith_iff]
  refine ⟨mul_pos zero_lt_two hK, fun n hn x ↦ ?_⟩
  let A : Fin n → Set E := fun i ↦ {-x i, x i}
  have hA_bdd (i : Fin n) : Bornology.IsBounded (A i) :=
    ((Set.finite_singleton (x i)).insert (-x i)).isBounded
  obtain ⟨a, ha_mem, ha_bound⟩ := hsel n hn A (fun i ↦ ⟨-x i, x i, rfl⟩) hA_bdd 0
    (fun i ↦ zero_mem_convexHull_neg_pair (x i))
  classical
  let ε : Fin n → ℤˣ := fun i ↦ if a i = x i then 1 else -1
  have hε_eq (i : Fin n) : ε i • x i = a i := by
    dsimp [ε]
    split_ifs with heq
    · simp [heq]
    · rcases ha_mem i with hneg | hpos
      · simp [hneg]
      · exact False.elim (heq hpos)
  have hsum_diam : (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) ≤
      2 * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p)
        ≤ (∑ i : Fin n, (2 * ‖x i‖) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
            (Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow Metric.diam_nonneg (diam_neg_pair_le_two_mul_norm (x i)) hp.le)
            (one_div_nonneg.2 hp.le)
      _ = ((2 : ℝ) ^ p * ∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
          simp_rw [Real.mul_rpow zero_le_two (norm_nonneg _), ← Finset.mul_sum]
      _ = 2 * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hsum_nn,
            ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]
  calc minSignSumNorm x
      ≤ ‖∑ i : Fin n, ε i • x i‖ := minSignSumNorm_le_norm_sum x ε
    _ = ‖∑ i : Fin n, (a i - 0)‖ := by simp [hε_eq]
    _ ≤ K * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) := ha_bound
    _ ≤ K * (2 * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hsum_diam hK.le
    _ = 2 * K * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by ring

/-- The `i`-th coordinate antipodal pair `{-e_i, e_i}` in `lp (fun _ : ℕ ↦ ℝ) 1`. -/
def lpOneAntipodalSet (i : ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {-lp.single 1 i (1 : ℝ), lp.single 1 i (1 : ℝ)}

/-- Definitional expansion of `PaperLib.Infratype.lpOneAntipodalSet`. -/
theorem lpOneAntipodalSet_def (i : ℕ) :
    lpOneAntipodalSet i = {-lp.single 1 i (1 : ℝ), lp.single 1 i (1 : ℝ)} := by
  rfl

/-- Membership characterization for `PaperLib.Infratype.lpOneAntipodalSet`. -/
@[simp, grind =]
theorem mem_lpOneAntipodalSet_iff {i : ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ lpOneAntipodalSet i ↔ x = -lp.single 1 i (1 : ℝ) ∨ x = lp.single 1 i (1 : ℝ) := by
  simp only [lpOneAntipodalSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Each coordinate antipodal set `lpOneAntipodalSet i` is bounded in `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem isBounded_lpOneAntipodalSet (i : ℕ) : Bornology.IsBounded (lpOneAntipodalSet i) := by
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 i (1 : ℝ)
  rw [lpOneAntipodalSet_def]
  exact ((Set.finite_singleton e).insert (-e)).isBounded

/-- Zero belongs to the convex hull of `lpOneAntipodalSet i` for every `i : ℕ`. -/
theorem zero_mem_convexHull_lpOneAntipodalSet (i : ℕ) :
    (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∈ convexHull ℝ (lpOneAntipodalSet i) := by
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 i (1 : ℝ)
  rw [lpOneAntipodalSet_def]
  exact zero_mem_convexHull_neg_pair e

/-- The metric diameter of `lpOneAntipodalSet i` equals `2`. -/
@[simp, grind =]
theorem diam_lpOneAntipodalSet_eq_two (i : ℕ) :
    Metric.diam (lpOneAntipodalSet i) = 2 := by
  let e : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 i (1 : ℝ)
  refine le_antisymm ?_ ?_
  · rw [lpOneAntipodalSet_def]
    exact (diam_neg_pair_le_two_mul_norm e).trans_eq
      (by simp [e, lp.norm_single zero_lt_one])
  · have hdist : dist (-e) e = 2 := by
      rw [dist_eq_norm]
      change ‖-lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ) -
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (1 : ℝ)‖ = 2
      rw [← lp.single_neg, ← lp.single_sub, lp.norm_single zero_lt_one]
      norm_num
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isBounded_lpOneAntipodalSet i)
      (mem_lpOneAntipodalSet_iff.2 (Or.inl rfl))
      (mem_lpOneAntipodalSet_iff.2 (Or.inr rfl))

/-- The metric diameter of `lpOneAntipodalSet i` is bounded above by `2`. -/
theorem diam_lpOneAntipodalSet_le_two (i : ℕ) :
    Metric.diam (lpOneAntipodalSet i) ≤ 2 :=
  (diam_lpOneAntipodalSet_eq_two i).le

/-- Every selection `a i ∈ lpOneAntipodalSet i.1` (`i : Fin n`) in `lp (fun _ : ℕ ↦ ℝ) 1` has
exact $\ell^1$-norm `‖∑ i, a i‖ = n`. -/
theorem norm_sum_mem_lpOneAntipodalSet_eq (n : ℕ)
    (a : Fin n → lp (fun _ : ℕ ↦ ℝ) 1)
    (ha : ∀ i, a i ∈ lpOneAntipodalSet i.1) :
    ‖∑ i : Fin n, a i‖ = (n : ℝ) := by
  classical
  let c : Fin n → ℝ := fun i ↦ if a i = lp.single 1 i.1 (1 : ℝ) then 1 else -1
  have ha_eq (i : Fin n) : a i = lp.single 1 i.1 (c i) := by
    dsimp [c]
    split_ifs with hpos
    · exact hpos
    · rcases mem_lpOneAntipodalSet_iff.1 (ha i) with hneg | hpos'
      · rw [hneg, ← lp.single_neg]
      · exact False.elim (hpos hpos')
  have hc_norm (i : Fin n) : ‖c i‖ = 1 := by
    dsimp [c]
    split_ifs <;> norm_num
  let g : ℕ → ℝ := fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0
  have hsum_eq : ∑ i : Fin n, a i = ∑ k ∈ Finset.range n, lp.single 1 k (g k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ lp.single 1 k (g k)) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, i.2, ha_eq i]
  have hnorm_pow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1)
    (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) g (Finset.range n)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm_pow
  rw [hsum_eq, hnorm_pow, ← Fin.sum_univ_eq_sum_range (fun k ↦ ‖g k‖) n]
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖g i.1‖ = 1 := fun i _ ↦ by
    simp [g, i.2, hc_norm i]
  rw [Finset.sum_congr rfl hterms]
  simp

/-- **Sharpness of nontrivial infratype in Kadets' selection theorem.** In `lp (fun _ : ℕ ↦ ℝ) 1`,
for every `1 < p` and `0 < K`, there exists `n ≥ 1` for which no selection
`a i ∈ lpOneAntipodalSet i.1` satisfies
`‖∑ i, a i‖ ≤ K * (∑ i, Metric.diam (lpOneAntipodalSet i.1) ^ p) ^ (1 / p)`. -/
theorem not_exists_sublinear_selection_lp_one {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    ∃ n : ℕ, 0 < n ∧
      ¬ ∃ a : Fin n → lp (fun _ : ℕ ↦ ℝ) 1,
        (∀ i, a i ∈ lpOneAntipodalSet i.1) ∧
          ‖∑ i : Fin n, a i‖ ≤
            K * (∑ i : Fin n, Metric.diam (lpOneAntipodalSet i.1) ^ p) ^ (1 / p) := by
  by_contra hall
  push Not at hall
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hexp : (1 : ℝ) ≤ 1 / p :=
    TauCeti.le_of_forall_rpow_le_mul_rpow (C := 2 * K) fun m ↦ by
      let n : ℕ := m + 1
      obtain ⟨a, ha_mem, ha_bound⟩ := hall n (Nat.succ_pos m)
      have hnorm : ‖∑ i : Fin n, a i‖ = (n : ℝ) :=
        norm_sum_mem_lpOneAntipodalSet_eq n a ha_mem
      have hdiam_sum :
          (∑ i : Fin n, Metric.diam (lpOneAntipodalSet i.1) ^ p) ^ (1 / p) ≤
            2 * (n : ℝ) ^ (1 / p) := by
        simp only [diam_lpOneAntipodalSet_eq_two, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp₀.ne', Real.rpow_one, mul_comm]
      have hle : (n : ℝ) ≤ K * (2 * (n : ℝ) ^ (1 / p)) :=
        (hnorm.symm.trans_le ha_bound).trans (mul_le_mul_of_nonneg_left hdiam_sum hK.le)
      rw [Real.rpow_one]
      have hn_eq : ((m : ℝ) + 1) = (n : ℝ) := by simp [n]
      rw [hn_eq]
      linarith
  have hp_le : p ≤ 1 := by
    have := (le_div_iff₀ hp₀).1 hexp
    linarith
  exact not_lt_of_ge hp_le hp

end ConverseAndSharpness

end PaperLib.Infratype

end
