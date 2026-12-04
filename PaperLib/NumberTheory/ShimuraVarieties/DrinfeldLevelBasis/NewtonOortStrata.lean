module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Cast.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Mul
public import TauCeti.NumberTheory.NewtonPolygon.Realization
public import TauCeti.NumberTheory.NewtonPolygon.Slopes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton–Oort Stratification of Harris–Taylor $(1, n-1)$ Shimura Varieties

On a Kottwitz–Harris–Taylor unitary Shimura variety of signature $(1, n-1)$ at a split place,
the universal $\mathcal{O}_K$-Barsotti–Tate group $\mathcal{G}_x$ of height $n$ and dimension $1$
at a geometric point $x$ of the special fiber splits via
$0 \to \mathcal{G}_x^0 \to \mathcal{G}_x \to \mathcal{G}_x^{\mathrm{et}} \to 0$, where
$\mathcal{G}_x^{\mathrm{et}}$ has étale height $h \in \{0, \dots, n - 1\}$ (slope $0$ with
multiplicity $h$) and $\mathcal{G}_x^0$ has connected height $n - h \ge 1$ (pure slope
$1 / (n - h)$ with multiplicity $n - h$).

## Main declarations

- `ShimuraVarieties.NewtonOortStrata.polygonOfSlopes`,
  `ShimuraVarieties.NewtonOortStrata.polygonOfSlopes_injective`,
  `ShimuraVarieties.NewtonOortStrata.monotone_iff_convex_polygonOfSlopes`: cumulative Newton
  polygons and equivalence between slope monotonicity and discrete convexity.
- `ShimuraVarieties.NewtonOortStrata.htSlopeVec`,
  `ShimuraVarieties.NewtonOortStrata.htNewtonPolygon`,
  `ShimuraVarieties.NewtonOortStrata.htNewtonPolygon_eq_ite`,
  `ShimuraVarieties.NewtonOortStrata.htNewtonPolygon_convex`: Harris–Taylor slope vectors,
  cumulative Newton polygons, Hodge endpoints, piecewise closed form, and convexity.
- `ShimuraVarieties.NewtonOortStrata.IsBreakpoint`,
  `ShimuraVarieties.NewtonOortStrata.IsBreakpointIntegral`,
  `ShimuraVarieties.NewtonOortStrata.IsAdmissibleBTSlopeVec`,
  `ShimuraVarieties.NewtonOortStrata.eq_htSlopeVec_of_pure_connected`,
  `ShimuraVarieties.NewtonOortStrata.isAdmissibleBTSlopeVec_one_iff_existsUnique_htSlopeVec`:
  Dieudonné–Manin breakpoint integrality and complete classification in Hodge weight $1$.
- `ShimuraVarieties.NewtonOortStrata.NewtonDominates`,
  `ShimuraVarieties.NewtonOortStrata.newtonDominates_htNewtonPolygon_iff`,
  `ShimuraVarieties.NewtonOortStrata.newtonDominates_supersingular_top`,
  `ShimuraVarieties.NewtonOortStrata.newtonDominates_ordinary_bot`: Grothendieck–Katz
  specialization partial order and the linear $n$-strata chain.
- `ShimuraVarieties.NewtonOortStrata.igusaStratumDim`,
  `ShimuraVarieties.NewtonOortStrata.igusaStratumCodim`,
  `ShimuraVarieties.NewtonOortStrata.htSlopePresentation`,
  `ShimuraVarieties.NewtonOortStrata.eisensteinModelPoly`,
  `ShimuraVarieties.NewtonOortStrata.htStratumPoly`,
  `ShimuraVarieties.NewtonOortStrata.polyTrailingValuation`,
  `ShimuraVarieties.NewtonOortStrata.newtonSlopes_htStratumPoly`,
  `ShimuraVarieties.NewtonOortStrata.exists_incomparable_admissibleBTSlopeVec_weight_two`:
  Igusa dimension/codimension, `TauCeti` polynomial realization, $n = 3, 4$ chains, and $d = 2$
  sharpness counterexample.

## References

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, Princeton University Press, 2001, §II.1 and §III.4.
- A. Grothendieck, *Groupes de Barsotti–Tate et cristaux de Dieudonné*, Montréal, 1974.
- F. Oort, *Foliations in moduli spaces of abelian varieties*, J. Amer. Math. Soc. 17 (2004).
-/

@[expose] public section

namespace ShimuraVarieties.NewtonOortStrata

open Finset

/-! ### 1. Cumulative Polygons of Slope Vectors and Discrete Convexity -/

/-- Cumulative Newton polygon `Fin (n + 1) → ℚ` of a slope vector `lam : Fin n → ℚ`. -/
def polygonOfSlopes {n : ℕ} (lam : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  fun k => ∑ i : Fin n with i.val < k.val, lam i

/-- Unfolding formula for `polygonOfSlopes`. -/
@[simp] theorem polygonOfSlopes_apply {n : ℕ} (lam : Fin n → ℚ) (k : Fin (n + 1)) :
    polygonOfSlopes lam k = ∑ i : Fin n with i.val < k.val, lam i := rfl

private lemma polygonOfSlopes_eq_prefixSum {n : ℕ} (lam : Fin n → ℚ) (k : Fin (n + 1)) :
    polygonOfSlopes lam k = TauCeti.prefixSum k.val lam := by
  rw [polygonOfSlopes_apply, TauCeti.prefixSum_def]

/-- Every cumulative slope polygon vanishes at vertex `0`. -/
theorem polygonOfSlopes_zero {n : ℕ} (lam : Fin n → ℚ) : polygonOfSlopes lam 0 = 0 := by
  rw [polygonOfSlopes_eq_prefixSum]
  exact TauCeti.prefixSum_zero lam

/-- At `Fin.last n`, `polygonOfSlopes lam` equals the sum of all slopes. -/
theorem polygonOfSlopes_last {n : ℕ} (lam : Fin n → ℚ) :
    polygonOfSlopes lam (Fin.last n) = ∑ i : Fin n, lam i := by
  rw [polygonOfSlopes_eq_prefixSum, Fin.val_last]
  exact TauCeti.prefixSum_of_le le_rfl lam

/-- One-step recurrence `P(i + 1) = P(i) + lam(i)`. -/
theorem polygonOfSlopes_succ_eq_add {n : ℕ} (lam : Fin n → ℚ) (i : Fin n) :
    polygonOfSlopes lam i.succ = polygonOfSlopes lam i.castSucc + lam i := by
  rw [polygonOfSlopes_eq_prefixSum, polygonOfSlopes_eq_prefixSum, Fin.val_succ, Fin.val_castSucc]
  exact TauCeti.prefixSum_succ i.isLt lam

/-- Unit-edge first difference `P(i + 1) - P(i) = lam(i)`. -/
theorem polygonOfSlopes_succ_sub_castSucc {n : ℕ} (lam : Fin n → ℚ) (i : Fin n) :
    polygonOfSlopes lam i.succ - polygonOfSlopes lam i.castSucc = lam i := by
  rw [polygonOfSlopes_succ_eq_add]
  ring

/-- A cumulative polygon anchored at `0` uniquely determines its slope vector. -/
theorem polygonOfSlopes_injective {n : ℕ} : Function.Injective (@polygonOfSlopes n) := by
  intro lam₁ lam₂ hEq
  funext i
  have hDiff := congrArg (fun P => P i.succ - P i.castSucc) hEq
  rwa [polygonOfSlopes_succ_sub_castSucc, polygonOfSlopes_succ_sub_castSucc] at hDiff

/-- Non-negative unit slopes produce a non-decreasing cumulative polygon. -/
theorem monotone_polygonOfSlopes_of_nonneg {n : ℕ} {lam : Fin n → ℚ}
    (hpos : ∀ i : Fin n, 0 ≤ lam i) : Monotone (polygonOfSlopes lam) := by
  intro j k hjk
  rw [polygonOfSlopes_apply, polygonOfSlopes_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hpos i)
  intro i hi
  rw [Finset.mem_filter_univ] at hi ⊢
  exact lt_of_lt_of_le hi (Fin.le_def.mp hjk)

/-- Second-difference identity `P(k) + P(k + 2) - 2 P(k + 1) = lam(k + 1) - lam(k)`. -/
theorem second_diff_polygonOfSlopes {m : ℕ} (lam : Fin (m + 1) → ℚ) (k : Fin m) :
    polygonOfSlopes lam k.castSucc.castSucc + polygonOfSlopes lam k.succ.succ -
        2 * polygonOfSlopes lam k.castSucc.succ = lam k.succ - lam k.castSucc := by
  have h₁ := polygonOfSlopes_succ_eq_add lam k.castSucc
  have h₂ := polygonOfSlopes_succ_eq_add lam k.succ
  have hmid : k.succ.castSucc = k.castSucc.succ := Fin.ext (by simp [Fin.val_succ])
  rw [hmid] at h₂
  linarith

/-- Equivalence between slope monotonicity and discrete convexity of `polygonOfSlopes`. -/
theorem monotone_iff_convex_polygonOfSlopes {m : ℕ} (lam : Fin (m + 1) → ℚ) :
    Monotone lam ↔ ∀ k : Fin m,
      2 * polygonOfSlopes lam k.castSucc.succ ≤
        polygonOfSlopes lam k.castSucc.castSucc + polygonOfSlopes lam k.succ.succ := by
  constructor
  · intro hmono k
    have hdiff := second_diff_polygonOfSlopes lam k
    have hle : k.castSucc ≤ k.succ := Fin.le_def.mpr (Nat.le_succ k.val)
    have hstep := hmono hle
    linarith
  · intro hconv
    refine Fin.monotone_iff_le_succ.mpr fun k => ?_
    have hdiff := second_diff_polygonOfSlopes lam k
    have hk := hconv k
    linarith

/-! ### 2. Harris–Taylor $(1, n-1)$ Barsotti–Tate Slope Vectors and Newton Polygons -/

/-- Harris–Taylor Barsotti–Tate slope vector of height `n` and étale rank `h`. -/
def htSlopeVec (n h : ℕ) : Fin n → ℚ :=
  fun i => if i.val < h then 0 else 1 / ((n - h : ℕ) : ℚ)

/-- Defining formula for `htSlopeVec` with `1 / (n - h)`. -/
theorem htSlopeVec_def (n h : ℕ) (i : Fin n) :
    htSlopeVec n h i = if i.val < h then 0 else 1 / ((n - h : ℕ) : ℚ) := rfl

/-- Simp-normal unfolding formula for `htSlopeVec`. -/
@[simp] theorem htSlopeVec_apply (n h : ℕ) (i : Fin n) :
    htSlopeVec n h i = if (i : ℕ) < h then 0 else ((n - h : ℕ) : ℚ)⁻¹ := by
  rw [htSlopeVec_def, one_div]

/-- Below the étale rank `h`, `htSlopeVec n h i = 0`. -/
theorem htSlopeVec_of_lt {n h : ℕ} {i : Fin n} (hi : i.val < h) : htSlopeVec n h i = 0 := by
  rw [htSlopeVec_def, ite_eq_left hi]

/-- From index `h` onward, `htSlopeVec n h i = 1 / (n - h)`. -/
theorem htSlopeVec_of_le {n h : ℕ} {i : Fin n} (hi : h ≤ i.val) :
    htSlopeVec n h i = 1 / ((n - h : ℕ) : ℚ) := by
  rw [htSlopeVec_def, ite_eq_right (not_lt.mpr hi)]

/-- Non-negativity `0 ≤ htSlopeVec n h i`. -/
theorem htSlopeVec_nonneg (n h : ℕ) (i : Fin n) : 0 ≤ htSlopeVec n h i := by
  rw [htSlopeVec_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Upper bound `htSlopeVec n h i ≤ 1`. -/
theorem htSlopeVec_le_one (n h : ℕ) (i : Fin n) : htSlopeVec n h i ≤ 1 := by
  rw [htSlopeVec_def]
  split_ifs with hi
  · exact zero_le_one
  · have hpos : 1 ≤ n - h := by
      have hilt := i.isLt
      omega
    exact div_le_one_of_le₀ (by exact_mod_cast hpos) (by positivity)

/-- Monotonicity of `htSlopeVec n h`. -/
theorem monotone_htSlopeVec (n h : ℕ) : Monotone (htSlopeVec n h) := by
  intro i j hij
  have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
  by_cases hj : j.val < h
  · rw [htSlopeVec_of_lt (lt_of_le_of_lt hij_val hj), htSlopeVec_of_lt hj]
  · rw [htSlopeVec_of_le (not_lt.mp hj)]
    by_cases hi : i.val < h
    · rw [htSlopeVec_of_lt hi]
      positivity
    · rw [htSlopeVec_of_le (not_lt.mp hi)]

/-- On the supersingular stratum `h = 0`, every slope equals `1 / n`. -/
theorem htSlopeVec_supersingular (n : ℕ) (i : Fin n) : htSlopeVec n 0 i = 1 / (n : ℚ) := by
  rw [htSlopeVec_of_le (Nat.zero_le i.val), Nat.sub_zero]

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) : #{i : Fin n | i.val < k} = k := by
  have hEq : (Finset.univ.filter fun i : Fin n => i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter_univ, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

private lemma card_filter_val_Ico {n h k : ℕ} (hhk : h ≤ k) (hkn : k ≤ n) :
    #{i : Fin n | h ≤ i.val ∧ i.val < k} = k - h := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < h)
      (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < k) := by
    rw [Finset.disjoint_filter]
    intro i _ hi₁ hi₂
    omega
  have hunion : (Finset.univ.filter fun i : Fin n => i.val < h) ∪
      (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < k) =
        (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_filter_val_lt (le_trans hhk hkn), card_filter_val_lt hkn] at hcard
  omega

/-- Étale multiplicity `# {i | htSlopeVec n h i = 0} = h` for `h < n`. -/
theorem card_filter_htSlopeVec_eq_zero {n h : ℕ} (hh : h < n) :
    #{i : Fin n | htSlopeVec n h i = 0} = h := by
  have hne : n - h ≠ 0 := Nat.sub_ne_zero_of_lt hh
  have hfilt : (Finset.univ.filter fun i : Fin n => htSlopeVec n h i = 0) =
      (Finset.univ.filter fun i : Fin n => i.val < h) := by
    ext i
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ, htSlopeVec_def]
    split_ifs with hi
    · simp [hi]
    · simp [hi, hne]
  rw [hfilt]
  exact card_filter_val_lt (le_of_lt hh)

/-- Connected multiplicity `# {i | 0 < htSlopeVec n h i} = n - h` for `h < n`. -/
theorem card_filter_htSlopeVec_pos {n h : ℕ} (hh : h < n) :
    #{i : Fin n | 0 < htSlopeVec n h i} = n - h := by
  have hfilt : (Finset.univ.filter fun i : Fin n => 0 < htSlopeVec n h i) =
      (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < n) := by
    ext i
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ, htSlopeVec_def]
    split_ifs with hi
    · simp [not_le.mpr hi]
    · simp [not_lt.mp hi, i.isLt, hh]
  rw [hfilt]
  exact card_filter_val_Ico (le_of_lt hh) le_rfl

/-- Unit Hodge weight `∑ i, htSlopeVec n h i = 1` for `h < n`. -/
theorem sum_htSlopeVec_eq_one {n h : ℕ} (hh : h < n) : ∑ i : Fin n, htSlopeVec n h i = 1 := by
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < h) _).symm]
  have hzero : (∑ i : Fin n with i.val < h, htSlopeVec n h i) = 0 :=
    Finset.sum_eq_zero fun i hi => htSlopeVec_of_lt (Finset.mem_filter.mp hi).2
  have hfilt : (Finset.univ.filter fun i : Fin n => ¬ i.val < h) =
      (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < n) := by
    ext i
    simp only [Finset.mem_filter_univ, i.isLt, and_true, not_lt]
  have hconst : (∑ i : Fin n with ¬ i.val < h, htSlopeVec n h i) =
      ∑ _i ∈ (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < n),
        (1 / ((n - h : ℕ) : ℚ)) := by
    rw [hfilt]
    exact Finset.sum_congr rfl fun i hi => htSlopeVec_of_le (Finset.mem_filter.mp hi).2.1
  rw [hzero, zero_add, hconst, Finset.sum_const, card_filter_val_Ico (le_of_lt hh) le_rfl]
  rw [nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast Nat.sub_ne_zero_of_lt hh)

/-- Cumulative Newton polygon `Fin (n + 1) → ℚ` of the Harris–Taylor stratum `(n, h)`. -/
def htNewtonPolygon (n h : ℕ) : Fin (n + 1) → ℚ :=
  fun k => ∑ i : Fin n with i.val < k.val, htSlopeVec n h i

/-- Unfolding formula for `htNewtonPolygon`. -/
@[simp] theorem htNewtonPolygon_apply (n h : ℕ) (k : Fin (n + 1)) :
    htNewtonPolygon n h k = ∑ i : Fin n with i.val < k.val, htSlopeVec n h i := rfl

/-- `htNewtonPolygon n h` agrees with `polygonOfSlopes (htSlopeVec n h)`. -/
theorem htNewtonPolygon_eq_polygonOfSlopes (n h : ℕ) :
    htNewtonPolygon n h = polygonOfSlopes (htSlopeVec n h) := rfl

/-- Left Hodge endpoint `htNewtonPolygon n h 0 = 0`. -/
theorem htNewtonPolygon_zero (n h : ℕ) : htNewtonPolygon n h 0 = 0 :=
  polygonOfSlopes_zero (htSlopeVec n h)

/-- Exact closed-form piecewise formula for `htNewtonPolygon n h`. -/
theorem htNewtonPolygon_eq_ite (n h : ℕ) (k : Fin (n + 1)) :
    htNewtonPolygon n h k =
      if k.val ≤ h then 0 else ((k.val - h : ℕ) : ℚ) / ((n - h : ℕ) : ℚ) := by
  rw [htNewtonPolygon_apply]
  split_ifs with hk
  · exact Finset.sum_eq_zero fun i hi =>
      htSlopeVec_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk)
  · have hlt : h < k.val := not_le.mp hk
    have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    have hpart : (Finset.univ.filter fun i : Fin n => i.val < k.val) =
        (Finset.univ.filter fun i : Fin n => i.val < h) ∪
          (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < k.val) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter_univ]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < h)
        (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < k.val) := by
      rw [Finset.disjoint_filter]
      intro i _ hi₁ hi₂
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hleft : (∑ i : Fin n with i.val < h, htSlopeVec n h i) = 0 :=
      Finset.sum_eq_zero fun i hi => htSlopeVec_of_lt (Finset.mem_filter.mp hi).2
    have hright : (∑ i : Fin n with h ≤ i.val ∧ i.val < k.val, htSlopeVec n h i) =
        ∑ _i ∈ (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < k.val),
          (1 / ((n - h : ℕ) : ℚ)) :=
      Finset.sum_congr rfl fun i hi => htSlopeVec_of_le (Finset.mem_filter.mp hi).2.1
    rw [hleft, zero_add, hright, Finset.sum_const, card_filter_val_Ico (le_of_lt hlt) hkn]
    rw [nsmul_eq_mul, mul_one_div]

/-- Right Hodge endpoint `htNewtonPolygon n h (Fin.last n) = 1` for `h < n`. -/
theorem htNewtonPolygon_last {n h : ℕ} (hh : h < n) : htNewtonPolygon n h (Fin.last n) = 1 := by
  rw [htNewtonPolygon_eq_polygonOfSlopes, polygonOfSlopes_last]
  exact sum_htSlopeVec_eq_one hh

/-- Breakpoint value `htNewtonPolygon n h ⟨h, _⟩ = 0` at the étale rank `h < n`. -/
theorem htNewtonPolygon_at_etaleRank {n h : ℕ} (hh : h < n) :
    htNewtonPolygon n h ⟨h, Nat.lt_succ_of_lt hh⟩ = 0 := by
  rw [htNewtonPolygon_eq_ite, ite_eq_left le_rfl]

/-- Supersingular Newton polygon `htNewtonPolygon n 0 k = k / n` (`1 ≤ n`). -/
theorem htNewtonPolygon_supersingular {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    htNewtonPolygon n 0 k = (k.val : ℚ) / (n : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hn0, htNewtonPolygon_eq_ite]
  split_ifs with hk
  · simp [Nat.eq_zero_of_le_zero hk]
  · simp [div_mul_cancel₀ _ hn0]

/-- Ordinary Newton polygon `htNewtonPolygon n (n - 1) k` (`1 ≤ n`). -/
theorem htNewtonPolygon_ordinary {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    htNewtonPolygon n (n - 1) k = if k.val < n then 0 else 1 := by
  rw [htNewtonPolygon_eq_ite]
  by_cases hkn : k.val < n
  · rw [ite_eq_left (by omega), ite_eq_left hkn]
  · have hkeq : k.val = n := by
      have hklt := k.isLt
      omega
    rw [ite_eq_right (by omega), ite_eq_right hkn, hkeq, show n - (n - 1) = 1 by omega]
    norm_num

/-- Monotonicity of `htNewtonPolygon n h`. -/
theorem monotone_htNewtonPolygon (n h : ℕ) : Monotone (htNewtonPolygon n h) :=
  monotone_polygonOfSlopes_of_nonneg (htSlopeVec_nonneg n h)

/-- Discrete convexity of `htNewtonPolygon (m + 1) h` in `Fin`-succ form. -/
theorem htNewtonPolygon_convex (m h : ℕ) (k : Fin m) :
    2 * htNewtonPolygon (m + 1) h k.castSucc.succ ≤
      htNewtonPolygon (m + 1) h k.castSucc.castSucc + htNewtonPolygon (m + 1) h k.succ.succ :=
  (monotone_iff_convex_polygonOfSlopes (htSlopeVec (m + 1) h)).mp
    (monotone_htSlopeVec (m + 1) h) k

/-- Discrete convexity of `htNewtonPolygon n h` at `(k, k + 1, k + 2)` (`k + 2 ≤ n`). -/
theorem htNewtonPolygon_second_diff_nonneg {n h k : ℕ} (hk : k + 2 ≤ n) :
    2 * htNewtonPolygon n h ⟨k + 1, by omega⟩ ≤
      htNewtonPolygon n h ⟨k, by omega⟩ + htNewtonPolygon n h ⟨k + 2, by omega⟩ := by
  rcases n with _ | m
  · omega
  · exact htNewtonPolygon_convex m h ⟨k, by omega⟩

/-! ### 3. Breakpoint Integrality and Admissible Barsotti–Tate Slope Vectors -/

/-- Breakpoint predicate on `Fin (n + 1)` for a slope vector `lam : Fin n → ℚ`. -/
def IsBreakpoint {n : ℕ} (lam : Fin n → ℚ) (k : Fin (n + 1)) : Prop :=
  k.val = 0 ∨ k.val = n ∨
    ∃ (h₀ : 0 < k.val) (h₁ : k.val < n), lam ⟨k.val - 1, by omega⟩ < lam ⟨k.val, h₁⟩

/-- Unfolding characterization of `IsBreakpoint`. -/
@[simp] theorem isBreakpoint_iff {n : ℕ} (lam : Fin n → ℚ) (k : Fin (n + 1)) :
    IsBreakpoint lam k ↔ k.val = 0 ∨ k.val = n ∨
      ∃ (h₀ : 0 < k.val) (h₁ : k.val < n), lam ⟨k.val - 1, by omega⟩ < lam ⟨k.val, h₁⟩ :=
  Iff.rfl

/-- Producer 1 for `IsBreakpoint`: `0` is a breakpoint. -/
theorem isBreakpoint_zero {n : ℕ} (lam : Fin n → ℚ) : IsBreakpoint lam 0 := Or.inl rfl

/-- Producer 2 for `IsBreakpoint`: `Fin.last n` is a breakpoint. -/
theorem isBreakpoint_last {n : ℕ} (lam : Fin n → ℚ) : IsBreakpoint lam (Fin.last n) :=
  Or.inr (Or.inl (Fin.val_last n))

/-- Producer 3 for `IsBreakpoint`: an interior strict slope jump creates a breakpoint. -/
theorem isBreakpoint_of_jump {n : ℕ} {lam : Fin n → ℚ} {k : Fin (n + 1)}
    (h₀ : 0 < k.val) (h₁ : k.val < n)
    (hjump : lam ⟨k.val - 1, by omega⟩ < lam ⟨k.val, h₁⟩) : IsBreakpoint lam k :=
  Or.inr (Or.inr ⟨h₀, h₁, hjump⟩)

/-- Producer 4 for `IsBreakpoint`: `h` is an interior breakpoint of `htSlopeVec n h` for
`0 < h < n`. -/
theorem isBreakpoint_htSlopeVec_etaleRank {n h : ℕ} (hh₀ : 0 < h) (hh : h < n) :
    IsBreakpoint (htSlopeVec n h) ⟨h, Nat.lt_succ_of_lt hh⟩ := by
  refine isBreakpoint_of_jump hh₀ hh ?_
  have hprev : htSlopeVec n h ⟨h - 1, by omega⟩ = 0 :=
    htSlopeVec_of_lt (Nat.sub_lt hh₀ Nat.one_pos)
  have hcur : htSlopeVec n h ⟨(⟨h, Nat.lt_succ_of_lt hh⟩ : Fin (n + 1)).val, hh⟩ =
      1 / ((n - h : ℕ) : ℚ) := htSlopeVec_of_le le_rfl
  rw [hprev, hcur]
  have hsub : 0 < n - h := Nat.sub_pos_of_lt hh
  positivity

/-- For `h < n`, the breakpoints of `htSlopeVec n h` are precisely `{0, h, n}`. -/
theorem isBreakpoint_htSlopeVec_iff {n h : ℕ} (hh : h < n) (k : Fin (n + 1)) :
    IsBreakpoint (htSlopeVec n h) k ↔ k.val = 0 ∨ k.val = h ∨ k.val = n := by
  constructor
  · rintro (hk0 | hkn | ⟨hk0, hkn, hjump⟩)
    · exact Or.inl hk0
    · exact Or.inr (Or.inr hkn)
    · refine Or.inr (Or.inl ?_)
      by_contra hneh
      rcases lt_or_gt_of_ne hneh with hlt | hgt
      · have h₁ : htSlopeVec n h ⟨k.val - 1, by omega⟩ = 0 :=
          htSlopeVec_of_lt (lt_trans (Nat.sub_lt hk0 Nat.one_pos) hlt)
        have h₂ : htSlopeVec n h ⟨k.val, hkn⟩ = 0 := htSlopeVec_of_lt hlt
        rw [h₁, h₂] at hjump
        exact lt_irrefl 0 hjump
      · have h₁ : htSlopeVec n h ⟨k.val - 1, by omega⟩ = 1 / ((n - h : ℕ) : ℚ) :=
          htSlopeVec_of_le (Nat.le_sub_one_of_lt hgt)
        have h₂ : htSlopeVec n h ⟨k.val, hkn⟩ = 1 / ((n - h : ℕ) : ℚ) :=
          htSlopeVec_of_le (le_of_lt hgt)
        rw [h₁, h₂] at hjump
        exact lt_irrefl _ hjump
  · rintro (hk0 | hkh | hkn)
    · exact Or.inl hk0
    · rcases Nat.eq_zero_or_pos h with rfl | hhpos
      · exact Or.inl hkh
      · rw [show k = ⟨h, Nat.lt_succ_of_lt hh⟩ from Fin.ext hkh]
        exact isBreakpoint_htSlopeVec_etaleRank hhpos hh
    · exact Or.inr (Or.inl hkn)

/-- Dieudonné–Manin breakpoint integrality on `polygonOfSlopes lam`. -/
def IsBreakpointIntegral {n : ℕ} (lam : Fin n → ℚ) : Prop :=
  ∀ k : Fin (n + 1), IsBreakpoint lam k → ∃ z : ℤ, (z : ℚ) = polygonOfSlopes lam k

/-- Unfolding characterization of `IsBreakpointIntegral`. -/
@[simp] theorem isBreakpointIntegral_iff {n : ℕ} (lam : Fin n → ℚ) :
    IsBreakpointIntegral lam ↔
      ∀ k : Fin (n + 1), IsBreakpoint lam k → ∃ z : ℤ, (z : ℚ) = polygonOfSlopes lam k :=
  Iff.rfl

/-- Producer 1 for `IsBreakpointIntegral`: the zero slope vector is breakpoint-integral. -/
theorem isBreakpointIntegral_zero (n : ℕ) : IsBreakpointIntegral (0 : Fin n → ℚ) :=
  fun _ _ => ⟨0, by simp [polygonOfSlopes_apply]⟩

/-- Producer 2 for `IsBreakpointIntegral`: any constant integer vector is breakpoint-integral. -/
theorem isBreakpointIntegral_const_int (n : ℕ) (z : ℤ) :
    IsBreakpointIntegral (fun _ : Fin n => (z : ℚ)) := by
  intro k _
  refine ⟨(k.val : ℤ) * z, ?_⟩
  rw [polygonOfSlopes_apply, Finset.sum_const, card_filter_val_lt (Nat.le_of_lt_succ k.isLt)]
  rw [nsmul_eq_mul]
  push_cast
  rfl

/-- Producer 3 for `IsBreakpointIntegral`: `htSlopeVec n h` is breakpoint-integral (`h < n`). -/
theorem isBreakpointIntegral_htSlopeVec {n h : ℕ} (hh : h < n) :
    IsBreakpointIntegral (htSlopeVec n h) := by
  intro k hk
  rw [← htNewtonPolygon_eq_polygonOfSlopes]
  rcases (isBreakpoint_htSlopeVec_iff hh k).mp hk with hk0 | hkh | hkn
  · refine ⟨0, ?_⟩
    rw [show k = 0 from Fin.ext hk0, htNewtonPolygon_zero]
    rfl
  · refine ⟨0, ?_⟩
    rw [show k = ⟨h, Nat.lt_succ_of_lt hh⟩ from Fin.ext hkh, htNewtonPolygon_at_etaleRank hh]
    rfl
  · refine ⟨1, ?_⟩
    rw [show k = Fin.last n from Fin.ext (hkn.trans (Fin.val_last n).symm), htNewtonPolygon_last hh]
    norm_num

/-- Integrality witness at the étale breakpoint `k = h`: height `0 = (0 : ℤ)`. -/
theorem htNewtonPolygon_etaleRank_int {n h : ℕ} (hh : h < n) :
    ∃ z : ℤ, (z : ℚ) = htNewtonPolygon n h ⟨h, Nat.lt_succ_of_lt hh⟩ ∧ z = 0 := by
  refine ⟨0, ?_, rfl⟩
  rw [htNewtonPolygon_at_etaleRank hh]
  rfl

/-- Integrality witness at the right endpoint `Fin.last n`: height `1 = (1 : ℤ)`. -/
theorem htNewtonPolygon_last_int {n h : ℕ} (hh : h < n) :
    ∃ z : ℤ, (z : ℚ) = htNewtonPolygon n h (Fin.last n) ∧ z = 1 := by
  refine ⟨1, ?_, rfl⟩
  rw [htNewtonPolygon_last hh]
  norm_num

/-- Admissible Barsotti–Tate Newton slope vectors of height `n` and Hodge weight `d`. -/
def IsAdmissibleBTSlopeVec (n d : ℕ) (lam : Fin n → ℚ) : Prop :=
  Monotone lam ∧ (∀ i : Fin n, 0 ≤ lam i ∧ lam i ≤ 1) ∧
    (∑ i : Fin n, lam i = (d : ℚ)) ∧ IsBreakpointIntegral lam

/-- Unfolding characterization of `IsAdmissibleBTSlopeVec`. -/
@[simp] theorem isAdmissibleBTSlopeVec_iff (n d : ℕ) (lam : Fin n → ℚ) :
    IsAdmissibleBTSlopeVec n d lam ↔ Monotone lam ∧ (∀ i : Fin n, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      (∑ i : Fin n, lam i = (d : ℚ)) ∧ IsBreakpointIntegral lam :=
  Iff.rfl

/-- Producer 1 for `IsAdmissibleBTSlopeVec`: constant `0` vector (`d = 0`). -/
theorem isAdmissibleBTSlopeVec_zero (n : ℕ) : IsAdmissibleBTSlopeVec n 0 (0 : Fin n → ℚ) :=
  ⟨monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, isBreakpointIntegral_zero n⟩

/-- Producer 2 for `IsAdmissibleBTSlopeVec`: constant `1` vector (`d = n`). -/
theorem isAdmissibleBTSlopeVec_ones (n : ℕ) :
    IsAdmissibleBTSlopeVec n n (fun _ : Fin n => 1) :=
  ⟨monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp,
    by simpa using isBreakpointIntegral_const_int n 1⟩

/-- Producer 3 for `IsAdmissibleBTSlopeVec`: Harris–Taylor slope vector `htSlopeVec n h`
(`h < n`, `d = 1`). -/
theorem isAdmissibleBTSlopeVec_htSlopeVec {n h : ℕ} (hh : h < n) :
    IsAdmissibleBTSlopeVec n 1 (htSlopeVec n h) := by
  refine ⟨monotone_htSlopeVec n h,
    fun i => ⟨htSlopeVec_nonneg n h i, htSlopeVec_le_one n h i⟩, ?_,
    isBreakpointIntegral_htSlopeVec hh⟩
  rw [sum_htSlopeVec_eq_one hh]
  norm_num

/-! ### 4. Classification of Dimension-$1$ Barsotti–Tate Polygons -/

/-- Injectivity of `h ↦ htSlopeVec n h` on `{0, ..., n - 1}`. -/
theorem htSlopeVec_inj_on_lt {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n)
    (hEq : htSlopeVec n h₁ = htSlopeVec n h₂) : h₁ = h₂ := by
  have hcard₁ := card_filter_htSlopeVec_eq_zero hh₁
  rw [hEq, card_filter_htSlopeVec_eq_zero hh₂] at hcard₁
  exact hcard₁.symm

private lemma eq_zero_iff_val_lt_card_filter_zero {n : ℕ} {lam : Fin n → ℚ}
    (hmono : Monotone lam) (hnonneg : ∀ i : Fin n, 0 ≤ lam i) (i : Fin n) :
    lam i = 0 ↔ i.val < #{j : Fin n | lam j = 0} := by
  constructor
  · intro hi0
    have hsub : (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) ⊆
        (Finset.univ.filter fun j : Fin n => lam j = 0) := by
      intro j hj
      rw [Finset.mem_filter_univ] at hj ⊢
      exact le_antisymm (hi0 ▸ hmono (Fin.le_def.mpr (by omega))) (hnonneg j)
    have hle := Finset.card_le_card hsub
    rwa [card_filter_val_lt (Nat.succ_le_of_lt i.isLt)] at hle
  · intro hilt
    by_contra hine
    have hipos : 0 < lam i := lt_of_le_of_ne (hnonneg i) (Ne.symm hine)
    have hsub : (Finset.univ.filter fun j : Fin n => lam j = 0) ⊆
        (Finset.univ.filter fun j : Fin n => j.val < i.val) := by
      intro j hj
      rw [Finset.mem_filter_univ] at hj ⊢
      by_contra hnotlt
      have hjpos : 0 < lam j := lt_of_lt_of_le hipos (hmono (Fin.le_def.mpr (not_lt.mp hnotlt)))
      exact (ne_of_gt hjpos) hj
    have hle := Finset.card_le_card hsub
    rw [card_filter_val_lt (le_of_lt i.isLt)] at hle
    omega

/-- **Pure Formal-Group Classification**: any non-decreasing, non-negative slope vector of total
weight `1` with at most one positive slope equals `htSlopeVec n h` for
`h = #{i | lam i = 0} < n`. -/
theorem eq_htSlopeVec_of_pure_connected {n : ℕ} {lam : Fin n → ℚ}
    (hmono : Monotone lam) (hnonneg : ∀ i : Fin n, 0 ≤ lam i) (hsum : ∑ i : Fin n, lam i = 1)
    (hpure : ∀ i j : Fin n, 0 < lam i → 0 < lam j → lam i = lam j) :
    #{i : Fin n | lam i = 0} < n ∧ lam = htSlopeVec n #{i : Fin n | lam i = 0} := by
  set h := #{i : Fin n | lam i = 0}
  have hlt : h < n := by
    have hle : h ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => lam i = 0)
    refine lt_of_le_of_ne hle fun hEq => ?_
    have hall : ∀ i : Fin n, lam i = 0 := by
      intro i
      refine (eq_zero_iff_val_lt_card_filter_zero hmono hnonneg i).mpr ?_
      change i.val < h
      rw [hEq]
      exact i.isLt
    exact one_ne_zero (hsum.symm.trans (Finset.sum_eq_zero fun i _ => hall i))
  refine ⟨hlt, ?_⟩
  let i₀ : Fin n := ⟨h, hlt⟩
  have hi₀_ne : lam i₀ ≠ 0 := fun h0 =>
    lt_irrefl h ((eq_zero_iff_val_lt_card_filter_zero hmono hnonneg i₀).mp h0)
  have hi₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hnonneg i₀) (Ne.symm hi₀_ne)
  have hconst_ge : ∀ i : Fin n, h ≤ i.val → lam i = lam i₀ := by
    intro i hhi
    have hi_ne : lam i ≠ 0 := fun h0 =>
      not_lt.mpr hhi ((eq_zero_iff_val_lt_card_filter_zero hmono hnonneg i).mp h0)
    exact hpure i i₀ (lt_of_le_of_ne (hnonneg i) (Ne.symm hi_ne)) hi₀_pos
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < h) lam).symm
  have hzero_part : (∑ i : Fin n with i.val < h, lam i) = 0 :=
    Finset.sum_eq_zero fun i hi =>
      (eq_zero_iff_val_lt_card_filter_zero hmono hnonneg i).mpr (Finset.mem_filter.mp hi).2
  have hfilt : (Finset.univ.filter fun i : Fin n => ¬ i.val < h) =
      (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < n) := by
    ext i
    simp only [Finset.mem_filter_univ, i.isLt, and_true, not_lt]
  have hpos_part : (∑ i : Fin n with ¬ i.val < h, lam i) = ((n - h : ℕ) : ℚ) * lam i₀ := by
    rw [hfilt, Finset.sum_congr rfl fun i hi => hconst_ge i (Finset.mem_filter.mp hi).2.1]
    rw [Finset.sum_const, card_filter_val_Ico (le_of_lt hlt) le_rfl, nsmul_eq_mul]
  rw [hzero_part, zero_add, hpos_part, hsum] at hsplit
  have hi₀_val : lam i₀ = 1 / ((n - h : ℕ) : ℚ) := eq_one_div_of_mul_eq_one_right hsplit.symm
  funext i
  by_cases hi : i.val < h
  · rw [htSlopeVec_of_lt hi]
    exact (eq_zero_iff_val_lt_card_filter_zero hmono hnonneg i).mpr hi
  · rw [htSlopeVec_of_le (not_lt.mp hi), hconst_ge i (not_lt.mp hi), hi₀_val]

/-- **Dieudonné–Manin Purity in Hodge Weight $1$**: every admissible Barsotti–Tate slope vector
of weight `1` automatically has at most one positive slope. -/
theorem pure_connected_of_isAdmissibleBTSlopeVec_one {n : ℕ} {lam : Fin n → ℚ}
    (hadm : IsAdmissibleBTSlopeVec n 1 lam) :
    ∀ i j : Fin n, 0 < lam i → 0 < lam j → lam i = lam j := by
  obtain ⟨hmono, hbds, hsum, hbp⟩ := hadm
  have hnonneg : ∀ r : Fin n, 0 ≤ lam r := fun r => (hbds r).1
  suffices hstep : ∀ m : ℕ, (hm : m + 1 < n) → 0 < lam ⟨m, by omega⟩ →
      lam ⟨m, by omega⟩ = lam ⟨m + 1, hm⟩ by
    have hshift : ∀ a d : ℕ, (had : a + d < n) → 0 < lam ⟨a, by omega⟩ →
        lam ⟨a, by omega⟩ = lam ⟨a + d, had⟩ := by
      intro a d
      induction d with
      | zero => exact fun _ _ => congrArg lam (Fin.ext (Nat.add_zero a).symm)
      | succ d ih =>
        intro had hapos
        have hmid := ih (by omega) hapos
        exact hmid.trans (hstep (a + d) (by omega) (hmid ▸ hapos))
    have hle_eq : ∀ i j : Fin n, i ≤ j → 0 < lam i → lam i = lam j := by
      intro i j hij hipos
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
      rw [show j = ⟨i.val + d, hd ▸ j.isLt⟩ from Fin.ext hd]
      exact hshift i.val d (hd ▸ j.isLt) hipos
    intro i j hipos hjpos
    rcases le_total i j with hij | hji
    · exact hle_eq i j hij hipos
    · exact (hle_eq j i hji hjpos).symm
  intro m hm hmpos
  have hle : lam ⟨m, by omega⟩ ≤ lam ⟨m + 1, hm⟩ := hmono (Fin.le_def.mpr (Nat.le_succ m))
  by_contra hne
  have hlt : lam ⟨m, by omega⟩ < lam ⟨m + 1, hm⟩ := lt_of_le_of_ne hle hne
  let k : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_lt hm⟩
  obtain ⟨z, hz⟩ := hbp k (isBreakpoint_of_jump (Nat.succ_pos m) hm (by simpa [k] using hlt))
  have hpos_poly : 0 < polygonOfSlopes lam k := by
    rw [polygonOfSlopes_apply]
    have hmem : (⟨m, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun r : Fin n => r.val < k.val) := by
      simp [k]
    exact lt_of_lt_of_le hmpos (Finset.single_le_sum (fun r _ => hnonneg r) hmem)
  have hlt_one_poly : polygonOfSlopes lam k < 1 := by
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.val < k.val) lam).symm
    have hmem_hi : (⟨m + 1, hm⟩ : Fin n) ∈
        Finset.univ.filter (fun r : Fin n => ¬ r.val < k.val) := by
      simp [k]
    have htail_pos : 0 < ∑ r : Fin n with ¬ r.val < k.val, lam r :=
      lt_of_lt_of_le (lt_trans hmpos hlt) (Finset.single_le_sum (fun r _ => hnonneg r) hmem_hi)
    rw [polygonOfSlopes_apply]
    have hsum1 : ∑ r : Fin n, lam r = 1 := by simpa using hsum
    linarith
  rw [← hz] at hpos_poly hlt_one_poly
  have hz_gt : (0 : ℤ) < z := by exact_mod_cast hpos_poly
  have hz_lt : z < (1 : ℤ) := by exact_mod_cast hlt_one_poly
  omega

/-- **Complete Classification in Hodge Weight $1$**: `IsAdmissibleBTSlopeVec n 1 lam` holds iff
`lam = htSlopeVec n h` for a unique étale height `h < n`. -/
theorem isAdmissibleBTSlopeVec_one_iff_existsUnique_htSlopeVec {n : ℕ} (lam : Fin n → ℚ) :
    IsAdmissibleBTSlopeVec n 1 lam ↔ ∃! h : ℕ, h < n ∧ lam = htSlopeVec n h := by
  constructor
  · intro hadm
    have hpure := pure_connected_of_isAdmissibleBTSlopeVec_one hadm
    obtain ⟨hmono, hbds, hsum, _⟩ := hadm
    obtain ⟨hh, hEq⟩ := eq_htSlopeVec_of_pure_connected hmono (fun i => (hbds i).1)
      (by simpa using hsum) hpure
    exact ⟨#{i : Fin n | lam i = 0}, ⟨hh, hEq⟩, fun h' ⟨hh', hEq'⟩ =>
      htSlopeVec_inj_on_lt hh' hh (hEq'.symm.trans hEq)⟩
  · rintro ⟨h, ⟨hh, rfl⟩, _⟩
    exact isAdmissibleBTSlopeVec_htSlopeVec hh

/-! ### 5. Grothendieck–Katz Specialization Order and the Linear $n$-Strata Chain -/

/-- Grothendieck–Katz specialization dominance order: `P(n) = Q(n)` and `∀ k, Q(k) ≤ P(k)`. -/
def NewtonDominates {n : ℕ} (P Q : Fin (n + 1) → ℚ) : Prop :=
  P (Fin.last n) = Q (Fin.last n) ∧ ∀ k : Fin (n + 1), Q k ≤ P k

/-- Unfolding characterization of `NewtonDominates`. -/
@[simp] theorem newtonDominates_iff {n : ℕ} (P Q : Fin (n + 1) → ℚ) :
    NewtonDominates P Q ↔ P (Fin.last n) = Q (Fin.last n) ∧ ∀ k : Fin (n + 1), Q k ≤ P k :=
  Iff.rfl

/-- Producer 1 for `NewtonDominates`: reflexivity. -/
theorem newtonDominates_refl {n : ℕ} (P : Fin (n + 1) → ℚ) : NewtonDominates P P :=
  ⟨rfl, fun _ => le_rfl⟩

/-- Antisymmetry of `NewtonDominates`. -/
theorem newtonDominates_antisymm {n : ℕ} {P Q : Fin (n + 1) → ℚ}
    (hPQ : NewtonDominates P Q) (hQP : NewtonDominates Q P) : P = Q :=
  funext fun k => le_antisymm (hQP.2 k) (hPQ.2 k)

/-- Transitivity of `NewtonDominates`. -/
theorem newtonDominates_trans {n : ℕ} {P Q R : Fin (n + 1) → ℚ}
    (hPQ : NewtonDominates P Q) (hQR : NewtonDominates Q R) : NewtonDominates P R :=
  ⟨hPQ.1.trans hQR.1, fun k => le_trans (hQR.2 k) (hPQ.2 k)⟩

/-- Producer 2 for `NewtonDominates`: `h₁ ≤ h₂ < n` implies `P_{n, h₁}` dominates `P_{n, h₂}`. -/
theorem newtonDominates_htNewtonPolygon_of_le {n h₁ h₂ : ℕ}
    (hh₁ : h₁ < n) (hh₂ : h₂ < n) (hle : h₁ ≤ h₂) :
    NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) := by
  refine ⟨by rw [htNewtonPolygon_last hh₁, htNewtonPolygon_last hh₂], fun k => ?_⟩
  rw [htNewtonPolygon_eq_ite, htNewtonPolygon_eq_ite]
  by_cases hk₂ : k.val ≤ h₂
  · rw [ite_eq_left hk₂]
    split_ifs
    · exact le_rfl
    · positivity
  · rw [ite_eq_right hk₂, ite_eq_right (by omega)]
    have hpos₁ : (0 : ℚ) < ((n - h₁ : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hh₁
    have hpos₂ : (0 : ℚ) < ((n - h₂ : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hh₂
    rw [div_le_div_iff₀ hpos₂ hpos₁]
    have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    have hnat : (k.val - h₂) * (n - h₁) ≤ (k.val - h₁) * (n - h₂) := by
      zify [show h₂ ≤ k.val by omega, show h₁ ≤ k.val by omega, le_of_lt hh₁, le_of_lt hh₂]
      have hk_le_n : (k.val : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
      have hh_le : (h₁ : ℤ) ≤ (h₂ : ℤ) := by exact_mod_cast hle
      nlinarith
    exact_mod_cast hnat

/-- **Harris–Taylor Linear Stratification Theorem**: for `h₁, h₂ < n`,
`NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ↔ h₁ ≤ h₂`. -/
theorem newtonDominates_htNewtonPolygon_iff {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n) :
    NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ↔ h₁ ≤ h₂ := by
  refine ⟨?_, newtonDominates_htNewtonPolygon_of_le hh₁ hh₂⟩
  intro hdom
  by_contra hnotle
  have hlt : h₂ < h₁ := not_le.mp hnotle
  let k : Fin (n + 1) := ⟨h₂ + 1, Nat.succ_lt_succ hh₂⟩
  have hk_ineq := hdom.2 k
  have hk₁ : htNewtonPolygon n h₁ k = 0 := by
    rw [htNewtonPolygon_eq_ite, ite_eq_left (Nat.succ_le_of_lt hlt)]
  have hk₂ : 0 < htNewtonPolygon n h₂ k := by
    rw [htNewtonPolygon_eq_ite, ite_eq_right (by simp [k]), show (k.val - h₂ : ℕ) = 1 by simp [k]]
    have hden : 0 < n - h₂ := Nat.sub_pos_of_lt hh₂
    positivity
  linarith

/-- Total linearity of the Harris–Taylor Newton stratification in signature `(1, n - 1)`. -/
theorem newtonDominates_htNewtonPolygon_total {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n) :
    NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ∨
      NewtonDominates (htNewtonPolygon n h₂) (htNewtonPolygon n h₁) := by
  rcases le_total h₁ h₂ with hle | hge
  · exact Or.inl (newtonDominates_htNewtonPolygon_of_le hh₁ hh₂ hle)
  · exact Or.inr (newtonDominates_htNewtonPolygon_of_le hh₂ hh₁ hge)

/-- Strict dominance characterization `P_{n, h₁} ≻ P_{n, h₂} ↔ h₁ < h₂`. -/
theorem strict_newtonDominates_htNewtonPolygon_iff {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n) :
    (NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ∧
        htNewtonPolygon n h₁ ≠ htNewtonPolygon n h₂) ↔ h₁ < h₂ := by
  rw [newtonDominates_htNewtonPolygon_iff hh₁ hh₂]
  refine ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle fun hEq => hne (congrArg _ hEq), fun hlt => ?_⟩
  exact ⟨le_of_lt hlt, fun hEq =>
    (ne_of_lt hlt) (htSlopeVec_inj_on_lt hh₁ hh₂ (polygonOfSlopes_injective hEq))⟩

/-- Producer 3 for `NewtonDominates`: the supersingular stratum `h = 0` is the maximum. -/
theorem newtonDominates_supersingular_top {n h : ℕ} (hh : h < n) :
    NewtonDominates (htNewtonPolygon n 0) (htNewtonPolygon n h) :=
  newtonDominates_htNewtonPolygon_of_le (Nat.zero_lt_of_lt hh) hh (Nat.zero_le h)

/-- Producer 4 for `NewtonDominates`: the ordinary stratum `h = n - 1` is the minimum. -/
theorem newtonDominates_ordinary_bot {n h : ℕ} (hh : h < n) :
    NewtonDominates (htNewtonPolygon n h) (htNewtonPolygon n (n - 1)) :=
  newtonDominates_htNewtonPolygon_of_le hh (by omega) (by omega)

/-! ### 6. Igusa/Oort Stratum Dimension, Codimension, and `TauCeti` Realization -/

/-- Dimension `h` of the Oort/Igusa stratum of étale height `h`. -/
def igusaStratumDim (h : ℕ) : ℕ := h

/-- Unfolding formula for `igusaStratumDim`. -/
@[simp] theorem igusaStratumDim_eq (h : ℕ) : igusaStratumDim h = h := rfl

/-- Codimension `n - 1 - h` of the Oort/Igusa stratum inside the `(n - 1)`-dimensional fiber. -/
def igusaStratumCodim (n h : ℕ) : ℕ := n - 1 - h

/-- Unfolding formula for `igusaStratumCodim`. -/
@[simp] theorem igusaStratumCodim_eq (n h : ℕ) : igusaStratumCodim n h = n - 1 - h := rfl

/-- Pure-codimension identity `dim + codim = n - 1` (`h < n`). -/
theorem igusaStratumDim_add_codim {n h : ℕ} (hh : h < n) :
    igusaStratumDim h + igusaStratumCodim n h = n - 1 := by
  simp only [igusaStratumDim_eq, igusaStratumCodim_eq]
  omega

/-- Supersingular dimension `igusaStratumDim 0 = 0`. -/
theorem igusaStratumDim_supersingular : igusaStratumDim 0 = 0 := rfl

/-- Supersingular codimension `igusaStratumCodim n 0 = n - 1`. -/
theorem igusaStratumCodim_supersingular (n : ℕ) : igusaStratumCodim n 0 = n - 1 := by simp

/-- Ordinary dimension `igusaStratumDim (n - 1) = n - 1`. -/
theorem igusaStratumDim_ordinary (n : ℕ) : igusaStratumDim (n - 1) = n - 1 := rfl

/-- Ordinary codimension `igusaStratumCodim n (n - 1) = 0`. -/
theorem igusaStratumCodim_ordinary (n : ℕ) : igusaStratumCodim n (n - 1) = 0 := by simp

/-- Specialization vs. Igusa dimension (`P_{n, h₁} ⪰ P_{n, h₂} ↔ dim(h₁) ≤ dim(h₂)`). -/
theorem newtonDominates_iff_igusaStratumDim_le {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n) :
    NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ↔
      igusaStratumDim h₁ ≤ igusaStratumDim h₂ := by
  rw [newtonDominates_htNewtonPolygon_iff hh₁ hh₂, igusaStratumDim_eq, igusaStratumDim_eq]

/-- Specialization vs. Igusa codimension (`P_{n, h₁} ⪰ P_{n, h₂} ↔ codim(h₂) ≤ codim(h₁)`). -/
theorem newtonDominates_iff_igusaStratumCodim_ge {n h₁ h₂ : ℕ} (hh₁ : h₁ < n) (hh₂ : h₂ < n) :
    NewtonDominates (htNewtonPolygon n h₁) (htNewtonPolygon n h₂) ↔
      igusaStratumCodim n h₂ ≤ igusaStratumCodim n h₁ := by
  rw [newtonDominates_htNewtonPolygon_iff hh₁ hh₂, igusaStratumCodim_eq, igusaStratumCodim_eq]
  omega

/-- Canonical `TauCeti.FiniteSlopeData ℚ` presentation of the Harris–Taylor stratum `(n, h)`. -/
def htSlopePresentation (n h : ℕ) : TauCeti.FiniteSlopeData ℚ where
  start := 0
  initialHeight := 0
  length := n
  slope := htSlopeVec n h
  monotone := monotone_htSlopeVec n h

/-- Simp projection `(htSlopePresentation n h).start = 0`. -/
@[simp] theorem htSlopePresentation_start (n h : ℕ) : (htSlopePresentation n h).start = 0 := rfl

/-- Simp projection `(htSlopePresentation n h).initialHeight = 0`. -/
@[simp] theorem htSlopePresentation_initialHeight (n h : ℕ) :
    (htSlopePresentation n h).initialHeight = 0 := rfl

/-- Simp projection `(htSlopePresentation n h).length = n`. -/
@[simp] theorem htSlopePresentation_length (n h : ℕ) : (htSlopePresentation n h).length = n := rfl

/-- Simp projection `(htSlopePresentation n h).slope = htSlopeVec n h`. -/
@[simp] theorem htSlopePresentation_slope (n h : ℕ) :
    (htSlopePresentation n h).slope = htSlopeVec n h := rfl

/-- Compatibility between `(htSlopePresentation n h).heights` and `htNewtonPolygon n h`. -/
theorem htSlopePresentation_heights_coe (n h : ℕ) (k : Fin (n + 1)) :
    (htSlopePresentation n h).heights k.val = (htNewtonPolygon n h k : WithTop ℚ) := by
  let d : TauCeti.FiniteSlopeData ℚ := ⟨0, 0, n, htSlopeVec n h, monotone_htSlopeVec n h⟩
  change d.heights k.val = (htNewtonPolygon n h k : WithTop ℚ)
  have hadd := d.heights_start_add (Nat.le_of_lt_succ k.isLt)
  dsimp only [d] at hadd ⊢
  rw [zero_add, zero_add, TauCeti.prefixSum_def] at hadd
  rw [hadd, htNewtonPolygon_apply]

/-- Slope multiset of `htSlopePresentation n h` (`h ≤ n`): `h` zeros and `n - h` copies of
`1 / (n - h)`. -/
theorem htSlopePresentation_slopeMultiset {n h : ℕ} (hh : h ≤ n) :
    (htSlopePresentation n h).slopeMultiset =
      Multiset.replicate h 0 + Multiset.replicate (n - h) (1 / ((n - h : ℕ) : ℚ)) := by
  let d : TauCeti.FiniteSlopeData ℚ := ⟨0, 0, n, htSlopeVec n h, monotone_htSlopeVec n h⟩
  change d.slopeMultiset = _
  rcases eq_or_lt_of_le hh with rfl | hlt
  · rw [Nat.sub_self, Multiset.replicate_zero, add_zero]
    refine Multiset.eq_replicate.mpr ⟨by simp [d], fun q hq => ?_⟩
    rw [TauCeti.FiniteSlopeData.mem_slopeMultiset] at hq
    obtain ⟨i, rfl⟩ := hq
    exact htSlopeVec_of_lt i.isLt
  · ext q
    rw [TauCeti.FiniteSlopeData.count_slopeMultiset]
    dsimp only [d]
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    have hsub : 0 < n - h := Nat.sub_pos_of_lt hlt
    have hne : (0 : ℚ) ≠ 1 / ((n - h : ℕ) : ℚ) := ne_of_lt (by positivity)
    by_cases hq0 : q = 0
    · subst hq0
      rw [ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
      exact card_filter_htSlopeVec_eq_zero hlt
    · rw [ite_eq_right (Ne.symm hq0), zero_add]
      by_cases hqc : q = 1 / ((n - h : ℕ) : ℚ)
      · subst hqc
        rw [ite_eq_left rfl]
        have hfilt : (Finset.univ.filter fun i : Fin n =>
            htSlopeVec n h i = 1 / ((n - h : ℕ) : ℚ)) =
              (Finset.univ.filter fun i : Fin n => h ≤ i.val ∧ i.val < n) := by
          ext i
          rw [Finset.mem_filter_univ, Finset.mem_filter_univ, htSlopeVec_def]
          split_ifs with hi
          · exact ⟨fun h => absurd h hne, fun h => absurd h.1 (not_le.mpr hi)⟩
          · simp [not_lt.mp hi, i.isLt]
        rw [hfilt]
        exact card_filter_val_Ico (le_of_lt hlt) le_rfl
      · rw [ite_eq_right (Ne.symm hqc)]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => ?_)
        rw [htSlopeVec_def]
        split_ifs
        · exact Ne.symm hq0
        · exact Ne.symm hqc

/-- Pure Eisenstein polynomial `X ^ c + C π` of connected height `c`. -/
noncomputable def eisensteinModelPoly {R : Type*} [Ring R] (π : R) (c : ℕ) : Polynomial R :=
  Polynomial.X ^ c + Polynomial.C π

/-- Unfolding formula for `eisensteinModelPoly`. -/
@[simp] theorem eisensteinModelPoly_eq {R : Type*} [Ring R] (π : R) (c : ℕ) :
    eisensteinModelPoly π c = Polynomial.X ^ c + Polynomial.C π := rfl

/-- Full Harris–Taylor stratum model polynomial `(X - 1) ^ h * (X ^ (n - h) + C π).reverse`. -/
noncomputable def htStratumPoly {R : Type*} [Ring R] (π : R) (n h : ℕ) : Polynomial R :=
  (Polynomial.X - 1) ^ h * (eisensteinModelPoly π (n - h)).reverse

/-- Simp-normal unfolding formula for `htStratumPoly`. -/
@[simp] theorem htStratumPoly_eq {R : Type*} [Ring R] (π : R) (n h : ℕ) :
    htStratumPoly π n h =
      (Polynomial.X - 1) ^ h * (Polynomial.X ^ (n - h) + Polynomial.C π).reverse := rfl

private lemma nontrivial_of_valuation_eq_one {R : Type*} [Ring R]
    {v : AddValuation R (WithTop ℝ)} {π : R} (hπ : v π = 1) : Nontrivial R :=
  ⟨π, 0, fun hEq => WithTop.top_ne_one (v.map_zero ▸ hEq ▸ hπ)⟩

private lemma monic_X_pow_add_C {R : Type*} [Ring R] (hN : Nontrivial R) (π : R) {c : ℕ}
    (hc : 1 ≤ c) : (Polynomial.X ^ c + Polynomial.C π).Monic := by
  refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow c) ?_
  refine lt_of_le_of_lt Polynomial.degree_C_le ?_
  rw [@Polynomial.degree_X_pow R _ hN c]
  exact_mod_cast hc

private lemma natDegree_X_pow_add_C {R : Type*} [Ring R] (hN : Nontrivial R) (π : R) {c : ℕ}
    (hc : 1 ≤ c) : (Polynomial.X ^ c + Polynomial.C π).natDegree = c := by
  have hdegX : (Polynomial.X ^ c : Polynomial R).natDegree = c :=
    @Polynomial.natDegree_X_pow R _ hN c
  have hlt : (Polynomial.C π).natDegree < (Polynomial.X ^ c : Polynomial R).natDegree := by
    rw [hdegX, Polynomial.natDegree_C]
    exact hc
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdegX]

/-- **Eisenstein Slope Realization (`TauCeti`)**: `(X ^ c + C π).newtonSlopes v` equals `c`
copies of `-(1 / c)` when `1 ≤ c` and `v π = 1`. -/
theorem newtonSlopes_eisensteinModelPoly {R : Type*} [Ring R]
    (v : AddValuation R (WithTop ℝ)) {π : R} (hπ : v π = 1) {c : ℕ} (hc : 1 ≤ c) :
    (eisensteinModelPoly π c).newtonSlopes v = Multiset.replicate c (-(1 / (c : ℝ))) := by
  have hN : Nontrivial R := nontrivial_of_valuation_eq_one hπ
  have hdeg : (eisensteinModelPoly π c).natDegree = c := by
    rw [eisensteinModelPoly_eq]
    exact natDegree_X_pow_add_C hN π hc
  have hmonic : (eisensteinModelPoly π c).Monic := by
    rw [eisensteinModelPoly_eq]
    exact monic_X_pow_add_C hN π hc
  have hlead : v (eisensteinModelPoly π c).leadingCoeff = 0 := by
    rw [hmonic.leadingCoeff, v.map_one]
  have hc_ne : c ≠ 0 := by omega
  have h0 : v ((eisensteinModelPoly π c).coeff 0) = 1 := by
    rw [eisensteinModelPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [ite_eq_right hc_ne.symm, zero_add, Polynomial.coeff_C_zero, hπ]
  have hmem : ∀ k, 0 < k → k < (eisensteinModelPoly π c).natDegree →
      1 ≤ v ((eisensteinModelPoly π c).coeff k) := by
    intro k hk0 hkc
    rw [hdeg] at hkc
    rw [eisensteinModelPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [ite_eq_right (ne_of_lt hkc), Polynomial.coeff_C_of_ne_zero (ne_of_gt hk0)]
    rw [add_zero, v.map_zero]
    exact le_top
  have heis := Polynomial.newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem
  rwa [hdeg, ← one_div] at heis

/-- **Reversed Eisenstein / Lubin–Tate Realization (`TauCeti`)**:
`(eisensteinModelPoly π c).reverse` has `c` finite slopes equal to `+1 / c`. -/
theorem newtonSlopes_reverse_eisensteinModelPoly {R : Type*} [Ring R]
    (v : AddValuation R (WithTop ℝ)) {π : R} (hπ : v π = 1) {c : ℕ} (hc : 1 ≤ c) :
    (eisensteinModelPoly π c).reverse.newtonSlopes v = Multiset.replicate c (1 / (c : ℝ)) := by
  rw [Polynomial.newtonSlopes_reverse, newtonSlopes_eisensteinModelPoly v hπ hc]
  rw [Multiset.map_replicate, neg_neg]

/-- **Full Harris–Taylor Stratum Realization (`TauCeti`)**: for `h < n` and `v π = 1`,
`htStratumPoly π n h` has `Polynomial.newtonSlopes` equal to `h` slopes `0` plus `n - h` slopes
`1 / (n - h)`. -/
theorem newtonSlopes_htStratumPoly {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) {π : R} (hπ : v π = 1) {n h : ℕ} (hh : h < n) :
    (htStratumPoly π n h).newtonSlopes v =
      Multiset.replicate h (0 : ℝ) + Multiset.replicate (n - h) (1 / ((n - h : ℕ) : ℝ)) := by
  have hN : Nontrivial R := nontrivial_of_valuation_eq_one hπ
  have hc : 1 ≤ n - h := by omega
  have hX1_eq : (Polynomial.X - (1 : Polynomial R)) = Polynomial.X - Polynomial.C (1 : R) := by
    simp
  have hmonX : ((Polynomial.X - (1 : Polynomial R)) ^ h).Monic := by
    rw [hX1_eq]
    exact (Polynomial.monic_X_sub_C (1 : R)).pow h
  have hne_et : ((Polynomial.X - (1 : Polynomial R)) ^ h).newtonPolygon v ≠ ⊤ :=
    hmonX.newtonPolygon_ne_top v
  have hmon_eis : (eisensteinModelPoly π (n - h)).Monic := by
    rw [eisensteinModelPoly_eq]
    exact monic_X_pow_add_C hN π hc
  have hrev_zero : ((eisensteinModelPoly π (n - h)).reverse).coeff 0 = 1 := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, ← Polynomial.leadingCoeff]
    exact hmon_eis.leadingCoeff
  have hne_conn : ((eisensteinModelPoly π (n - h)).reverse).newtonPolygon v ≠ ⊤ := by
    intro htop
    have h0 := congrFun htop 0
    rw [Polynomial.newtonPolygon_apply_zero, hrev_zero, v.map_one] at h0
    exact WithTop.zero_ne_top h0
  have hslopes_et :
      ((Polynomial.X - (1 : Polynomial R)) ^ h).newtonSlopes v = Multiset.replicate h (0 : ℝ) := by
    have hprod : ((Polynomial.X - (1 : Polynomial R)) ^ h) =
        ∏ _i ∈ Finset.range h, (Polynomial.X - Polynomial.C (1 : R)) := by
      rw [Finset.prod_const, Finset.card_range, ← hX1_eq]
    rw [hprod, Polynomial.newtonSlopes_prod v (Finset.range h) _ (fun _ _ =>
      (Polynomial.monic_X_sub_C (1 : R)).newtonPolygon_ne_top v)]
    have hone_ne_top : v (1 : R) ≠ ⊤ := by
      rw [v.map_one]
      exact WithTop.zero_ne_top
    have hlin : (Polynomial.X - Polynomial.C (1 : R)).newtonSlopes v = {(0 : ℝ)} := by
      rw [Polynomial.newtonSlopes_X_sub_C v hone_ne_top, v.map_one, WithTop.untop₀_zero, neg_zero]
    rw [Finset.sum_const, Finset.card_range, hlin, Multiset.nsmul_singleton]
  have hdef : htStratumPoly π n h =
      ((Polynomial.X - (1 : Polynomial R)) ^ h) * (eisensteinModelPoly π (n - h)).reverse := rfl
  rw [hdef, Polynomial.newtonSlopes_mul _ _ v hne_et hne_conn, hslopes_et]
  rw [newtonSlopes_reverse_eisensteinModelPoly v hπ hc]

/-- Concrete `X`-adic trailing-degree additive valuation on `Polynomial ℚ` (`v X = 1`). -/
noncomputable def polyTrailingValuation : AddValuation (Polynomial ℚ) (WithTop ℝ) :=
  AddValuation.of
    (fun f : Polynomial ℚ => if f = 0 then ⊤ else ((f.natTrailingDegree : ℝ) : WithTop ℝ))
    (ite_eq_left rfl) (by simp)
    (fun f g => by
      by_cases hfg : f + g = 0
      · rw [ite_eq_left hfg]
        exact le_top
      · rw [ite_eq_right hfg]
        by_cases hf : f = 0
        · subst hf
          rw [zero_add, ite_eq_left rfl, min_top_left, ite_eq_right (zero_add g ▸ hfg)]
        · by_cases hg : g = 0
          · subst hg
            rw [add_zero, ite_eq_left rfl, min_top_right, ite_eq_right (add_zero f ▸ hfg)]
          · rw [ite_eq_right hf, ite_eq_right hg, ← WithTop.coe_min, WithTop.coe_le_coe]
            have hle_deg : min f.natTrailingDegree g.natTrailingDegree ≤
                (f + g).natTrailingDegree := by
              refine Polynomial.le_natTrailingDegree hfg fun m hm => ?_
              rw [Polynomial.coeff_add]
              rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
                (lt_of_lt_of_le hm (min_le_left _ _))]
              rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
                (lt_of_lt_of_le hm (min_le_right _ _))]
              exact add_zero 0
            exact_mod_cast hle_deg)
    (fun f g => by
      by_cases hf : f = 0
      · subst hf
        simp
      · by_cases hg : g = 0
        · subst hg
          simp
        · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
          rw [ite_eq_right hfg, ite_eq_right hf, ite_eq_right hg]
          rw [Polynomial.natTrailingDegree_mul hf hg, Nat.cast_add, WithTop.coe_add])

/-- Evaluation formula for `polyTrailingValuation`. -/
theorem polyTrailingValuation_apply (f : Polynomial ℚ) :
    polyTrailingValuation f = if f = 0 then ⊤ else ((f.natTrailingDegree : ℝ) : WithTop ℝ) := rfl

/-- Unconditional uniformizer identity `polyTrailingValuation X = 1`. -/
@[simp] theorem polyTrailingValuation_X :
    polyTrailingValuation (Polynomial.X : Polynomial ℚ) = 1 := by
  rw [polyTrailingValuation_apply, ite_eq_right Polynomial.X_ne_zero]
  rw [Polynomial.natTrailingDegree_X]
  norm_num

/-- Unconditional `0`-axiom polynomial realization of every Harris–Taylor stratum `h < n` over
`(Polynomial ℚ, polyTrailingValuation)`. -/
theorem newtonSlopes_htStratumPoly_X {n h : ℕ} (hh : h < n) :
    (htStratumPoly (Polynomial.X : Polynomial ℚ) n h).newtonSlopes polyTrailingValuation =
      Multiset.replicate h (0 : ℝ) + Multiset.replicate (n - h) (1 / ((n - h : ℕ) : ℝ)) :=
  newtonSlopes_htStratumPoly polyTrailingValuation polyTrailingValuation_X hh

/-! ### 7. Concrete $n = 3$ and $n = 4$ Strata Witnesses and Chains -/

private lemma ext_fin3 {u v : Fin 3 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  funext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma ext_fin4 {u v : Fin 4 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- Supersingular slope vector for `n = 3, h = 0`: `(1 / 3, 1 / 3, 1 / 3)`. -/
theorem htSlopeVec_three_zero : htSlopeVec 3 0 = ![1 / 3, 1 / 3, 1 / 3] :=
  ext_fin3 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
    (by norm_num [htSlopeVec_def])

/-- Intermediate slope vector for `n = 3, h = 1`: `(0, 1 / 2, 1 / 2)`. -/
theorem htSlopeVec_three_one : htSlopeVec 3 1 = ![0, 1 / 2, 1 / 2] :=
  ext_fin3 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
    (by norm_num [htSlopeVec_def])

/-- Ordinary slope vector for `n = 3, h = 2`: `(0, 0, 1)`. -/
theorem htSlopeVec_three_two : htSlopeVec 3 2 = ![0, 0, 1] :=
  ext_fin3 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
    (by norm_num [htSlopeVec_def])

/-- Supersingular Newton polygon for `n = 3, h = 0`: `(0, 1 / 3, 2 / 3, 1)`. -/
theorem htNewtonPolygon_three_zero : htNewtonPolygon 3 0 = ![0, 1 / 3, 2 / 3, 1] := by
  rw [funext (htNewtonPolygon_eq_ite 3 0)]
  exact ext_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Intermediate Newton polygon for `n = 3, h = 1`: `(0, 0, 1 / 2, 1)`. -/
theorem htNewtonPolygon_three_one : htNewtonPolygon 3 1 = ![0, 0, 1 / 2, 1] := by
  rw [funext (htNewtonPolygon_eq_ite 3 1)]
  exact ext_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Ordinary Newton polygon for `n = 3, h = 2`: `(0, 0, 0, 1)`. -/
theorem htNewtonPolygon_three_two : htNewtonPolygon 3 2 = ![0, 0, 0, 1] := by
  rw [funext (htNewtonPolygon_eq_ite 3 2)]
  exact ext_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strict `3`-strata specialization chain `P_{3, 0} ≻ P_{3, 1} ≻ P_{3, 2}`. -/
theorem newtonDominates_three_strict_chain :
    NewtonDominates (htNewtonPolygon 3 0) (htNewtonPolygon 3 1) ∧
      htNewtonPolygon 3 0 ≠ htNewtonPolygon 3 1 ∧
      NewtonDominates (htNewtonPolygon 3 1) (htNewtonPolygon 3 2) ∧
      htNewtonPolygon 3 1 ≠ htNewtonPolygon 3 2 := by
  have h01 := (strict_newtonDominates_htNewtonPolygon_iff (n := 3) (h₁ := 0) (h₂ := 1)
    (by omega) (by omega)).mpr (by omega)
  have h12 := (strict_newtonDominates_htNewtonPolygon_iff (n := 3) (h₁ := 1) (h₂ := 2)
    (by omega) (by omega)).mpr (by omega)
  exact ⟨h01.1, h01.2, h12.1, h12.2⟩

/-- Concrete slope vectors of all four Harris–Taylor strata in height `n = 4`. -/
theorem htSlopeVec_four_witnesses :
    htSlopeVec 4 0 = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] ∧
      htSlopeVec 4 1 = ![0, 1 / 3, 1 / 3, 1 / 3] ∧
      htSlopeVec 4 2 = ![0, 0, 1 / 2, 1 / 2] ∧
      htSlopeVec 4 3 = ![0, 0, 0, 1] :=
  ⟨ext_fin4 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
      (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def]),
    ext_fin4 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
      (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def]),
    ext_fin4 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
      (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def]),
    ext_fin4 (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])
      (by norm_num [htSlopeVec_def]) (by norm_num [htSlopeVec_def])⟩

/-- Strict `4`-strata specialization chain `P_{4, 0} ≻ P_{4, 1} ≻ P_{4, 2} ≻ P_{4, 3}`. -/
theorem newtonDominates_four_strict_chain :
    NewtonDominates (htNewtonPolygon 4 0) (htNewtonPolygon 4 1) ∧
      htNewtonPolygon 4 0 ≠ htNewtonPolygon 4 1 ∧
      NewtonDominates (htNewtonPolygon 4 1) (htNewtonPolygon 4 2) ∧
      htNewtonPolygon 4 1 ≠ htNewtonPolygon 4 2 ∧
      NewtonDominates (htNewtonPolygon 4 2) (htNewtonPolygon 4 3) ∧
      htNewtonPolygon 4 2 ≠ htNewtonPolygon 4 3 := by
  have h01 := (strict_newtonDominates_htNewtonPolygon_iff (n := 4) (h₁ := 0) (h₂ := 1)
    (by omega) (by omega)).mpr (by omega)
  have h12 := (strict_newtonDominates_htNewtonPolygon_iff (n := 4) (h₁ := 1) (h₂ := 2)
    (by omega) (by omega)).mpr (by omega)
  have h23 := (strict_newtonDominates_htNewtonPolygon_iff (n := 4) (h₁ := 2) (h₂ := 3)
    (by omega) (by omega)).mpr (by omega)
  exact ⟨h01.1, h01.2, h12.1, h12.2, h23.1, h23.2⟩

/-! ### 8. Higher Hodge-Weight Sharpness Counterexample ($d = 2$, $n = 6$) -/

/-- First weight-`2` height-`6` slope vector `(1/4, 1/4, 1/4, 1/4, 1/2, 1/2)`. -/
def siegelCrossSlopeA : Fin 6 → ℚ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 2, 1 / 2]

/-- Simp-normal unfolding formula for `siegelCrossSlopeA`. -/
@[simp] theorem siegelCrossSlopeA_apply (i : Fin 6) :
    siegelCrossSlopeA i =
      ![(4 : ℚ)⁻¹, (4 : ℚ)⁻¹, (4 : ℚ)⁻¹, (4 : ℚ)⁻¹, (2 : ℚ)⁻¹, (2 : ℚ)⁻¹] i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · norm_num [siegelCrossSlopeA]
  · norm_num [siegelCrossSlopeA]
  · norm_num [siegelCrossSlopeA]
  · norm_num [siegelCrossSlopeA]
  · norm_num [siegelCrossSlopeA]
  · norm_num [siegelCrossSlopeA]
  · omega

/-- Second weight-`2` height-`6` slope vector `(0, 2/5, 2/5, 2/5, 2/5, 2/5)`. -/
def siegelCrossSlopeB : Fin 6 → ℚ := ![0, 2 / 5, 2 / 5, 2 / 5, 2 / 5, 2 / 5]

/-- Simp-normal unfolding formula for `siegelCrossSlopeB`. -/
@[simp] theorem siegelCrossSlopeB_apply (i : Fin 6) :
    siegelCrossSlopeB i = ![0, 2 / 5, 2 / 5, 2 / 5, 2 / 5, 2 / 5] i := rfl

private lemma polygonOfSlopes_fin6_eq {lam : Fin 6 → ℚ} {v : Fin 7 → ℚ}
    (h : ∀ k : Fin 7, (∑ i : Fin 6, if i.val < k.val then lam i else 0) = v k) :
    polygonOfSlopes lam = v := by
  funext k
  rw [polygonOfSlopes_apply, Finset.sum_filter]
  exact h k

private lemma polygonOfSlopes_siegelCrossSlopeA_eq :
    polygonOfSlopes siegelCrossSlopeA = ![0, 1 / 4, 1 / 2, 3 / 4, 1, 3 / 2, 2] := by
  refine polygonOfSlopes_fin6_eq fun k => ?_
  rw [Fin.sum_univ_six]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | m, hm⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · omega

private lemma polygonOfSlopes_siegelCrossSlopeB_eq :
    polygonOfSlopes siegelCrossSlopeB = ![0, 0, 2 / 5, 4 / 5, 6 / 5, 8 / 5, 2] := by
  refine polygonOfSlopes_fin6_eq fun k => ?_
  rw [Fin.sum_univ_six]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | m, hm⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · omega

private lemma not_isBreakpoint_of_eq {lam : Fin 6 → ℚ} {k : Fin 7}
    (hk0 : k.val ≠ 0) (hk6 : k.val ≠ 6)
    (heq : ∀ (h₀ : 0 < k.val) (h₁ : k.val < 6),
      ¬ lam ⟨k.val - 1, by omega⟩ < lam ⟨k.val, h₁⟩) : ¬ IsBreakpoint lam k := by
  rintro (h0 | h6 | ⟨h₀, h₁, hlt⟩)
  · exact hk0 h0
  · exact hk6 h6
  · exact heq h₀ h₁ hlt

/-- Interior slope-jump `IsBreakpoint` witness on `htSlopeVec 3 1` at `k = 1`. -/
theorem isBreakpoint_htSlopeVec_three_one :
    IsBreakpoint (htSlopeVec 3 1) ⟨1, by decide⟩ :=
  Or.inr (Or.inr ⟨by decide, by decide, by norm_num⟩)

/-- Interior slope-jump `IsBreakpoint` witness on `siegelCrossSlopeA` at `k = 4`. -/
theorem isBreakpoint_siegelCrossSlopeA_four :
    IsBreakpoint siegelCrossSlopeA ⟨4, by decide⟩ :=
  Or.inr (Or.inr ⟨by decide, by decide, by norm_num⟩)

/-- Breakpoint integrality of `siegelCrossSlopeA` (`{0, 4, 6}` with heights `0, 1, 2`). -/
theorem isBreakpointIntegral_siegelCrossSlopeA : IsBreakpointIntegral siegelCrossSlopeA := by
  intro k hk
  rw [polygonOfSlopes_siegelCrossSlopeA_eq]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | m, hm⟩
  · exact ⟨0, by norm_num⟩
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact ⟨1, by norm_num⟩
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact ⟨2, by norm_num⟩
  · omega

/-- Breakpoint integrality of `siegelCrossSlopeB` (`{0, 1, 6}` with heights `0, 0, 2`). -/
theorem isBreakpointIntegral_siegelCrossSlopeB : IsBreakpointIntegral siegelCrossSlopeB := by
  intro k hk
  rw [polygonOfSlopes_siegelCrossSlopeB_eq]
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | m, hm⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact False.elim (not_isBreakpoint_of_eq (by simp) (by simp) (by norm_num) hk)
  · exact ⟨2, by norm_num⟩
  · omega

private lemma admissible_fin6_of_checks {lam : Fin 6 → ℚ}
    (hstep : ∀ i : Fin 5, lam i.castSucc ≤ lam i.succ)
    (hbds : ∀ i : Fin 6, 0 ≤ lam i ∧ lam i ≤ 1)
    (hsum : lam 0 + lam 1 + lam 2 + lam 3 + lam 4 + lam 5 = 2)
    (hbp : IsBreakpointIntegral lam) : IsAdmissibleBTSlopeVec 6 2 lam := by
  refine ⟨Fin.monotone_iff_le_succ.mpr hstep, hbds, ?_, hbp⟩
  rw [Fin.sum_univ_six, hsum]
  norm_num

/-- Admissibility of `siegelCrossSlopeA` in height `6` and Hodge weight `2`. -/
theorem isAdmissibleBTSlopeVec_siegelCrossSlopeA :
    IsAdmissibleBTSlopeVec 6 2 siegelCrossSlopeA := by
  refine admissible_fin6_of_checks (fun i => ?_) (fun i => ?_) (by norm_num)
    isBreakpointIntegral_siegelCrossSlopeA
  · rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega

/-- Admissibility of `siegelCrossSlopeB` in height `6` and Hodge weight `2`. -/
theorem isAdmissibleBTSlopeVec_siegelCrossSlopeB :
    IsAdmissibleBTSlopeVec 6 2 siegelCrossSlopeB := by
  refine admissible_fin6_of_checks (fun i => ?_) (fun i => ?_) (by norm_num)
    isBreakpointIntegral_siegelCrossSlopeB
  · rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega

/-- Crossing at `k = 4`: `P_A(4) = 1 < 6 / 5 = P_B(4)`, so `¬ NewtonDominates P_A P_B`. -/
theorem not_newtonDominates_siegelCross_AB :
    ¬ NewtonDominates (polygonOfSlopes siegelCrossSlopeA)
        (polygonOfSlopes siegelCrossSlopeB) := by
  intro hdom
  have hk4 := hdom.2 ⟨4, by omega⟩
  rw [polygonOfSlopes_siegelCrossSlopeA_eq, polygonOfSlopes_siegelCrossSlopeB_eq] at hk4
  norm_num at hk4

/-- Crossing at `k = 1`: `P_B(1) = 0 < 1 / 4 = P_A(1)`, so `¬ NewtonDominates P_B P_A`. -/
theorem not_newtonDominates_siegelCross_BA :
    ¬ NewtonDominates (polygonOfSlopes siegelCrossSlopeB)
        (polygonOfSlopes siegelCrossSlopeA) := by
  intro hdom
  have hk1 := hdom.2 ⟨1, by omega⟩
  rw [polygonOfSlopes_siegelCrossSlopeA_eq, polygonOfSlopes_siegelCrossSlopeB_eq] at hk1
  norm_num at hk1

/-- **Sharpness of Hodge Weight $1$**: in Hodge weight `d = 2` and height `n = 6`, there exist
two admissible Barsotti–Tate Newton polygons that cross strictly and are incomparable under
`NewtonDominates`. -/
theorem exists_incomparable_admissibleBTSlopeVec_weight_two :
    ∃ lam₁ lam₂ : Fin 6 → ℚ,
      IsAdmissibleBTSlopeVec 6 2 lam₁ ∧ IsAdmissibleBTSlopeVec 6 2 lam₂ ∧
        ¬ NewtonDominates (polygonOfSlopes lam₁) (polygonOfSlopes lam₂) ∧
        ¬ NewtonDominates (polygonOfSlopes lam₂) (polygonOfSlopes lam₁) :=
  ⟨siegelCrossSlopeA, siegelCrossSlopeB,
    isAdmissibleBTSlopeVec_siegelCrossSlopeA, isAdmissibleBTSlopeVec_siegelCrossSlopeB,
    not_newtonDominates_siegelCross_AB, not_newtonDominates_siegelCross_BA⟩

end ShimuraVarieties.NewtonOortStrata
