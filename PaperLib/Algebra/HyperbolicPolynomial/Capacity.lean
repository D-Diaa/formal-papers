module

public import PaperLib.Algebra.HyperbolicPolynomial.Garding

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Polynomial Capacity, Doubly-Stochastic Scaling, and Gurvits's Main Inequality

This module develops subset degree (`MvPolynomial.subsetDegree`), nonnegative and strictly positive
homogeneous polynomial cones (`MvPolynomial.HasNonnegHomogCoeffs`,
`MvPolynomial.HasPosHomogCoeffs`),
doubly-stochastic homogeneous polynomials (`MvPolynomial.IsDoublyStochasticHomog`), index-agnostic
homogeneous capacity (`MvPolynomial.homogCapacity`) bridged definitionally on `Fin m` to
`MvPolynomial.polyCapacity`, unit-product capacity characterization, capacity `1` for
doubly-stochastic homogeneous polynomials, compact minimizer attainment and doubly-stochastic
positive coordinate scaling on `HasPosHomogCoeffs`, the Van der Waerden constant (`Real.vdwConst`)
and Gurvits factor (`Real.gurvitsFactor`) with strict monotonicity, Gurvits's one-step boundary
derivative capacity bound, and Gurvits's refined degree-aware permanent-type mixed-derivative
inequality.

## Main declarations

- `MvPolynomial.subsetDegree`, `MvPolynomial.HasNonnegHomogCoeffs`,
  `MvPolynomial.HasPosHomogCoeffs`, `MvPolynomial.IsDoublyStochasticHomog`: subset rank,
  homogeneous positivity cones, and doubly-stochastic homogeneous polynomials.
- `MvPolynomial.homogCapacity`, `MvPolynomial.homogCapacity_fin_eq_polyCapacity`,
  `MvPolynomial.homogCapacity_eq_sInf_prod_eq_one`,
  `MvPolynomial.IsDoublyStochasticHomog.homogCapacity_eq_one`,
  `MvPolynomial.HasPosHomogCoeffs.exists_pos_scaling_isDoublyStochasticHomog`: polynomial capacity,
  unit-product formula, doubly-stochastic capacity `1`, and positive scaling to doubly-stochastic
  form.
- `Real.vdwConst`, `Real.gurvitsFactor`, `Real.gurvitsFactor_antitone`,
  `Real.gurvitsFactor_strictAntiOn_Ici_one`, `Real.prod_gurvitsFactor_Icc_eq_vdwConst`: Van der
  Waerden constants and Gurvits factors.
- `MvPolynomial.homogCapacity_pderivZeroAt_ge_gurvitsFactor_mul`,
  `MvPolynomial.coeff_ones_ge_prod_gurvitsFactor_mul_polyCapacity`,
  `MvPolynomial.coeff_ones_ge_vdwConst_mul_polyCapacity`: Gurvits's one-step capacity inequality,
  degree-refined mixed-derivative lower bound, and Van der Waerden capacity bound.
-/

public section

noncomputable section

open Filter Finset Set Topology

/-! ### 1. Van der Waerden constants (`Real.vdwConst`) and Gurvits factors (`Real.gurvitsFactor`) -/

namespace Real

/-- The *Van der Waerden constant* `vdw(k) = k! / k^k` (`vdw(0) = 1`). -/
def vdwConst (k : ℕ) : ℝ :=
  (k.factorial : ℝ) / (k : ℝ) ^ k

/-- Unfolding identity for `Real.vdwConst`. -/
theorem vdwConst_def (k : ℕ) : vdwConst k = (k.factorial : ℝ) / (k : ℝ) ^ k := by rfl

/-- At `k = 0`, the van der Waerden constant `vdwConst 0` equals `1`. -/
@[simp]
theorem vdwConst_zero : vdwConst 0 = 1 := by simp [vdwConst_def]

/-- At `k = 1`, the van der Waerden constant `vdwConst 1` equals `1`. -/
@[simp]
theorem vdwConst_one : vdwConst 1 = 1 := by simp [vdwConst_def]

/-- The van der Waerden constant `vdwConst k = k! / k ^ k` is strictly positive for all `k`. -/
theorem vdwConst_pos (k : ℕ) : 0 < vdwConst k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [vdwConst_def]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hk_pos k)

/-- *Gurvits's factor* `G(k) = ((k - 1) / k) ^ (k - 1)` for `k ≥ 1` (with `G(0) = 1` and
`G(1) = 1`). -/
def gurvitsFactor (k : ℕ) : ℝ :=
  if k = 0 then 1 else (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1)

/-- Unfolding identity for `Real.gurvitsFactor`. -/
theorem gurvitsFactor_def (k : ℕ) :
    gurvitsFactor k = if k = 0 then 1 else (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) := by rfl

/-- At `k = 0`, the Gurvits factor `gurvitsFactor 0` equals `1`. -/
@[simp]
theorem gurvitsFactor_zero : gurvitsFactor 0 = 1 := by simp [gurvitsFactor_def]

/-- At `k = 1`, the Gurvits factor `gurvitsFactor 1` equals `1`. -/
@[simp]
theorem gurvitsFactor_one : gurvitsFactor 1 = 1 := by simp [gurvitsFactor_def]

/-- Formula for `gurvitsFactor (m + 1)` as `(m / (m + 1)) ^ m`. -/
theorem gurvitsFactor_succ (m : ℕ) :
    gurvitsFactor (m + 1) = ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
  simp [gurvitsFactor_def]

/-- For `1 ≤ k`, `gurvitsFactor k` equals `((k - 1) / k) ^ (k - 1)`. -/
theorem gurvitsFactor_of_pos {k : ℕ} (hk : 1 ≤ k) :
    gurvitsFactor k = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [gurvitsFactor_def, hk0]

/-- The Gurvits factor `gurvitsFactor k` is strictly positive for every `k : ℕ`. -/
theorem gurvitsFactor_pos (k : ℕ) : 0 < gurvitsFactor k := by
  rcases k with _ | _ | m
  · simp
  · simp
  · rw [gurvitsFactor_succ]
    positivity

/-- The Gurvits factor `gurvitsFactor k` is at most `1` for every `k : ℕ`. -/
theorem gurvitsFactor_le_one (k : ℕ) : gurvitsFactor k ≤ 1 := by
  rcases k with _ | _ | m
  · simp
  · simp
  · rw [gurvitsFactor_succ]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact Nat.cast_le.mpr (Nat.le_succ _)

/-- For `2 ≤ k`, the Gurvits factor `gurvitsFactor k` is strictly less than `1`. -/
theorem gurvitsFactor_lt_one_of_two_le {k : ℕ} (hk : 2 ≤ k) : gurvitsFactor k < 1 := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rw [gurvitsFactor_succ]
    refine pow_lt_one₀ (by positivity) ?_ (by omega)
    rw [div_lt_one (by positivity)]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

/-- Ratio identity `gurvitsFactor k = vdwConst k / vdwConst (k - 1)` for `k ≥ 1`. -/
theorem gurvitsFactor_eq_vdwConst_div {k : ℕ} (hk : 1 ≤ k) :
    gurvitsFactor k = vdwConst k / vdwConst (k - 1) := by
  rcases k with _ | m
  · omega
  · rcases m with _ | m
    · simp
    · rw [gurvitsFactor_succ, vdwConst_def, vdwConst_def, Nat.add_sub_cancel]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((m + 1 + 1).factorial : ℝ) =
          ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hpow : ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1) =
          ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1) := pow_succ' _ _
      have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac, hpow, div_pow]
      field_simp [hm1, hm2, hfac_ne]

/-- Telescoping product `∏ i ∈ range n, gurvitsFactor (i + 1) = vdwConst n`. -/
theorem prod_gurvitsFactor_range_eq_vdwConst (n : ℕ) :
    (∏ i ∈ range n, gurvitsFactor (i + 1)) = vdwConst n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, gurvitsFactor_eq_vdwConst_div (Nat.succ_pos m)]
    simp [Nat.succ_eq_add_one, mul_div_cancel₀ _ (vdwConst_pos m).ne']

/-- Telescoping product `∏ k ∈ Finset.Icc 1 n, gurvitsFactor k = vdwConst n`. -/
theorem prod_gurvitsFactor_Icc_eq_vdwConst (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, gurvitsFactor k) = vdwConst n := by
  rw [← prod_gurvitsFactor_range_eq_vdwConst]
  refine prod_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
  · intro k hk; rw [Finset.mem_Icc] at hk
    rw [Nat.sub_add_cancel hk.1]

private lemma gurvitsFactor_succ_gt_succ_succ (n : ℕ) :
    gurvitsFactor (n + 2) < gurvitsFactor (n + 1) := by
  rcases n with _ | m
  · norm_num [gurvitsFactor_def]
  · set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hinv_lt : (((k : ℝ) + 1) / (k : ℝ)) ^ k < (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) := by
      set x : ℝ := -(1 / ((k : ℝ) + 1) ^ 2)
      have hx_gt : -1 < x := by
        dsimp [x]
        have h1 : (1 : ℝ) < ((k : ℝ) + 1) ^ 2 := by nlinarith
        have hdiv : 1 / ((k : ℝ) + 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr h1
        linarith
      have hbern_le : 1 + (k : ℝ) * x ≤ (1 + x) ^ k :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) k
      have hfactor : 1 + x =
          (((k : ℝ) + 2) / ((k : ℝ) + 1)) / (((k : ℝ) + 1) / (k : ℝ)) := by
        dsimp [x]; field_simp; ring
      rw [hfactor, div_pow] at hbern_le
      have hstrict_lhs : 1 < (((k : ℝ) + 2) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * x) := by
        have hdiff : (((k : ℝ) + 2) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * x) - 1 =
            1 / ((k : ℝ) + 1) ^ 3 := by dsimp [x]; field_simp; ring
        have hpos3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 3 := by positivity
        linarith
      have hlt_mul := lt_of_lt_of_le hstrict_lhs
        (mul_le_mul_of_nonneg_left hbern_le (by positivity))
      rw [mul_div_assoc', ← pow_succ', one_lt_div (by positivity)] at hlt_mul
      exact hlt_mul
    have hrec1 : gurvitsFactor (k + 1) = ((((k : ℝ) + 1) / (k : ℝ)) ^ k)⁻¹ := by
      rw [gurvitsFactor_succ, ← inv_pow, inv_div]; push_cast; rfl
    have hrec2 : gurvitsFactor (k + 2) = ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1))⁻¹ := by
      change gurvitsFactor ((k + 1) + 1) = _
      rw [gurvitsFactor_succ, ← inv_pow, inv_div]; push_cast; ring_nf
    rw [hrec1, hrec2]
    exact inv_strictAnti₀ (by positivity) hinv_lt

/-- `Real.gurvitsFactor` is strictly decreasing on `{k : ℕ | 1 ≤ k}`. -/
theorem gurvitsFactor_strictAntiOn_Ici_one : StrictAntiOn gurvitsFactor (Set.Ici 1) := by
  intro a ha b hb hab
  replace ha : 1 ≤ a := ha
  have hba : ∃ d : ℕ, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  rcases hba with ⟨d, rfl⟩
  induction d with
  | zero =>
    rcases a with _ | m
    · omega
    · simpa [Nat.add_assoc] using gurvitsFactor_succ_gt_succ_succ m
  | succ d ih =>
    have hstep : gurvitsFactor (a + (d + 1 + 1)) < gurvitsFactor (a + (d + 1)) := by
      rcases a with _ | m
      · omega
      · have heq1 : m + 1 + (d + 1 + 1) = (m + d + 1) + 2 := by omega
        have heq2 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
        rw [heq1, heq2]
        exact gurvitsFactor_succ_gt_succ_succ (m + d + 1)
    exact hstep.trans (ih (Set.mem_Ici.mpr (by omega)) (by omega))

/-- `Real.gurvitsFactor` is antitone on all of `ℕ`. -/
theorem gurvitsFactor_antitone : Antitone gurvitsFactor := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases eq_or_ne a 0 with rfl | ha0
    · simpa using gurvitsFactor_le_one b
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      exact (gurvitsFactor_strictAntiOn_Ici_one ha1 (ha1.trans hab) hlt).le

end Real

/-! ### 2. Subset degree, homogeneous positivity cones, and doubly-stochastic polynomials -/

namespace MvPolynomial

/-- Total degree $\mathrm{Rank}_p(S)$ of `p : MvPolynomial ι R` in a subset of variables
`S : Finset ι`. -/
def subsetDegree {ι R : Type*} [CommSemiring R] (S : Finset ι) (p : MvPolynomial ι R) : ℕ :=
  p.support.sup fun s ↦ ∑ i ∈ S, s i

/-- Unfolding identity for `MvPolynomial.subsetDegree`. -/
theorem subsetDegree_def {ι R : Type*} [CommSemiring R] (S : Finset ι) (p : MvPolynomial ι R) :
    subsetDegree S p = p.support.sup fun s ↦ ∑ i ∈ S, s i := by rfl

/-- The subset degree of the zero polynomial is `0`. -/
@[simp]
theorem subsetDegree_zero {ι R : Type*} [CommSemiring R] (S : Finset ι) :
    subsetDegree S (0 : MvPolynomial ι R) = 0 := by
  simp [subsetDegree_def]

/-- The subset degree of any polynomial with respect to the empty variable set is `0`. -/
@[simp]
theorem subsetDegree_empty {ι R : Type*} [CommSemiring R] (p : MvPolynomial ι R) :
    subsetDegree (∅ : Finset ι) p = 0 := by
  simp [subsetDegree_def]

/-- The subset degree with respect to a singleton `{k}` equals `MvPolynomial.degreeOf k`. -/
@[simp]
theorem subsetDegree_singleton {ι R : Type*} [CommSemiring R] (k : ι) (p : MvPolynomial ι R) :
    subsetDegree ({k} : Finset ι) p = p.degreeOf k := by
  rw [subsetDegree_def, degreeOf_eq_sup]
  simp

/-- Subset degree `subsetDegree S p` is monotone with respect to the variable subset `S`. -/
theorem subsetDegree_mono {ι R : Type*} [CommSemiring R] {S T : Finset ι} (hST : S ⊆ T)
    (p : MvPolynomial ι R) : subsetDegree S p ≤ subsetDegree T p := by
  rw [subsetDegree_def, subsetDegree_def]
  exact Finset.sup_mono_fun fun s _ ↦
    sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ Nat.zero_le _

/-- For a degree-`n` homogeneous polynomial `p`, `subsetDegree S p ≤ n`. -/
theorem IsHomogeneous.subsetDegree_le {ι R : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) (S : Finset ι) :
    subsetDegree S p ≤ n := by
  classical
  rw [subsetDegree_def, Finset.sup_le_iff]
  intro s hs
  have hdeg : ∑ i ∈ s.support, s i = n := (hp.degree_eq_sum_deg_support hs).symm
  calc ∑ i ∈ S, s i
      = ∑ i ∈ S ∩ s.support, s i := by
        symm; refine sum_subset inter_subset_left fun i hi hnot ↦ ?_
        rw [Finset.mem_inter, not_and] at hnot
        exact Finsupp.notMem_support_iff.mp (hnot hi)
    _ ≤ ∑ i ∈ s.support, s i :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.zero_le _
    _ = n := hdeg

/-- For a degree-`n` homogeneous polynomial `p`, `p.degreeOf k ≤ n`. -/
theorem IsHomogeneous.degreeOf_le {ι R : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ι) :
    p.degreeOf k ≤ n := by
  classical
  rw [← subsetDegree_singleton]
  exact hp.subsetDegree_le {k}

/-- Nonnegative homogeneous polynomial cone $\mathrm{Hom}_{+}(\iota, n)$: `p` is homogeneous of
degree `n` and all coefficients of `p` are nonnegative. -/
def HasNonnegHomogCoeffs {ι : Type*} (n : ℕ) (p : MvPolynomial ι ℝ) : Prop :=
  p.IsHomogeneous n ∧ ∀ s : ι →₀ ℕ, 0 ≤ p.coeff s

/-- Unfolding characterization of `MvPolynomial.HasNonnegHomogCoeffs`. -/
theorem hasNonnegHomogCoeffs_def {ι : Type*} (n : ℕ) (p : MvPolynomial ι ℝ) :
    p.HasNonnegHomogCoeffs n = (p.IsHomogeneous n ∧ ∀ s : ι →₀ ℕ, 0 ≤ p.coeff s) := by rfl

/-- Strictly positive homogeneous polynomial cone $\mathrm{Hom}_{++}(\iota, n)$: `p` is homogeneous
of degree `n` and every degree-`n` monomial has strictly positive coefficient. -/
def HasPosHomogCoeffs {ι : Type*} (n : ℕ) (p : MvPolynomial ι ℝ) : Prop :=
  p.IsHomogeneous n ∧ ∀ s : ι →₀ ℕ, (s.sum fun _ k ↦ k) = n → 0 < p.coeff s

/-- Unfolding identity for `MvPolynomial.HasPosHomogCoeffs`. -/
theorem hasPosHomogCoeffs_def {ι : Type*} (n : ℕ) (p : MvPolynomial ι ℝ) :
    p.HasPosHomogCoeffs n =
      (p.IsHomogeneous n ∧ ∀ s : ι →₀ ℕ, (s.sum fun _ k ↦ k) = n → 0 < p.coeff s) := by rfl

/-- Strictly positive degree-`n` coefficients imply nonnegative degree-`n` coefficients. -/
theorem HasPosHomogCoeffs.hasNonnegHomogCoeffs {ι : Type*} {n : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p.HasPosHomogCoeffs n) : p.HasNonnegHomogCoeffs n := by
  refine ⟨hp.1, fun s ↦ ?_⟩
  by_cases hs : (s.sum fun _ k ↦ k) = n
  · exact (hp.2 s hs).le
  · by_contra hneg
    have hmem : s ∈ p.support := mem_support_iff.mpr (by linarith)
    exact hs (hp.1.degree_eq_sum_deg_support hmem).symm

/-- Doubly-stochastic homogeneous polynomial (`IsDoublyStochasticHomog`): `p` is homogeneous of
degree `Fintype.card ι` with nonnegative coefficients and satisfies `(∂_i p)(1, ..., 1) = 1` for
every `i : ι`. -/
def IsDoublyStochasticHomog {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : Prop :=
  p.HasNonnegHomogCoeffs (Fintype.card ι) ∧ ∀ i : ι, eval (fun _ ↦ 1) (pderiv i p) = 1

/-- Unfolding identity for `MvPolynomial.IsDoublyStochasticHomog`. -/
theorem isDoublyStochasticHomog_def {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    p.IsDoublyStochasticHomog =
      (p.HasNonnegHomogCoeffs (Fintype.card ι) ∧
        ∀ i : ι, eval (fun _ ↦ 1) (pderiv i p) = 1) := by rfl

/-- **Euler's homogeneous polynomial identity**: for a homogeneous polynomial `p` of degree `n`,
`∑ i, x i * (pderiv i p)(x) = n * p(x)`. -/
theorem IsHomogeneous.sum_mul_eval_pderiv {ι R : Type*} [CommSemiring R] [Fintype ι]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) (x : ι → R) :
    ∑ i : ι, x i * eval x (pderiv i p) = (n : R) * eval x p := by
  have := congrArg (eval x) hp.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

/-- Every doubly-stochastic homogeneous polynomial evaluates to `1` at the all-ones vector. -/
theorem IsDoublyStochasticHomog.eval_ones_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsDoublyStochasticHomog) :
    eval (fun _ ↦ 1) p = 1 := by
  have heul := hp.1.1.sum_mul_eval_pderiv (fun _ : ι ↦ (1 : ℝ))
  simp only [hp.2, sum_const, card_univ, nsmul_eq_mul, mul_one] at heul
  have hc_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_left_cancel₀ hc_ne (by linarith)

/-! ### 3. Index-agnostic homogeneous capacity (`homogCapacity`) and doubly-stochastic scaling -/

/-- **Homogeneous polynomial capacity** on any finite index set `ι`:
`Cap(p) = inf_{x > 0} p(x) / ∏_i x_i`. -/
def homogCapacity {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i})

/-- Unfolding identity for `MvPolynomial.homogCapacity`. -/
theorem homogCapacity_def {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    p.homogCapacity = sInf ((fun x : ι → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) := by rfl

/-- On `Fin m`, `MvPolynomial.homogCapacity` is definitionally equal to
`MvPolynomial.polyCapacity`. -/
@[simp]
theorem homogCapacity_fin_eq_polyCapacity {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    p.homogCapacity = p.polyCapacity := by rfl

/-- A polynomial with nonnegative real coefficients evaluates nonnegatively on the nonnegative
orthant. -/
theorem eval_nonneg_of_coeff_nonneg_fintype {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : ∀ s, 0 ≤ p.coeff s) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval x p := by
  classical
  rw [eval_eq]
  exact sum_nonneg fun s _ ↦ mul_nonneg (hp s) (prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

/-- A polynomial `p` with nonnegative real coefficients has nonnegative capacity
`0 ≤ p.homogCapacity`. -/
theorem homogCapacity_nonneg {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : ∀ s, 0 ≤ p.coeff s) : 0 ≤ p.homogCapacity := by
  rw [homogCapacity_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg_fintype hp fun i ↦ (hx i).le)
    (prod_nonneg fun i _ ↦ (hx i).le)

/-- For a polynomial `p` with nonnegative coefficients and any strictly positive vector `x`,
`p.homogCapacity ≤ eval x p / ∏ i, x i`. -/
theorem homogCapacity_le {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : ∀ s, 0 ≤ p.coeff s) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    p.homogCapacity ≤ eval x p / ∏ i, x i := by
  rw [homogCapacity_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg_fintype hp fun i ↦ (hy i).le)
    (prod_nonneg fun i _ ↦ (hy i).le)

/-- Polynomial capacity `homogCapacity` is invariant under relabeling variables by a bijection. -/
theorem homogCapacity_rename_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : MvPolynomial ι ℝ) :
    (rename e p).homogCapacity = p.homogCapacity := by
  rw [homogCapacity_def, homogCapacity_def]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ e, fun i ↦ hy (e i), ?_⟩
    rw [eval_rename]
    change eval (y ∘ e) p / ∏ i, y (e i) = _
    rw [Equiv.prod_comp e y]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ e.symm, fun k ↦ hx (e.symm k), ?_⟩
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    change eval x p / ∏ k, x (e.symm k) = _
    rw [Equiv.prod_comp e.symm x]

/-- **Unit-product capacity formula**: for a degree-`|ι|` homogeneous polynomial `p` on a nonempty
finite index set `ι`, `Cap(p) = inf_{x > 0, ∏ x_i = 1} p(x)`. -/
theorem homogCapacity_eq_sInf_prod_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous (Fintype.card ι)) :
    p.homogCapacity =
      sInf ((fun x : ι → ℝ ↦ eval x p) '' {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∏ i, x i = 1}) := by
  rw [homogCapacity_def]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hprod_pos : 0 < ∏ i, x i := prod_pos fun i _ ↦ hx i
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    set c : ℝ := (∏ i, x i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hprod_pos _
    have hc_pow : c ^ Fintype.card ι = ∏ i, x i := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    refine ⟨c⁻¹ • x, ⟨fun i ↦ mul_pos (inv_pos.mpr hc_pos) (hx i), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ, inv_pow,
        hc_pow, inv_mul_cancel₀ hprod_pos.ne']
    · rw [eval_smul_of_isHomogeneous hp, inv_pow, hc_pow, div_eq_inv_mul]
  · rintro ⟨x, ⟨hx, hprod1⟩, rfl⟩
    exact ⟨x, hx, by rw [hprod1, div_one]⟩

/-- Every doubly-stochastic homogeneous polynomial on a nonempty finite index set has
capacity `1`. -/
theorem IsDoublyStochasticHomog.homogCapacity_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsDoublyStochasticHomog) :
    p.homogCapacity = 1 := by
  classical
  apply le_antisymm
  · have hle := homogCapacity_le hp.1.2 (x := fun _ ↦ 1) (fun _ ↦ one_pos)
    simpa [hp.eval_ones_eq_one] using hle
  · rw [homogCapacity_eq_sInf_prod_eq_one hp.1.1]
    refine le_csInf ⟨eval (fun _ ↦ 1) p, fun _ ↦ 1, ⟨fun _ ↦ one_pos, by simp⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hx, hprod1⟩, rfl⟩
    set S := p.support
    have hw_nn : ∀ s ∈ S, 0 ≤ p.coeff s := fun s _ ↦ hp.1.2 s
    have hw_sum : ∑ s ∈ S, p.coeff s = 1 := by
      have h1 := hp.eval_ones_eq_one
      rw [eval_eq] at h1; simpa [S] using h1
    set z : (ι →₀ ℕ) → ℝ := fun s ↦ ∏ i : ι, x i ^ s i
    have hz_pos : ∀ s ∈ S, 0 < z s := fun s _ ↦ prod_pos fun i _ ↦ pow_pos (hx i) _
    have hgm := Real.geom_mean_le_arith_mean_weighted S (fun s ↦ p.coeff s) z hw_nn hw_sum
      (fun s hs ↦ (hz_pos s hs).le)
    have hev_eq : eval x p = ∑ s ∈ S, p.coeff s * z s := by
      rw [eval_eq]
      refine sum_congr rfl fun s _ ↦ ?_
      congr 1; dsimp [z]
      refine prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    change 1 ≤ eval x p
    rw [hev_eq]
    refine le_trans (le_of_eq ?_) hgm
    -- Show ∏ s ∈ S, (∏ i, x i ^ s i) ^ p.coeff s = ∏ i, x i = 1 via Real.log (since z s > 0):
    have hprod_pos : 0 < ∏ s ∈ S, z s ^ p.coeff s :=
      prod_pos fun s hs ↦ Real.rpow_pos_of_pos (hz_pos s hs) _
    rw [← Real.log_injOn_pos (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hprod_pos)]
    rw [Real.log_one, Real.log_prod fun s hs ↦ (Real.rpow_pos_of_pos (hz_pos s hs) _).ne']
    have hlog_z : ∀ s ∈ S, Real.log (z s ^ p.coeff s) =
        ∑ i : ι, (p.coeff s * (s i : ℝ)) * Real.log (x i) := fun s hs ↦ by
      rw [Real.log_rpow (hz_pos s hs)]
      dsimp [z]
      rw [Real.log_prod fun i _ ↦ (pow_pos (hx i) _).ne', mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [Real.log_pow]; ring
    rw [sum_congr rfl hlog_z, Finset.sum_comm]
    have hcol : ∀ i : ι, (∑ s ∈ S, p.coeff s * (s i : ℝ)) = 1 := fun i ↦ by
      have hpdi := hp.2 i
      have hp_sum : p = ∑ s ∈ S, monomial s (p.coeff s) := p.as_sum
      have hpderiv_eq : eval (fun _ ↦ 1) (pderiv i p) =
          ∑ s ∈ S, p.coeff s * (s i : ℝ) := by
        conv_lhs => rw [hp_sum, map_sum, map_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [pderiv_monomial, eval_monomial]
        simp [mul_comm]
      exact hpderiv_eq.symm.trans hpdi
    simp_rw [← sum_mul, hcol, one_mul]
    rw [← Real.log_prod fun i _ ↦ (hx i).ne', hprod1, Real.log_one]

/-- Positive diagonal coordinate rescaling `(scaleVars d p)(y) = p(d_1 y_1, ..., d_n y_n)` over
`ℝ`. -/
def scaleVars {ι : Type*} (d : ι → ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  aeval (fun i ↦ C (d i) * X i) p

/-- Unfolding identity for `MvPolynomial.scaleVars`. -/
theorem scaleVars_def {ι : Type*} (d : ι → ℝ) (p : MvPolynomial ι ℝ) :
    scaleVars d p = aeval (fun i ↦ C (d i) * X i) p := by rfl

/-- Evaluating `scaleVars d p` at `y` evaluates `p` at `fun i ↦ d i * y i`. -/
@[simp]
theorem eval_scaleVars {ι : Type*} (d : ι → ℝ) (p : MvPolynomial ι ℝ) (y : ι → ℝ) :
    eval y (scaleVars d p) = eval (fun i ↦ d i * y i) p := by
  rw [scaleVars_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, aeval_X, map_mul, hf, map_mul, eval_C, map_mul, eval_X, eval_X]

/-- Coefficient of `scaleVars d p` at a monomial exponent `s`. -/
theorem coeff_scaleVars {ι : Type*} (d : ι → ℝ) (p : MvPolynomial ι ℝ) (s : ι →₀ ℕ) :
    (scaleVars d p).coeff s = p.coeff s * ∏ i ∈ s.support, d i ^ s i := by
  classical
  rw [scaleVars_def]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ t : ι →₀ ℕ,
      (aeval (fun i ↦ C (d i) * X i) (monomial t (p.coeff t))).coeff s =
        if t = s then p.coeff t * ∏ i ∈ t.support, d i ^ t i else 0 := by
    intro t
    rw [aeval_monomial, algebraMap_eq]
    have hprod : (t.prod fun i e ↦ (C (d i) * X i) ^ e) =
        C (∏ i ∈ t.support, d i ^ t i) * monomial t 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finsupp.prod]
      simp_rw [mul_pow, ← C_pow]
      rw [prod_mul_distrib, map_prod C]
    rw [hprod, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one, coeff_monomial]
  simp_rw [hterm]
  by_cases hs : s ∈ p.support
  · rw [sum_eq_single s]
    · simp
    · intro t _ hne; simp [hne]
    · intro h; exact absurd hs h
  · rw [sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    intro t ht; by_cases hts : t = s
    · subst hts; exact absurd ht hs
    · simp [hts]

private lemma poly_deriv_at_one_eq_one_of_ge_id {Q : Polynomial ℝ}
    (h1 : Q.eval 1 = 1) (hge : ∀ t : ℝ, 0 < t → t ≤ Q.eval t) :
    Q.derivative.eval 1 = 1 := by
  set P : Polynomial ℝ := Q - Polynomial.X
  have hP1 : P.IsRoot 1 := by simp [P, h1]
  obtain ⟨R, hPR⟩ := Polynomial.dvd_iff_isRoot.mpr hP1
  have hR_pos : ∀ t : ℝ, 1 < t → 0 ≤ R.eval t := fun t ht ↦ by
    have hPt : 0 ≤ P.eval t := by
      dsimp [P]; rw [Polynomial.eval_sub, Polynomial.eval_X]; linarith [hge t (by linarith)]
    rw [hPR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hPt
    exact nonneg_of_mul_nonneg_right hPt (by linarith)
  have hR_neg : ∀ t : ℝ, 0 < t → t < 1 → R.eval t ≤ 0 := fun t ht0 ht1 ↦ by
    have hPt : 0 ≤ P.eval t := by
      dsimp [P]; rw [Polynomial.eval_sub, Polynomial.eval_X]; linarith [hge t ht0]
    rw [hPR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hPt
    have hneg := nonneg_of_mul_nonneg_right (by nlinarith : (1 - t) * (-R.eval t) ≥ 0)
      (by linarith)
    linarith
  have hR1_ge : 0 ≤ R.eval 1 := by
    have hseq : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto (R.continuous.continuousAt.tendsto.comp hseq)
      (Eventually.of_forall fun m : ℕ ↦ hR_pos (1 + 1 / ((m : ℝ) + 1))
        (lt_add_of_pos_right 1 (by positivity)))
  have hR1_le : R.eval 1 ≤ 0 := by
    have hseq : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have heq : (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ (1 : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        ext m; push_cast; ring_nf
      rw [heq]; simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto (R.continuous.continuousAt.tendsto.comp hseq)
      (Eventually.of_forall fun m : ℕ ↦ hR_neg _
        (by have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
            linarith)
        (by have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            linarith))
  have hR1 : R.eval 1 = 0 := le_antisymm hR1_le hR1_ge
  have hP_der : P.derivative.eval 1 = R.eval 1 := by
    rw [hPR, Polynomial.derivative_mul]
    simp [Polynomial.C_1]
  have hQ_der : P.derivative.eval 1 = Q.derivative.eval 1 - 1 := by
    dsimp [P]; simp
  rw [hR1] at hP_der
  linarith [hP_der, hQ_der]

/-- **Compact minimizer attainment for `homogCapacity`**: on `Hom_{++}(ι, |ι|)`,
`0 < p.homogCapacity`
and there exists `d > 0` with `∏ i, d i = 1` and `eval d p = p.homogCapacity`. -/
theorem HasPosHomogCoeffs.exists_pos_minimizer_homogCapacity
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : MvPolynomial ι ℝ}
    (hp : p.HasPosHomogCoeffs (Fintype.card ι)) :
    0 < p.homogCapacity ∧
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ ∏ i, d i = 1 ∧ eval d p = p.homogCapacity := by
  classical
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hp_nn : ∀ s, 0 ≤ p.coeff s := hp.hasNonnegHomogCoeffs.2
  -- Pure-power coefficients c_i = p.coeff (single i n) > 0:
  have hc_pos : ∀ i : ι, 0 < p.coeff (Finsupp.single i n) := fun i ↦
    hp.2 (Finsupp.single i n) (by simp)
  set c_min : ℝ := univ.inf' univ_nonempty fun i ↦ p.coeff (Finsupp.single i n)
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc_pos i
  set B : ℝ := eval (fun _ ↦ 1) p
  set M : ℝ := max 1 (B / c_min + 1)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  set m_lo : ℝ := (M ^ (n - 1))⁻¹
  have hm_lo_pos : 0 < m_lo := inv_pos.mpr (pow_pos hM_pos _)
  have hm_lo_le1 : m_lo ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM_ge1)
  -- Sublevel set K = {x : ι → ℝ | (∀ i, m_lo ≤ x i ∧ x i ≤ M) ∧ ∏ i, x i = 1 ∧ eval x p ≤ B}:
  let K : Set (ι → ℝ) :=
    {x : ι → ℝ | (∀ i, m_lo ≤ x i ∧ x i ≤ M) ∧ ∏ i, x i = 1 ∧ eval x p ≤ B}
  have h1_mem_K : (fun _ : ι ↦ (1 : ℝ)) ∈ K :=
    ⟨fun _ ↦ ⟨hm_lo_le1, hM_ge1⟩, by simp, le_rfl⟩
  have hcont_ev : Continuous fun x : ι → ℝ ↦ eval x p := by
    rw [funext fun x ↦ eval_eq x p]
    exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow _)
  have hcont_prod : Continuous fun x : ι → ℝ ↦ ∏ i : ι, x i :=
    continuous_finsetProd _ fun i _ ↦ continuous_apply i
  have hK_comp : IsCompact K := by
    let Box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m_lo M
    have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hBox_comp.of_isClosed_subset ?_ (fun x hx i _ ↦ hx.1 i)
    have hK_eq : K = Box ∩ ({x | ∏ i, x i = 1} ∩ {x | eval x p ≤ B}) := by
      ext x
      simp only [K, Box, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
    rw [hK_eq]
    exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter
      ((isClosed_eq hcont_prod continuous_const).inter
        (isClosed_le hcont_ev continuous_const))
  -- Every x > 0 with ∏ x_i = 1 and eval x p ≤ B lies in K:
  have hsub_K : ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∏ i, x i = 1 → eval x p ≤ B → x ∈ K := by
    intro x hx hprod1 hev_le
    have hup : ∀ i : ι, x i ≤ M := fun i ↦ by
      by_cases hxi1 : x i ≤ 1
      · exact hxi1.trans hM_ge1
      · have hxi_ge1 : 1 ≤ x i := le_of_not_ge hxi1
        have hpow_ge : x i ≤ x i ^ n := le_self_pow₀ hxi_ge1 hn_pos.ne'
        have hmon_le : c_min * x i ^ n ≤ eval x p := by
          have hc_le : c_min ≤ p.coeff (Finsupp.single i n) :=
            Finset.inf'_le _ (mem_univ i)
          have hsup_i : (Finsupp.single i n).support = {i} :=
            (by ext j; simp [hn_pos.ne'])
          calc c_min * x i ^ n
              ≤ p.coeff (Finsupp.single i n) * x i ^ n :=
                mul_le_mul_of_nonneg_right hc_le (pow_nonneg (hx i).le n)
            _ = p.coeff (Finsupp.single i n) *
                  ∏ j ∈ (Finsupp.single i n).support, x j ^ Finsupp.single i n j := by
                rw [hsup_i, Finset.prod_singleton, Finsupp.single_eq_same]
            _ ≤ eval x p := by
                rw [eval_eq]
                exact single_le_sum (fun s _ ↦ mul_nonneg (hp_nn s)
                  (prod_nonneg fun j _ ↦ pow_nonneg (hx j).le _))
                  (mem_support_iff.mpr (hc_pos i).ne')
        have hxi_div : x i ≤ B / c_min := by
          rw [le_div_iff₀ hc_min_pos]; nlinarith
        dsimp [M]
        exact (le_of_lt (by linarith)).trans (le_max_right _ _)
    refine ⟨fun i ↦ ⟨?_, hup i⟩, hprod1, hev_le⟩
    have hprod_erase : ∏ j ∈ univ.erase i, x j ≤ M ^ (n - 1) := by
      calc ∏ j ∈ univ.erase i, x j
          ≤ ∏ _ ∈ univ.erase i, M :=
            Finset.prod_le_prod₀ (fun j _ ↦ (hx j).le) (fun j _ ↦ hup j)
        _ = M ^ (n - 1) := by
            rw [prod_const, card_erase_of_mem (mem_univ i), card_univ]
    have hmul_eq : x i * ∏ j ∈ univ.erase i, x j = 1 := by
      rw [mul_prod_erase univ x (mem_univ i), hprod1]
    dsimp [m_lo]
    rw [inv_le_comm₀ (pow_pos hM_pos _) (hx i)]
    calc (x i)⁻¹ = 1 / x i := inv_eq_one_div (x i)
      _ = ∏ j ∈ univ.erase i, x j := by field_simp [(hx i).ne']; linarith
      _ ≤ M ^ (n - 1) := hprod_erase
  obtain ⟨d, hd_K, hd_min⟩ := hK_comp.exists_isMinOn ⟨_, h1_mem_K⟩ hcont_ev.continuousOn
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hm_lo_pos (hd_K.1 i).1
  have hd_prod1 : ∏ i, d i = 1 := hd_K.2.1
  have hcap_eq : p.homogCapacity = eval d p := by
    rw [homogCapacity_eq_sInf_prod_eq_one hp.1]
    apply le_antisymm
    · exact csInf_le ⟨0, by
        rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
        exact eval_nonneg_of_coeff_nonneg_fintype hp_nn fun i ↦ (hx i).le⟩
        ⟨d, ⟨hd_pos, hd_prod1⟩, rfl⟩
    · refine le_csInf ⟨B, fun _ ↦ 1, ⟨fun _ ↦ one_pos, by simp⟩, rfl⟩ ?_
      rintro _ ⟨x, ⟨hx, hprod1⟩, rfl⟩
      by_cases hleB : eval x p ≤ B
      · exact hd_min (hsub_K x hx hprod1 hleB)
      · exact (hd_min h1_mem_K).trans (le_of_not_ge hleB)
  have hcap_pos : 0 < p.homogCapacity := by
    rw [hcap_eq, eval_eq]
    let i₀ : ι := Classical.arbitrary ι
    have hsup_i₀ : (Finsupp.single i₀ n).support = {i₀} :=
      (by ext j; simp [hn_pos.ne'])
    refine lt_of_lt_of_le (b := p.coeff (Finsupp.single i₀ n) * d i₀ ^ n)
      (mul_pos (hc_pos i₀) (pow_pos (hd_pos i₀) n)) ?_
    have hterm_eq : p.coeff (Finsupp.single i₀ n) * d i₀ ^ n =
        p.coeff (Finsupp.single i₀ n) *
          ∏ j ∈ (Finsupp.single i₀ n).support, d j ^ Finsupp.single i₀ n j := by
      rw [hsup_i₀, Finset.prod_singleton, Finsupp.single_eq_same]
    rw [hterm_eq]
    exact single_le_sum (fun s _ ↦ mul_nonneg (hp_nn s)
      (prod_nonneg fun j _ ↦ pow_nonneg (hd_pos j).le _))
      (mem_support_iff.mpr (hc_pos i₀).ne')
  exact ⟨hcap_pos, d, hd_pos, hd_prod1, hcap_eq.symm⟩

/-- For every strictly positive homogeneous
polynomial `p ∈ Hom_{++}(ι, |ι|)` on a nonempty finite index set `ι`, `0 < p.homogCapacity` and
there exists a positive vector `d : ι → ℝ` (`∀ i, 0 < d i`) with `∏ i, d i = 1` and
`eval d p = p.homogCapacity` such that `(p.homogCapacity)⁻¹ • scaleVars d p` is doubly-stochastic
(`IsDoublyStochasticHomog`) and belongs to `Hom_{++}(ι, |ι|)`. -/
theorem HasPosHomogCoeffs.exists_pos_scaling_isDoublyStochasticHomog
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : MvPolynomial ι ℝ}
    (hp : p.HasPosHomogCoeffs (Fintype.card ι)) :
    0 < p.homogCapacity ∧
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ ∏ i, d i = 1 ∧ eval d p = p.homogCapacity ∧
        (C p.homogCapacity⁻¹ * scaleVars d p).IsDoublyStochasticHomog ∧
        (C p.homogCapacity⁻¹ * scaleVars d p).HasPosHomogCoeffs (Fintype.card ι) := by
  classical
  set n : ℕ := Fintype.card ι
  have hp_nn : ∀ s, 0 ≤ p.coeff s := hp.hasNonnegHomogCoeffs.2
  obtain ⟨hcap_pos, d, hd_pos, hd_prod1, hcap_eq_rev⟩ := hp.exists_pos_minimizer_homogCapacity
  have hcap_eq : p.homogCapacity = eval d p := hcap_eq_rev.symm
  set q : MvPolynomial ι ℝ := C p.homogCapacity⁻¹ * scaleVars d p
  have hq_pos_coeffs : q.HasPosHomogCoeffs n := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · intro s hs
      dsimp [q] at hs
      rw [coeff_C_mul, coeff_scaleVars] at hs
      exact hp.1 (left_ne_zero_of_mul (right_ne_zero_of_mul hs))
    · dsimp [q]
      rw [coeff_C_mul, coeff_scaleVars]
      exact mul_pos (inv_pos.mpr hcap_pos)
        (mul_pos (hp.2 s hs) (prod_pos fun i _ ↦ pow_pos (hd_pos i) _))
  have hq_ev1 : eval (fun _ ↦ 1) q = 1 := by
    dsimp [q]
    simp [← hcap_eq, inv_mul_cancel₀ hcap_pos.ne']
  have hq_ge_prod : ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∏ i, y i ≤ eval y q := by
    intro y hy
    dsimp [q]; rw [map_mul, eval_C, eval_scaleVars]
    have hdy_pos : ∀ i, 0 < d i * y i := fun i ↦ mul_pos (hd_pos i) (hy i)
    have hle := homogCapacity_le hp_nn hdy_pos
    have hprod_dy : ∏ i, (d i * y i) = ∏ i, y i := by
      rw [prod_mul_distrib, hd_prod1, one_mul]
    rw [hprod_dy, le_div_iff₀ (prod_pos fun i _ ↦ hy i)] at hle
    calc ∏ i, y i = p.homogCapacity⁻¹ * (p.homogCapacity * ∏ i, y i) := by
          rw [inv_mul_cancel_left₀ hcap_pos.ne']
      _ ≤ p.homogCapacity⁻¹ * eval (fun i ↦ d i * y i) p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcap_pos.le)
  have hq_ds : q.IsDoublyStochasticHomog := by
    refine ⟨hq_pos_coeffs.hasNonnegHomogCoeffs, fun i₀ ↦ ?_⟩
    have hslice_ev : ∀ (t : ℝ) (f : MvPolynomial ι ℝ),
        (aeval (fun i ↦ if i = i₀ then (Polynomial.X : Polynomial ℝ) else 1) f).eval t =
          eval (fun i ↦ if i = i₀ then t else 1) f := fun t f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
      | mul_X f₁ j hj =>
        rw [map_mul, aeval_X, Polynomial.eval_mul, hj, map_mul, eval_X]
        congr 1; by_cases hji : j = i₀ <;> simp [hji]
    have hslice_der : ∀ f : MvPolynomial ι ℝ,
        (aeval (fun i ↦ if i = i₀ then (Polynomial.X : Polynomial ℝ) else 1) f).derivative =
          aeval (fun i ↦ if i = i₀ then (Polynomial.X : Polynomial ℝ) else 1) (pderiv i₀ f) :=
      fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.derivative_add, h₁, h₂, map_add, map_add]
        | mul_X f₁ j hj =>
          rw [map_mul, aeval_X, Polynomial.derivative_mul, hj, Derivation.leibniz, smul_eq_mul,
            smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
          by_cases hji : j = i₀
          · subst j
            simp only [↓reduceIte, pderiv_X_self, map_one, Polynomial.derivative_X]
            ring
          · simp only [hji, ↓reduceIte, pderiv_X_of_ne hji, map_zero, Polynomial.derivative_one,
              mul_zero, add_zero]
            ring
    set Q_slice : Polynomial ℝ := aeval (fun i ↦ if i = i₀ then Polynomial.X else 1) q
    have hQ_ev : ∀ t : ℝ, Q_slice.eval t = eval (fun i ↦ if i = i₀ then t else 1) q :=
      fun t ↦ hslice_ev t q
    have hQ_der1 : Q_slice.derivative.eval 1 = eval (fun _ ↦ 1) (pderiv i₀ q) := by
      dsimp [Q_slice]; rw [hslice_der q, hslice_ev 1 (pderiv i₀ q)]
      have hpt : (fun i : ι ↦ if i = i₀ then (1 : ℝ) else 1) = fun _ ↦ 1 := by
        ext i; split_ifs <;> rfl
      rw [hpt]
    rw [← hQ_der1]
    refine poly_deriv_at_one_eq_one_of_ge_id (by simpa [hQ_ev] using hq_ev1) fun t ht ↦ ?_
    rw [hQ_ev]
    have hprod_t : (∏ i : ι, if i = i₀ then t else (1 : ℝ)) = t := by simp
    have hpos_t : ∀ i : ι, 0 < (if i = i₀ then t else (1 : ℝ)) := fun i ↦ by
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]; exact ht
      · simp only [hi, ↓reduceIte]; exact one_pos
    simpa [hprod_t] using hq_ge_prod (fun i ↦ if i = i₀ then t else 1) hpos_t
  exact ⟨hcap_pos, d, hd_pos, hd_prod1, hcap_eq.symm, hq_ds, hq_pos_coeffs⟩

/-! ### 4. Gurvits's one-step capacity inequality and degree-refined main theorem -/

private lemma slice_real_poly_props {ι : Type*} [DecidableEq ι] (k : ι)
    (y : {i : ι // i ≠ k} → ℝ) (p : MvPolynomial ι ℝ) :
    let Q : Polynomial ℝ := aeval (fun i ↦ if hi : i = k then Polynomial.X
      else Polynomial.C (y ⟨i, hi⟩)) p
    (∀ t : ℝ, Q.eval t = eval (fun i ↦ if hi : i = k then t else y ⟨i, hi⟩) p) ∧
      Q.coeff 1 = eval y (pderivZeroAt k p) ∧
      Q.natDegree ≤ p.degreeOf k ∧
      ((∀ s, 0 ≤ p.coeff s) → (∀ j, 0 < y j) → ∀ m, 0 ≤ Q.coeff m) := by
  classical
  dsimp only
  set Q : Polynomial ℝ := aeval (fun i ↦ if hi : i = k then Polynomial.X
    else Polynomial.C (y ⟨i, hi⟩)) p
  have heval_all : ∀ (t : ℝ) (f : MvPolynomial ι ℝ),
      (aeval (fun i ↦ if hi : i = k then (Polynomial.X : Polynomial ℝ)
        else Polynomial.C (y ⟨i, hi⟩)) f).eval t =
        eval (fun i ↦ if hi : i = k then t else y ⟨i, hi⟩) f := fun t f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
    | mul_X f₁ j hj =>
      rw [map_mul, aeval_X, Polynomial.eval_mul, hj, map_mul, eval_X]
      congr 1; by_cases hjk : j = k <;> simp [hjk]
  have heval : ∀ t : ℝ, Q.eval t = eval (fun i ↦ if hi : i = k then t else y ⟨i, hi⟩) p :=
    fun t ↦ heval_all t p
  have hQ_sum : Q = ∑ s ∈ p.support,
      Polynomial.C (p.coeff s * ∏ i ∈ s.support.erase k,
        (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) * Polynomial.X ^ s k := by
    dsimp [Q]
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
    by_cases hk_mem : k ∈ s.support
    · conv_lhs => rw [← insert_erase hk_mem, prod_insert (notMem_erase _ _)]
      have herase : (∏ x ∈ s.support.erase k,
          (if hi : x = k then (Polynomial.X : Polynomial ℝ)
            else Polynomial.C (y ⟨x, hi⟩)) ^ s x) =
          Polynomial.C (∏ i ∈ s.support.erase k,
            (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
        rw [map_prod Polynomial.C]
        refine prod_congr rfl fun x hx ↦ ?_
        have hxk : x ≠ k := (mem_erase.mp hx).1
        simp [hxk]
      simp only [↓reduceDIte, herase, Polynomial.C_mul]
      ring
    · have hsk0 : s k = 0 := Finsupp.notMem_support_iff.mp hk_mem
      have hall : (∏ x ∈ s.support,
          (if hi : x = k then (Polynomial.X : Polynomial ℝ)
            else Polynomial.C (y ⟨x, hi⟩)) ^ s x) =
          Polynomial.C (∏ i ∈ s.support.erase k,
            (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
        rw [erase_eq_of_notMem hk_mem, map_prod Polynomial.C]
        refine prod_congr rfl fun x hx ↦ ?_
        have hxk : x ≠ k := fun h ↦ hk_mem (h ▸ hx)
        simp [hxk]
      rw [hsk0, pow_zero, mul_one, hall, ← Polynomial.C_mul]
  have hc1 : Q.coeff 1 = eval y (pderivZeroAt k p) := by
    have hder_all : ∀ f : MvPolynomial ι ℝ,
        (aeval (fun i ↦ if hi : i = k then (Polynomial.X : Polynomial ℝ)
          else Polynomial.C (y ⟨i, hi⟩)) f).derivative =
          aeval (fun i ↦ if hi : i = k then Polynomial.X
            else Polynomial.C (y ⟨i, hi⟩)) (pderiv k f) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.derivative_add, h₁, h₂, map_add, map_add]
      | mul_X f₁ j hj =>
        rw [map_mul, aeval_X, Polynomial.derivative_mul, hj, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
        by_cases hjk : j = k
        · subst j
          simp only [↓reduceDIte, pderiv_X_self, map_one, Polynomial.derivative_X]
          ring
        · simp only [hjk, ↓reduceDIte, pderiv_X_of_ne hjk, map_zero, Polynomial.derivative_C,
            mul_zero, add_zero]
          ring
    have hc1_der : Q.derivative.eval 0 = Q.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero (p := Q.derivative), Polynomial.coeff_derivative]
      simp
    rw [← hc1_der, show Q.derivative = _ from hder_all p, pderivZeroAt_def, eval_specializeZeroAt,
      heval_all 0 (pderiv k p)]
  have hdeg : Q.natDegree ≤ p.degreeOf k := by
    rw [hQ_sum, degreeOf_eq_sup]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.le_sup (f := fun m : ι →₀ ℕ ↦ m k) hs
  have hnn : (∀ s, 0 ≤ p.coeff s) → (∀ j, 0 < y j) → ∀ m, 0 ≤ Q.coeff m := by
    intro hp_nn hy m
    rw [hQ_sum, Polynomial.finsetSum_coeff]
    refine sum_nonneg fun s _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact mul_nonneg (hp_nn s) (prod_nonneg fun i _ ↦ by
        by_cases hik : i = k
        · simp [hik]
        · simp only [hik, ↓reduceDIte]; exact pow_nonneg (hy ⟨i, hik⟩).le _)
    · exact le_rfl
  exact ⟨heval, hc1, hdeg, hnn⟩

/-- For any H-stable
homogeneous polynomial `p ∈ Hom_{+}(ι, |ι|)` on a finite index set `ι` and any variable `k : ι`,
`Cap(p'_k|_{x_k = 0}) ≥ G(deg_p(k)) * Cap(p)`. -/
theorem homogCapacity_pderivZeroAt_ge_gurvitsFactor_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} (hp : p.HasNonnegHomogCoeffs (Fintype.card ι))
    (hstab : (p.map (algebraMap ℝ ℂ)).IsHStable) (k : ι) :
    Real.gurvitsFactor (p.degreeOf k) * p.homogCapacity ≤
      (pderivZeroAt k p).homogCapacity := by
  rcases eq_or_lt_of_le (homogCapacity_nonneg hp.2) with hcap0 | hcap_pos
  · rw [← hcap0, mul_zero]
    exact homogCapacity_nonneg fun s' ↦ by rw [coeff_pderivZeroAt]; exact hp.2 _
  · rw [homogCapacity_def]
    refine le_csInf ⟨_, ⟨fun _ ↦ 1, fun _ ↦ one_pos, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hprod_y : 0 < ∏ j : {i : ι // i ≠ k}, y j := prod_pos fun j _ ↦ hy j
    rw [le_div_iff₀ hprod_y, mul_assoc]
    obtain ⟨hQ_ev, hQ_c1, hQ_deg, hQ_nn_fn⟩ := slice_real_poly_props k y p
    set Q : Polynomial ℝ := aeval (fun i ↦ if hi : i = k then Polynomial.X
      else Polynomial.C (y ⟨i, hi⟩)) p
    have hQ_nn : ∀ m, 0 ≤ Q.coeff m := hQ_nn_fn hp.2 hy
    -- Slope lower bound PaperLib.Polynomial.posRaySlopeInf Q ≥ p.homogCapacity * ∏ j, y j:
    have hC_ge : p.homogCapacity * ∏ j : {i : ι // i ≠ k}, y j ≤
        PaperLib.Polynomial.posRaySlopeInf Q := by
      rw [PaperLib.Polynomial.posRaySlopeInf_def]
      refine le_csInf ⟨Q.eval 1 / 1, 1, Set.mem_Ioi.mpr one_pos, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      replace ht : 0 < t := ht
      have hpos_ext : ∀ i : ι, 0 < (if hi : i = k then t else y ⟨i, hi⟩) := fun i ↦ by
        by_cases hi : i = k
        · simp [hi, ht]
        · simp only [hi, ↓reduceDIte]; exact hy ⟨i, hi⟩
      have hcap_le := homogCapacity_le hp.2 hpos_ext
      have hprod_ext : (∏ i : ι, if hi : i = k then t else y ⟨i, hi⟩) =
          t * ∏ j : {i : ι // i ≠ k}, y j := by
        rw [← Equiv.prod_comp (Equiv.optionSubtypeNe k), Fintype.prod_option]
        simp only [Equiv.optionSubtypeNe_none, ↓reduceDIte, Equiv.optionSubtypeNe_some]
        congr 1
        exact prod_congr rfl fun j _ ↦ by simp [j.2]
      rwa [← hQ_ev t, hprod_ext, ← div_div, le_div_iff₀ hprod_y] at hcap_le
    have hC_pos : 0 < PaperLib.Polynomial.posRaySlopeInf Q :=
      lt_of_lt_of_le (mul_pos hcap_pos hprod_y) hC_ge
    -- Q cannot be constant (r = Q.natDegree ≥ 1):
    have hr_pos : 1 ≤ Q.natDegree := by
      by_contra hr0
      have hd0 : Q.natDegree = 0 := by omega
      have hQ_const : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      set t_big : ℝ := (Q.coeff 0 + 1) / PaperLib.Polynomial.posRaySlopeInf Q
      have ht_big : 0 < t_big := by dsimp [t_big]; have := hQ_nn 0; positivity
      have hle_slope := PaperLib.Polynomial.posRaySlopeInf_le_of_coeff_nonneg hQ_nn ht_big
      have hev_const : Q.eval t_big = Q.coeff 0 := by
        conv_lhs => rw [hQ_const]
        rw [Polynomial.eval_C]
      rw [hev_const, le_div_iff₀ ht_big] at hle_slope
      have hmul_eq : PaperLib.Polynomial.posRaySlopeInf Q * t_big = Q.coeff 0 + 1 := by
        dsimp [t_big]; exact mul_div_cancel₀ _ hC_pos.ne'
      linarith
    rw [← hQ_c1]
    rcases eq_or_lt_of_le hr_pos with hr1 | hr2
    · -- Degree 1: Q = C a₀ + C a₁ * X, so PaperLib.Polynomial.posRaySlopeInf Q ≤ Q.coeff 1:
      have hQ_lin : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
        ext m; rcases m with _ | _ | m
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
      have hC_le_c1 : PaperLib.Polynomial.posRaySlopeInf Q ≤ Q.coeff 1 := by
        by_contra hgt; push Not at hgt
        set ε : ℝ := PaperLib.Polynomial.posRaySlopeInf Q - Q.coeff 1
        have hε : 0 < ε := sub_pos.mpr hgt
        set t₀ : ℝ := (Q.coeff 0 + 1) / (ε / 2)
        have ht₀ : 0 < t₀ := by have := hQ_nn 0; positivity
        have hle := PaperLib.Polynomial.posRaySlopeInf_le_of_coeff_nonneg hQ_nn ht₀
        have hev_lin : Q.eval t₀ = Q.coeff 0 + Q.coeff 1 * t₀ := by rw [hQ_lin]; simp
        rw [hev_lin] at hle
        have hdiv : (Q.coeff 0 + Q.coeff 1 * t₀) / t₀ = Q.coeff 0 / t₀ + Q.coeff 1 := by
          field_simp [ht₀.ne']
        have hq0_lt : Q.coeff 0 / t₀ < ε / 2 := by
          dsimp [t₀]
          rw [div_div_eq_mul_div, div_lt_iff₀ (by have := hQ_nn 0; linarith)]
          nlinarith [half_pos hε]
        linarith
      calc Real.gurvitsFactor (p.degreeOf k) * (p.homogCapacity * ∏ j, y j)
          ≤ 1 * PaperLib.Polynomial.posRaySlopeInf Q :=
            mul_le_mul (Real.gurvitsFactor_le_one _) hC_ge (by positivity) zero_le_one
        _ ≤ Q.coeff 1 := by linarith
    · -- Degree r ≥ 2: apply PaperLib.Polynomial.coeff_one_ge_pow_mul_posRaySlopeInf!
      have hreal_roots : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
        intro z hz
        have hz0 : (Q.map (algebraMap ℝ ℂ)).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
        have hev_p : eval (fun i : ι ↦ z * ((if i = k then (1 : ℝ) else 0 : ℝ) : ℂ) +
            ((if hi : i = k then (0 : ℝ) else y ⟨i, hi⟩ : ℝ) : ℂ))
            (p.map (algebraMap ℝ ℂ)) = 0 := by
          have hQ_map_ev : (Q.map (algebraMap ℝ ℂ)).eval z =
              eval (fun i : ι ↦ z * ((if i = k then (1 : ℝ) else 0 : ℝ) : ℂ) +
                ((if hi : i = k then (0 : ℝ) else y ⟨i, hi⟩ : ℝ) : ℂ))
                (p.map (algebraMap ℝ ℂ)) := by
            have hall : ∀ f : MvPolynomial ι ℝ,
                ((aeval (fun i ↦ if hi : i = k then (Polynomial.X : Polynomial ℝ)
                  else Polynomial.C (y ⟨i, hi⟩)) f).map (algebraMap ℝ ℂ)).eval z =
                eval (fun i : ι ↦ z * ((if i = k then (1 : ℝ) else 0 : ℝ) : ℂ) +
                  ((if hi : i = k then (0 : ℝ) else y ⟨i, hi⟩ : ℝ) : ℂ))
                  (f.map (algebraMap ℝ ℂ)) := fun f ↦ by
              induction f using MvPolynomial.induction_on with
              | C c => simp
              | add f₁ f₂ h₁ h₂ =>
                rw [map_add, Polynomial.map_add, Polynomial.eval_add, h₁, h₂, map_add, map_add]
              | mul_X f₁ j hj =>
                rw [map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul, hj, map_mul, map_X,
                  map_mul, eval_X]
                congr 1; by_cases hjk : j = k <;> simp [hjk]
            exact hall p
          rwa [← hQ_map_ev]
        exact (hp.1.map _).im_eq_zero_of_eval_line_eq_zero_of_isHStable hstab
          (fun i ↦ by
            by_cases hi : i = k
            · simp [hi]
            · simp only [hi, ↓reduceIte, ↓reduceDIte, zero_add]; exact hy ⟨i, hi⟩) hev_p
      have hslope :=
        PaperLib.Polynomial.coeff_one_ge_pow_mul_posRaySlopeInf hr2 rfl hQ_nn hreal_roots
      have hgf_eq : (((Q.natDegree - 1 : ℕ) : ℝ) / (Q.natDegree : ℝ)) ^ (Q.natDegree - 1) =
          Real.gurvitsFactor Q.natDegree :=
        (Real.gurvitsFactor_of_pos (by omega)).symm
      rw [hgf_eq] at hslope
      have hanti : Real.gurvitsFactor (p.degreeOf k) ≤ Real.gurvitsFactor Q.natDegree :=
        Real.gurvitsFactor_antitone hQ_deg
      calc Real.gurvitsFactor (p.degreeOf k) * (p.homogCapacity * ∏ j, y j)
          ≤ Real.gurvitsFactor Q.natDegree * PaperLib.Polynomial.posRaySlopeInf Q :=
            mul_le_mul hanti hC_ge (by positivity) (Real.gurvitsFactor_pos _).le
        _ ≤ Q.coeff 1 := hslope

private lemma pderivLastEvalZero_eq_rename_pderivZeroAt {m : ℕ}
    (p : MvPolynomial (Fin (m + 1)) ℝ) :
    pderivLastEvalZero p =
      rename (fun u : {i : Fin (m + 1) // i ≠ Fin.last m} ↦ u.1.castPred u.2)
        (pderivZeroAt (Fin.last m) p) := by
  rw [pderivLastEvalZero_def, pderivZeroAt_def]
  induction (pderiv (Fin.last m) p) using MvPolynomial.induction_on with
  | C r => rw [evalLastZero_def, specializeZeroAt_def, aeval_C, aeval_C, algebraMap_eq,
      algebraMap_eq, rename_C]
  | add f₁ f₂ h₁ h₂ =>
    rw [evalLastZero_def, map_add, specializeZeroAt_def, map_add, map_add, ← evalLastZero_def,
      ← evalLastZero_def, ← specializeZeroAt_def, ← specializeZeroAt_def, h₁, h₂]
  | mul_X f₁ i h₁ =>
    rw [evalLastZero_def, map_mul, aeval_X, specializeZeroAt_def, map_mul, aeval_X, map_mul,
      ← evalLastZero_def, ← specializeZeroAt_def, h₁]
    congr 1
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last, rename_X]

private lemma degreeOf_pderivLastEvalZero_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (j : Fin m) :
    (pderivLastEvalZero p).degreeOf j ≤ p.degreeOf j.castSucc := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, Finset.sup_le_iff]
  intro s hs
  have hne : (pderivLastEvalZero p).coeff s ≠ 0 := mem_support_iff.mp hs
  let e : {i : Fin (m + 1) // i ≠ Fin.last m} ≃ Fin m :=
    { toFun := fun u ↦ u.1.castPred u.2
      invFun := fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩
      left_inv := fun u ↦ Subtype.ext (Fin.castSucc_castPred u.1 u.2)
      right_inv := fun _ ↦ Fin.castPred_castSucc }
  have hs_eq : (s.mapDomain e.symm).mapDomain e = s := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hren : p.pderivLastEvalZero = rename e (pderivZeroAt (Fin.last m) p) :=
    pderivLastEvalZero_eq_rename_pderivZeroAt p
  rw [hren, ← hs_eq, coeff_rename_mapDomain e e.injective, coeff_pderivZeroAt] at hne
  set t := (s.mapDomain e.symm).mapDomain Subtype.val + Finsupp.single (Fin.last m) 1
  have ht_mem : t ∈ p.support := mem_support_iff.mpr hne
  have hle := Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ ↦ u j.castSucc) ht_mem
  have htj : t j.castSucc = s j := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero,
      ← Finsupp.mapDomain_comp]
    have hinj : Function.Injective (Subtype.val ∘ ⇑e.symm) :=
      Subtype.val_injective.comp e.symm.injective
    simpa [e] using Finsupp.mapDomain_apply_of_injective hinj s j
  simpa [htj] using hle

/-- One-step capacity bound on `Fin (m + 1)` refined by `p.degreeOf (Fin.last m)`:
`Cap(pderivLastEvalZero p) ≥ G(deg_p(m + 1)) * Cap(p)`. -/
theorem polyCapacity_pderivLastEvalZero_ge_gurvitsFactor {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.HasNonnegHomogCoeffs (m + 1)) (hstab : (p.map (algebraMap ℝ ℂ)).IsHStable) :
    Real.gurvitsFactor (p.degreeOf (Fin.last m)) * p.polyCapacity ≤
      (pderivLastEvalZero p).polyCapacity := by
  have hp_card : p.HasNonnegHomogCoeffs (Fintype.card (Fin (m + 1))) := by
    simpa using hp
  have hstep := homogCapacity_pderivZeroAt_ge_gurvitsFactor_mul hp_card hstab (Fin.last m)
  let e : {i : Fin (m + 1) // i ≠ Fin.last m} ≃ Fin m :=
    { toFun := fun u ↦ u.1.castPred u.2
      invFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      left_inv := fun u ↦ Subtype.ext (Fin.castSucc_castPred u.1 u.2)
      right_inv := fun _ ↦ Fin.castPred_castSucc }
  have hcap_eq : (pderivLastEvalZero p).polyCapacity =
      (pderivZeroAt (Fin.last m) p).homogCapacity := by
    rw [← homogCapacity_fin_eq_polyCapacity, pderivLastEvalZero_eq_rename_pderivZeroAt]
    exact homogCapacity_rename_equiv e (pderivZeroAt (Fin.last m) p)
  rwa [homogCapacity_fin_eq_polyCapacity, ← hcap_eq] at hstep

/-- Gurvits's degree-refined
main inequality for homogeneous H-stable polynomials with nonnegative coefficients:
`[x_1 ⋯ x_n] p ≥ (∏_{i=1}^n G(min(i, deg_p(i)))) * Cap(p)`. -/
theorem coeff_ones_ge_prod_gurvitsFactor_mul_polyCapacity :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ},
      p.HasNonnegHomogCoeffs n → (p.map (algebraMap ℝ ℂ)).IsHStable →
      (∏ i : Fin n, Real.gurvitsFactor (min (i.val + 1) (p.degreeOf i))) * p.polyCapacity ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
  | 0, p, _, _ => by
    have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 ↦ (1 : ℕ))) = 0 := by
      ext i; exact Fin.elim0 i
    rw [univ_eq_empty, Finset.prod_empty, one_mul, h0]
    have hpC : p = C (p.coeff 0) := by
      ext s; rw [show s = 0 from by ext i; exact Fin.elim0 i]; simp
    have hset : ((fun x : Fin 0 → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) =
        {p.coeff 0} := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hr⟩ ↦ by rw [← hr, hpC]; simp,
        fun hr ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by rw [hpC, hr]; simp⟩⟩
    rw [polyCapacity_def, hset, csInf_singleton]
  | m + 1, p, hp, hstab => by
    set q := pderivLastEvalZero p
    let e : {i : Fin (m + 1) // i ≠ Fin.last m} ≃ Fin m :=
      { toFun := fun u ↦ u.1.castPred u.2
        invFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
        left_inv := fun u ↦ Subtype.ext (Fin.castSucc_castPred u.1 u.2)
        right_inv := fun _ ↦ Fin.castPred_castSucc }
    have hq_eq_ren : q = rename e (pderivZeroAt (Fin.last m) p) :=
      pderivLastEvalZero_eq_rename_pderivZeroAt p
    have hq_hom : q.IsHomogeneous m := by
      rw [hq_eq_ren]
      exact (hp.1.pderivZeroAt (Fin.last m)).rename_isHomogeneous
    have hq_nn : ∀ s, 0 ≤ q.coeff s := by
      intro s
      have hs_eq : (s.mapDomain e.symm).mapDomain e = s := by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      rw [hq_eq_ren, ← hs_eq, coeff_rename_mapDomain e e.injective, coeff_pderivZeroAt]
      exact hp.2 _
    have hcoeff_ones : q.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
      have hs1_eq :
          ((Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℕ)).mapDomain e.symm).mapDomain e =
            Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℕ) := by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      rw [hq_eq_ren]
      conv_lhs => rw [← hs1_eq]
      rw [coeff_rename_mapDomain e e.injective, coeff_pderivZeroAt]
      congr 1; ext i; cases i using Fin.lastCases with
      | last =>
        rw [Finsupp.add_apply, ← Finsupp.mapDomain_comp, Finsupp.single_eq_same]
        have h0 : ((Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℕ)).mapDomain
            (Subtype.val ∘ ⇑e.symm)) (Fin.last m) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj
        rw [h0]; simp
      | cast j =>
        rw [Finsupp.add_apply, ← Finsupp.mapDomain_comp,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
        have hinj : Function.Injective (Subtype.val ∘ ⇑e.symm) :=
          Subtype.val_injective.comp e.symm.injective
        have hval := Finsupp.mapDomain_apply_of_injective hinj
          (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℕ)) j
        simpa [e] using hval
    -- Map q to ℂ and check q = 0 vs q.IsHStable:
    have hqC_eq : q.map (algebraMap ℝ ℂ) =
        rename e (pderivZeroAt (Fin.last m) (p.map (algebraMap ℝ ℂ))) := by
      rw [hq_eq_ren, map_rename, pderivZeroAt_def, pderivZeroAt_def, map_specializeZeroAt]
      congr 2; ext u; simp [coeff_pderiv, coeff_map]
    rcases (hp.1.map (algebraMap ℝ ℂ)).pderivZeroAt_eq_zero_or_isHStable hstab (Fin.last m)
      with hpd0 | hpd_stab
    · -- q = 0, so q.polyCapacity = 0, and by 1-step bound gurvitsFactor * p.polyCapacity ≤ 0:
      have hq0 : q = 0 := by
        apply MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        simp [hqC_eq, hpd0]
      have hq_cap0 : q.polyCapacity = 0 := by
        rw [hq0, polyCapacity_def]
        have hset0 : ((fun x : Fin m → ℝ ↦ eval x 0 / ∏ i, x i) '' {x | ∀ i, 0 < x i}) = {0} := by
          ext r; simp only [map_zero, zero_div, Set.mem_image, Set.mem_ofPred_eq,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ 1, fun _ ↦ one_pos, hr.symm⟩⟩
        rw [hset0, csInf_singleton]
      have hstep := polyCapacity_pderivLastEvalZero_ge_gurvitsFactor hp hstab
      change _ ≤ q.polyCapacity at hstep
      rw [hq_cap0] at hstep
      have hcap0 : p.polyCapacity = 0 := by
        have hnn := polyCapacity_nonneg hp.2
        have hpos_g := Real.gurvitsFactor_pos (p.degreeOf (Fin.last m))
        nlinarith
      rw [hcap0, mul_zero, ← hcoeff_ones, hq0]; exact le_rfl
    · have hq_stab : (q.map (algebraMap ℝ ℂ)).IsHStable := by
        rw [hqC_eq]
        exact (isHStable_rename_equiv_iff e _).mpr hpd_stab
      have ih := coeff_ones_ge_prod_gurvitsFactor_mul_polyCapacity ⟨hq_hom, hq_nn⟩ hq_stab
      rw [hcoeff_ones] at ih
      have hstep := polyCapacity_pderivLastEvalZero_ge_gurvitsFactor hp hstab
      change _ ≤ q.polyCapacity at hstep
      -- Compare Gurvits factors:
      have hprod_le : (∏ i : Fin (m + 1),
          Real.gurvitsFactor (min (i.val + 1) (p.degreeOf i))) ≤
          (∏ j : Fin m, Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j))) *
            Real.gurvitsFactor (p.degreeOf (Fin.last m)) := by
        rw [Fin.prod_univ_castSucc]
        refine mul_le_mul ?_ ?_ (Real.gurvitsFactor_pos _).le
          (prod_nonneg fun _ _ ↦ (Real.gurvitsFactor_pos _).le)
        · refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.gurvitsFactor_pos _).le) fun j _ ↦ ?_
          exact Real.gurvitsFactor_antitone (min_le_min le_rfl
            (degreeOf_pderivLastEvalZero_le p j))
        · have hdeg_le : p.degreeOf (Fin.last m) ≤ m + 1 := hp.1.degreeOf_le (Fin.last m)
          have hmin_eq : min ((Fin.last m).val + 1) (p.degreeOf (Fin.last m)) =
              p.degreeOf (Fin.last m) := min_eq_right hdeg_le
          rw [hmin_eq]
      calc (∏ i : Fin (m + 1), Real.gurvitsFactor (min (i.val + 1) (p.degreeOf i))) *
              p.polyCapacity
          ≤ ((∏ j : Fin m, Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j))) *
              Real.gurvitsFactor (p.degreeOf (Fin.last m))) * p.polyCapacity :=
            mul_le_mul_of_nonneg_right hprod_le (polyCapacity_nonneg hp.2)
        _ = (∏ j : Fin m, Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j))) *
              (Real.gurvitsFactor (p.degreeOf (Fin.last m)) * p.polyCapacity) := by ring
        _ ≤ (∏ j : Fin m, Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j))) * q.polyCapacity :=
            mul_le_mul_of_nonneg_left hstep (prod_nonneg fun _ _ ↦ (Real.gurvitsFactor_pos _).le)
        _ ≤ p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := ih

/-- For any homogeneous H-stable
polynomial `p ∈ Hom_{+}(Fin n, n)`, `[x_1 ⋯ x_n] p ≥ vdw(n) * Cap(p)`. -/
theorem coeff_ones_ge_vdwConst_mul_polyCapacity {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.HasNonnegHomogCoeffs n) (hstab : (p.map (algebraMap ℝ ℂ)).IsHStable) :
    Real.vdwConst n * p.polyCapacity ≤
      p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  refine le_trans ?_ (coeff_ones_ge_prod_gurvitsFactor_mul_polyCapacity hp hstab)
  refine mul_le_mul_of_nonneg_right ?_ (polyCapacity_nonneg hp.2)
  rw [← Real.prod_gurvitsFactor_range_eq_vdwConst, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.gurvitsFactor_pos _).le) fun i _ ↦
    Real.gurvitsFactor_antitone (min_le_left _ _)

end MvPolynomial
