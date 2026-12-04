module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
public import PaperLib.Geometry.CurvatureFlow.CurvatureMoments
public import PaperLib.Geometry.GeometricFlow.HypersurfacePinching
public import PaperLib.Geometry.GeometricFlow.ShiftedCurvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shifted Elementary Symmetric Curvatures, Outer-Parallel Expansions, and Conformal Formulas

Under standard Lean axioms, algebraic, combinatorial, and analytic theory for normalized and
shifted elementary
symmetric curvatures in $\mathbb{H}^{n+1}$, outer-parallel hypersurface curvature transformations
(finite curvatures and generalized projective pairs encoding $\kappa_i \in [1, \infty]$), and the
Poincaré-ball conformal inner-parallel curvature formula.

## Main declarations

- **Shifted and generalized curvatures** (extending `normElemSymm` from
  `ShiftedCurvature`): `TauCeti.shiftedElemSymmCurv` (`_def`, `_zero`, `_one`, `_eq_zero_of_lt`,
  `_const`, `_const_one`, `_nonneg`, `_pos`), `TauCeti.shiftedCurvQuot`
  (`_def`, `_const`, `_nonneg`, `_pos`), `TauCeti.mccoyCurvatureAvg_shiftedCurvQuot`,
  `TauCeti.shiftedElemSymmCurv_eq_sum`, `TauCeti.normElemSymm_eq_sum_shifted`.
- **Newton–Maclaurin and derivative contractions**: `TauCeti.normElemSymm_newton`,
  `TauCeti.shiftedElemSymmCurv_newton`, `TauCeti.shiftedElemSymmCurv_step_ineq`,
  `TauCeti.normElemSymmDeriv` (`_def`, `_zero`, `_one`, `_nonneg`), `TauCeti.shiftedCurvQuotDeriv`
  (`_def`), `TauCeti.sum_normElemSymmDeriv`, `TauCeti.sum_mul_normElemSymmDeriv`,
  `TauCeti.sum_sq_mul_normElemSymmDeriv`, `TauCeti.shiftedCurv_reaction_identity`,
  `TauCeti.shiftedCurv_reaction_div_le`, `TauCeti.sum_shiftedCurvQuotDeriv_eq`,
  `TauCeti.sum_shiftedCurvQuotDeriv_bounds`, `TauCeti.sq_le_sum_sq_mul_shiftedCurvQuotDeriv`.
- **Outer-parallel curvatures and projective densities**: `TauCeti.parallelCurv` (`_def`, `_zero`,
  `_denom_pos`, `_sub_one`, `_lt_coth`, `_pullback_sff`, `_pullback_sff_sub`),
  `TauCeti.one_le_parallelCurv`, `TauCeti.genElemSymm` (`_def`, `_zero`, `_eq_zero_of_lt`,
  `_nonneg`, `_swap`, `_smul_left`, `_mul_eq_normElemSymm`, `_add_smul`, `_eq_sum_shifted`),
  `TauCeti.genShiftedElemSymm` (`_def`, `_zero`, `_eq_zero_of_lt`, `_eq_genElemSymm`, `_nonneg`,
  `_mul_eq_shiftedElemSymmCurv`, `_eq_sum`, `_parallelProj`), `TauCeti.parallelProjA` (`_def`,
  `_zero`, `_sub_parallelProjB`), `TauCeti.parallelProjB` (`_def`, `_zero`, `_eq_exp_add_sinh`),
  `TauCeti.abs_genShiftedElemSymm_parallelProj_sub_le`,
  `TauCeti.integral_abs_genShiftedElemSymm_parallelProj_sub_le`,
  `TauCeti.integral_abs_genShiftedElemSymm_parallelProj_sub_le_linear`, `TauCeti.curvWeight`
  (`_def`), `TauCeti.parallelCurvWeight` (`_def`), `TauCeti.parallelCurvJacobian` (`_def`),
  `TauCeti.parallelCurvJacobian_mul_weight_mul_shiftedElemSymmCurv`.
- **Poincaré-ball conformal formulas**: `TauCeti.poincareHypCurv` (`_def`,
  `_innerParallel_sub_eq`, `_innerParallel_sub_ge`), `TauCeti.euclInnerParallelCurv` (`_def`,
  `_zero`), `TauCeti.one_lt_of_one_le_poincareHypCurv`.
- **Concrete witnesses**: `TauCeti.shiftedElemSymmCurv_fin_two_witness`,
  `TauCeti.shiftedCurvQuot_fin_two_witness`, `TauCeti.genShiftedElemSymm_infinite_curv_witness`,
  `TauCeti.parallelCurv_witness`, `TauCeti.poincareHypCurv_witness`,
  `TauCeti.shiftedElemSymmCurv_neg_witness`.
-/

public section
open PaperLib.Geometry.GeometricFlow

noncomputable section

open Finset MeasureTheory

namespace TauCeti

/-! ### Normalized, Shifted, and Generalized Projective Curvatures -/

section GeneralizedProjective

variable {n : ℕ}

/-- The $l$-th shifted elementary symmetric curvature $\tilde{E}_l(\kappa) = E_l(\kappa - 1)$. -/
def shiftedElemSymmCurv (l : ℕ) (κ : Fin n → ℝ) : ℝ :=
  normElemSymm l (fun i ↦ κ i - 1)

theorem shiftedElemSymmCurv_def (l : ℕ) (κ : Fin n → ℝ) :
    shiftedElemSymmCurv l κ = normElemSymm l (fun i ↦ κ i - 1) := by rfl

@[simp, grind =]
theorem shiftedElemSymmCurv_zero (κ : Fin n → ℝ) : shiftedElemSymmCurv 0 κ = 1 := by
  simp [shiftedElemSymmCurv_def]

theorem shiftedElemSymmCurv_one (κ : Fin n → ℝ) :
    shiftedElemSymmCurv 1 κ = (∑ i : Fin n, (κ i - 1)) / (n : ℝ) := by
  rw [shiftedElemSymmCurv_def, normElemSymm_one]

@[simp, grind =]
theorem shiftedElemSymmCurv_eq_zero_of_lt {l : ℕ} (hl : n < l) (κ : Fin n → ℝ) :
    shiftedElemSymmCurv l κ = 0 := by
  rw [shiftedElemSymmCurv_def, normElemSymm_def, elemSymmCurv_eq_zero_of_lt hl, zero_div]

theorem shiftedElemSymmCurv_const {l : ℕ} (hl : l ≤ n) (c : ℝ) :
    shiftedElemSymmCurv l (fun _ : Fin n ↦ c) = (c - 1) ^ l := normElemSymm_const hl (c - 1)

@[simp, grind =]
theorem shiftedElemSymmCurv_const_one {l : ℕ} (hl : 1 ≤ l) :
    shiftedElemSymmCurv l (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  by_cases hln : l ≤ n
  · rw [shiftedElemSymmCurv_const hln 1, sub_self, zero_pow (by omega)]
  · exact shiftedElemSymmCurv_eq_zero_of_lt (Nat.lt_of_not_ge hln) _

theorem shiftedElemSymmCurv_nonneg {l : ℕ} {κ : Fin n → ℝ} (hκ : ∀ i, 1 ≤ κ i) :
    0 ≤ shiftedElemSymmCurv l κ := normElemSymm_nonneg l fun i ↦ sub_nonneg.mpr (hκ i)

theorem shiftedElemSymmCurv_pos {l : ℕ} (hl : l ≤ n) {κ : Fin n → ℝ}
    (hκ : ∀ i, 1 < κ i) : 0 < shiftedElemSymmCurv l κ :=
  normElemSymm_pos hl fun i ↦ sub_pos.mpr (hκ i)

/-- The shifted curvature quotient $F(\kappa) = \tilde{E}_{k+1}(\kappa) / \tilde{E}_k(\kappa)$. -/
def shiftedCurvQuot (k : ℕ) (κ : Fin n → ℝ) : ℝ :=
  shiftedElemSymmCurv (k + 1) κ / shiftedElemSymmCurv k κ

theorem shiftedCurvQuot_def (k : ℕ) (κ : Fin n → ℝ) :
    shiftedCurvQuot k κ = shiftedElemSymmCurv (k + 1) κ / shiftedElemSymmCurv k κ := by rfl

theorem shiftedCurvQuot_const {k : ℕ} (hk : k + 1 ≤ n) {c : ℝ} (hc : c ≠ 1) :
    shiftedCurvQuot k (fun _ : Fin n ↦ c) = c - 1 := by
  rw [shiftedCurvQuot_def, shiftedElemSymmCurv_const hk c,
    shiftedElemSymmCurv_const (Nat.le_of_succ_le hk) c, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.mpr hc))]

theorem shiftedCurvQuot_nonneg {k : ℕ} {κ : Fin n → ℝ} (hκ : ∀ i, 1 ≤ κ i) :
    0 ≤ shiftedCurvQuot k κ :=
  div_nonneg (shiftedElemSymmCurv_nonneg hκ) (shiftedElemSymmCurv_nonneg hκ)

theorem shiftedCurvQuot_pos {k : ℕ} (hk : k + 1 ≤ n) {κ : Fin n → ℝ}
    (hκ : ∀ i, 1 < κ i) : 0 < shiftedCurvQuot k κ :=
  div_pos (shiftedElemSymmCurv_pos hk hκ) (shiftedElemSymmCurv_pos (Nat.le_of_succ_le hk) hκ)

/-- McCoy weighted average of $F = \tilde{E}_{k+1} / \tilde{E}_k$ with weight $\tilde{E}_k$. -/
theorem mccoyCurvatureAvg_shiftedCurvQuot {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (k : ℕ) (κ : M → Fin n → ℝ)
    (hκ : ∀ x, shiftedElemSymmCurv k (κ x) ≠ 0) :
    mccoyCurvatureAvg μ (fun x ↦ shiftedCurvQuot k (κ x))
        (fun x ↦ shiftedElemSymmCurv k (κ x)) =
      (∫ x, shiftedElemSymmCurv (k + 1) (κ x) ∂μ) /
        (∫ x, shiftedElemSymmCurv k (κ x) ∂μ) := by
  rw [mccoyCurvatureAvg_def]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [shiftedCurvQuot_def, div_mul_cancel₀ _ (hκ x)])

/-- Homogeneous projective $l$-th elementary symmetric curvature density $g_\Omega E_l(a, b)$. -/
def genElemSymm (l : ℕ) (a b : Fin n → ℝ) : ℝ :=
  (Nat.choose n l : ℝ)⁻¹ * ∑ I ∈ (univ : Finset (Fin n)).powersetCard l,
    (∏ i ∈ I, a i) * (∏ i ∈ univ \ I, b i)

theorem genElemSymm_def (l : ℕ) (a b : Fin n → ℝ) :
    genElemSymm l a b = (Nat.choose n l : ℝ)⁻¹ *
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard l,
        (∏ i ∈ I, a i) * (∏ i ∈ univ \ I, b i) := by rfl

@[simp, grind =]
theorem genElemSymm_zero (a b : Fin n → ℝ) : genElemSymm 0 a b = ∏ i : Fin n, b i := by
  simp [genElemSymm_def]

@[simp, grind =]
theorem genElemSymm_eq_zero_of_lt {l : ℕ} (hl : n < l) (a b : Fin n → ℝ) :
    genElemSymm l a b = 0 := by
  rw [genElemSymm_def, powersetCard_eq_empty.mpr (by simpa using hl), sum_empty, mul_zero]

theorem genElemSymm_nonneg {l : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) : 0 ≤ genElemSymm l a b := by
  rw [genElemSymm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦
    mul_nonneg (prod_nonneg fun i _ ↦ ha i) (prod_nonneg fun i _ ↦ hb i))

/-- Complement symmetry `genElemSymm l a b = genElemSymm (n - l) b a` for $l \le n$. -/
theorem genElemSymm_swap {l : ℕ} (hl : l ≤ n) (a b : Fin n → ℝ) :
    genElemSymm l a b = genElemSymm (n - l) b a := by
  rw [genElemSymm_def, genElemSymm_def, Nat.choose_symm hl]; congr 1
  refine sum_bij (fun I _ ↦ univ \ I)
    (fun I hI ↦ mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin,
        (mem_powersetCard.mp hI).2]⟩)
    (fun I₁ _ I₂ _ h ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (subset_univ I₁),
        ← Finset.sdiff_sdiff_eq_self (subset_univ I₂), h])
    (fun J hJ ↦ ⟨univ \ J, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin,
        (mem_powersetCard.mp hJ).2]; omega⟩, Finset.sdiff_sdiff_eq_self (subset_univ J)⟩)
    (fun I _ ↦ by rw [Finset.sdiff_sdiff_eq_self (subset_univ I), mul_comm])

/-- Homogeneity of `genElemSymm` in its first projective argument. -/
theorem genElemSymm_smul_left (l : ℕ) (c : ℝ) (a b : Fin n → ℝ) :
    genElemSymm l (fun i ↦ c * a i) b = c ^ l * genElemSymm l a b := by
  rw [genElemSymm_def, genElemSymm_def, mul_left_comm]; congr 1; rw [mul_sum]
  exact sum_congr rfl fun I hI ↦ by
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hI).2, mul_assoc]

/-- Agreement of `genElemSymm` with `normElemSymm` on finite curvatures $a_i = \kappa_i b_i$. -/
theorem genElemSymm_mul_eq_normElemSymm (l : ℕ) (κ b : Fin n → ℝ) :
    genElemSymm l (fun i ↦ κ i * b i) b = (∏ i : Fin n, b i) * normElemSymm l κ := by
  rw [genElemSymm_def, normElemSymm_def, elemSymmCurv_def, div_eq_inv_mul,
    mul_left_comm]; congr 1; rw [mul_sum]
  exact sum_congr rfl fun I _ ↦ by
    rw [prod_mul_distrib, mul_assoc, ← compl_eq_univ_sdiff, prod_mul_prod_compl I b, mul_comm]

private lemma card_filter_supset {k : ℕ} (J : Finset (Fin n)) (hJk : J.card ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter fun I ↦ J ⊆ I).card =
      Nat.choose (n - J.card) (k - J.card) := by
  rw [card_bij (fun I _ ↦ I \ J)
      (fun I hI ↦ mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ I) Subset.rfl, by
        rw [card_sdiff_of_subset (mem_filter.mp hI).2,
          (mem_powersetCard.mp (mem_filter.mp hI).1).2]⟩)
      (fun I₁ hI₁ I₂ hI₂ h ↦ by
        rw [← sdiff_union_of_subset (mem_filter.mp hI₁).2,
          ← sdiff_union_of_subset (mem_filter.mp hI₂).2, h])
      (fun K hK ↦ by
        have hd : Disjoint K J :=
          disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hK).1 h)).2
        exact ⟨K ∪ J, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_union_of_disjoint hd, (mem_powersetCard.mp hK).2]; omega⟩,
          subset_union_right⟩, union_sdiff_cancel_right hd⟩)
      (t := (univ \ J).powersetCard (k - J.card)),
    card_powersetCard, card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin]

/-- Binomial shift identity for homogeneous projective curvature densities ($k \le n$). -/
theorem genElemSymm_add_smul {k : ℕ} (hk : k ≤ n) (c : ℝ) (a b : Fin n → ℝ) :
    genElemSymm k (fun i ↦ a i + c * b i) b =
      ∑ l ∈ range (k + 1), c ^ (k - l) * (Nat.choose k l : ℝ) * genElemSymm l a b := by
  let f : Finset (Fin n) → ℝ :=
    fun J ↦ c ^ (k - J.card) * ((∏ j ∈ J, a j) * (∏ j ∈ univ \ J, b j))
  have hexp : ∀ I ∈ (univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ I, (a i + c * b i)) * (∏ i ∈ univ \ I, b i) = ∑ J ∈ I.powerset, f J := by
    intro I hI; rw [prod_add, sum_mul]; refine sum_congr rfl fun J hJ ↦ ?_
    have hJI : J ⊆ I := mem_powerset.mp hJ
    rw [prod_mul_distrib, prod_const, card_sdiff_of_subset hJI, (mem_powersetCard.mp hI).2]
    have hpb : (∏ i ∈ I \ J, b i) * (∏ i ∈ univ \ I, b i) = ∏ j ∈ univ \ J, b j := by
      rw [← prod_union (disjoint_left.mpr fun _ h1 h2 ↦
        (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)]
      congr 1; ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 hxJ ↦ h2 (hJI hxJ)),
        fun hxJ ↦ (em (x ∈ I)).elim (fun hxI ↦ Or.inl ⟨hxI, hxJ⟩) Or.inr⟩
    simp only [f]; linear_combination (c ^ (k - J.card) * ∏ j ∈ J, a j) * hpb
  have hsum : ∑ I ∈ (univ : Finset (Fin n)).powersetCard k, ∑ J ∈ I.powerset, f J =
      ∑ l ∈ range (k + 1), c ^ (k - l) * (Nat.choose (n - l) (k - l) : ℝ) *
        ∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
          (∏ j ∈ J, a j) * (∏ j ∈ univ \ J, b j) := by
    have h1 : ∑ I ∈ (univ : Finset (Fin n)).powersetCard k, ∑ J ∈ I.powerset, f J =
        ∑ J ∈ (univ : Finset (Fin n)).powerset,
          (((univ : Finset (Fin n)).powersetCard k).filter fun I ↦ J ⊆ I).card • f J := by
      trans ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ J ∈ (univ : Finset (Fin n)).powerset, if J ⊆ I then f J else 0
      · exact sum_congr rfl fun _ _ ↦ by
          rw [← sum_filter]; exact sum_congr (by ext J; simp) (by simp)
      · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const]
    rw [h1, show ∑ J ∈ (univ : Finset (Fin n)).powerset,
          (((univ : Finset (Fin n)).powersetCard k).filter fun I ↦ J ⊆ I).card • f J =
        ∑ l ∈ range (k + 1), ∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
          (((univ : Finset (Fin n)).powersetCard k).filter fun I ↦ J ⊆ I).card • f J by
      rw [← sum_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)]
      refine (sum_subset (fun J _ ↦ mem_powerset.mpr (subset_univ J)) fun J _ hJn ↦ ?_).symm
      have hgt : k < J.card := by
        by_contra hle; exact hJn (mem_biUnion.mpr ⟨J.card, mem_range.mpr (by omega),
          mem_powersetCard.mpr ⟨subset_univ J, rfl⟩⟩)
      rw [filter_eq_empty_iff.mpr fun I hI hJI ↦ by
        have := (mem_powersetCard.mp hI).2; have := card_le_card hJI; omega, card_empty, zero_smul]]
    refine sum_congr rfl fun l hl ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun J hJ ↦ ?_
    have hJc : J.card = l := (mem_powersetCard.mp hJ).2
    rw [card_filter_supset J (hJc ▸ Nat.lt_succ_iff.mp (mem_range.mp hl)), hJc, nsmul_eq_mul]
    simp only [f, hJc]; ring
  rw [genElemSymm_def, sum_congr rfl hexp, hsum, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hck : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hcl : (Nat.choose n l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hlk.trans hk)).ne'
  have hbn : (Nat.choose n k : ℝ) * (Nat.choose k l : ℝ) =
      (Nat.choose n l : ℝ) * (Nat.choose (n - l) (k - l) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) (k := k) (s := l) hlk)
  have hr : (Nat.choose n k : ℝ)⁻¹ * (Nat.choose (n - l) (k - l) : ℝ) =
      (Nat.choose k l : ℝ) * (Nat.choose n l : ℝ)⁻¹ := by field_simp [hck, hcl]; linarith
  rw [genElemSymm_def]
  linear_combination (c ^ (k - l) * ∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
    (∏ j ∈ J, a j) * ∏ j ∈ univ \ J, b j) * hr

/-- Homogeneous projective $l$-th shifted elementary symmetric curvature density
$g_\Omega \tilde{E}_l(a, b)$. -/
def genShiftedElemSymm (l : ℕ) (a b : Fin n → ℝ) : ℝ :=
  (Nat.choose n l : ℝ)⁻¹ * ∑ I ∈ (univ : Finset (Fin n)).powersetCard l,
    (∏ i ∈ I, (a i - b i)) * (∏ i ∈ univ \ I, b i)

theorem genShiftedElemSymm_def (l : ℕ) (a b : Fin n → ℝ) :
    genShiftedElemSymm l a b = (Nat.choose n l : ℝ)⁻¹ *
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard l,
        (∏ i ∈ I, (a i - b i)) * (∏ i ∈ univ \ I, b i) := by rfl

theorem genShiftedElemSymm_eq_genElemSymm (l : ℕ) (a b : Fin n → ℝ) :
    genShiftedElemSymm l a b = genElemSymm l (fun i ↦ a i - b i) b := by
  rw [genShiftedElemSymm_def, genElemSymm_def]

@[simp, grind =]
theorem genShiftedElemSymm_zero (a b : Fin n → ℝ) :
    genShiftedElemSymm 0 a b = ∏ i : Fin n, b i := by
  rw [genShiftedElemSymm_eq_genElemSymm, genElemSymm_zero]

@[simp, grind =]
theorem genShiftedElemSymm_eq_zero_of_lt {l : ℕ} (hl : n < l) (a b : Fin n → ℝ) :
    genShiftedElemSymm l a b = 0 := by
  rw [genShiftedElemSymm_eq_genElemSymm, genElemSymm_eq_zero_of_lt hl]

theorem genShiftedElemSymm_nonneg {l : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, b i ≤ a i)
    (hb : ∀ i, 0 ≤ b i) : 0 ≤ genShiftedElemSymm l a b := by
  rw [genShiftedElemSymm_eq_genElemSymm]
  exact genElemSymm_nonneg (fun i ↦ sub_nonneg.mpr (hab i)) hb

/-- Agreement of `genShiftedElemSymm` with `shiftedElemSymmCurv` on finite curvatures. -/
theorem genShiftedElemSymm_mul_eq_shiftedElemSymmCurv (l : ℕ) (κ b : Fin n → ℝ) :
    genShiftedElemSymm l (fun i ↦ κ i * b i) b =
      (∏ i : Fin n, b i) * shiftedElemSymmCurv l κ := by
  rw [genShiftedElemSymm_eq_genElemSymm,
    show (fun i ↦ κ i * b i - b i) = fun i ↦ (κ i - 1) * b i from funext fun _ ↦ by ring,
    genElemSymm_mul_eq_normElemSymm, shiftedElemSymmCurv_def]

/-- Generalized binomial shift identity ($k \le n$):
$g_\Omega \tilde{E}_k = \sum_{l=0}^k (-1)^{k-l} \binom{k}{l} g_\Omega E_l$. -/
theorem genShiftedElemSymm_eq_sum {k : ℕ} (hk : k ≤ n) (a b : Fin n → ℝ) :
    genShiftedElemSymm k a b = ∑ l ∈ range (k + 1),
      (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * genElemSymm l a b := by
  rw [genShiftedElemSymm_eq_genElemSymm,
    show (fun i ↦ a i - b i) = fun i ↦ a i + (-1 : ℝ) * b i from funext fun _ ↦ by ring,
    genElemSymm_add_smul hk (-1) a b]

/-- Inverse generalized binomial shift identity ($k \le n$):
$g_\Omega E_k = \sum_{l=0}^k \binom{k}{l} g_\Omega \tilde{E}_l$. -/
theorem genElemSymm_eq_sum_shifted {k : ℕ} (hk : k ≤ n) (a b : Fin n → ℝ) :
    genElemSymm k a b =
      ∑ l ∈ range (k + 1), (Nat.choose k l : ℝ) * genShiftedElemSymm l a b := by
  conv_lhs => rw [show a = fun i ↦ (a i - b i) + (1 : ℝ) * b i from funext fun _ ↦ by ring]
  rw [genElemSymm_add_smul hk 1 (fun i ↦ a i - b i) b]
  exact sum_congr rfl fun _ _ ↦ by rw [one_pow, one_mul, genShiftedElemSymm_eq_genElemSymm]

/-- Exact binomial shift identity for finite curvatures ($k \le n$). -/
theorem shiftedElemSymmCurv_eq_sum {k : ℕ} (hk : k ≤ n) (κ : Fin n → ℝ) :
    shiftedElemSymmCurv k κ = ∑ l ∈ range (k + 1),
      (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * normElemSymm l κ := by
  have h := genShiftedElemSymm_eq_sum hk (fun i ↦ κ i * 1) (fun _ ↦ 1)
  simp only [genShiftedElemSymm_mul_eq_shiftedElemSymmCurv, genElemSymm_mul_eq_normElemSymm,
    prod_const_one, one_mul] at h; exact h

/-- Inverse binomial shift identity for finite curvatures ($k \le n$). -/
theorem normElemSymm_eq_sum_shifted {k : ℕ} (hk : k ≤ n) (κ : Fin n → ℝ) :
    normElemSymm k κ =
      ∑ l ∈ range (k + 1), (Nat.choose k l : ℝ) * shiftedElemSymmCurv l κ := by
  have h := genElemSymm_eq_sum_shifted hk (fun i ↦ κ i * 1) (fun _ ↦ 1)
  simp only [genShiftedElemSymm_mul_eq_shiftedElemSymmCurv, genElemSymm_mul_eq_normElemSymm,
    prod_const_one, one_mul] at h; exact h

end GeneralizedProjective

/-! ### Newton–Maclaurin Inequalities and Derivative Contractions -/

section NewtonAndDerivatives

variable {n : ℕ}

/-- Newton's inequality for normalized elementary symmetric curvatures ($k + 1 < n$). -/
theorem normElemSymm_newton {k : ℕ} (hk : k + 1 < n) (κ : Fin n → ℝ) :
    normElemSymm k κ * normElemSymm (k + 2) κ ≤ normElemSymm (k + 1) κ ^ 2 := by
  simpa only [normElemSymm_def, elemSymmCurv_def, Nat.add_sub_cancel] using
    TauCeti.PDE.newton_ineq_esymm (N := n) (j := k + 1) (by omega) hk κ

/-- Newton's inequality for shifted elementary symmetric curvatures ($k + 1 < n$). -/
theorem shiftedElemSymmCurv_newton {k : ℕ} (hk : k + 1 < n) (κ : Fin n → ℝ) :
    shiftedElemSymmCurv k κ * shiftedElemSymmCurv (k + 2) κ ≤
      shiftedElemSymmCurv (k + 1) κ ^ 2 := normElemSymm_newton hk (fun i ↦ κ i - 1)

/-- Step comparison from Newton's inequality ($k + 1 < n$, $\tilde{E}_k(\kappa) > 0$). -/
theorem shiftedElemSymmCurv_step_ineq {k : ℕ} (hk : k + 1 < n) {κ : Fin n → ℝ}
    (hEk : 0 < shiftedElemSymmCurv k κ) (φ : ℝ) :
    shiftedElemSymmCurv (k + 2) κ - φ * shiftedElemSymmCurv (k + 1) κ ≤
      shiftedCurvQuot k κ * (shiftedElemSymmCurv (k + 1) κ - φ * shiftedElemSymmCurv k κ) := by
  have hnewt := shiftedElemSymmCurv_newton hk κ
  rw [shiftedCurvQuot_def, show shiftedElemSymmCurv (k + 1) κ / shiftedElemSymmCurv k κ *
      (shiftedElemSymmCurv (k + 1) κ - φ * shiftedElemSymmCurv k κ) =
      shiftedElemSymmCurv (k + 1) κ ^ 2 / shiftedElemSymmCurv k κ -
        φ * shiftedElemSymmCurv (k + 1) κ by field_simp [hEk.ne']]
  have hdiv : shiftedElemSymmCurv (k + 2) κ ≤
      shiftedElemSymmCurv (k + 1) κ ^ 2 / shiftedElemSymmCurv k κ :=
    (le_div_iff₀ hEk).mpr (by linarith)
  linarith

private lemma esymmErase_eq (m : ℕ) (s : Fin n → ℝ) (i : Fin n) :
    TauCeti.PDE.esymmErase m s i = ((univ.erase i).powersetCard m).sum fun t ↦ t.prod s := rfl

/-- Partial derivative $\frac{\partial E_l}{\partial s_i}(s)$ of `normElemSymm`. -/
def normElemSymmDeriv (l : ℕ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  if l = 0 then 0 else TauCeti.PDE.esymmErase (l - 1) s i / (Nat.choose n l : ℝ)

theorem normElemSymmDeriv_def (l : ℕ) (s : Fin n → ℝ) (i : Fin n) :
    normElemSymmDeriv l s i =
      if l = 0 then 0 else TauCeti.PDE.esymmErase (l - 1) s i / (Nat.choose n l : ℝ) := by rfl

@[simp, grind =]
theorem normElemSymmDeriv_zero (s : Fin n → ℝ) (i : Fin n) : normElemSymmDeriv 0 s i = 0 := by
  simp [normElemSymmDeriv_def]

@[simp, grind =]
theorem normElemSymmDeriv_one (s : Fin n → ℝ) (i : Fin n) :
    normElemSymmDeriv 1 s i = (n : ℝ)⁻¹ := by simp [normElemSymmDeriv_def, esymmErase_eq]

theorem normElemSymmDeriv_nonneg (l : ℕ) {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (i : Fin n) :
    0 ≤ normElemSymmDeriv l s i := by
  rw [normElemSymmDeriv_def]; split_ifs
  · exact le_rfl
  · rw [esymmErase_eq]
    exact div_nonneg (sum_nonneg fun _ _ ↦ prod_nonneg fun j _ ↦ hs j) (Nat.cast_nonneg _)

/-- Partial derivative $\frac{\partial}{\partial s_i}(E_{k+1}(s) / E_k(s))$. -/
def shiftedCurvQuotDeriv (k : ℕ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  (normElemSymmDeriv (k + 1) s i * normElemSymm k s -
      normElemSymm (k + 1) s * normElemSymmDeriv k s i) / normElemSymm k s ^ 2

theorem shiftedCurvQuotDeriv_def (k : ℕ) (s : Fin n → ℝ) (i : Fin n) :
    shiftedCurvQuotDeriv k s i =
      (normElemSymmDeriv (k + 1) s i * normElemSymm k s -
          normElemSymm (k + 1) s * normElemSymmDeriv k s i) / normElemSymm k s ^ 2 := by
  rfl

private lemma filter_notMem_powersetCard (m : ℕ) (i : Fin n) :
    ((univ : Finset (Fin n)).powersetCard m).filter (fun t ↦ i ∉ t) =
      (univ.erase i).powersetCard m := by
  ext t; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun ⟨hc, hi⟩ ↦
      ⟨fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hi (h ▸ hx), mem_univ x⟩, hc⟩,
    fun ⟨hs, hc⟩ ↦ ⟨hc, fun hi ↦ notMem_erase i univ (hs hi)⟩⟩

private lemma esymmErase_succ_recurrence (m : ℕ) (s : Fin n → ℝ) (i : Fin n) :
    elemSymmCurv (m + 1) s =
      s i * TauCeti.PDE.esymmErase m s i + TauCeti.PDE.esymmErase (m + 1) s i := by
  rw [elemSymmCurv_def, esymmErase_eq, esymmErase_eq,
    ← sum_filter_add_sum_filter_not _ (fun t ↦ i ∈ t), filter_notMem_powersetCard]
  congr 1; rw [mul_sum]
  refine (sum_bij (fun t _ ↦ insert i t)
    (fun t ht ↦ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem fun h ↦ notMem_erase i univ ((mem_powersetCard.mp ht).1 h),
        (mem_powersetCard.mp ht).2]⟩, mem_insert_self i t⟩)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have h₁ : i ∉ t₁ := fun h ↦ notMem_erase i univ ((mem_powersetCard.mp ht₁).1 h)
      have h₂ : i ∉ t₂ := fun h ↦ notMem_erase i univ ((mem_powersetCard.mp ht₂).1 h)
      simpa [erase_insert h₁, erase_insert h₂] using
        congrArg (fun t : Finset (Fin n) ↦ t.erase i) heq)
    (fun t ht ↦ ⟨t.erase i, mem_powersetCard.mpr ⟨erase_subset_erase i (subset_univ t), by
      rw [card_erase_of_mem (mem_filter.mp ht).2,
        (mem_powersetCard.mp (mem_filter.mp ht).1).2]; simp⟩,
      insert_erase (mem_filter.mp ht).2⟩)
    (fun t ht ↦ (prod_insert fun h ↦
      notMem_erase i univ ((mem_powersetCard.mp ht).1 h)).symm)).symm

private lemma sum_esymmErase (m : ℕ) (s : Fin n → ℝ) :
    ∑ i : Fin n, TauCeti.PDE.esymmErase m s i = ((n - m : ℕ) : ℝ) * elemSymmCurv m s := by
  simp_rw [show ∀ i : Fin n, TauCeti.PDE.esymmErase m s i =
    ∑ t ∈ (univ : Finset (Fin n)).powersetCard m, if i ∉ t then t.prod s else 0 from
    fun i ↦ by rw [esymmErase_eq, ← filter_notMem_powersetCard, sum_filter]]
  rw [sum_comm, elemSymmCurv_def, mul_sum]
  exact sum_congr rfl fun t ht ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      show (univ.filter fun i : Fin n ↦ i ∉ t) = univ \ t from by ext i; simp,
      card_sdiff_of_subset (subset_univ t), card_univ, Fintype.card_fin,
      (mem_powersetCard.mp ht).2]

private lemma sum_mul_esymmErase (m : ℕ) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i * TauCeti.PDE.esymmErase m s i =
      ((m + 1 : ℕ) : ℝ) * elemSymmCurv (m + 1) s := by
  simp_rw [show ∀ i : Fin n, s i * TauCeti.PDE.esymmErase m s i =
    ∑ t ∈ (univ : Finset (Fin n)).powersetCard (m + 1), if i ∈ t then t.prod s else 0 from
    fun i ↦ by
      have hrec := esymmErase_succ_recurrence m s i
      rw [elemSymmCurv_def, esymmErase_eq (m + 1),
        ← sum_filter_add_sum_filter_not _ (fun t ↦ i ∈ t), filter_notMem_powersetCard] at hrec
      rw [← sum_filter]; linarith]
  rw [sum_comm, elemSymmCurv_def, mul_sum]
  exact sum_congr rfl fun t ht ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      show (univ.filter fun i : Fin n ↦ i ∈ t) = t from by ext i; simp,
      (mem_powersetCard.mp ht).2]

private lemma normElemSymmDeriv_of_ne_zero {l : ℕ} (hl0 : l ≠ 0) (s : Fin n → ℝ)
    (i : Fin n) :
    normElemSymmDeriv l s i = TauCeti.PDE.esymmErase (l - 1) s i / (Nat.choose n l : ℝ) := by
  rw [normElemSymmDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl0]

/-- Sum of partial derivatives: $\sum_i \frac{\partial E_l}{\partial s_i}(s) = l E_{l-1}(s)$. -/
theorem sum_normElemSymmDeriv {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) (s : Fin n → ℝ) :
    ∑ i : Fin n, normElemSymmDeriv l s i = (l : ℝ) * normElemSymm (l - 1) s := by
  have hcl : (Nat.choose n l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
  have hcp : (Nat.choose n (l - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  simp_rw [normElemSymmDeriv_of_ne_zero (by omega : l ≠ 0)]
  rw [← sum_div, sum_esymmErase, normElemSymm_def]
  have hbn : (l : ℝ) * (Nat.choose n l : ℝ) =
      ((n - (l - 1) : ℕ) : ℝ) * (Nat.choose n (l - 1) : ℝ) := by
    have h2 := Nat.choose_succ_right_eq n (l - 1); rw [Nat.sub_add_cancel hl1] at h2
    exact_mod_cast (show l * Nat.choose n l = (n - (l - 1)) * Nat.choose n (l - 1) by linarith)
  field_simp [hcl, hcp]; linear_combination -elemSymmCurv (l - 1) s * hbn

/-- Euler homogeneity contraction: $\sum_i s_i \frac{\partial E_l}{\partial s_i}(s) = l E_l(s)$. -/
theorem sum_mul_normElemSymmDeriv {l : ℕ} (hln : l ≤ n) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i * normElemSymmDeriv l s i = (l : ℝ) * normElemSymm l s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · simp_rw [normElemSymmDeriv_of_ne_zero (by omega : l ≠ 0), mul_div_assoc']
    rw [← sum_div, sum_mul_esymmErase, Nat.sub_add_cancel hl1, normElemSymm_def,
      mul_div_assoc]

/-- Quadratic contraction:
$\sum_i s_i^2 \frac{\partial E_l}{\partial s_i}(s) = n E_1(s) E_l(s) - (n - l) E_{l+1}(s)$. -/
theorem sum_sq_mul_normElemSymmDeriv {l : ℕ} (hln : l ≤ n) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i ^ 2 * normElemSymmDeriv l s i =
      (n : ℝ) * normElemSymm 1 s * normElemSymm l s -
        ((n - l : ℕ) : ℝ) * normElemSymm (l + 1) s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcl : (Nat.choose n l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
    have hrec_sq : ∑ i : Fin n, s i ^ 2 * TauCeti.PDE.esymmErase (l - 1) s i =
        (∑ i : Fin n, s i) * elemSymmCurv l s -
          ((l + 1 : ℕ) : ℝ) * elemSymmCurv (l + 1) s := by
      simp_rw [show ∀ i : Fin n, s i ^ 2 * TauCeti.PDE.esymmErase (l - 1) s i =
        s i * elemSymmCurv l s - s i * TauCeti.PDE.esymmErase l s i from fun i ↦ by
        have h := esymmErase_succ_recurrence (l - 1) s i; rw [Nat.sub_add_cancel hl1] at h
        linear_combination -s i * h]
      rw [sum_sub_distrib, ← sum_mul, sum_mul_esymmErase]
    simp_rw [normElemSymmDeriv_of_ne_zero (by omega : l ≠ 0), mul_div_assoc']
    rw [← sum_div, hrec_sq, sub_div, normElemSymm_one, mul_div_cancel₀ _ hn_ne,
      normElemSymm_def, normElemSymm_def]
    by_cases hlt : l < n
    · have hcs : (Nat.choose n (l + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hlt).ne'
      have hbn : ((l + 1 : ℕ) : ℝ) * (Nat.choose n (l + 1) : ℝ) =
          ((n - l : ℕ) : ℝ) * (Nat.choose n l : ℝ) := by
        exact_mod_cast (show (l + 1) * Nat.choose n (l + 1) = (n - l) * Nat.choose n l by
          linarith [Nat.choose_succ_right_eq n l])
      field_simp [hcl, hcs]; linear_combination -elemSymmCurv (l + 1) s * hbn
    · obtain rfl : l = n := by omega
      rw [Nat.sub_self, Nat.cast_zero, zero_mul,
        elemSymmCurv_eq_zero_of_lt (Nat.lt_succ_self l) s]; ring

/-- Exact shifted curvature flow reaction identity for $D = E_{k+1}(s) - \varphi E_k(s)$. -/
theorem shiftedCurv_reaction_identity {k : ℕ} (hk : k < n) (s : Fin n → ℝ) (φ : ℝ) :
    (∑ i : Fin n,
        (normElemSymmDeriv (k + 1) s i - φ * normElemSymmDeriv k s i) * (s i ^ 2 + 2 * s i)) -
      ((n : ℝ) + (n : ℝ) * normElemSymm 1 s) *
        (normElemSymm (k + 1) s - φ * normElemSymm k s) =
      (2 * (k : ℝ) + 2 - (n : ℝ) + ((n - k : ℕ) : ℝ) * φ) * normElemSymm (k + 1) s +
        ((n : ℝ) - 2 * (k : ℝ)) * φ * normElemSymm k s -
        ((n - k - 1 : ℕ) : ℝ) * normElemSymm (k + 2) s := by
  simp_rw [show ∀ i : Fin n,
    (normElemSymmDeriv (k + 1) s i - φ * normElemSymmDeriv k s i) * (s i ^ 2 + 2 * s i) =
      s i ^ 2 * normElemSymmDeriv (k + 1) s i + 2 * (s i * normElemSymmDeriv (k + 1) s i) -
        φ * (s i ^ 2 * normElemSymmDeriv k s i) - 2 * φ * (s i * normElemSymmDeriv k s i) from
    fun _ ↦ by ring]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_sq_mul_normElemSymmDeriv hk s, sum_mul_normElemSymmDeriv hk s,
    sum_sq_mul_normElemSymmDeriv (Nat.le_of_lt hk) s,
    sum_mul_normElemSymmDeriv (Nat.le_of_lt hk) s, show n - (k + 1) = n - k - 1 by omega]
  push_cast; ring

/-- Upper bound on the normalized shifted curvature flow reaction term divided by $E_k(s)$. -/
theorem shiftedCurv_reaction_div_le {k : ℕ} (hk : k < n) {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) {φ : ℝ} (hφ : 0 ≤ φ) :
    ((∑ i : Fin n,
          (normElemSymmDeriv (k + 1) s i - φ * normElemSymmDeriv k s i) * (s i ^ 2 + 2 * s i)) -
        ((n : ℝ) + (n : ℝ) * normElemSymm 1 s) *
          (normElemSymm (k + 1) s - φ * normElemSymm k s)) / normElemSymm k s ≤
      (|2 * (k : ℝ) + 2 - (n : ℝ)| + ((n - k : ℕ) : ℝ) * φ) *
        (normElemSymm (k + 1) s / normElemSymm k s) + |(n : ℝ) - 2 * (k : ℝ)| * φ := by
  rw [shiftedCurv_reaction_identity hk s φ]
  have hEk := normElemSymm_pos (Nat.le_of_lt hk) hs
  have hq : 0 ≤ normElemSymm (k + 1) s / normElemSymm k s :=
    div_nonneg (normElemSymm_nonneg (k + 1) fun i ↦ (hs i).le) hEk.le
  have hdrop :
      0 ≤ ((n - k - 1 : ℕ) : ℝ) * normElemSymm (k + 2) s / normElemSymm k s :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (normElemSymm_nonneg (k + 2) fun i ↦ (hs i).le))
      hEk.le
  have hdiv : ((2 * (k : ℝ) + 2 - (n : ℝ) + ((n - k : ℕ) : ℝ) * φ) *
        normElemSymm (k + 1) s + ((n : ℝ) - 2 * (k : ℝ)) * φ * normElemSymm k s -
        ((n - k - 1 : ℕ) : ℝ) * normElemSymm (k + 2) s) / normElemSymm k s =
      (2 * (k : ℝ) + 2 - (n : ℝ) + ((n - k : ℕ) : ℝ) * φ) *
        (normElemSymm (k + 1) s / normElemSymm k s) + ((n : ℝ) - 2 * (k : ℝ)) * φ -
        ((n - k - 1 : ℕ) : ℝ) * normElemSymm (k + 2) s / normElemSymm k s := by
    field_simp [hEk.ne']
  rw [hdiv]
  have h1 := mul_le_mul_of_nonneg_right
    (add_le_add_right (le_abs_self (2 * (k : ℝ) + 2 - (n : ℝ))) (((n - k : ℕ) : ℝ) * φ)) hq
  linarith [mul_le_mul_of_nonneg_right (le_abs_self ((n : ℝ) - 2 * (k : ℝ))) hφ]

/-- Exact trace of the derivative of $F = E_{k+1} / E_k$ for $1 \le k < n$ when $E_k(s) \neq 0$. -/
theorem sum_shiftedCurvQuotDeriv_eq {k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) {s : Fin n → ℝ}
    (hEk : normElemSymm k s ≠ 0) :
    ∑ i : Fin n, shiftedCurvQuotDeriv k s i =
      (k : ℝ) + 1 - (k : ℝ) * (normElemSymm (k - 1) s * normElemSymm (k + 1) s /
        normElemSymm k s ^ 2) := by
  simp_rw [shiftedCurvQuotDeriv_def]
  rw [← sum_div, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_normElemSymmDeriv (by omega) hk s, sum_normElemSymmDeriv hk1 (Nat.le_of_lt hk) s,
    Nat.succ_sub_one]; push_cast; field_simp [hEk]

/-- Universal bounds $1 \le \sum_i \dot{F}_i \le k + 1$ for $k < n$ and all $s_i > 0$. -/
theorem sum_shiftedCurvQuotDeriv_bounds {k : ℕ} (hk : k < n) {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) :
    1 ≤ ∑ i : Fin n, shiftedCurvQuotDeriv k s i ∧
      ∑ i : Fin n, shiftedCurvQuotDeriv k s i ≤ (k : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ∑ i : Fin n, shiftedCurvQuotDeriv 0 s i = 1 by
      simp [shiftedCurvQuotDeriv_def, hn_ne]]; norm_num
  · have hEk := normElemSymm_pos (Nat.le_of_lt hk) hs
    rw [sum_shiftedCurvQuotDeriv_eq hk1 hk hEk.ne']
    have hnewt : normElemSymm (k - 1) s * normElemSymm (k + 1) s ≤
        normElemSymm k s ^ 2 := by
      have h := normElemSymm_newton (k := k - 1) (by omega) s
      rwa [Nat.sub_add_cancel hk1, show k - 1 + 2 = k + 1 by omega] at h
    have hle := (div_le_one (sq_pos_of_pos hEk)).mpr hnewt
    have hnn : 0 ≤ normElemSymm (k - 1) s * normElemSymm (k + 1) s /
        normElemSymm k s ^ 2 :=
      div_nonneg (mul_nonneg (normElemSymm_nonneg (k - 1) fun i ↦ (hs i).le)
        (normElemSymm_nonneg (k + 1) fun i ↦ (hs i).le)) (sq_nonneg _)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact ⟨by nlinarith, by nlinarith⟩

/-- Quadratic derivative lower bound $F(s)^2 \le \sum_i s_i^2 \dot{F}_i$ for $k < n$. -/
theorem sq_le_sum_sq_mul_shiftedCurvQuotDeriv {k : ℕ} (hk : k < n) (s : Fin n → ℝ) :
    (normElemSymm (k + 1) s / normElemSymm k s) ^ 2 ≤
      ∑ i : Fin n, s i ^ 2 * shiftedCurvQuotDeriv k s i := by
  have hsum : ∑ i : Fin n, s i ^ 2 * shiftedCurvQuotDeriv k s i =
      (((n - k : ℕ) : ℝ) * normElemSymm (k + 1) s ^ 2 -
          ((n - k - 1 : ℕ) : ℝ) * normElemSymm k s * normElemSymm (k + 2) s) /
        normElemSymm k s ^ 2 := by
    simp_rw [show ∀ i : Fin n, s i ^ 2 * shiftedCurvQuotDeriv k s i =
      ((s i ^ 2 * normElemSymmDeriv (k + 1) s i) * normElemSymm k s -
        normElemSymm (k + 1) s * (s i ^ 2 * normElemSymmDeriv k s i)) /
        normElemSymm k s ^ 2 from fun i ↦ by rw [shiftedCurvQuotDeriv_def]; ring]
    rw [← sum_div, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_sq_mul_normElemSymmDeriv hk s, sum_sq_mul_normElemSymmDeriv (Nat.le_of_lt hk) s,
      show n - (k + 1) = n - k - 1 by omega]; ring
  rw [hsum, div_pow]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hlt : k + 1 < n
  · have hnewt := normElemSymm_newton hlt s
    have hcoeff : ((n - k : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n - k = (n - k - 1) + 1 by omega)
    have hnn : (0 : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hcoeff]; nlinarith
  · rw [show n - k = 1 by omega]; norm_num

end NewtonAndDerivatives

/-! ### Outer-Parallel Curvatures and Generalized Shifted Measure Expansion -/

section OuterParallel

variable {n : ℕ}

/-- Outer-parallel principal curvature at distance $\varepsilon$ in hyperbolic space. -/
def parallelCurv (ε k : ℝ) : ℝ :=
  (Real.sinh ε + Real.cosh ε * k) / (Real.cosh ε + Real.sinh ε * k)

theorem parallelCurv_def (ε k : ℝ) :
    parallelCurv ε k =
      (Real.sinh ε + Real.cosh ε * k) / (Real.cosh ε + Real.sinh ε * k) := by rfl

@[simp, grind =]
theorem parallelCurv_zero (k : ℝ) : parallelCurv 0 k = k := by simp [parallelCurv_def]

theorem parallelCurv_denom_pos {ε k : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    0 < Real.cosh ε + Real.sinh ε * k := by
  have := Real.cosh_pos ε; have := Real.sinh_nonneg_iff.mpr hε; nlinarith

/-- Shifted outer-parallel curvature:
$k(\varepsilon) - 1 = e^{-\varepsilon} (k - 1) / (\cosh \varepsilon + \sinh \varepsilon k)$. -/
theorem parallelCurv_sub_one {ε k : ℝ} (hden : Real.cosh ε + Real.sinh ε * k ≠ 0) :
    parallelCurv ε k - 1 = Real.exp (-ε) * (k - 1) / (Real.cosh ε + Real.sinh ε * k) := by
  rw [parallelCurv_def, div_sub_one hden, Real.cosh_eq, Real.sinh_eq]; field_simp [hden]; ring

/-- Outer-parallel hypersurfaces preserve h-convexity $k \ge 1$ for $\varepsilon \ge 0$. -/
theorem one_le_parallelCurv {ε k : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    1 ≤ parallelCurv ε k := by
  have hden := parallelCurv_denom_pos hε (by linarith)
  linarith [parallelCurv_sub_one hden.ne',
    div_nonneg (mul_nonneg (Real.exp_pos (-ε)).le (sub_nonneg.mpr hk)) hden.le]

/-- Strict upper bound $k(\varepsilon) < \coth \varepsilon$ for $\varepsilon > 0$ and $k \ge 0$. -/
theorem parallelCurv_lt_coth {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    parallelCurv ε k < Real.cosh ε / Real.sinh ε := by
  rw [parallelCurv_def,
    div_lt_div_iff₀ (parallelCurv_denom_pos hε.le hk) (Real.sinh_pos_iff.mpr hε)]
  nlinarith [Real.cosh_sq_sub_sinh_sq ε]

/-- Pullback second fundamental form eigenvalue identity for $\varphi_t(x) = \exp_x(t \nu(x))$. -/
theorem parallelCurv_pullback_sff {t k : ℝ} (hden : Real.cosh t + Real.sinh t * k ≠ 0) :
    (Real.cosh t + Real.sinh t * k) ^ 2 * parallelCurv t k =
      Real.sinh t * Real.cosh t + (Real.sinh t ^ 2 + Real.cosh t ^ 2) * k +
        Real.sinh t * Real.cosh t * k ^ 2 := by
  rw [parallelCurv_def, sq, mul_assoc, mul_div_cancel₀ _ hden]; ring

/-- Pullback second fundamental form difference identity along the outer-parallel map. -/
theorem parallelCurv_pullback_sff_sub {t k : ℝ} (hden : Real.cosh t + Real.sinh t * k ≠ 0) :
    (Real.cosh t + Real.sinh t * k) ^ 2 * parallelCurv t k - k =
      (Real.cosh t ^ 2 - 1) * k + (Real.sinh t * Real.cosh t + Real.sinh t ^ 2 * k +
        Real.sinh t * Real.cosh t * k ^ 2) := by rw [parallelCurv_pullback_sff hden]; ring

/-- First projective coordinate after outer-parallel evolution. -/
def parallelProjA (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sinh ε * b i + Real.cosh ε * a i

theorem parallelProjA_def (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) :
    parallelProjA ε a b i = Real.sinh ε * b i + Real.cosh ε * a i := by rfl

@[simp, grind =]
theorem parallelProjA_zero (a b : Fin n → ℝ) (i : Fin n) : parallelProjA 0 a b i = a i := by
  simp [parallelProjA_def]

/-- Second projective coordinate after outer-parallel evolution. -/
def parallelProjB (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.cosh ε * b i + Real.sinh ε * a i

theorem parallelProjB_def (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) :
    parallelProjB ε a b i = Real.cosh ε * b i + Real.sinh ε * a i := by rfl

@[simp, grind =]
theorem parallelProjB_zero (a b : Fin n → ℝ) (i : Fin n) : parallelProjB 0 a b i = b i := by
  simp [parallelProjB_def]

theorem parallelProjA_sub_parallelProjB (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) :
    parallelProjA ε a b i - parallelProjB ε a b i = Real.exp (-ε) * (a i - b i) := by
  rw [parallelProjA_def, parallelProjB_def, Real.cosh_eq, Real.sinh_eq]; ring

theorem parallelProjB_eq_exp_add_sinh (ε : ℝ) (a b : Fin n → ℝ) (i : Fin n) :
    parallelProjB ε a b i = Real.exp ε * b i + Real.sinh ε * (a i - b i) := by
  rw [parallelProjB_def, Real.cosh_eq, Real.sinh_eq]; ring

/-- Exact outer-parallel shifted curvature expansion for all generalized curvatures ($l \le n$). -/
theorem genShiftedElemSymm_parallelProj {l : ℕ} (hl : l ≤ n) (ε : ℝ) (a b : Fin n → ℝ) :
    genShiftedElemSymm l (parallelProjA ε a b) (parallelProjB ε a b) =
      ∑ m ∈ range (n - l + 1),
        (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
          Real.sinh ε ^ m * genShiftedElemSymm (l + m) a b := by
  let d : Fin n → ℝ := fun i ↦ a i - b i
  rw [genShiftedElemSymm_eq_genElemSymm,
    show (fun i ↦ parallelProjA ε a b i - parallelProjB ε a b i) =
      fun i ↦ Real.exp (-ε) * d i from funext fun i ↦ parallelProjA_sub_parallelProjB ε a b i,
    show parallelProjB ε a b = fun i ↦ Real.exp ε * b i + Real.sinh ε * d i from
      funext fun i ↦ parallelProjB_eq_exp_add_sinh ε a b i,
    genElemSymm_smul_left, genElemSymm_swap hl,
    genElemSymm_add_smul (Nat.sub_le n l) (Real.sinh ε) (fun i ↦ Real.exp ε * b i) d,
    mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n - l := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hlm_le : l + m ≤ n := by omega
  rw [show n - l + 1 - 1 - m = n - l - m by omega, show n - l - (n - l - m) = m by omega,
    Nat.choose_symm hm_le, genElemSymm_smul_left, show n - l - m = n - (l + m) by omega,
    ← genElemSymm_swap hlm_le d b, ← genShiftedElemSymm_eq_genElemSymm]
  have hexp : Real.exp (-ε) ^ l * Real.exp ε ^ (n - (l + m)) =
      Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; rw [Nat.cast_sub hlm_le, Nat.cast_add]; ring
  linear_combination ((Nat.choose (n - l) m : ℝ) * Real.sinh ε ^ m *
    genShiftedElemSymm (l + m) a b) * hexp

/-- Pointwise $L^1$ difference estimate for outer-parallel shifted curvature densities. -/
theorem abs_genShiftedElemSymm_parallelProj_sub_le {l : ℕ} (hl : l ≤ n) {ε : ℝ}
    (hε : 0 ≤ ε) {a b : Fin n → ℝ} (hab : ∀ i, b i ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |genShiftedElemSymm l (parallelProjA ε a b) (parallelProjB ε a b) -
        genShiftedElemSymm l a b| ≤
      |Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1| * genShiftedElemSymm l a b +
        ∑ m ∈ Ico 1 (n - l + 1),
          (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
            Real.sinh ε ^ m * genShiftedElemSymm (l + m) a b := by
  rw [genShiftedElemSymm_parallelProj hl ε a b, ← Nat.Ico_zero_eq_range,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul, pow_zero,
    mul_one, Nat.add_zero]
  set S := ∑ m ∈ Ico 1 (n - l + 1), (Nat.choose (n - l) m : ℝ) *
    Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) * Real.sinh ε ^ m *
      genShiftedElemSymm (l + m) a b
  have hS : 0 ≤ S := sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.exp_pos _).le) (pow_nonneg (Real.sinh_nonneg_iff.mpr hε) m))
    (genShiftedElemSymm_nonneg hab hb)
  rw [show Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) * genShiftedElemSymm l a b + S -
      genShiftedElemSymm l a b =
    (Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1) * genShiftedElemSymm l a b + S by ring]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_of_nonneg (genShiftedElemSymm_nonneg hab hb), abs_of_nonneg hS])

/-- Integral $L^1$ difference bound for outer-parallel generalized shifted curvature densities. -/
theorem integral_abs_genShiftedElemSymm_parallelProj_sub_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {l : ℕ} (hl : l ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (a b : X → Fin n → ℝ)
    (hab : ∀ v i, b v i ≤ a v i) (hb : ∀ v i, 0 ≤ b v i)
    (hint : ∀ m ≤ n - l, Integrable (fun v ↦ genShiftedElemSymm (l + m) (a v) (b v)) μ)
    (hdiff : Integrable (fun v ↦
      |genShiftedElemSymm l (parallelProjA ε (a v) (b v)) (parallelProjB ε (a v) (b v)) -
        genShiftedElemSymm l (a v) (b v)|) μ) :
    ∫ v, |genShiftedElemSymm l (parallelProjA ε (a v) (b v)) (parallelProjB ε (a v) (b v)) -
        genShiftedElemSymm l (a v) (b v)| ∂μ ≤
      |Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1| *
          (∫ v, genShiftedElemSymm l (a v) (b v) ∂μ) +
        ∑ m ∈ Ico 1 (n - l + 1),
          (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
            Real.sinh ε ^ m * (∫ v, genShiftedElemSymm (l + m) (a v) (b v) ∂μ) := by
  have hint_m : ∀ m ∈ Ico 1 (n - l + 1), Integrable (fun v ↦
      (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
        Real.sinh ε ^ m * genShiftedElemSymm (l + m) (a v) (b v)) μ := fun m hm ↦
    (hint m (Nat.lt_succ_iff.mp (mem_Ico.mp hm).2)).const_mul _
  have hint0 := (hint 0 (Nat.zero_le _)).const_mul |Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1|
  simp only [Nat.add_zero] at hint0
  refine (integral_mono hdiff (hint0.add (integrable_finsetSum _ hint_m))
    fun v ↦ abs_genShiftedElemSymm_parallelProj_sub_le hl hε (hab v) (hb v)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hint0 (integrable_finsetSum _ hint_m), integral_const_mul,
    integral_finsetSum _ hint_m]
  congr 1; exact sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- Linearized $L^1$ outer-parallel difference bound on $\varepsilon \in [0, 1]$. -/
theorem integral_abs_genShiftedElemSymm_parallelProj_sub_le_linear
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {l : ℕ} (hl : l ≤ n)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (a b : X → Fin n → ℝ)
    (hab : ∀ v i, b v i ≤ a v i) (hb : ∀ v i, 0 ≤ b v i)
    (hint : ∀ m ≤ n - l, Integrable (fun v ↦ genShiftedElemSymm (l + m) (a v) (b v)) μ)
    (hbound : ∀ m ≤ n - l, ∫ v, genShiftedElemSymm (l + m) (a v) (b v) ∂μ ≤ B)
    (hdiff : Integrable (fun v ↦
      |genShiftedElemSymm l (parallelProjA ε (a v) (b v)) (parallelProjB ε (a v) (b v)) -
        genShiftedElemSymm l (a v) (b v)|) μ) :
    ∫ v, |genShiftedElemSymm l (parallelProjA ε (a v) (b v)) (parallelProjB ε (a v) (b v)) -
        genShiftedElemSymm l (a v) (b v)| ∂μ ≤
      B * (|Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1| +
        (∑ m ∈ Ico 1 (n - l + 1),
          (Nat.choose (n - l) m : ℝ) * Real.exp (n : ℝ) * Real.sinh 1 ^ (m - 1)) *
          Real.sinh ε) := by
  have hbase := integral_abs_genShiftedElemSymm_parallelProj_sub_le μ hl hε0 a b hab hb hint hdiff
  have h0 : |Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1| *
      (∫ v, genShiftedElemSymm l (a v) (b v) ∂μ) ≤
      B * |Real.exp (((n : ℝ) - 2 * (l : ℝ)) * ε) - 1| := by
    have hle := hbound 0 (Nat.zero_le _); rw [Nat.add_zero] at hle
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hsinh_le := Real.sinh_le_sinh.mpr hε1
  have hsinh_nn := Real.sinh_nonneg_iff.mpr hε0
  have htail : ∑ m ∈ Ico 1 (n - l + 1),
      (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
        Real.sinh ε ^ m * (∫ v, genShiftedElemSymm (l + m) (a v) (b v) ∂μ) ≤
      B * ((∑ m ∈ Ico 1 (n - l + 1), (Nat.choose (n - l) m : ℝ) * Real.exp (n : ℝ) *
        Real.sinh 1 ^ (m - 1)) * Real.sinh ε) := by
    rw [sum_mul, mul_sum]; refine sum_le_sum fun m hm ↦ ?_
    have hexp_le : Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) ≤ Real.exp (n : ℝ) :=
      Real.exp_le_exp.mpr (by
        have := Nat.cast_nonneg (α := ℝ) n; have := Nat.cast_nonneg (α := ℝ) l
        have := Nat.cast_nonneg (α := ℝ) m; nlinarith)
    have hpow_le : Real.sinh ε ^ m ≤ Real.sinh 1 ^ (m - 1) * Real.sinh ε := by
      conv_lhs => rw [← Nat.sub_add_cancel (mem_Ico.mp hm).1, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsinh_nn hsinh_le _) hsinh_nn
    have hch_nn : (0 : ℝ) ≤ (Nat.choose (n - l) m : ℝ) := Nat.cast_nonneg _
    have hc1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hch_nn)
      (pow_nonneg hsinh_nn m)).trans
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hch_nn (Real.exp_pos _).le))
    exact (mul_le_mul hc1 (hbound m (Nat.lt_succ_iff.mp (mem_Ico.mp hm).2))
      (integral_nonneg fun v ↦ genShiftedElemSymm_nonneg (hab v) (hb v))
      (mul_nonneg (mul_nonneg hch_nn (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg (hsinh_nn.trans hsinh_le) _) hsinh_nn))).trans_eq (by ring)
  linarith

/-- Curvature normal-bundle weight $g_\Omega(\kappa) = \prod_i (1 + \kappa_i^2)^{-1/2}$. -/
def curvWeight (κ : Fin n → ℝ) : ℝ := ∏ i : Fin n, (Real.sqrt (1 + κ i ^ 2))⁻¹

theorem curvWeight_def (κ : Fin n → ℝ) :
    curvWeight κ = ∏ i : Fin n, (Real.sqrt (1 + κ i ^ 2))⁻¹ := by rfl

/-- Outer-parallel normal-bundle curvature weight $g_{\Omega^\varepsilon}(f_\varepsilon(v))$. -/
def parallelCurvWeight (ε : ℝ) (κ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (Real.cosh ε + Real.sinh ε * κ i) /
    Real.sqrt ((Real.cosh ε + Real.sinh ε * κ i) ^ 2 + (Real.sinh ε + Real.cosh ε * κ i) ^ 2)

theorem parallelCurvWeight_def (ε : ℝ) (κ : Fin n → ℝ) :
    parallelCurvWeight ε κ = ∏ i : Fin n, (Real.cosh ε + Real.sinh ε * κ i) /
      Real.sqrt ((Real.cosh ε + Real.sinh ε * κ i) ^ 2 +
        (Real.sinh ε + Real.cosh ε * κ i) ^ 2) := by rfl

/-- Geodesic-flow Jacobian $J_n(f_\varepsilon)$ on the normal bundle for finite curvatures. -/
def parallelCurvJacobian (ε : ℝ) (κ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, Real.sqrt ((Real.cosh ε + Real.sinh ε * κ i) ^ 2 +
      (Real.sinh ε + Real.cosh ε * κ i) ^ 2) / Real.sqrt (1 + κ i ^ 2)

theorem parallelCurvJacobian_def (ε : ℝ) (κ : Fin n → ℝ) :
    parallelCurvJacobian ε κ = ∏ i : Fin n, Real.sqrt
      ((Real.cosh ε + Real.sinh ε * κ i) ^ 2 + (Real.sinh ε + Real.cosh ε * κ i) ^ 2) /
      Real.sqrt (1 + κ i ^ 2) := by rfl

/-- Finite-curvature outer-parallel shifted measure expansion ($l \le n$). -/
theorem parallelCurvJacobian_mul_weight_mul_shiftedElemSymmCurv {l : ℕ} (hl : l ≤ n)
    (ε : ℝ) {κ : Fin n → ℝ} (hden : ∀ i, Real.cosh ε + Real.sinh ε * κ i ≠ 0) :
    parallelCurvJacobian ε κ * parallelCurvWeight ε κ *
        shiftedElemSymmCurv l (fun i ↦ parallelCurv ε (κ i)) =
      ∑ m ∈ range (n - l + 1),
        (Nat.choose (n - l) m : ℝ) * Real.exp (((n : ℝ) - 2 * (l : ℝ) - (m : ℝ)) * ε) *
          Real.sinh ε ^ m * (curvWeight κ * shiftedElemSymmCurv (l + m) κ) := by
  let b : Fin n → ℝ := fun i ↦ (Real.sqrt (1 + κ i ^ 2))⁻¹
  let a : Fin n → ℝ := fun i ↦ κ i * b i
  have hprod_eq : parallelCurvJacobian ε κ * parallelCurvWeight ε κ =
      ∏ i : Fin n, parallelProjB ε a b i := by
    rw [parallelCurvJacobian_def, parallelCurvWeight_def, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hs : Real.sqrt ((Real.cosh ε + Real.sinh ε * κ i) ^ 2 +
        (Real.sinh ε + Real.cosh ε * κ i) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hden i))
        (sq_nonneg _))).ne'
    rw [parallelProjB_def]; simp only [a, b]; field_simp [hs]
  have hprojA : parallelProjA ε a b =
      fun i ↦ parallelCurv ε (κ i) * parallelProjB ε a b i := by
    funext i; rw [parallelProjA_def, parallelProjB_def, parallelCurv_def]
    simp only [a, b]; have := hden i; field_simp [this]
  rw [show parallelCurvJacobian ε κ * parallelCurvWeight ε κ *
      shiftedElemSymmCurv l (fun i ↦ parallelCurv ε (κ i)) =
      genShiftedElemSymm l (parallelProjA ε a b) (parallelProjB ε a b) by
      rw [hprod_eq, hprojA, genShiftedElemSymm_mul_eq_shiftedElemSymmCurv],
    genShiftedElemSymm_parallelProj hl ε a b]
  exact sum_congr rfl fun _ _ ↦ by
    rw [genShiftedElemSymm_mul_eq_shiftedElemSymmCurv, curvWeight_def]

end OuterParallel

/-! ### Poincaré-Ball Conformal and Inner-Parallel Curvature Formulas -/

section PoincareBall

/-- Hyperbolic principal curvature in the Poincaré ball:
$k^{\mathbb{H}} = \frac{1 - r^2}{2} k^{\mathbb{R}} + c$. -/
def poincareHypCurv (rSq c kEucl : ℝ) : ℝ := (1 - rSq) / 2 * kEucl + c

theorem poincareHypCurv_def (rSq c kEucl : ℝ) :
    poincareHypCurv rSq c kEucl = (1 - rSq) / 2 * kEucl + c := by rfl

/-- Euclidean inner-parallel principal curvature $k / (1 - \varepsilon k)$. -/
def euclInnerParallelCurv (ε kEucl : ℝ) : ℝ := kEucl / (1 - ε * kEucl)

theorem euclInnerParallelCurv_def (ε kEucl : ℝ) :
    euclInnerParallelCurv ε kEucl = kEucl / (1 - ε * kEucl) := by rfl

@[simp, grind =]
theorem euclInnerParallelCurv_zero (kEucl : ℝ) : euclInnerParallelCurv 0 kEucl = kEucl := by
  simp [euclInnerParallelCurv_def]

/-- Any horospherically convex point ($k^{\mathbb{H}} \ge 1$) with $r^2 < 1, c^2 \le r^2$ has
$k^{\mathbb{R}} > 1$. -/
theorem one_lt_of_one_le_poincareHypCurv {rSq c kEucl : ℝ} (hrSq : rSq < 1) (hc : c ^ 2 ≤ rSq)
    (hkh : 1 ≤ poincareHypCurv rSq c kEucl) : 1 < kEucl := by
  rw [poincareHypCurv_def] at hkh
  have : c < 1 := by nlinarith
  have : 1 - rSq < 2 * (1 - c) := by nlinarith
  nlinarith

/-- Exact hyperbolic curvature increment under Euclidean inward parallel shift by $\varepsilon$. -/
theorem poincareHypCurv_innerParallel_sub_eq {rSq c kEucl ε : ℝ} (hden : 1 - ε * kEucl ≠ 0) :
    poincareHypCurv (rSq - 2 * ε * c + ε ^ 2) (c - ε) (euclInnerParallelCurv ε kEucl) -
        poincareHypCurv rSq c kEucl =
      (ε * (1 - rSq) * kEucl ^ 2 + (2 * ε * c + ε ^ 2) * kEucl - 2 * ε) /
        (2 * (1 - ε * kEucl)) := by
  rw [poincareHypCurv_def, poincareHypCurv_def, euclInnerParallelCurv_def]; field_simp [hden]; ring

/-- Uniform positive hyperbolic curvature increment under Euclidean inward parallel shift. -/
theorem poincareHypCurv_innerParallel_sub_ge {rSq c kEucl ε : ℝ}
    (hrSq : rSq < 1) (hc : c ^ 2 ≤ rSq) (hkh : 1 ≤ poincareHypCurv rSq c kEucl)
    (hε : 0 < ε) (hεk : ε * kEucl < 1) :
    ε ^ 2 * kEucl / (2 * (1 - ε * kEucl)) ≤
      poincareHypCurv (rSq - 2 * ε * c + ε ^ 2) (c - ε) (euclInnerParallelCurv ε kEucl) -
        poincareHypCurv rSq c kEucl := by
  have hk1 := one_lt_of_one_le_poincareHypCurv hrSq hc hkh
  have hden := sub_pos.mpr hεk
  rw [poincareHypCurv_innerParallel_sub_eq hden.ne']
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [poincareHypCurv_def] at hkh
  have : 0 ≤ (1 - rSq) * kEucl ^ 2 + 2 * c * kEucl - 2 := by nlinarith
  nlinarith

end PoincareBall

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma powersetCard_two_fin_two :
    ((univ : Finset (Fin 2)).powersetCard 2) = {univ} := by
  ext s; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
  exact ⟨fun h ↦ eq_univ_of_card s (by simpa using h), fun h ↦ by simp [h]⟩

/-- Positive $n = 2$ witness for `shiftedElemSymmCurv` at $\kappa = (2, 3)$. -/
theorem shiftedElemSymmCurv_fin_two_witness :
    shiftedElemSymmCurv 1 (![2, 3] : Fin 2 → ℝ) = 3 / 2 ∧
      shiftedElemSymmCurv 2 (![2, 3] : Fin 2 → ℝ) = 2 := by
  refine ⟨by rw [shiftedElemSymmCurv_one, Fin.sum_univ_two]; norm_num, ?_⟩
  rw [shiftedElemSymmCurv_def, normElemSymm_def, elemSymmCurv_def, powersetCard_two_fin_two,
    sum_singleton, Fin.prod_univ_two]; norm_num

/-- Positive $n = 2$ witness for `shiftedCurvQuot` at $\kappa = (2, 3)$. -/
theorem shiftedCurvQuot_fin_two_witness : shiftedCurvQuot 1 (![2, 3] : Fin 2 → ℝ) = 4 / 3 := by
  rcases shiftedElemSymmCurv_fin_two_witness with ⟨h1, h2⟩
  rw [shiftedCurvQuot_def, h1, h2]; norm_num

/-- Positive $n = 2$ witness for `genShiftedElemSymm` on infinite-curvature pair
$a = (1, 2/\sqrt{5}), b = (0, 1/\sqrt{5})$ representing $\kappa_1 = \infty, \kappa_2 = 2$. -/
theorem genShiftedElemSymm_infinite_curv_witness :
    genShiftedElemSymm 0 (![1, 2 / Real.sqrt 5] : Fin 2 → ℝ) (![0, 1 / Real.sqrt 5]) = 0 ∧
      genShiftedElemSymm 1 (![1, 2 / Real.sqrt 5] : Fin 2 → ℝ) (![0, 1 / Real.sqrt 5]) =
        1 / (2 * Real.sqrt 5) ∧
      genShiftedElemSymm 2 (![1, 2 / Real.sqrt 5] : Fin 2 → ℝ) (![0, 1 / Real.sqrt 5]) =
        1 / Real.sqrt 5 := by
  refine ⟨by rw [genShiftedElemSymm_zero, Fin.prod_univ_two]; simp, ?_, ?_⟩
  · rw [genShiftedElemSymm_def, powersetCard_one, sum_map, Fin.sum_univ_two]
    have h0 : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
    have h1 : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
    simp only [Function.Embedding.coeFn_mk, prod_singleton, h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num; ring
  · rw [genShiftedElemSymm_def, powersetCard_two_fin_two, sum_singleton, Finset.sdiff_self,
      prod_empty, mul_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num; ring

/-- Concrete witness for `parallelCurv` at $\varepsilon = 1, k = 2$. -/
theorem parallelCurv_witness :
    1 ≤ parallelCurv 1 2 ∧ parallelCurv 1 2 < Real.cosh 1 / Real.sinh 1 :=
  ⟨one_le_parallelCurv zero_le_one (by norm_num),
    parallelCurv_lt_coth zero_lt_one (by norm_num)⟩

/-- Concrete witness for `poincareHypCurv` and its positive Euclidean inner-parallel increment. -/
theorem poincareHypCurv_witness :
    poincareHypCurv (1 / 4) (1 / 2) 2 = 5 / 4 ∧
      (1 / 8 : ℝ) ≤
        poincareHypCurv (1 / 4 - 2 * (1 / 4) * (1 / 2) + (1 / 4) ^ 2)
            (1 / 2 - 1 / 4) (euclInnerParallelCurv (1 / 4) 2) -
          poincareHypCurv (1 / 4) (1 / 2) 2 := by
  have hval : poincareHypCurv (1 / 4) (1 / 2) 2 = 5 / 4 := by rw [poincareHypCurv_def]; norm_num
  have hge := poincareHypCurv_innerParallel_sub_ge (rSq := 1 / 4) (c := 1 / 2) (kEucl := 2)
    (ε := 1 / 4) (by norm_num) (by norm_num) (by linarith [hval]) (by norm_num) (by norm_num)
  exact ⟨hval, by linarith⟩

/-- Negative $n = 2$ witness: principal curvatures below $1$ yield $\tilde{E}_1(0, 1/2) < 0$. -/
theorem shiftedElemSymmCurv_neg_witness :
    shiftedElemSymmCurv 1 (![0, 1 / 2] : Fin 2 → ℝ) < 0 := by
  rw [shiftedElemSymmCurv_one, Fin.sum_univ_two]; norm_num

end Witnesses

end TauCeti
