module

public import PaperLib.Algebra.HyperbolicPolynomial.Capacity
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Linear-Form Powers, Diagonal Dominance, and Gurvits Extremality

This module establishes nonsingularity of strictly column-diagonally dominant real matrices,
analyzes positive homogeneous linear-form powers $(\sum_i a_i x_i)^{|\iota|}$ (evaluating their
capacity, all-ones monomial coefficient, and codimension-one lineality space
$\dim \mathrm{Null}_p = |\iota| - 1$), defines Gurvits-extremal H-stable polynomials
(`MvPolynomial.IsGurvitsExtremal`), and proves their structural upgrade to strong H-stability and
strictly positive homogeneous coefficients (`HasPosHomogCoeffs`).

## Main declarations

- `Matrix.det_ne_zero_of_strictColDiagDominant`: nonsingularity of strictly column-diagonally
  dominant real matrices.
- `MvPolynomial.linearFormPow`, `MvPolynomial.coeff_ones_linearFormPow`,
  `MvPolynomial.homogCapacity_linearFormPow`,
  `MvPolynomial.finrank_hyperbolicNullSubspace_linearFormPow`: positive linear-form powers
  $(\sum_i a_i x_i)^{|\iota|}$ and their capacity, mixed-derivative, and null-space dimension.
- `MvPolynomial.IsGurvitsExtremal`, `MvPolynomial.IsGurvitsExtremal.isStronglyHStable`,
  `MvPolynomial.IsGurvitsExtremal.hasPosHomogCoeffs`,
  `MvPolynomial.IsGurvitsExtremal.C_mul_scaleVars`: Gurvits extremality, upgrade to strong
  H-stability and strictly positive homogeneous coefficients, and invariance under positive
  coordinate scaling.
-/

public section

noncomputable section

open Finset

/-! ### 1. Nonsingularity of strictly column-diagonally dominant matrices -/

namespace Matrix

/-- **Levy--Desplanques nonsingularity (column version)**: if `M : Matrix ι ι ℝ` satisfies
`∑_{j ≠ i} |M j i| < |M i i|` for every column `i : ι`, then `M.det ≠ 0`. -/
theorem det_ne_zero_of_strictColDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ}
    (hdom : ∀ i : ι, ∑ j ∈ univ.erase i, |M j i| < |M i i|) :
    M.det ≠ 0 := by
  rw [← det_transpose]
  by_contra hdet0
  obtain ⟨v, hv_ne, hMv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  have hne_ι : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hv_ne (funext fun i ↦ hemp.elim i)
  obtain ⟨i₀, _, hi₀_max⟩ := exists_max_image univ (fun i ↦ |v i|) univ_nonempty
  have hvi₀_pos : 0 < |v i₀| := by
    by_contra hle
    have hall0 : ∀ j : ι, v j = 0 := fun j ↦
      abs_eq_zero.mp (le_antisymm ((hi₀_max j (mem_univ j)).trans (not_lt.mp hle)) (abs_nonneg _))
    exact hv_ne (funext hall0)
  have hrow0 : ∑ j : ι, M j i₀ * v j = 0 := by
    have := congrFun hMv0 i₀
    simpa [mulVec, dotProduct, transpose_apply] using this
  have hdiag_eq : M i₀ i₀ * v i₀ = -(∑ j ∈ univ.erase i₀, M j i₀ * v j) := by
    rw [← add_sum_erase univ (fun j ↦ M j i₀ * v j) (mem_univ i₀)] at hrow0
    linarith
  have habs_eq : |M i₀ i₀| * |v i₀| ≤ (∑ j ∈ univ.erase i₀, |M j i₀|) * |v i₀| := by
    calc |M i₀ i₀| * |v i₀|
        = |M i₀ i₀ * v i₀| := (abs_mul _ _).symm
      _ = |-(∑ j ∈ univ.erase i₀, M j i₀ * v j)| := by rw [hdiag_eq]
      _ = |∑ j ∈ univ.erase i₀, M j i₀ * v j| := abs_neg _
      _ ≤ ∑ j ∈ univ.erase i₀, |M j i₀ * v j| := abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ univ.erase i₀, |M j i₀| * |v j| :=
          sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ univ.erase i₀, |M j i₀| * |v i₀| :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi₀_max j (mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ univ.erase i₀, |M j i₀|) * |v i₀| := (sum_mul _ _ _).symm
  have hlt := mul_lt_mul_of_pos_right (hdom i₀) hvi₀_pos
  linarith

end Matrix

/-! ### 2. Positive scaling laws and `linearFormPow` -/

namespace MvPolynomial

/-- Capacity scaling under `C c * scaleVars d p` for `c ≥ 0` and `d > 0`. -/
theorem homogCapacity_C_mul_scaleVars {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : ∀ s, 0 ≤ p.coeff s) {c : ℝ} (hc : 0 ≤ c) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (C c * scaleVars d p).homogCapacity = c * (∏ i, d i) * p.homogCapacity := by
  have hd_prod : 0 < ∏ i, d i := prod_pos fun i _ ↦ hd i
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [C_0, zero_mul]
    rw [homogCapacity_def]
    have hset : ((fun x : ι → ℝ ↦ eval x 0 / ∏ i, x i) '' {x | ∀ i, 0 < x i}) = {0} := by
      ext r; simp only [map_zero, zero_div, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ 1, fun _ ↦ one_pos, hr.symm⟩⟩
    rw [hset, csInf_singleton]
  · have hscaled_nn : ∀ s, 0 ≤ (C c * scaleVars d p).coeff s := fun s ↦ by
      rw [coeff_C_mul, coeff_scaleVars]
      exact mul_nonneg hc (mul_nonneg (hp s) (prod_nonneg fun i _ ↦ pow_nonneg (hd i).le _))
    apply le_antisymm
    · rw [le_iff_forall_pos_lt_add]
      intro ε hε
      have hpos_cd : 0 < c * ∏ i, d i := mul_pos hc_pos hd_prod
      have hcap_lt :
          sInf ((fun x : ι → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) <
            p.homogCapacity + ε / (c * ∏ i, d i) := by
        rw [← homogCapacity_def]
        linarith [div_pos hε hpos_cd]
      have hne_s : ((fun x : ι → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}).Nonempty :=
        Set.Nonempty.image _ ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
      obtain ⟨v, ⟨y, hy, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne_s hcap_lt
      have hxy_pos : ∀ i, 0 < (d i)⁻¹ * y i := fun i ↦ mul_pos (inv_pos.mpr (hd i)) (hy i)
      have hle := homogCapacity_le hscaled_nn hxy_pos
      have hev_xy : eval (fun i ↦ (d i)⁻¹ * y i) (C c * scaleVars d p) /
          (∏ i, ((d i)⁻¹ * y i)) = c * (∏ i, d i) * (eval y p / ∏ i, y i) := by
        rw [map_mul, eval_C, eval_scaleVars]
        have hmul_dy : (fun i ↦ d i * ((d i)⁻¹ * y i)) = y := by
          ext i; field_simp [(hd i).ne']
        rw [hmul_dy, prod_mul_distrib, prod_inv_distrib]
        field_simp [hd_prod.ne', (prod_pos fun i _ ↦ hy i).ne']
      rw [hev_xy] at hle
      have hmul_lt := mul_lt_mul_of_pos_left hv_lt hpos_cd
      rw [mul_add, mul_div_cancel₀ _ hpos_cd.ne'] at hmul_lt
      exact lt_of_le_of_lt hle hmul_lt
    · conv_rhs => rw [homogCapacity_def]
      have hne_s2 :
          ((fun x : ι → ℝ ↦ eval x (C c * scaleVars d p) / ∏ i, x i) ''
            {x | ∀ i, 0 < x i}).Nonempty :=
        Set.Nonempty.image _ ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
      refine le_csInf hne_s2 ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [map_mul, eval_C, eval_scaleVars]
      have hdx_pos : ∀ i, 0 < d i * x i := fun i ↦ mul_pos (hd i) (hx i)
      have hle := homogCapacity_le hp hdx_pos
      rw [prod_mul_distrib] at hle
      have hdiv_eq : c * eval (fun i ↦ d i * x i) p / ∏ i, x i =
          c * (∏ i, d i) * (eval (fun i ↦ d i * x i) p / ((∏ i, d i) * ∏ i, x i)) := by
        field_simp [hd_prod.ne', (prod_pos fun i _ ↦ hx i).ne']
      rw [hdiv_eq]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg hc hd_prod.le)

/-- Power `(∑ i, a_i X_i)^d` of a homogeneous real linear form. -/
def linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) : MvPolynomial ι ℝ :=
  (∑ i : ι, C (a i) * X i) ^ d

/-- Definitional unfolding of `linearFormPow`. -/
theorem linearFormPow_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) :
    linearFormPow a d = (∑ i : ι, C (a i) * X i) ^ d := by rfl

/-- Real evaluation of `linearFormPow a d`. -/
@[simp]
theorem eval_linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) (x : ι → ℝ) :
    eval x (linearFormPow a d) = (∑ i : ι, a i * x i) ^ d := by
  simp [linearFormPow_def, map_pow, map_sum]

/-- Complex evaluation of `linearFormPow a d`. -/
theorem eval_map_linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) (z : ι → ℂ) :
    eval z ((linearFormPow a d).map (algebraMap ℝ ℂ)) =
      (∑ i : ι, (a i : ℂ) * z i) ^ d := by
  simp [linearFormPow_def, map_pow, map_sum]

/-- `linearFormPow a d` is homogeneous of degree `d`. -/
theorem isHomogeneous_linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) :
    (linearFormPow a d).IsHomogeneous d := by
  rw [linearFormPow_def]
  simpa [one_mul] using
    (IsHomogeneous.sum univ (fun i ↦ C (a i) * X i) 1 fun i _ ↦ isHomogeneous_C_mul_X _ _).pow d

/-- If `∀ i, 0 ≤ a i`, all coefficients of `linearFormPow a d` are nonnegative. -/
theorem coeff_nonneg_linearFormPow {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∀ (d : ℕ) (s : ι →₀ ℕ), 0 ≤ (linearFormPow a d).coeff s
  | 0, s => by
      classical
      rw [linearFormPow_def, pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> norm_num
  | d + 1, s => by
      classical
      rw [linearFormPow_def, pow_succ, ← linearFormPow_def, coeff_mul]
      refine sum_nonneg fun uv _ ↦ mul_nonneg (coeff_nonneg_linearFormPow ha d uv.1) ?_
      rw [coeff_sum]
      exact sum_nonneg fun i _ ↦ by
        rw [coeff_C_mul, coeff_X]
        split_ifs <;> simp [ha i]

/-- If `∀ i, 0 ≤ a i`, then `linearFormPow a d ∈ Hom_{+}(ι, d)`. -/
theorem hasNonnegHomogCoeffs_linearFormPow {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (d : ℕ) :
    (linearFormPow a d).HasNonnegHomogCoeffs d := by
  rw [hasNonnegHomogCoeffs_def]
  exact ⟨isHomogeneous_linearFormPow a d, coeff_nonneg_linearFormPow ha d⟩

/-- If `∀ i, 0 < a i` on a nonempty finite set `ι`, `linearFormPow a d` is strongly H-stable. -/
theorem isStronglyHStable_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (d : ℕ) :
    ((linearFormPow a d).map (algebraMap ℝ ℂ)).IsStronglyHStable := by
  have hev_ne : ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) → (∃ i, 0 < (z i).re) →
      eval z ((linearFormPow a d).map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro z hz_nn ⟨i₀, hi₀⟩
    rw [eval_map_linearFormPow]
    refine pow_ne_zero d (fun h0 ↦ ?_)
    have hre0 : (∑ i : ι, (a i : ℂ) * z i).re = 0 := by rw [h0]; simp
    have hre_pos : 0 < (∑ i : ι, (a i : ℂ) * z i).re := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact lt_of_lt_of_le (mul_pos (ha i₀) hi₀)
        (single_le_sum (fun i _ ↦ mul_nonneg (ha i).le (hz_nn i)) (mem_univ i₀))
    linarith
  exact isStronglyHStable_iff.mpr ⟨fun h0 ↦ hev_ne (fun _ ↦ 1) (fun _ ↦ by simp)
    ⟨Classical.arbitrary ι, by simp⟩ (by simp [h0]), hev_ne⟩

/-- Partial derivative of `linearFormPow a (d + 1)` with respect to `x_k`. -/
theorem pderiv_linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℕ) (k : ι) :
    pderiv k (linearFormPow a (d + 1)) =
      C (((d + 1 : ℕ) : ℝ) * a k) * linearFormPow a d := by
  classical
  rw [linearFormPow_def, pderiv_pow, Nat.add_sub_cancel, ← linearFormPow_def]
  have hlin : pderiv k (∑ i : ι, C (a i) * X i) = C (a k) := by
    rw [map_sum, sum_eq_single k]
    · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    · intro i _ hik; rw [pderiv_C_mul, pderiv_X_of_ne hik, mul_zero]
    · simp
  have hn_cast : (((d + 1 : ℕ) : MvPolynomial ι ℝ)) = C ((d + 1 : ℕ) : ℝ) := by simp
  rw [hlin, hn_cast, C_mul]
  ring

/-- Specializing `x_k = 0` in `linearFormPow a d` restricts `a` to `{i // i ≠ k}`. -/
theorem specializeZeroAt_linearFormPow {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (d : ℕ) (k : ι) :
    specializeZeroAt k (linearFormPow a d) =
      linearFormPow (fun j : {i : ι // i ≠ k} ↦ a j.1) d := by
  rw [specializeZeroAt_def, linearFormPow_def, linearFormPow_def, map_pow, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe k), Fintype.sum_option]
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, Equiv.optionSubtypeNe_none]
  simp only [↓reduceDIte, mul_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, Equiv.optionSubtypeNe_some]
  simp [j.2]

/-- Boundary partial derivative `pderivZeroAt k (linearFormPow a (d + 1))`. -/
theorem pderivZeroAt_linearFormPow {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (d : ℕ) (k : ι) :
    pderivZeroAt k (linearFormPow a (d + 1)) =
      C (((d + 1 : ℕ) : ℝ) * a k) * linearFormPow (fun j : {i : ι // i ≠ k} ↦ a j.1) d := by
  rw [pderivZeroAt_def, pderiv_linearFormPow, specializeZeroAt_def, map_mul, aeval_C,
    algebraMap_eq, ← specializeZeroAt_def, specializeZeroAt_linearFormPow]

/-- All-ones monomial coefficient `[∏_i x_i] (∑_i a_i x_i)^{|ι|} = |ι|! * ∏_i a_i`. -/
theorem coeff_ones_linearFormPow {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (linearFormPow a (Fintype.card ι)).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
      ((Fintype.card ι).factorial : ℝ) * ∏ i : ι, a i := by
  suffices ∀ m : ℕ, ∀ {κ : Type _} [Fintype κ], Fintype.card κ = m → ∀ b : κ → ℝ,
      (linearFormPow b m).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
        (m.factorial : ℝ) * ∏ i : κ, b i from
    this (Fintype.card ι) rfl a
  intro m
  induction m with
  | zero =>
    intro κ _ hcard b
    have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    have hs0 : (Finsupp.equivFunOnFinite.symm fun _ : κ ↦ 1) = 0 :=
      Finsupp.ext fun i ↦ hemp.elim i
    simp [hs0, linearFormPow_def, univ_eq_empty]
  | succ m ihm =>
    intro κ _ hcard b
    classical
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    let k : κ := Classical.arbitrary κ
    have hsub : Fintype.card {i : κ // i ≠ k} = m := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe k)
      rw [Fintype.card_option] at this; omega
    have hones_eq : ((Finsupp.equivFunOnFinite.symm fun _ : {i : κ // i ≠ k} ↦ 1).mapDomain
        Subtype.val + Finsupp.single k 1) =
        (Finsupp.equivFunOnFinite.symm fun _ : κ ↦ 1) := by
      apply Finsupp.ext; intro i
      by_cases hik : i = k
      · subst i
        have h0 : ((Finsupp.equivFunOnFinite.symm fun _ : {j : κ // j ≠ k} ↦ 1).mapDomain
            Subtype.val) k = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
        rw [Finsupp.add_apply, h0]; simp
      · let u : {j : κ // j ≠ k} := ⟨i, hik⟩
        have hval := Finsupp.mapDomain_apply_of_injective Subtype.val_injective
          (Finsupp.equivFunOnFinite.symm fun _ : {j : κ // j ≠ k} ↦ 1) u
        change (Finsupp.mapDomain Subtype.val _) u.1 + _ = 1
        rw [hval]; simp [u, hik]
    have hc := coeff_pderivZeroAt k (linearFormPow b (m + 1))
      (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
    rw [hones_eq, pderivZeroAt_linearFormPow, coeff_C_mul, ihm hsub] at hc
    have hprod_b : b k * ∏ j : {i : κ // i ≠ k}, b j.1 = ∏ i : κ, b i := by
      rw [← Equiv.prod_comp (Equiv.optionSubtypeNe k) b, Fintype.prod_option]; rfl
    rw [← hc, Nat.factorial_succ]; push_cast
    calc ((m : ℝ) + 1) * b k * ((m.factorial : ℝ) * ∏ j : {i : κ // i ≠ k}, b j.1)
        = ((m : ℝ) + 1) * (m.factorial : ℝ) * (b k * ∏ j : {i : κ // i ≠ k}, b j.1) := by ring
      _ = ((m : ℝ) + 1) * (m.factorial : ℝ) * ∏ i : κ, b i := by rw [hprod_b]

/-- Capacity of `(∑_i a_i x_i)^{|ι|}` for positive `a_i > 0`:
`Cap((∑_i a_i x_i)^{|ι|}) = |ι|^{|ι|} * ∏_i a_i`. -/
theorem homogCapacity_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) :
    (linearFormPow a (Fintype.card ι)).homogCapacity =
      (Fintype.card ι : ℝ) ^ Fintype.card ι * ∏ i : ι, a i := by
  classical
  set n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set u : MvPolynomial ι ℝ := linearFormPow (fun _ ↦ 1 / (n : ℝ)) n
  have hu_ds : u.IsDoublyStochasticHomog := by
    rw [isDoublyStochasticHomog_def]
    refine ⟨hasNonnegHomogCoeffs_linearFormPow (fun _ ↦ by positivity) n, fun i ↦ ?_⟩
    have hn_card : Fintype.card ι = n := rfl
    rcases n with _ | m
    · exact absurd hn_card Fintype.card_pos.ne'
    · dsimp [u]
      rw [pderiv_linearFormPow, map_mul, eval_C, eval_linearFormPow]
      have hsum1 : (∑ _ : ι, 1 / ((m + 1 : ℕ) : ℝ) * (1 : ℝ)) = 1 := by
        rw [sum_const, card_univ, hn_card, nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']
      rw [hsum1, one_pow, mul_one]
      field_simp [hn_pos.ne']
  have hscale_eq : linearFormPow a n = C ((n : ℝ) ^ n) * scaleVars a u := by
    dsimp [u]
    rw [C_pow, linearFormPow_def, linearFormPow_def, scaleVars_def, map_pow, ← mul_pow]
    congr 1
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, aeval_X, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
    congr 1; field_simp [hn_pos.ne']
  have hu_nn : ∀ s, 0 ≤ u.coeff s :=
    (hasNonnegHomogCoeffs_def n u ▸ (isDoublyStochasticHomog_def u ▸ hu_ds).1).2
  rw [hscale_eq, homogCapacity_C_mul_scaleVars hu_nn (by positivity) ha,
    hu_ds.homogCapacity_eq_one, mul_one]

/-- Null subspace of a linear-form power `(∑_i a_i X_i)^d` (`d ≥ 1`):
`Null_p = {v : ι → ℝ | ∑_i a_i v_i = 0}`. -/
theorem hyperbolicNullSubspace_linearFormPow {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (((linearFormPow a d).map (algebraMap ℝ ℂ)).hyperbolicNullSubspace : Set (ι → ℝ)) =
      {v : ι → ℝ | ∑ i : ι, a i * v i = 0} := by
  ext v
  rw [SetLike.mem_coe, mem_hyperbolicNullSubspace_iff_eval_real_add, Set.mem_ofPred_eq]
  constructor
  · intro hv
    have h0 := hv (fun _ ↦ 0)
    simp only [eval_map_linearFormPow, zero_add, Complex.ofReal_zero,
      mul_zero, sum_const_zero, zero_pow (by omega : d ≠ 0)] at h0
    have hpow0 : (∑ i : ι, (a i : ℂ) * (v i : ℂ)) = 0 := eq_zero_of_pow_eq_zero h0
    have hre := congrArg Complex.re hpow0
    simpa [Complex.re_sum] using hre
  · intro hsum x
    simp only [eval_map_linearFormPow]
    congr 1
    have hcast : ∑ i : ι, (a i : ℂ) * ((x i + v i : ℝ) : ℂ) =
        (∑ i : ι, (a i : ℂ) * (x i : ℂ)) + ((∑ i : ι, a i * v i : ℝ) : ℂ) := by
      push_cast; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    rw [hcast, hsum, Complex.ofReal_zero, add_zero]

/-- For `a_i > 0` and `d ≥ 1`, the null subspace of `(∑_i a_i X_i)^d` has dimension `|ι| - 1`. -/
theorem finrank_hyperbolicNullSubspace_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ ((linearFormPow a d).map (algebraMap ℝ ℂ)).hyperbolicNullSubspace =
      Fintype.card ι - 1 := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i : ι, a i • LinearMap.proj i
  have hker : ((linearFormPow a d).map (algebraMap ℝ ℂ)).hyperbolicNullSubspace =
      LinearMap.ker L := by
    ext v
    have hset := Set.ext_iff.mp (hyperbolicNullSubspace_linearFormPow a hd) v
    simpa [L, LinearMap.mem_ker, LinearMap.sum_apply, smul_eq_mul] using hset
  have hsurj : Function.Surjective L := by
    intro r
    let i₀ : ι := Classical.arbitrary ι
    classical
    refine ⟨fun i ↦ if i = i₀ then r / a i₀ else 0, ?_⟩
    simp [L, LinearMap.sum_apply, smul_eq_mul, mul_div_cancel₀ _ (ha i₀).ne']
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
  rw [hker]; omega

/-! ### 3. `IsGurvitsExtremal` and structural upgrade to `IsStronglyHStable` & `Hom_{++}` -/

/-- A polynomial `p : MvPolynomial ι ℝ` is *Gurvits-extremal* (`IsGurvitsExtremal`) if `p` lies in
`Hom_{+}(ι, |ι|)`, is H-stable over `ℂ`, has strictly positive capacity `0 < p.homogCapacity`, and
achieves equality `[∏_i x_i] p = vdw(|ι|) * p.homogCapacity` in Gurvits's Van der Waerden capacity
bound. -/
def IsGurvitsExtremal {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : Prop :=
  p.HasNonnegHomogCoeffs (Fintype.card ι) ∧
    (p.map (algebraMap ℝ ℂ)).IsHStable ∧
    0 < p.homogCapacity ∧
    p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
      Real.vdwConst (Fintype.card ι) * p.homogCapacity

/-- Definitional unfolding of `IsGurvitsExtremal`. -/
theorem isGurvitsExtremal_def {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    p.IsGurvitsExtremal =
      (p.HasNonnegHomogCoeffs (Fintype.card ι) ∧
        (p.map (algebraMap ℝ ℂ)).IsHStable ∧
        0 < p.homogCapacity ∧
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
          Real.vdwConst (Fintype.card ι) * p.homogCapacity) := by rfl

/-- Every positive linear-form power `(∑_i a_i X_i)^{|ι|}` (`a_i > 0`) is Gurvits-extremal. -/
theorem isGurvitsExtremal_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) :
    (linearFormPow a (Fintype.card ι)).IsGurvitsExtremal := by
  rw [isGurvitsExtremal_def]
  have hcap := homogCapacity_linearFormPow ha
  have hones := coeff_ones_linearFormPow a
  have hn_ne : ((Fintype.card ι : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  refine ⟨hasNonnegHomogCoeffs_linearFormPow (fun i ↦ (ha i).le) _,
    (isStronglyHStable_linearFormPow ha _).isHStable, ?_, ?_⟩
  · rw [hcap]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _) (prod_pos fun i _ ↦ ha i)
  · rw [hones, hcap, Real.vdwConst_def]
    field_simp [hn_ne]

private lemma eval_map_scaleVars {ι : Type*} (d : ι → ℝ) (p : MvPolynomial ι ℝ) (z : ι → ℂ) :
    eval z ((scaleVars d p).map (algebraMap ℝ ℂ)) =
      eval (fun i ↦ (d i : ℂ) * z i) (p.map (algebraMap ℝ ℂ)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleVars_def]
  | add f g ihf ihg =>
    rw [scaleVars_def, map_add, map_add, map_add, map_add, map_add, ← scaleVars_def,
      ← scaleVars_def, ihf, ihg]
  | mul_X f i ihf =>
    rw [scaleVars_def, map_mul, aeval_X, map_mul, map_mul, ← scaleVars_def, ihf]
    simp

/-- Positive scalar and coordinate scaling preserves `IsGurvitsExtremal`. -/
theorem IsGurvitsExtremal.C_mul_scaleVars {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p.IsGurvitsExtremal) {c : ℝ} (hc : 0 < c) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (C c * scaleVars d p).IsGurvitsExtremal := by
  classical
  rw [isGurvitsExtremal_def] at hp ⊢
  obtain ⟨hp_hnn, hp_stab, hp_cap_pos, hp_eq⟩ := hp
  rw [hasNonnegHomogCoeffs_def] at hp_hnn
  obtain ⟨hp_hom, hp_nn⟩ := hp_hnn
  set q := C c * scaleVars d p
  have hq_hom : q.IsHomogeneous (Fintype.card ι) := by
    intro s hs
    dsimp [q] at hs
    rw [coeff_C_mul, coeff_scaleVars] at hs
    exact hp_hom (left_ne_zero_of_mul (right_ne_zero_of_mul hs))
  have hq_nn : ∀ s, 0 ≤ q.coeff s := fun s ↦ by
    dsimp [q]; rw [coeff_C_mul, coeff_scaleVars]
    exact mul_nonneg hc.le
      (mul_nonneg (hp_nn s) (prod_nonneg fun i _ ↦ pow_nonneg (hd i).le _))
  have hq_stab : (q.map (algebraMap ℝ ℂ)).IsHStable := by
    rw [isHStable_iff]
    intro z hz
    dsimp [q]
    rw [map_mul, map_C, map_mul, eval_C, eval_map_scaleVars]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (hp_stab.eval_ne_zero fun i ↦ ?_)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (hd i) (hz i)
  have hcap_q : q.homogCapacity = c * (∏ i, d i) * p.homogCapacity :=
    homogCapacity_C_mul_scaleVars hp_nn hc.le hd
  have hd_prod : 0 < ∏ i, d i := prod_pos fun i _ ↦ hd i
  refine ⟨by rw [hasNonnegHomogCoeffs_def]; exact ⟨hq_hom, hq_nn⟩, hq_stab,
    by rw [hcap_q]; exact mul_pos (mul_pos hc hd_prod) hp_cap_pos, ?_⟩
  dsimp [q]
  rw [coeff_C_mul, coeff_scaleVars, hcap_q, hp_eq]
  set ones : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hsup : ones.support = univ := by ext i; simp [ones]
  have hpow1 : ∏ i ∈ ones.support, d i ^ ones i = ∏ i, d i := by
    rw [hsup]; exact prod_congr rfl fun i _ ↦ by simp [ones]
  rw [hpow1]; ring

private lemma degreeOf_eq_card_of_isGurvitsExtremal {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {p : MvPolynomial ι ℝ} (hp : p.IsGurvitsExtremal) (i₀ : ι) :
    p.degreeOf i₀ = Fintype.card ι := by
  classical
  rw [isGurvitsExtremal_def] at hp
  obtain ⟨hp_hnn, hp_stab, hp_cap_pos, hp_eq⟩ := hp
  rw [hasNonnegHomogCoeffs_def] at hp_hnn
  obtain ⟨hp_hom, hp_nn⟩ := hp_hnn
  set n : ℕ := Fintype.card ι
  have hle : p.degreeOf i₀ ≤ n := hp_hom.degreeOf_le i₀
  by_contra hne
  have hlt : p.degreeOf i₀ < n := lt_of_le_of_ne hle hne
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  let e₀ : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hmn.symm)
  let e : ι ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ i₀) (Fin.last m))
  have hei₀ : e i₀ = Fin.last m := by simp [e]
  set q : MvPolynomial (Fin (m + 1)) ℝ := rename e p
  have hq_coeff : ∀ s : Fin (m + 1) →₀ ℕ, q.coeff s = p.coeff (s.mapDomain e.symm) := fun s ↦ by
    have hs_eq : (s.mapDomain e.symm).mapDomain e = s := by
      rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
    conv_lhs => dsimp [q]; rw [← hs_eq, coeff_rename_mapDomain e e.injective]
  have hq_hnn : q.HasNonnegHomogCoeffs (m + 1) := by
    rw [hasNonnegHomogCoeffs_def]
    refine ⟨?_, fun s ↦ by rw [hq_coeff]; exact hp_nn _⟩
    dsimp [q]
    have hp_hom_m : p.IsHomogeneous (m + 1) := hmn.symm ▸ hp_hom
    exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (R := ℝ) (f := e) hp_hom_m
  have hq_stab : (q.map (algebraMap ℝ ℂ)).IsHStable := by
    dsimp [q]; rw [map_rename, isHStable_rename_equiv_iff]; exact hp_stab
  have hq_cap : q.polyCapacity = p.homogCapacity := by
    rw [← homogCapacity_fin_eq_polyCapacity]; exact (homogCapacity_rename_equiv e p)
  have hq_ones : q.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
      p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
    rw [hq_coeff]; congr 1; apply Finsupp.ext; intro i
    rw [← e.symm_apply_apply i, Finsupp.mapDomain_apply_of_injective e.symm.injective]; simp
  have hq_deg : q.degreeOf (Fin.last m) ≤ m := by
    rw [← subsetDegree_singleton, subsetDegree_def, Finset.sup_le_iff]
    intro s hs
    rw [mem_support_iff, hq_coeff] at hs
    have ht_mem : s.mapDomain e.symm ∈ p.support := mem_support_iff.mpr hs
    have hti₀ : (s.mapDomain e.symm) i₀ ≤ p.degreeOf i₀ := by
      have := Finset.le_sup (f := fun t : ι →₀ ℕ ↦ ∑ j ∈ ({i₀} : Finset ι), t j) ht_mem
      rwa [sum_singleton, ← subsetDegree_def, subsetDegree_singleton] at this
    have hs_last : s (Fin.last m) = (s.mapDomain e.symm) i₀ := by
      have h1 := Finsupp.mapDomain_apply_of_injective e.symm.injective s (Fin.last m)
      have hsym : e.symm (Fin.last m) = i₀ := e.symm_apply_eq.mpr hei₀.symm
      rw [hsym] at h1; exact h1.symm
    rw [sum_singleton, hs_last]; omega
  -- Apply degree-refined main bound on q:
  have hmain := coeff_ones_ge_prod_gurvitsFactor_mul_polyCapacity hq_hnn hq_stab
  rw [hq_cap, hq_ones] at hmain
  -- Show the factor product strictly exceeds vdwConst (m + 1) = vdwConst n:
  have hlast_gt : Real.gurvitsFactor (m + 1) <
      Real.gurvitsFactor (min (m + 1) (q.degreeOf (Fin.last m))) := by
    have hmin_eq : min (m + 1) (q.degreeOf (Fin.last m)) = q.degreeOf (Fin.last m) :=
      min_eq_right (by omega)
    rw [hmin_eq]
    rcases Nat.eq_zero_or_pos (q.degreeOf (Fin.last m)) with hd0 | hd_pos
    · rw [hd0, Real.gurvitsFactor_zero]
      exact Real.gurvitsFactor_lt_one_of_two_le (by omega)
    · exact Real.gurvitsFactor_strictAntiOn_Ici_one hd_pos (by change 1 ≤ m + 1; omega) (by omega)
  have hprod_gt : Real.vdwConst n <
      ∏ j : Fin (m + 1), Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j)) := by
    rw [← hmn, ← Real.prod_gurvitsFactor_range_eq_vdwConst, ← Fin.prod_univ_eq_prod_range,
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpref_le : (∏ j : Fin m, Real.gurvitsFactor (j.val + 1)) ≤
        ∏ j : Fin m, Real.gurvitsFactor (min (j.val + 1) (q.degreeOf j.castSucc)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (Real.gurvitsFactor_pos _).le) fun j _ ↦
        Real.gurvitsFactor_antitone (min_le_left _ _)
    have hpref_pos : 0 < ∏ j : Fin m, Real.gurvitsFactor (j.val + 1) :=
      prod_pos fun _ _ ↦ Real.gurvitsFactor_pos _
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hpref_le (Real.gurvitsFactor_pos _).le)
      (mul_lt_mul_of_pos_left hlast_gt (lt_of_lt_of_le hpref_pos hpref_le))
  have hstrict := mul_lt_mul_of_pos_right hprod_gt hp_cap_pos
  linarith

/-- Every Gurvits-extremal polynomial on a nonempty finite set `ι` is strongly H-stable. -/
theorem IsGurvitsExtremal.isStronglyHStable {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsGurvitsExtremal) :
    ((p.map (algebraMap ℝ ℂ)).IsStronglyHStable) := by
  classical
  have hp' := hp
  rw [isGurvitsExtremal_def] at hp'
  obtain ⟨hp_hnn, hp_stab, hp_cap_pos, hp_eq⟩ := hp'
  rw [hasNonnegHomogCoeffs_def] at hp_hnn
  obtain ⟨hp_hom, hp_nn⟩ := hp_hnn
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  rcases eq_or_lt_of_le hn1 with hn_eq1 | hn_gt1
  · -- Case |ι| = 1: p = C a * X i₀ with a > 0
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hn_eq1.symm
    set a₀ : ℝ := p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
    have ha₀_pos : 0 < a₀ := by
      rw [hp_eq, ← hn_eq1, Real.vdwConst_one, one_mul]; exact hp_cap_pos
    have hp_lin : p = linearFormPow (fun _ ↦ a₀) 1 := by
      have huniv : (univ : Finset ι) = {i₀} := by ext j; simp [hi₀ j]
      ext s
      rw [linearFormPow_def, pow_one, huniv, sum_singleton, coeff_C_mul, coeff_X]
      by_cases hs1 : s = Finsupp.single i₀ 1
      · subst hs1
        simp only [↓reduceIte, mul_one]
        dsimp [a₀]
        congr 1; apply Finsupp.ext; intro j; rw [hi₀ j]; simp
      · have hs1' : Finsupp.single i₀ 1 ≠ s := Ne.symm hs1
        simp only [hs1', ↓reduceIte, mul_zero]
        by_contra hne0
        have hdeg : (s.sum fun _ k ↦ k) = n :=
          (hp_hom.degree_eq_sum_deg_support (mem_support_iff.mpr hne0)).symm
        apply hs1; apply Finsupp.ext; intro j; rw [hi₀ j, Finsupp.single_eq_same]
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv, sum_singleton] at hdeg
        omega
    rw [hp_lin]
    exact isStronglyHStable_linearFormPow (fun _ ↦ ha₀_pos) 1
  · -- Case |ι| ≥ 2: p.degreeOf i = n for all i, hence eval e_i p = p.coeff (single i n) ≠ 0
    refine (hp_hom.map (algebraMap ℝ ℂ)).isStronglyHStable_of_isHStable_of_eval_single_ne_zero
      hp_stab fun i ↦ ?_
    have hdeg_i : p.degreeOf i = n := degreeOf_eq_card_of_isGurvitsExtremal (by omega) hp i
    have hones_pos : 0 < p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
      rw [hp_eq]; exact mul_pos (Real.vdwConst_pos n) hp_cap_pos
    have hsup_ne : p.support.Nonempty := ⟨_, mem_support_iff.mpr hones_pos.ne'⟩
    rw [← subsetDegree_singleton, subsetDegree_def] at hdeg_i
    obtain ⟨s, hs_mem, hs_sup⟩ :=
      exists_mem_eq_sup p.support hsup_ne fun t : ι →₀ ℕ ↦ ∑ j ∈ ({i} : Finset ι), t j
    rw [hdeg_i, sum_singleton] at hs_sup
    have hs_single : s = Finsupp.single i n := by
      have htot : ∑ j ∈ s.support, s j = n := (hp_hom.degree_eq_sum_deg_support hs_mem).symm
      apply Finsupp.ext; intro j
      rcases eq_or_ne j i with rfl | hji
      · simpa using hs_sup.symm
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hj_ne
        have hj_mem : j ∈ s.support := Finsupp.mem_support_iff.mpr hj_ne
        have hi_mem : i ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
        have hpair : s i + s j ≤ ∑ u ∈ s.support, s u := by
          rw [← sum_pair hji.symm]
          exact sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ by
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption)
            fun _ _ _ ↦ Nat.zero_le _
        omega
    subst hs_single
    have hc_ne : p.coeff (Finsupp.single i n) ≠ 0 := mem_support_iff.mp hs_mem
    have hev_ei : eval (fun j ↦ if j = i then (1 : ℂ) else 0) (p.map (algebraMap ℝ ℂ)) =
        (p.coeff (Finsupp.single i n) : ℂ) := by
      rw [eval_eq, sum_eq_single (Finsupp.single i n)]
      · have hsup_s : (Finsupp.single i n).support = {i} := by ext j; simp [(show n ≠ 0 by omega)]
        rw [coeff_map, hsup_s, Finset.prod_singleton]; simp
      · intro t ht hne_t
        have htot_t : ∑ j ∈ t.support, t j = n :=
          ((hp_hom.map (algebraMap ℝ ℂ)).degree_eq_sum_deg_support ht).symm
        obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ : ∃ j₀ ∈ t.support, j₀ ≠ i := by
          by_contra hall; push Not at hall
          apply hne_t; apply Finsupp.ext; intro j
          rcases eq_or_ne j i with rfl | hji
          · have hsub : t.support = {j} := by
              ext u; refine ⟨fun hu ↦ mem_singleton.mpr (hall u hu), fun hu ↦ ?_⟩
              rw [mem_singleton.mp hu]
              by_contra hni
              have h0 : ∑ w ∈ t.support, t w = 0 :=
                sum_eq_zero fun w hw ↦ absurd (hall w hw ▸ hw) hni
              omega
            rw [hsub, sum_singleton] at htot_t; simp [htot_t]
          · rw [Finsupp.single_eq_of_ne hji]
            by_contra hne0; exact hji (hall j (Finsupp.mem_support_iff.mpr hne0))
        rw [← insert_erase hj₀_mem, prod_insert (notMem_erase _ _)]
        simp [hj₀_ne, zero_pow (Finsupp.mem_support_iff.mp hj₀_mem)]
      · intro hnot
        exfalso; apply hnot
        rw [mem_support_iff, coeff_map]
        exact Complex.ofReal_ne_zero.mpr hc_ne
    rw [hev_ei]
    exact Complex.ofReal_ne_zero.mpr hc_ne

/-- Every Gurvits-extremal polynomial on a nonempty finite set `ι` has strictly positive
coefficients on all degree-`|ι|` monomials (`HasPosHomogCoeffs (Fintype.card ι)`). -/
theorem IsGurvitsExtremal.hasPosHomogCoeffs {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsGurvitsExtremal) :
    p.HasPosHomogCoeffs (Fintype.card ι) := by
  have hss := hp.isStronglyHStable
  rw [isGurvitsExtremal_def] at hp
  obtain ⟨hp_hnn, _, hp_cap_pos, _⟩ := hp
  rw [hasNonnegHomogCoeffs_def] at hp_hnn
  obtain ⟨hp_hom, hp_nn⟩ := hp_hnn
  rw [hasPosHomogCoeffs_def]
  refine ⟨hp_hom, fun s hs ↦ ?_⟩
  obtain ⟨q, _, hq_eq, hq_pos⟩ :=
    (hp_hom.map (algebraMap ℝ ℂ)).coeff_div_eval_pos_of_isStronglyHStable hss (fun _ ↦ one_pos)
  have hev1_pos : 0 < eval (fun _ ↦ 1) p := by
    have hle := homogCapacity_le hp_nn (x := fun _ ↦ 1) (fun _ ↦ one_pos)
    simpa using lt_of_lt_of_le hp_cap_pos hle
  have hev1_all : ∀ f : MvPolynomial ι ℝ,
      eval (fun _ : ι ↦ ((1 : ℝ) : ℂ)) (f.map (algebraMap ℝ ℂ)) =
        (eval (fun _ : ι ↦ (1 : ℝ)) f : ℂ) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ ihf ihg => rw [map_add, map_add, ihf, ihg, map_add, Complex.ofReal_add]
    | mul_X f₁ i ihf =>
      rw [map_mul, map_X, map_mul, eval_X, ihf, map_mul, eval_X]; simp
  have hev1_C := hev1_all p
  have hc := congrArg (fun f : MvPolynomial ι ℂ ↦ f.coeff s) hq_eq
  rw [coeff_C_mul, coeff_map, coeff_map, hev1_C] at hc
  have hreal_eq : (eval (fun _ ↦ 1) p)⁻¹ * p.coeff s = q.coeff s := by
    apply Complex.ofReal_injective
    push_cast; simpa using hc
  have hqs_pos := hq_pos s hs
  have hp_eq_mul : p.coeff s = eval (fun _ ↦ 1) p * q.coeff s := by
    rw [← hreal_eq, mul_inv_cancel_left₀ hev1_pos.ne']
  rw [hp_eq_mul]
  exact mul_pos hev1_pos hqs_pos

end MvPolynomial

end

end
