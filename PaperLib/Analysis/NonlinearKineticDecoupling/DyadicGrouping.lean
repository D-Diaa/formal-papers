module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LocalOrthogonality

/-!
# Dyadic Cell Grouping and Modular Local $L^2$ Orthogonality

This module provides scale-nested dyadic cell partitioning in $\mathbb{R}^n$:
- `dyadicCell`, `dyadicCell_dist_le`, `dyadicCell_nested`, `dyadicCell_sep_of_mod_eq`;
- `dyadicLevel` choosing $2^{-m} \in ((8\sqrt{d})^{-1}\rho^{1/2}, (4\sqrt{d})^{-1}\rho^{1/2}]$;
- `dyadicRep`, `dyadicProj`, `dyadicReps`, and `card_dyadicReps_le`;
- `weightedAvgLp_two_sum_le_dyadic_orthog`: local $L^2$ orthogonality for dyadic-cell
  representatives via modular coloring modulo $32d + 2$.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section DyadicGrouping

/-- Dyadic grid cell index at level `m` on `ℝ^n`: `i ↦ ⌊2^m x_i⌋`. -/
noncomputable def dyadicCell {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ m * x i⌋

lemma dyadicCell_apply {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dyadicCell m x i = ⌊(2 : ℝ) ^ m * x i⌋ :=
  rfl

@[simp] lemma dyadicCell_zero {n : ℕ} (m : ℕ) :
    dyadicCell m (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp [dyadicCell_apply]

/-- Points in the same level-`m` dyadic cell are within distance `√n * 2^{-m}`. -/
lemma dyadicCell_dist_le {n m : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : dyadicCell m x = dyadicCell m y) :
    ‖x - y‖ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcoord : ∀ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ ((2 : ℝ) ^ (-(m : ℝ))) ^ 2 := fun i ↦ by
    have hi : ⌊(2 : ℝ) ^ m * x i⌋ = ⌊(2 : ℝ) ^ m * y i⌋ := congrFun h i
    set k : ℤ := ⌊(2 : ℝ) ^ m * x i⌋
    have hx1 : (k : ℝ) ≤ (2 : ℝ) ^ m * x i := Int.floor_le _
    have hx2 : (2 : ℝ) ^ m * x i < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : (k : ℝ) ≤ (2 : ℝ) ^ m * y i := by rw [hi]; exact Int.floor_le _
    have hy2 : (2 : ℝ) ^ m * y i < (k : ℝ) + 1 := by rw [hi]; exact Int.lt_floor_add_one _
    have habs : |(2 : ℝ) ^ m * (x i - y i)| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    have hxy : |x i - y i| ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [abs_mul, abs_of_pos h2m_pos] at habs
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div, le_div_iff₀ h2m_pos, mul_comm]
      exact habs
    have hnorm : ‖(x - y) i‖ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
      simpa [Real.norm_eq_abs] using hxy
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin n, ‖(x - y) i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin n, ((2 : ℝ) ^ (-(m : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = Real.sqrt ((n : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (n : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity),
          Real.sqrt_eq_rpow]

private lemma floor_div_natCast_eq (t : ℝ) {p : ℕ} (hp : 0 < p) :
    ⌊t / (p : ℝ)⌋ = ⌊t⌋ / (p : ℤ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  set q : ℤ := ⌊t⌋ / (p : ℤ)
  have hq1 : (q : ℝ) ≤ t / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have h1 : q * (p : ℤ) ≤ ⌊t⌋ := Int.ediv_mul_le ⌊t⌋ hpZ.ne'
    have h1R : (q : ℝ) * (p : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast h1
    exact h1R.trans (Int.floor_le t)
  have hq2 : t / (p : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hp_pos]
    have hmod : ⌊t⌋ % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos ⌊t⌋ hpZ
    have hdiv : (p : ℤ) * q + ⌊t⌋ % (p : ℤ) = ⌊t⌋ := Int.mul_ediv_add_emod ⌊t⌋ (p : ℤ)
    have h2 : ⌊t⌋ + 1 ≤ (q + 1) * (p : ℤ) := by linarith
    have h2R : (⌊t⌋ : ℝ) + 1 ≤ ((q : ℝ) + 1) * (p : ℝ) := by exact_mod_cast h2
    exact (Int.lt_floor_add_one t).trans_le h2R
  exact Int.floor_eq_iff.mpr ⟨hq1, hq2⟩

/-- Exact dyadic nesting: agreement at finer level `m₂` implies agreement at coarser level `m₁`. -/
lemma dyadicCell_nested {n : ℕ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {x y : EuclideanSpace ℝ (Fin n)} (h : dyadicCell m₂ x = dyadicCell m₂ y) :
    dyadicCell m₁ x = dyadicCell m₁ y := by
  ext i
  simp only [dyadicCell_apply]
  have hp : 0 < 2 ^ (m₂ - m₁) := by positivity
  have hrew : ∀ z : ℝ, (2 : ℝ) ^ m₁ * z = ((2 : ℝ) ^ m₂ * z) / ((2 ^ (m₂ - m₁) : ℕ) : ℝ) := by
    intro z
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity)]
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hle]
  rw [hrew (x i), hrew (y i), floor_div_natCast_eq _ hp, floor_div_natCast_eq _ hp]
  have hi : ⌊(2 : ℝ) ^ m₂ * x i⌋ = ⌊(2 : ℝ) ^ m₂ * y i⌋ := congrFun h i
  rw [hi]

/-- Distinct level-`m` dyadic cells with identical residues mod `M ≥ 2` are separated by
`(M - 1) * 2^{-m}`. -/
lemma dyadicCell_sep_of_mod_eq {n m M : ℕ} (_hM : 2 ≤ M)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hne : dyadicCell m x ≠ dyadicCell m y)
    (hmod : ∀ i, dyadicCell m x i % (M : ℤ) = dyadicCell m y i % (M : ℤ)) :
    ((M : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) ≤ ‖x - y‖ := by
  have hex : ∃ i : Fin n, dyadicCell m x i ≠ dyadicCell m y i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  set a : ℤ := dyadicCell m x i
  set b : ℤ := dyadicCell m y i
  have hdvd : (M : ℤ) ∣ (a - b) := Int.dvd_iff_emod_eq_zero.mpr (by
    rw [Int.sub_emod, hmod i, sub_self, Int.zero_emod])
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hi (sub_eq_zero.mp hq)
  have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
  have hab_Z : (M : ℤ) ≤ |a - b| := by
    rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
    nlinarith
  have hab_R : (M : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast hab_Z
  have hx1 : (a : ℝ) ≤ (2 : ℝ) ^ m * x i := Int.floor_le _
  have hx2 : (2 : ℝ) ^ m * x i < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hy1 : (b : ℝ) ≤ (2 : ℝ) ^ m * y i := Int.floor_le _
  have hy2 : (2 : ℝ) ^ m * y i < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hfrac : |((2 : ℝ) ^ m * x i - a) - ((2 : ℝ) ^ m * y i - b)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hscaled : (M : ℝ) - 1 ≤ (2 : ℝ) ^ m * |x i - y i| := by
    have heq : (a : ℝ) - (b : ℝ) =
        ((2 : ℝ) ^ m * x i - (2 : ℝ) ^ m * y i) -
          (((2 : ℝ) ^ m * x i - a) - ((2 : ℝ) ^ m * y i - b)) := by ring
    have htri : |(a : ℝ) - (b : ℝ)| ≤
        |(2 : ℝ) ^ m * x i - (2 : ℝ) ^ m * y i| +
          |((2 : ℝ) ^ m * x i - a) - ((2 : ℝ) ^ m * y i - b)| := by
      rw [heq]; exact abs_sub _ _
    have hmul : |(2 : ℝ) ^ m * x i - (2 : ℝ) ^ m * y i| = (2 : ℝ) ^ m * |x i - y i| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    linarith
  have hcoord : ((M : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) ≤ |x i - y i| := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), mul_comm]
    exact hscaled
  calc ((M : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ))
      ≤ |x i - y i| := hcoord
    _ = ‖(x - y) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i

/-- Cardinality of level-`m` dyadic cells intersecting the closed unit ball in `ℝ^n`. -/
lemma dyadicCell_image_card_le {n m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1) :
    ((S.image (dyadicCell m)).card : ℝ) ≤ (3 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n := by
  classical
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ)
  have hsub : S.image (dyadicCell m) ⊆ box := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |x i| ≤ 1 := by
      have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      simpa [Real.norm_eq_abs] using h1.trans (hS x hx)
    have hxi_lo : -1 ≤ x i := (abs_le.mp hxi).1
    have hxi_hi : x i ≤ 1 := (abs_le.mp hxi).2
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    constructor
    · rw [dyadicCell_apply, Int.le_floor]
      push_cast
      nlinarith
    · rw [dyadicCell_apply]
      have hlt : (2 : ℝ) ^ m * x i < (((2 ^ m : ℕ) : ℤ) + 1 : ℤ) := by
        push_cast; nlinarith
      exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt)
  have hcard_box : box.card = (2 * 2 ^ m + 1) ^ n := by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hle : (S.image (dyadicCell m)).card ≤ (2 * 2 ^ m + 1) ^ n :=
    (Finset.card_le_card hsub).trans hcard_box.le
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  calc ((S.image (dyadicCell m)).card : ℝ)
      ≤ ((2 * 2 ^ m + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hle
    _ = (2 * (2 : ℝ) ^ m + 1) ^ n := by push_cast; rfl
    _ ≤ (3 * (2 : ℝ) ^ m) ^ n := by gcongr; linarith
    _ = (3 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n := mul_pow _ _ _

lemma exists_pow_two_ge (u : ℝ) : ∃ m : ℕ, u ≤ (2 : ℝ) ^ m := by
  refine ⟨Nat.ceil u, ?_⟩
  have h1 : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
  have h2 : (Nat.ceil u : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil u) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  exact h1.trans h2

/-- Dyadic refinement level chosen so that `2^{-m} ∈ ((8√d)^{-1} ρ^{1/2}, (4√d)^{-1} ρ^{1/2}]`. -/
noncomputable def dyadicLevel (d : ℕ) (ρ : ℝ) : ℕ :=
  by classical
     exact Nat.find (exists_pow_two_ge (4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))))

lemma dyadicLevel_mono {d : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (h12 : ρ₂ ≤ ρ₁) :
    dyadicLevel d ρ₁ ≤ dyadicLevel d ρ₂ := by
  classical
  unfold dyadicLevel
  refine Nat.find_min' _ ?_
  have hspec :=
    Nat.find_spec (exists_pow_two_ge (4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ₂ ^ (-(1 / 2 : ℝ))))
  have hpow : ρ₁ ^ (-(1 / 2 : ℝ)) ≤ ρ₂ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hρ₂ h12 (by norm_num)
  have hle : 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ₁ ^ (-(1 / 2 : ℝ)) ≤
      4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ₂ ^ (-(1 / 2 : ℝ)) := by gcongr
  exact hle.trans hspec

lemma two_rpow_neg_dyadicLevel_le {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) ^ (-(dyadicLevel d ρ : ℝ)) ≤
      (1 / (4 * (d : ℝ) ^ (1 / 2 : ℝ))) * ρ ^ (1 / 2 : ℝ) := by
  classical
  have hspec : 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) ≤
      (2 : ℝ) ^ (dyadicLevel d ρ) :=
    Nat.find_spec (exists_pow_two_ge (4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div,
    ← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc 4 * (d : ℝ) ^ (1 / 2 : ℝ)
      = 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (2 : ℝ) ^ (dyadicLevel d ρ) * ρ ^ (1 / 2 : ℝ) := by gcongr
    _ = ρ ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (dyadicLevel d ρ) := mul_comm _ _

lemma lt_two_rpow_neg_dyadicLevel {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (1 / (8 * (d : ℝ) ^ (1 / 2 : ℝ))) * ρ ^ (1 / 2 : ℝ) <
      (2 : ℝ) ^ (-(dyadicLevel d ρ : ℝ)) := by
  classical
  have hex := exists_pow_two_ge (4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)))
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
  have hρ_inv_ge1 : (1 : ℝ) ≤ ρ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hρ0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hρ0 _)).mpr
      (Real.rpow_le_one hρ0.le hρ1 (by norm_num))
  have hu_gt1 : (1 : ℝ) < 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by nlinarith
  have hm_pos : 0 < dyadicLevel d ρ := by
    by_contra hm0
    have h0 : dyadicLevel d ρ = 0 := by omega
    have hspec : 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (0 : ℕ) := by
      have hs := Nat.find_spec hex
      change 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (dyadicLevel d ρ) at hs
      simpa [h0] using hs
    norm_num at hspec
    linarith
  have hlt_prev : (2 : ℝ) ^ (dyadicLevel d ρ - 1) <
      4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by
    have hmin := Nat.find_min hex (m := dyadicLevel d ρ - 1) (by
      change dyadicLevel d ρ - 1 < dyadicLevel d ρ; omega)
    exact lt_of_not_ge hmin
  have hlt_two : (2 : ℝ) ^ (dyadicLevel d ρ) <
      8 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by
    have hpow : (2 : ℝ) ^ (dyadicLevel d ρ) = 2 * (2 : ℝ) ^ (dyadicLevel d ρ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    linarith
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, ← div_eq_inv_mul,
    inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc ρ ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (dyadicLevel d ρ)
      < ρ ^ (1 / 2 : ℝ) * (8 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = 8 * (d : ℝ) ^ (1 / 2 : ℝ) * (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) := by ring
    _ = 8 * (d : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hρ0, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Representative of a dyadic cell `a` chosen inside `S`. -/
noncomputable def dyadicRep {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (a : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  by classical
     exact if h : ∃ c ∈ S, dyadicCell m c = a then Classical.choose h else 0

/-- Projection sending `c ∈ S` to its level-`m` cell representative in `S`. -/
noncomputable def dyadicProj {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  dyadicRep S m (dyadicCell m c)

/-- Finset of chosen level-`m` cell representatives for `S`. -/
noncomputable def dyadicReps {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  by classical exact (S.image (dyadicCell m)).image (dyadicRep S m)

lemma dyadicRep_mem_and_cell {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {a : Fin n → ℤ} (ha : ∃ c ∈ S, dyadicCell m c = a) :
    dyadicRep S m a ∈ S ∧ dyadicCell m (dyadicRep S m a) = a := by
  classical
  simp only [dyadicRep, ha, ↓reduceDIte]
  exact Classical.choose_spec ha

lemma dyadicReps_subset {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    dyadicReps S m ⊆ S := by
  classical
  intro c hc
  unfold dyadicReps at hc
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  exact (dyadicRep_mem_and_cell (m := m) ⟨x, hx, rfl⟩).1

lemma dyadicProj_mem_dyadicReps {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ S) :
    dyadicProj S m c ∈ dyadicReps S m := by
  classical
  unfold dyadicReps dyadicProj
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc)

lemma dyadicCell_dyadicProj {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ S) :
    dyadicCell m (dyadicProj S m c) = dyadicCell m c :=
  (dyadicRep_mem_and_cell (m := m) ⟨c, hc, rfl⟩).2

lemma dyadicProj_dyadicProj {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ S) :
    dyadicProj S m₁ (dyadicProj S m₂ c) = dyadicProj S m₁ c := by
  change dyadicRep S m₁ (dyadicCell m₁ (dyadicProj S m₂ c)) = dyadicRep S m₁ (dyadicCell m₁ c)
  rw [dyadicCell_nested hle (dyadicCell_dyadicProj hc)]

lemma dyadicCell_injOn_dyadicReps {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Set.InjOn (dyadicCell m) (dyadicReps S m : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  intro c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe] at hc₁ hc₂
  unfold dyadicReps at hc₁ hc₂
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hc₂
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ha₂
  have h1 := (dyadicRep_mem_and_cell (m := m) ⟨x₁, hx₁, rfl⟩).2
  have h2 := (dyadicRep_mem_and_cell (m := m) ⟨x₂, hx₂, rfl⟩).2
  rw [h1, h2] at heq
  rw [heq]

lemma card_dyadicReps_le {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1) :
    ((dyadicReps S m).card : ℝ) ≤ (3 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n := by
  classical
  have h1 : (dyadicReps S m).card ≤ (S.image (dyadicCell m)).card := Finset.card_image_le
  exact (Nat.cast_le.mpr h1).trans (dyadicCell_image_card_le S hS)

/-- **Local $L^2$ orthogonality for dyadic-cell families** via modular coloring modulo `32 d + 2`:
any family `T` on which `dyadicCell (dyadicLevel d ρ)` is injective satisfies local $L^2$
orthogonality at scale `r ≥ ρ^{-1/2}` with constant depending only on `d` and `E`. -/
theorem weightedAvgLp_two_sum_le_dyadic_orthog {d : ℕ} (hd : 2 ≤ d) {E : ℝ} (hE : (d : ℝ) < E) :
    ∃ C > (0 : ℝ), ∀ {ρ r : ℝ}, 0 < ρ → ρ ≤ 1 → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (T : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        Set.InjOn (dyadicCell (dyadicLevel d ρ)) (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) →
        ∀ (G : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ T, tsupport ((𝓕 (G c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x : EuclideanSpace ℝ (Fin d),
            weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ T, G c y) x ≤
              ENNReal.ofReal C *
                finsetL2Norm T (fun c ↦ weightedAvgLp 2 r E (G c) x) := by
  classical
  obtain ⟨Corth, hCorth_pos, horth⟩ := weightedAvgLp_two_sum_le_orthog hE
  let M : ℕ := 32 * d + 2
  have hM_ge2 : 2 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  let C : ℝ := ((M : ℝ) ^ (d - 1)) ^ (1 / 2 : ℝ) * Corth
  refine ⟨C, by positivity, fun {ρ r} hρ0 hρ1 hr T hinj G hG x ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hρ0 _) hr
  let m : ℕ := dyadicLevel d ρ
  let colorOf : EuclideanSpace ℝ (Fin (d - 1)) → (Fin (d - 1) → Fin M) := fun c i ↦
    ⟨(dyadicCell m c i % (M : ℤ)).toNat, by
      have h1 : 0 ≤ dyadicCell m c i % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have h2 : dyadicCell m c i % (M : ℤ) < (M : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM_pos)
      omega⟩
  let Tcol : (Fin (d - 1) → Fin M) → Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
    fun κ ↦ T.filter fun c ↦ colorOf c = κ
  have hsum_eq : (fun y ↦ ∑ c ∈ T, G c y) =
      fun y ↦ ∑ κ : Fin (d - 1) → Fin M, ∑ c ∈ Tcol κ, G c y := by
    ext y
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun c ↦ G c y)).symm
  have hcol_sep : ∀ κ, ∀ c₁ ∈ Tcol κ, ∀ c₂ ∈ Tcol κ, c₁ ≠ c₂ →
      4 * ρ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖ := by
    intro κ c₁ hc₁ c₂ hc₂ hne
    have hm1 := Finset.mem_filter.mp hc₁
    have hm2 := Finset.mem_filter.mp hc₂
    have hcell_ne : dyadicCell m c₁ ≠ dyadicCell m c₂ := fun heq ↦
      hne (hinj hm1.1 hm2.1 heq)
    have hmod : ∀ i, dyadicCell m c₁ i % (M : ℤ) = dyadicCell m c₂ i % (M : ℤ) := fun i ↦ by
      have hκ : colorOf c₁ i = colorOf c₂ i := congrFun (hm1.2.trans hm2.2.symm) i
      have hval : (dyadicCell m c₁ i % (M : ℤ)).toNat =
          (dyadicCell m c₂ i % (M : ℤ)).toNat := congrArg Fin.val hκ
      have hnn1 : 0 ≤ dyadicCell m c₁ i % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hnn2 : 0 ≤ dyadicCell m c₂ i % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      omega
    have hsep1 := dyadicCell_sep_of_mod_eq hM_ge2 hcell_ne hmod
    have hlow := lt_two_rpow_neg_dyadicLevel (d := d) (by omega) hρ0 hρ1
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
    have hρ_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    have hM1 : 32 * (d : ℝ) ≤ (M : ℝ) - 1 := by
      dsimp only [M]; push_cast; linarith
    have hmul : 4 * ρ ^ (1 / 2 : ℝ) ≤ ((M : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) := by
      calc 4 * ρ ^ (1 / 2 : ℝ)
          ≤ 4 * (d : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by nlinarith
        _ = (32 * (d : ℝ)) * ((1 / (8 * (d : ℝ) ^ (1 / 2 : ℝ))) * ρ ^ (1 / 2 : ℝ)) := by
            have hsq : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
              rw [← Real.rpow_add hd_pos]; norm_num
            field_simp [show (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 by positivity]
            nlinarith
        _ ≤ ((M : ℝ) - 1) * (2 : ℝ) ^ (-(m : ℝ)) :=
            mul_le_mul hM1 hlow.le (by positivity) (by linarith)
    exact hmul.trans hsep1
  have hcol_bd : ∀ κ, weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ Tcol κ, G c y) x ≤
      ENNReal.ofReal Corth * finsetL2Norm (Tcol κ) (fun c ↦ weightedAvgLp 2 r E (G c) x) :=
    fun κ ↦ horth hρ0 hr (Tcol κ) (hcol_sep κ) G
      (fun c hc ↦ hG c (Finset.mem_filter.mp hc).1) x
  have hcard : ((Finset.univ : Finset (Fin (d - 1) → Fin M)).card : ℝ≥0∞) =
      ENNReal.ofReal ((M : ℝ) ^ (d - 1)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← ENNReal.ofReal_natCast]
    push_cast; rfl
  have hmeas_col : ∀ κ ∈ (Finset.univ : Finset (Fin (d - 1) → Fin M)),
      Measurable (fun y ↦ ∑ c ∈ Tcol κ, G c y) := fun κ _ ↦
    Finset.measurable_sum (Tcol κ) fun c _ ↦ (G c).continuous.measurable
  calc weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ T, G c y) x
      = weightedAvgLp 2 r E (fun y ↦ ∑ κ : Fin (d - 1) → Fin M, ∑ c ∈ Tcol κ, G c y) x := by
          rw [hsum_eq]
    _ ≤ ∑ κ : Fin (d - 1) → Fin M,
          weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ Tcol κ, G c y) x :=
        weightedAvgLp_sum_le one_le_two hr_pos Finset.univ hmeas_col x
    _ ≤ ((Finset.univ : Finset (Fin (d - 1) → Fin M)).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          finsetL2Norm Finset.univ
            (fun κ ↦ weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ Tcol κ, G c y) x) :=
        sum_le_sqrt_card_mul_finsetL2Norm Finset.univ _
    _ ≤ ENNReal.ofReal ((M : ℝ) ^ (d - 1)) ^ (1 / 2 : ℝ) *
          finsetL2Norm Finset.univ
            (fun κ ↦ ENNReal.ofReal Corth *
              finsetL2Norm (Tcol κ) (fun c ↦ weightedAvgLp 2 r E (G c) x)) := by
        rw [hcard]
        exact mul_le_mul_right (finsetL2Norm_mono fun κ _ ↦ hcol_bd κ) _
    _ = ENNReal.ofReal C *
          finsetL2Norm Finset.univ
            (fun κ ↦ finsetL2Norm (Tcol κ) (fun c ↦ weightedAvgLp 2 r E (G c) x)) := by
        rw [finsetL2Norm_const_mul, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal C * finsetL2Norm T (fun c ↦ weightedAvgLp 2 r E (G c) x) := by
        congr 1
        simp only [finsetL2Norm_def]
        congr 1
        have hsq : ∀ κ, ((∑ c ∈ Tcol κ, weightedAvgLp 2 r E (G c) x ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
            ∑ c ∈ Tcol κ, weightedAvgLp 2 r E (G c) x ^ 2 := fun κ ↦ by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        simp_rw [hsq]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
          (fun c ↦ weightedAvgLp 2 r E (G c) x ^ 2)

end DyadicGrouping

end MeasureTheory
