module

public import PaperLib.NumberTheory.Analytic.ProgressionExpSum
public import PaperLib.NumberTheory.Analytic.VaughanIdentity

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.Analytic.VaughanMoment

/-!
# Balog--Perelli Prime Exponential Sum Estimates in Arithmetic Progressions

This module establishes uniform Balog--Perelli rational-approximation bounds for
$S(x; d, c, \theta) = \sum_{1 \le n \le x,\, n \equiv c \pmod d} \Lambda(n)\,e(n\theta)$ via
Vaughan's identity, the $O(N(1 + \log N)^2)$ mean-square bound for Vaughan's Type II kernel, and
Chebyshev's mean-square estimate for $\Lambda$, proved entirely under standard Lean axioms.

## Main declarations

- `CircleMethod.norm_vaughanSumTypeII_ap_le`: generic Type II Vaughan bound in arithmetic
  progressions.
- `CircleMethod.norm_primeAPExpSum_le_of_rat_approx_sq`: Balog--Perelli bound for $x \ge 2$ and
  $|\theta - a / q| \le q^{-2}$.
- `CircleMethod.norm_primeAPExpSum_le_of_rat_approx`: Balog--Perelli bound for $x > 1$ and
  $|\theta - a / q| \le (q x)^{-1}$.
- `CircleMethod.norm_primeAPExpSum_le_of_mul_rat_approx_sq`: direct $d\theta$-approximation bound
  for shifted arithmetic progressions $d m + c$.
- `CircleMethod.exists_norm_primeAPExpSum_witness`: concrete non-vacuity witness.
-/

public section

namespace CircleMethod

/-! ### 1. Elementary logarithmic, power, and dyadic-splitting helpers -/

private lemma half_lt_log_two_and_lt_one_bp : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hlt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by positivity)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  rw [Real.exp_neg] at hexp_neg
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_neg (mul_pos two_pos hpos)
    have hcan : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      field_simp [hpos.ne']
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_half, hlt1⟩

private lemma rpow_half_mul_self_bp {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [← Real.rpow_add hpos]; norm_num

private lemma rpow_half_sq_bp {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [sq, rpow_half_mul_self_bp hx]

private lemma two_rpow_half_le_two : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
  have h : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    rw [rpow_half_sq_bp zero_le_two]; norm_num
  nlinarith [Real.rpow_nonneg zero_le_two (1 / 2 : ℝ)]

private lemma one_add_log_le_two_mul_bp {y x : ℝ} (hy : 1 ≤ y) (hx : 2 ≤ x) (hyx : y ≤ 2 * x) :
    1 + Real.log y ≤ 2 * (1 + Real.log x) := by
  have h1 : Real.log y ≤ Real.log 2 + Real.log x :=
    (Real.log_le_log (zero_lt_one.trans_le hy) hyx).trans_eq
      (Real.log_mul two_ne_zero (by positivity))
  linarith [half_lt_log_two_and_lt_one_bp.2, Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]

private lemma inv_le_rpow_neg_half_bp {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ)⁻¹ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (by norm_num)

private lemma sum_Ioc_eq_sum_range_Ioc_bp {E : Type*} [AddCommMonoid E]
    (a : ℕ → ℕ) (J : ℕ) (hmono : ∀ j < J, a j ≤ a (j + 1)) (g : ℕ → E) :
    ∑ m ∈ Finset.Ioc (a 0) (a J), g m =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (a j) (a (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0J : a 0 ≤ a J := by
      clear ih; induction J with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega)),
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc h0J (hmono J (by omega))]

private lemma norm_primeAPExpSum_vaughan_tri_le {U x θ : ℝ} {d : ℕ} {c : ℤ}
    (hU : 1 ≤ U) (hx : 1 ≤ x) (hUx : U ≤ x) :
    let f : ℕ → ℂ := fun n ↦ if (n : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0
    ‖primeAPExpSum x d c θ‖ ≤
      U * Real.log x + ‖ArithmeticFunction.vaughanSumTypeIOne U U x f‖ +
        ‖ArithmeticFunction.vaughanSumTypeITwo U x f‖ +
        ‖ArithmeticFunction.vaughanSumTypeII U U x f‖ := by
  intro f
  have hprime_eq : primeAPExpSum x d c θ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n := by
    rw [primeAPExpSum_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [f]; split_ifs <;> simp
  have h0 : ‖ArithmeticFunction.vaughanSumZero U x f‖ ≤ U * Real.log x := by
    rw [ArithmeticFunction.vaughanSumZero_eq_sum_mul, min_eq_right hUx]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          dsimp only [f]; split_ifs
          · rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · rw [mul_zero, norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ U * Real.log U := ArithmeticFunction.sum_Icc_vonMangoldt_le hU
      _ ≤ U * Real.log x :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hU) hUx) (by positivity)
  rw [hprime_eq, ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan hU hU hx f]
  set z₀ := ArithmeticFunction.vaughanSumZero U x f
  set z₁ := ArithmeticFunction.vaughanSumTypeIOne U U x f
  set z₂ := ArithmeticFunction.vaughanSumTypeITwo U x f
  set z₃ := ArithmeticFunction.vaughanSumTypeII U U x f
  linarith [norm_add_le (z₀ - z₁ + z₂) z₃, norm_add_le (z₀ - z₁) z₂, norm_sub_le z₀ z₁]

/-! ### 2. Type II bilinear dispersion along arithmetic progressions -/

private lemma sum_filter_modEq_side_le (R d : ℕ) (F : Finset ℕ) (r₁ : ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (θ : ℝ) (hF : ∀ r₂ ∈ F, (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] ∧
      ((r₂ < r₁ ∧ r₁ - r₂ ≤ R) ∨ (r₁ < r₂ ∧ r₂ - r₁ ≤ R)))
    (hord : (∀ r₂ ∈ F, r₂ < r₁) ∨ (∀ r₂ ∈ F, r₁ < r₂)) :
    ∑ r₂ ∈ F, (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) ≤
      ∑ h ∈ Finset.Icc 1 (R / d), (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
  let g : ℕ → ℕ := fun r₂ ↦ (if r₂ < r₁ then r₁ - r₂ else r₂ - r₁) / d
  have hdiff : ∀ r₂ ∈ F, d * g r₂ = (if r₂ < r₁ then r₁ - r₂ else r₂ - r₁) := fun r₂ hr₂ ↦ by
    obtain ⟨hmod, hcases⟩ := hF r₂ hr₂
    refine Nat.mul_div_cancel' ?_
    split_ifs with hlt
    · exact Int.ofNat_dvd.mp (by rw [Nat.cast_sub hlt.le]; exact hmod.symm.dvd)
    · have hgt : r₁ < r₂ := hcases.resolve_left (fun h ↦ hlt h.1) |>.1
      exact Int.ofNat_dvd.mp (by rw [Nat.cast_sub hgt.le]; exact hmod.dvd)
  have hinj : Set.InjOn g F := by
    intro a ha b hb heq
    have hda := hdiff a (Finset.mem_coe.mp ha); have hdb := hdiff b (Finset.mem_coe.mp hb)
    dsimp only [g] at heq hda hdb
    rcases hord with hlt | hgt
    · have ha' := hlt a (Finset.mem_coe.mp ha); have hb' := hlt b (Finset.mem_coe.mp hb)
      simp only [ha', hb', ↓reduceIte] at heq hda hdb; rw [heq] at hda; omega
    · have ha' := hgt a (Finset.mem_coe.mp ha); have hb' := hgt b (Finset.mem_coe.mp hb)
      simp only [not_lt.mpr ha'.le, not_lt.mpr hb'.le, ↓reduceIte] at heq hda hdb
      rw [heq] at hda; omega
  have hsub : F.image g ⊆ Finset.Icc 1 (R / d) := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨r₂, hr₂, rfl⟩
    have hmul := hdiff r₂ hr₂; obtain ⟨_, hcases⟩ := hF r₂ hr₂
    rcases hcases with ⟨hlt, hle⟩ | ⟨hgt, hle⟩
    · simp only [hlt, ↓reduceIte] at hmul
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega,
        by dsimp only [g]; rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hlt))]
           exact Nat.div_le_div_right hle⟩
    · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hmul
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega,
        by dsimp only [g]; rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (not_lt.mpr hgt.le hp))]
           exact Nat.div_le_div_right hle⟩
  have hrew : ∑ r₂ ∈ F, (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) =
      ∑ h ∈ F.image g, (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
    have hmul := hdiff r₂ hr₂; obtain ⟨_, hcases⟩ := hF r₂ hr₂
    rcases hcases with ⟨hlt, _⟩ | ⟨hgt, _⟩
    · simp only [hlt, ↓reduceIte] at hmul
      have hcast : (r₁ : ℝ) - (r₂ : ℝ) = (d : ℝ) * (g r₂ : ℝ) := by
        rw [← Nat.cast_sub hlt.le]; exact_mod_cast hmul.symm
      rw [hcast]; congr 2; ring
    · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hmul
      have hcast : (r₂ : ℝ) - (r₁ : ℝ) = (d : ℝ) * (g r₂ : ℝ) := by
        rw [← Nat.cast_sub hgt.le]; exact_mod_cast hmul.symm
      rw [show (d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ) = -((g r₂ : ℝ) * ((d : ℝ) ^ 2 * θ)) by
        linear_combination -(d : ℝ) * θ * hcast, Real.expSumCap_neg_right]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ ↦ by
    linarith [Real.expSumCap_nonneg hY ((h : ℝ) * ((d : ℝ) ^ 2 * θ))]

private lemma sum_Icc_sum_Icc_modEq_mul_le (R d : ℕ) (f : ℕ → ℝ)
    {Y : ℝ} (hY : 0 ≤ Y) (θ : ℝ) :
    ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R,
        (if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
          f r₁ * f r₂ * (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ)))
        else 0) ≤
      (∑ r ∈ Finset.Icc 1 R, f r ^ 2) *
        ((1 + Y) + 2 * ∑ h ∈ Finset.Icc 1 (R / d),
          (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ)))) := by
  set S : Finset ℕ := Finset.Icc 1 R
  let K : ℕ → ℕ → ℝ := fun r₁ r₂ ↦
    if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
      1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ)) else 0
  have hK_nn : ∀ r₁ r₂ : ℕ, 0 ≤ K r₁ r₂ := fun r₁ r₂ ↦ by
    dsimp only [K]; split_ifs
    · linarith [Real.expSumCap_nonneg hY ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))]
    · exact le_rfl
  have hK_symm : ∀ r₁ r₂ : ℕ, K r₁ r₂ = K r₂ r₁ := fun r₁ r₂ ↦ by
    dsimp only [K]; by_cases h : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h.symm)),
        show (d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ) =
          -((d : ℝ) * (((r₂ : ℝ) - (r₁ : ℝ)) * θ)) by ring, Real.expSumCap_neg_right]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp.symm))]
  have hrow : ∀ r₁ ∈ S, ∑ r₂ ∈ S, K r₁ r₂ ≤
      (1 + Y) + 2 * ∑ h ∈ Finset.Icc 1 (R / d),
        (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
    intro r₁ hr₁; rw [Finset.mem_Icc] at hr₁
    have hpart : S = Finset.Ico 1 r₁ ∪ ({r₁} ∪ Finset.Ioc r₁ R) := by
      ext r₂; simp only [S, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_singleton, Finset.mem_Ioc]; omega
    have hdisj₁ : Disjoint (Finset.Ico 1 r₁) ({r₁} ∪ Finset.Ioc r₁ R) := by
      rw [Finset.disjoint_left]; intro r₂ ha hb
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at ha hb
      omega
    conv_lhs =>
      rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union (by simp), Finset.sum_singleton]
    have hdiag : K r₁ r₁ = 1 + Y := by simp [K, Nat.ModEq.rfl]
    have hleft : ∑ r₂ ∈ Finset.Ico 1 r₁, K r₁ r₂ ≤
        ∑ h ∈ Finset.Icc 1 (R / d), (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
      dsimp only [K]; rw [← Finset.sum_filter]
      exact sum_filter_modEq_side_le R d _ r₁ hY θ
        (fun r₂ hr₂ ↦ by rw [Finset.mem_filter, Finset.mem_Ico] at hr₂
                         exact ⟨hr₂.2, Or.inl ⟨hr₂.1.2, by omega⟩⟩)
        (Or.inl fun r₂ hr₂ ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1).2)
    have hright : ∑ r₂ ∈ Finset.Ioc r₁ R, K r₁ r₂ ≤
        ∑ h ∈ Finset.Icc 1 (R / d), (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
      dsimp only [K]; rw [← Finset.sum_filter]
      exact sum_filter_modEq_side_le R d _ r₁ hY θ
        (fun r₂ hr₂ ↦ by rw [Finset.mem_filter, Finset.mem_Ioc] at hr₂
                         exact ⟨hr₂.2, Or.inr ⟨hr₂.1.1, by omega⟩⟩)
        (Or.inr fun r₂ hr₂ ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1)
    linarith
  have hamgm : ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * K r₁ r₂ ≤
      ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, K r₁ r₂ := by
    have hstep : ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * K r₁ r₂ ≤
        ∑ r₁ ∈ S, ∑ r₂ ∈ S, ((1 / 2 : ℝ) * f r₁ ^ 2 + (1 / 2 : ℝ) * f r₂ ^ 2) * K r₁ r₂ :=
      Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f r₁ - f r₂)]) (hK_nn r₁ r₂)
    have hsymm : ∑ r₁ ∈ S, ∑ r₂ ∈ S, (1 / 2 : ℝ) * f r₂ ^ 2 * K r₁ r₂ =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S, (1 / 2 : ℝ) * f r₁ ^ 2 * K r₁ r₂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ by rw [hK_symm]
    refine hstep.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hsymm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  calc ∑ r₁ ∈ S, ∑ r₂ ∈ S,
        (if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
          f r₁ * f r₂ * (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) else 0)
      = ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * K r₁ r₂ := Finset.sum_congr rfl fun r₁ _ ↦
        Finset.sum_congr rfl fun r₂ _ ↦ by dsimp only [K]; split_ifs <;> ring
    _ ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * ((1 + Y) + 2 * ∑ h ∈ Finset.Icc 1 (R / d),
          (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ)))) :=
        hamgm.trans (Finset.sum_le_sum fun r₁ hr₁ ↦ mul_le_mul_of_nonneg_left (hrow r₁ hr₁)
          (sq_nonneg _))
    _ = (∑ r ∈ S, f r ^ 2) * ((1 + Y) + 2 * ∑ h ∈ Finset.Icc 1 (R / d),
          (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ)))) := (Finset.sum_mul _ _ _).symm

private lemma sum_Ioc_norm_sq_inner_ap_le {U M M' x θ : ℝ} {d : ℕ} {c : ℤ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hx : 0 ≤ x)
    (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ)) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            (if ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r : ℕ) : ℝ) * θ)
              else 0)‖ ^ 2 ≤
      (∑ r ∈ Finset.Icc 1 ⌊x / M⌋₊, (ArithmeticFunction.vonMangoldt r) ^ 2) *
        ((1 + 2 * M / (d : ℝ)) + 2 * ∑ h ∈ Finset.Icc 1 (⌊x / M⌋₊ / d),
          (1 + Real.expSumCap (2 * M / (d : ℝ)) ((h : ℝ) * ((d : ℝ) ^ 2 * θ)))) := by
  let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set J_r : Finset ℕ := Finset.Ioc ⌊U⌋₊ ⌊x / M⌋₊
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU
  let P : ℕ → ℕ → Prop := fun m r ↦ m ≤ ⌊x / (r : ℝ)⌋₊ ∧ ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]
  have hfilt_eq : ∀ m ∈ I_m,
      Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊ = J_r.filter (fun r : ℕ ↦ m ≤ ⌊x / (r : ℝ)⌋₊) := by
    intro m hm; rw [Finset.mem_Ioc] at hm
    have hm_gt : M < (m : ℝ) := (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast hm.1)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hm_pos : (0 : ℝ) < m := hM_pos.trans hm_gt
    ext r; simp only [J_r, Finset.mem_Ioc, Finset.mem_filter]; constructor
    · rintro ⟨hrU, hrm⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (r : ℝ) * (m : ℝ) ≤ x :=
        (le_div_iff₀ hm_pos).mp
          ((Nat.cast_le.mpr hrm).trans (Nat.floor_le (div_nonneg hx hm_pos.le)))
      exact ⟨⟨hrU, hrm.trans (Nat.floor_mono (div_le_div_of_nonneg_left hx hM_pos hm_gt.le))⟩,
        Nat.le_floor ((le_div_iff₀ hr_pos).mpr (by linarith))⟩
    · rintro ⟨⟨hrU, _⟩, hm_le⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (m : ℝ) * (r : ℝ) ≤ x :=
        (le_div_iff₀ hr_pos).mp
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le (div_nonneg hx hr_pos.le)))
      exact ⟨hrU, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by linarith))⟩
  have hrewrite :
      ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊, (Λ r : ℂ) *
            (if ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r : ℕ) : ℝ) * θ)
              else 0)‖ ^ 2 =
        ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, Λ r₁ * Λ r₂ *
          (∑ m ∈ I_m.filter (fun m : ℕ ↦ P m r₁ ∧ P m r₂),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))).re := by
    have hterm : ∀ m ∈ I_m,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊, (Λ r : ℂ) *
            (if ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r : ℕ) : ℝ) * θ)
              else 0)‖ ^ 2 =
          ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, if P m r₁ ∧ P m r₂ then
              Λ r₁ * Λ r₂ * (stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))).re else 0 := by
      intro m hm
      have hsub_eq : ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊, (Λ r : ℂ) *
            (if ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r : ℕ) : ℝ) * θ)
              else 0) =
          ∑ r ∈ J_r, if P m r then (Λ r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * θ) else 0 := by
        rw [hfilt_eq m hm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [P]; split_ifs <;> simp_all
      rw [hsub_eq, ← Complex.normSq_eq_norm_sq, show ∀ z : ℂ, Complex.normSq z = (z * star z).re
        from fun z ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re],
        star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases h1 : P m r₁ <;> by_cases h2 : P m r₂
      · have hstar : star (Λ r₂ : ℂ) = (Λ r₂ : ℂ) := Complex.conj_ofReal _
        simp only [h1, h2, and_self, ↓reduceIte, star_mul', hstar, star_stdExp]
        have hexp : ((Λ r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * θ)) *
              ((Λ r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * θ))) =
            ((Λ r₁ * Λ r₂ : ℝ) : ℂ) * stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ)) := by
          rw [show ((Λ r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * θ)) *
              ((Λ r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * θ))) =
            ((Λ r₁ * Λ r₂ : ℝ) : ℂ) *
              (stdExp (((m * r₁ : ℕ) : ℝ) * θ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * θ))) by
            push_cast; ring, ← stdExp_add]
          congr 2; push_cast; ring
        rw [hexp, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← Complex.re_sum]
  set Y : ℝ := 2 * M / (d : ℝ)
  have hY_nn : 0 ≤ Y := by positivity
  have hinner : ∀ r₁ ∈ J_r, ∀ r₂ ∈ J_r,
      (∑ m ∈ I_m.filter (fun m : ℕ ↦ P m r₁ ∧ P m r₂),
          stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))).re ≤
        if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
          1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ)) else 0 := by
    intro r₁ _ r₂ _
    by_cases hmod : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hmod))]
      set B : ℕ := min ⌊M'⌋₊ (min ⌊x / (r₁ : ℝ)⌋₊ ⌊x / (r₂ : ℝ)⌋₊)
      have hfilt_m : I_m.filter (fun m : ℕ ↦ P m r₁ ∧ P m r₂) =
          (Finset.Ioc ⌊M⌋₊ B).filter (fun m : ℕ ↦ ((r₁ * m : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)]) := by
        ext m; simp only [I_m, B, P, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, _⟩⟩
          exact ⟨⟨h1, h2, h3, h5⟩, by simpa [mul_comm] using h4⟩
        · rintro ⟨⟨h1, h2, h3, h5⟩, h4⟩
          have hm1 : ((m * r₁ : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] := by simpa [mul_comm] using h4
          have hm2 : ((m * r₂ : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] :=
            (show ((m * r₂ : ℕ) : ℤ) ≡ ((m * r₁ : ℕ) : ℤ) [ZMOD (d : ℤ)] by
              push_cast; exact hmod.symm.mul_left (m : ℤ)).trans hm1
          exact ⟨⟨h1, h2⟩, ⟨h3, hm1⟩, ⟨h5, hm2⟩⟩
      rw [hfilt_m]
      by_cases hle : ⌊M⌋₊ ≤ B
      · refine (Complex.re_le_norm _).trans
          ((norm_sum_Ioc_mul_modEq_stdExp_le hle hd hcd _).trans
            (add_le_add_right (Real.expSumCap_mono_left ?_ _) 1))
        have hB_le : ((B - ⌊M⌋₊ : ℕ) : ℝ) ≤ 2 * M :=
          (Nat.cast_le.mpr (Nat.sub_le B ⌊M⌋₊)).trans
            ((Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.floor_mono hM'))).trans
              (Nat.floor_le (by positivity)))
        exact div_le_div_of_nonneg_right hB_le (Nat.cast_nonneg d)
      · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.filter_empty, Finset.sum_empty,
          Complex.zero_re]
        linarith [Real.expSumCap_nonneg hY_nn ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hmod hp))]
      have hempty : I_m.filter (fun m : ℕ ↦ P m r₁ ∧ P m r₂) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro m _ ⟨⟨_, hm1⟩, ⟨_, hm2⟩⟩
        rcases Int.modEq_iff_dvd.mp hm1 with ⟨t, ht⟩; rcases hcd with ⟨u, v, huv⟩
        have hcop_m : IsCoprime (m : ℤ) (d : ℤ) :=
          ⟨u * (r₁ : ℤ), v + u * t, by push_cast at ht; linear_combination huv - u * ht⟩
        rcases Int.modEq_iff_dvd.mp (hm1.trans hm2.symm) with ⟨s, hs⟩
        exact hmod (Int.modEq_iff_dvd.mpr (hcop_m.symm.dvd_of_dvd_mul_left
          ⟨s, by push_cast at hs; linear_combination hs⟩))
      rw [hempty, Finset.sum_empty, Complex.zero_re]
  have hΛ_nn : ∀ r : ℕ, 0 ≤ Λ r := fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hsub_J : J_r ⊆ Finset.Icc 1 ⌊x / M⌋₊ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨hU_fl.trans (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2⟩
  have hterm_nn : ∀ r₁ r₂ : ℕ, 0 ≤ (if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
      Λ r₁ * Λ r₂ * (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) else 0) := by
    intro r₁ r₂; split_ifs
    · exact mul_nonneg (mul_nonneg (hΛ_nn r₁) (hΛ_nn r₂))
        (by linarith [Real.expSumCap_nonneg hY_nn ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))])
    · exact le_rfl
  change ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊, (Λ r : ℂ) *
      (if ((m * r : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r : ℕ) : ℝ) * θ) else 0)‖ ^ 2 ≤ _
  rw [hrewrite]
  calc ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, Λ r₁ * Λ r₂ *
          (∑ m ∈ I_m.filter (fun m : ℕ ↦ P m r₁ ∧ P m r₂),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))).re
      ≤ ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r,
          (if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
            Λ r₁ * Λ r₂ * (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) else 0) :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ by
          have h := mul_le_mul_of_nonneg_left (hinner r₁ hr₁ r₂ hr₂)
            (mul_nonneg (hΛ_nn r₁) (hΛ_nn r₂))
          split_ifs at h ⊢ <;> linarith
    _ ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊x / M⌋₊, ∑ r₂ ∈ Finset.Icc 1 ⌊x / M⌋₊,
          (if (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (d : ℤ)] then
            Λ r₁ * Λ r₂ * (1 + Real.expSumCap Y ((d : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * θ))) else 0) :=
        (Finset.sum_le_sum fun r₁ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun r₂ _ _ ↦ hterm_nn r₁ r₂).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun r₁ _ _ ↦
          Finset.sum_nonneg fun r₂ _ ↦ hterm_nn r₁ r₂)
    _ ≤ (∑ r ∈ Finset.Icc 1 ⌊x / M⌋₊, (Λ r) ^ 2) *
          ((1 + Y) + 2 * ∑ h ∈ Finset.Icc 1 (⌊x / M⌋₊ / d),
            (1 + Real.expSumCap Y ((h : ℝ) * ((d : ℝ) ^ 2 * θ)))) :=
        sum_Icc_sum_Icc_modEq_mul_le ⌊x / M⌋₊ d Λ hY_nn θ

private noncomputable def typeIIMainTerm (U V x : ℝ) (d r : ℕ) : ℝ :=
  x / (V * (d : ℝ)) ^ (1 / 2 : ℝ) + x / (U * (d : ℝ)) ^ (1 / 2 : ℝ) +
    x / ((d : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)

private lemma sq_sum_le_typeIIMainTerm_sq {U V x : ℝ} {d r : ℕ}
    (hx : 0 ≤ x) (hU : 0 < U) (hV : 0 < V) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    x ^ 2 / (V * (d : ℝ)) + x ^ 2 / (U * (d : ℝ)) +
      x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ)) + x * (r : ℝ) ≤ (typeIIMainTerm U V x d r) ^ 2 := by
  dsimp only [typeIIMainTerm]
  set A₁ : ℝ := x / (V * (d : ℝ)) ^ (1 / 2 : ℝ)
  set A₂ : ℝ := x / (U * (d : ℝ)) ^ (1 / 2 : ℝ)
  set A₃ : ℝ := x / ((d : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ))
  set A₄ : ℝ := x ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)
  have h1 : A₁ ^ 2 = x ^ 2 / (V * (d : ℝ)) := by
    dsimp [A₁]; rw [div_pow, rpow_half_sq_bp (by positivity)]
  have h2 : A₂ ^ 2 = x ^ 2 / (U * (d : ℝ)) := by
    dsimp [A₂]; rw [div_pow, rpow_half_sq_bp (by positivity)]
  have h3 : A₃ ^ 2 = x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ)) := by
    dsimp [A₃]; rw [div_pow, mul_pow, rpow_half_sq_bp (Nat.cast_nonneg r)]
  have h4 : A₄ ^ 2 = x * (r : ℝ) := by
    dsimp [A₄]; rw [mul_pow, rpow_half_sq_bp hx, rpow_half_sq_bp (Nat.cast_nonneg r)]
  have hA1 : 0 ≤ A₁ := by positivity
  have hA2 : 0 ≤ A₂ := by positivity
  have hA3 : 0 ≤ A₃ := by positivity
  have hA4 : 0 ≤ A₄ := by positivity
  rw [← h1, ← h2, ← h3, ← h4]; nlinarith

private lemma norm_dyadic_block_typeII_ap_le {U V M x θ : ℝ} {d r : ℕ} {c b : ℤ}
    (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ 2 * x) (hbr : IsCoprime b (r : ℤ))
    (hθ : |(d : ℝ) ^ 2 * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2)
    (hM_lo : V ≤ M) (hM_hi : M < x / U) :
    ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊min (2 * M) (x / U)⌋₊,
        (ArithmeticFunction.vaughanWeightB V m : ℂ) *
          ∑ r' ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
            (ArithmeticFunction.vonMangoldt r' : ℂ) *
              (if ((m * r' : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r' : ℕ) : ℝ) * θ)
                else 0)‖ ≤
      500 * (1 + Real.log x) ^ 2 * typeIIMainTerm U V x d r := by
  set M' : ℝ := min (2 * M) (x / U); set L : ℝ := 1 + Real.log x
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set S_m : ℕ → ℂ := fun m ↦ ∑ r' ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊,
    (ArithmeticFunction.vonMangoldt r' : ℂ) *
      (if ((m * r' : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r' : ℕ) : ℝ) * θ) else 0)
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by positivity
  have hM1 : 1 ≤ M := hV.trans hM_lo; have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hMx : M ≤ x := hM_hi.le.trans (div_le_self hx_pos.le hU)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set B : ℝ := ‖∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB V m : ℂ) * S_m m‖
  have hB_cs : B ^ 2 ≤
      (∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB V m) ^ 2) * ∑ m ∈ I_m, ‖S_m m‖ ^ 2 := by
    have htri : B ≤ ∑ m ∈ I_m, |ArithmeticFunction.vaughanWeightB V m| * ‖S_m m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I_m
      (fun m ↦ |ArithmeticFunction.vaughanWeightB V m|) (fun m ↦ ‖S_m m‖)
  have hfac1 : ∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤ 800 * M * L ^ 2 := by
    have hsub : I_m ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_of_lt (Nat.floor_pos.mpr hM1)).trans hm.1.le,
        hm.2.trans (Nat.floor_mono (min_le_left _ _))⟩
    have hlog2M : 1 + Real.log (2 * M) ≤ 2 * L :=
      one_add_log_le_two_mul_bp (by linarith) hx (by linarith)
    have hlog2M_nn : 0 ≤ 1 + Real.log (2 * M) :=
      add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    calc ∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB V m) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ ≤ 100 * (2 * M) * (1 + Real.log (2 * M)) ^ 2 := sum_Icc_vaughanWeightB_sq_le (by linarith) V
      _ ≤ 100 * (2 * M) * (2 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M 2) (by positivity)
      _ = 800 * M * L ^ 2 := by ring
  have hxM_ge1 : 1 ≤ x / M := hU.trans ((lt_div_iff₀ hM_pos).mpr
    (by linarith [(lt_div_iff₀ (zero_lt_one.trans_le hU)).mp hM_hi])).le
  set R : ℕ := ⌊x / M⌋₊; set H : ℕ := R / d
  have hlog_xM : Real.log (x / M) ≤ Real.log x :=
    Real.log_le_log (zero_lt_one.trans_le hxM_ge1) (div_le_self hx_pos.le hM1)
  have hvon_sq : ∑ k ∈ Finset.Icc 1 R, (ArithmeticFunction.vonMangoldt k) ^ 2 ≤ 6 * (x / M) * L :=
    (sum_Icc_vonMangoldt_sq_le_chebyshev hxM_ge1).trans
      (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity))
  have hH_le : (H : ℝ) ≤ x / (M * (d : ℝ)) := by
    have h1 : (H : ℝ) * (d : ℝ) ≤ x / M :=
      (show (H : ℝ) * (d : ℝ) ≤ (R : ℝ) by exact_mod_cast Nat.div_mul_le_self R d).trans
        (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hM_pos).mp h1]
  have hdisp_sum :
      (1 + 2 * M / (d : ℝ)) + 2 * ∑ h ∈ Finset.Icc 1 H,
          (1 + Real.expSumCap (2 * M / (d : ℝ)) ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) ≤
        1 + 10 * M / (d : ℝ) + 50 * x * L / (M * (d : ℝ)) +
          24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L := by
    rcases Nat.eq_zero_or_pos H with hH0 | hH1
    · rw [hH0, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero, add_zero]
      have h8 : 2 * M / (d : ℝ) + 8 * M / (d : ℝ) = 10 * M / (d : ℝ) := by ring
      have hp : 0 ≤ 8 * M / (d : ℝ) + 50 * x * L / (M * (d : ℝ)) +
          24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L := by positivity
      linarith
    · have hsum1 : ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) = (H : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      have hconst := sum_Icc_expSumCap_const_le hr hH1 (by positivity : 0 ≤ 2 * M / (d : ℝ))
        hbr hθ
      have hlogr : 1 + Real.log r ≤ 2 * L :=
        one_add_log_le_two_mul_bp (Nat.one_le_cast.mpr hr) hx hrx
      have hcap_le : ∑ h ∈ Finset.Icc 1 H,
            Real.expSumCap (2 * M / (d : ℝ)) ((h : ℝ) * ((d : ℝ) ^ 2 * θ)) ≤
          (3 * (x / (M * (d : ℝ))) / (r : ℝ) + 1) * (4 * M / (d : ℝ) + 8 * (r : ℝ) * L) := by
        refine hconst.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
        have h4 : 4 * (r : ℝ) * (1 + Real.log r) ≤ 8 * (r : ℝ) * L := by nlinarith
        linarith [show 2 * (2 * M / (d : ℝ)) = 4 * M / (d : ℝ) by ring]
      have hexp : (1 + 2 * M / (d : ℝ)) + 2 * (x / (M * (d : ℝ)) +
            (3 * (x / (M * (d : ℝ))) / (r : ℝ) + 1) * (4 * M / (d : ℝ) + 8 * (r : ℝ) * L)) =
          1 + 10 * M / (d : ℝ) + (2 + 48 * L) * (x / (M * (d : ℝ))) +
            24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L := by
        have hM_ne : M ≠ 0 := hM_pos.ne'; have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp; ring
      have h50 : (2 + 48 * L) * (x / (M * (d : ℝ))) ≤ 50 * x * L / (M * (d : ℝ)) := by
        rw [show 50 * x * L / (M * (d : ℝ)) = (50 * L) * (x / (M * (d : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [Finset.sum_add_distrib, hsum1]; linarith
  have hdisp_nn : 0 ≤ (1 + 2 * M / (d : ℝ)) + 2 * ∑ h ∈ Finset.Icc 1 H,
      (1 + Real.expSumCap (2 * M / (d : ℝ)) ((h : ℝ) * ((d : ℝ) ^ 2 * θ))) := by
    refine add_nonneg (by positivity) (mul_nonneg zero_le_two (Finset.sum_nonneg fun h _ ↦ ?_))
    have hcap_nn := Real.expSumCap_nonneg (by positivity : 0 ≤ 2 * M / (d : ℝ))
      ((h : ℝ) * ((d : ℝ) ^ 2 * θ))
    linarith
  have hfac2 : ∑ m ∈ I_m, ‖S_m m‖ ^ 2 ≤
      (6 * (x / M) * L) * (1 + 10 * M / (d : ℝ) + 50 * x * L / (M * (d : ℝ)) +
        24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L) :=
    (sum_Ioc_norm_sq_inner_ap_le hU hM1 (min_le_left _ _) hx_pos.le hd hcd).trans
      (mul_le_mul hvon_sq hdisp_sum hdisp_nn (by positivity))
  have hB_sq : B ^ 2 ≤ (500 * L ^ 2 * typeIIMainTerm U V x d r) ^ 2 := by
    have hprod : B ^ 2 ≤ (800 * M * L ^ 2) * ((6 * (x / M) * L) *
        (1 + 10 * M / (d : ℝ) + 50 * x * L / (M * (d : ℝ)) +
          24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L)) :=
      hB_cs.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hsimp : (800 * M * L ^ 2) * ((6 * (x / M) * L) *
          (1 + 10 * M / (d : ℝ) + 50 * x * L / (M * (d : ℝ)) +
            24 * x / ((d : ℝ) ^ 2 * (r : ℝ)) + 16 * (r : ℝ) * L)) =
        4800 * L ^ 3 * x + 48000 * L ^ 3 * (x * M / (d : ℝ)) +
          240000 * L ^ 4 * (x ^ 2 / (M * (d : ℝ))) +
          115200 * L ^ 3 * (x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ))) +
          76800 * L ^ 4 * (x * (r : ℝ)) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'; have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp; ring
    rw [hsimp] at hprod
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hx_le_xr : x ≤ x * (r : ℝ) := le_mul_of_one_le_right hx_pos.le (Nat.one_le_cast.mpr hr)
    have hxMd : x * M / (d : ℝ) ≤ x ^ 2 / (U * (d : ℝ)) := by
      have hMU : M * U ≤ x := (le_div_iff₀ (zero_lt_one.trans_le hU)).mp hM_hi.le
      rw [div_le_div_iff₀ hd_pos (by positivity)]
      calc x * M * (U * (d : ℝ)) = (M * U) * (x * (d : ℝ)) := by ring
        _ ≤ x * (x * (d : ℝ)) := mul_le_mul_of_nonneg_right hMU (by positivity)
        _ = x ^ 2 * (d : ℝ) := by ring
    have hx2Md : x ^ 2 / (M * (d : ℝ)) ≤ x ^ 2 / (V * (d : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
        (mul_le_mul_of_nonneg_right hM_lo hd_pos.le)
    have h1 : 4800 * L ^ 3 * x ≤ 4800 * L ^ 4 * (x * (r : ℝ)) := by gcongr
    have h2 : 48000 * L ^ 3 * (x * M / (d : ℝ)) ≤ 48000 * L ^ 4 * (x ^ 2 / (U * (d : ℝ))) := by
      gcongr
    have h3 : 240000 * L ^ 4 * (x ^ 2 / (M * (d : ℝ))) ≤
        240000 * L ^ 4 * (x ^ 2 / (V * (d : ℝ))) := by gcongr
    have h4 : 115200 * L ^ 3 * (x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ))) ≤
        115200 * L ^ 4 * (x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ))) := by gcongr
    have hsum_240 : B ^ 2 ≤ 240000 * L ^ 4 * (x ^ 2 / (V * (d : ℝ)) + x ^ 2 / (U * (d : ℝ)) +
        x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ)) + x * (r : ℝ)) := by
      have ha : 0 ≤ L ^ 4 * (x ^ 2 / (U * (d : ℝ))) := by positivity
      have hb : 0 ≤ L ^ 4 * (x ^ 2 / ((d : ℝ) ^ 2 * (r : ℝ))) := by positivity
      have hc : 0 ≤ L ^ 4 * (x * (r : ℝ)) := by positivity
      linarith
    have hT_sq := sq_sum_le_typeIIMainTerm_sq hx_pos.le (zero_lt_one.trans_le hU)
      (zero_lt_one.trans_le hV) hd hr
    calc B ^ 2
        ≤ 240000 * L ^ 4 * (typeIIMainTerm U V x d r) ^ 2 := hsum_240.trans (by gcongr)
      _ = 240000 * (L ^ 4 * (typeIIMainTerm U V x d r) ^ 2) := by ring
      _ ≤ 250000 * (L ^ 4 * (typeIIMainTerm U V x d r) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (500 * L ^ 2 * typeIIMainTerm U V x d r) ^ 2 := by ring
  have hRHS_nn : 0 ≤ 500 * L ^ 2 * typeIIMainTerm U V x d r := by
    dsimp only [typeIIMainTerm]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) hRHS_nn).mp hB_sq

/-- Generic Type II Vaughan bound in arithmetic progressions: for $x \ge 2$, $U, V \ge 1$ with
$U V \le x$, $d \ge 1$ with $\gcd(c, d) = 1$, and a reduced approximation
$|d^2 \theta - b / r| \le r^{-2}$ with $1 \le r \le 2 x$,
$\bigl|S_{\mathrm{II}}(U, V, x; \mathbf{1}_{\equiv c \pmod d}\,e(\cdot\,\theta))\bigr| \le
1000\,(1 + \log x)^3\bigl(x(V d)^{-1/2} + x(U d)^{-1/2} + x d^{-1} r^{-1/2} +
x^{1/2} r^{1/2}\bigr)$. -/
theorem norm_vaughanSumTypeII_ap_le {U V x θ : ℝ} {d r : ℕ} {c b : ℤ}
    (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUV : U * V ≤ x)
    (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ 2 * x) (hbr : IsCoprime b (r : ℤ))
    (hθ : |(d : ℝ) ^ 2 * θ - (b : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖ArithmeticFunction.vaughanSumTypeII U V x
        (fun n ↦ if (n : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0)‖ ≤
      1000 * (1 + Real.log x) ^ 3 *
        (x / (V * (d : ℝ)) ^ (1 / 2 : ℝ) + x / (U * (d : ℝ)) ^ (1 / 2 : ℝ) +
          x / ((d : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) := by
  have hx_pos : 0 < x := by positivity
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one_bp.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hV_le : V ≤ x / U := (le_div_iff₀ (zero_lt_one.trans_le hU)).mpr (by linarith)
  set J : ℕ := ⌊Real.log x / Real.log 2⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * V) (x / U)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦ Nat.floor_mono (min_le_min_right _
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊V⌋₊ := by simp only [bnd, pow_zero, one_mul, min_eq_left hV_le]
  have hbndJ : bnd J = ⌊x / U⌋₊ := by
    have hlog_lt : Real.log x < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right (show Real.log x / Real.log 2 < (J : ℝ) by
        dsimp [J]; push_cast; exact Nat.lt_floor_add_one _) hlog2_pos
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    have hxU_le : x / U ≤ (2 : ℝ) ^ J * V := (div_le_self hx_pos.le hU).trans
      (((Real.log_lt_log_iff hx_pos (by positivity)).mp hlog_lt).le.trans
        (le_mul_of_one_le_right (by positivity) hV))
    simp only [bnd, min_eq_right hxU_le]
  have hJ_le : (J : ℝ) ≤ 2 * (1 + Real.log x) := by
    have hfl := Nat.floor_le (div_nonneg hlogx_pos.le hlog2_pos.le)
    have hdiv : Real.log x / Real.log 2 ≤ 2 * Real.log x :=
      (div_le_iff₀ hlog2_pos).mpr (by nlinarith)
    dsimp [J]; push_cast; linarith
  set F : ℕ → ℂ := fun m ↦ (ArithmeticFunction.vaughanWeightB V m : ℂ) *
    ∑ r' ∈ Finset.Ioc ⌊U⌋₊ ⌊x / m⌋₊, (ArithmeticFunction.vonMangoldt r' : ℂ) *
      (if ((m * r' : ℕ) : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp (((m * r' : ℕ) : ℝ) * θ) else 0)
  have hsplit := sum_Ioc_eq_sum_range_Ioc_bp bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit; rw [ArithmeticFunction.vaughanSumTypeII_eq_sum_mul]
  change ‖∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊x / U⌋₊, F m‖ ≤
    1000 * (1 + Real.log x) ^ 3 * typeIIMainTerm U V x d r
  rw [hsplit]
  have hT_nn : 0 ≤ typeIIMainTerm U V x d r := by dsimp only [typeIIMainTerm]; positivity
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ ≤
        500 * (1 + Real.log x) ^ 2 * typeIIMainTerm U V x d r := by
    intro j _; set M : ℝ := (2 : ℝ) ^ j * V
    by_cases hM_lt : M < x / U
    · rw [show bnd j = ⌊M⌋₊ by simp only [bnd, M, min_eq_left hM_lt.le],
        show bnd (j + 1) = ⌊min (2 * M) (x / U)⌋₊ by simp only [bnd, M, pow_succ', mul_assoc]]
      exact norm_dyadic_block_typeII_ap_le hx hU hV hd hcd hr hrx hbr hθ
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)) hM_lt
    · push Not at hM_lt
      have hM_succ : x / U ≤ (2 : ℝ) ^ (j + 1) * V := hM_lt.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity))
      rw [show bnd j = bnd (j + 1) by
          simp only [bnd, M] at hM_lt ⊢; rw [min_eq_right hM_lt, min_eq_right hM_succ],
        Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
  calc ‖∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖
      ≤ ∑ _j ∈ Finset.range J, (500 * (1 + Real.log x) ^ 2 * typeIIMainTerm U V x d r) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hblock)
    _ = (J : ℝ) * (500 * (1 + Real.log x) ^ 2 * typeIIMainTerm U V x d r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (1 + Real.log x)) * (500 * (1 + Real.log x) ^ 2 * typeIIMainTerm U V x d r) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 1000 * (1 + Real.log x) ^ 3 * typeIIMainTerm U V x d r := by ring

/-! ### 3. Main Balog--Perelli estimates and non-vacuity witness -/

private lemma norm_primeAPExpSum_triv_of_lt_q {x θ : ℝ} {d q : ℕ} {c : ℤ}
    (hx : 2 ≤ x) (hxq : x < (q : ℝ)) :
    ‖primeAPExpSum x d c θ‖ ≤
      65000 * (Real.log x) ^ 3 *
        (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) +
          x ^ (4 / 5 : ℝ)) := by
  have hx_pos : 0 < x := by positivity
  have hlog2 : (1 / 2 : ℝ) < Real.log x :=
    half_lt_log_two_and_lt_one_bp.1.trans_le (Real.log_le_log two_pos hx)
  have hx_le : x ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
    calc x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := (rpow_half_mul_self_bp hx_pos.le).symm
      _ ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hxq.le (by norm_num))
            (by positivity)
  have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
  have hprod : x * Real.log x ≤
      4 * (Real.log x) ^ 3 * (x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    have := mul_le_mul hx_le (show Real.log x ≤ 4 * (Real.log x) ^ 3 by nlinarith)
      (by linarith) (by positivity)
    linarith
  have htriv := norm_primeAPExpSum_triv (by linarith : 1 ≤ x) d c θ
  have hp1 : 0 ≤ (Real.log x) ^ 3 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
  have hp2 : 0 ≤ (Real.log x) ^ 3 * (x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by positivity
  have hp3 : 0 ≤ (Real.log x) ^ 3 * x ^ (4 / 5 : ℝ) := by positivity
  linarith

/-- **Uniform Balog--Perelli Estimate (Quadratic Denominator)**: for $x \ge 2$, $d \ge 1$ with
$\gcd(c, d) = 1$, and a reduced rational approximation $|\theta - a / q| \le q^{-2}$ with
$q \ge 1$,
$\bigl|S(x; d, c, \theta)\bigr| \le
65000\,(\log x)^3\,(x q^{-1/2} + x^{1/2} q^{1/2} + x^{4/5})$. -/
theorem norm_primeAPExpSum_le_of_rat_approx_sq {x θ : ℝ} {d q : ℕ} {c a : ℤ}
    (hx : 2 ≤ x) (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hq : 1 ≤ q) (haq : IsCoprime a (q : ℤ))
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeAPExpSum x d c θ‖ ≤
      65000 * (Real.log x) ^ 3 *
        (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) +
          x ^ (4 / 5 : ℝ)) := by
  rcases lt_or_ge x (q : ℝ) with hxq | hqx
  · exact norm_primeAPExpSum_triv_of_lt_q hx hxq
  set W : ℝ := x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) +
    x ^ (4 / 5 : ℝ)
  set U : ℝ := x ^ (2 / 5 : ℝ)
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by positivity
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUU : U * U = x ^ (4 / 5 : ℝ) := by dsimp [U]; rw [← Real.rpow_add hx_pos]; norm_num
  have hU_le_45 : U ≤ x ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (2 / 5 : ℝ) ≤ 4 / 5)
  have h45_le_x : x ^ (4 / 5 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hUx : U ≤ x := hU_le_45.trans h45_le_x
  have hL1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
  have hq_le_sqrt : (q : ℝ) ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
    (rpow_half_mul_self_bp (Nat.cast_nonneg q)).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg q) hqx (by norm_num))
        (by positivity))
  have hxq_le : x / (q : ℝ) ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_le_rpow_neg_half_bp hq) hx_pos.le
  set f : ℕ → ℂ := fun n ↦ if (n : ℤ) ≡ c [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0
  have htri := norm_primeAPExpSum_vaughan_tri_le (d := d) (c := c) (θ := θ) hU1 hx1 hUx
  have h0 : U * Real.log x ≤ (1 + Real.log x) ^ 3 * W := by
    have hlog_le : Real.log x ≤ (1 + Real.log x) ^ 3 := by
      linarith [le_self_pow₀ hL1 (by norm_num : 3 ≠ 0)]
    have hp1 : 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hp2 : 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hU_W : U ≤ W := by dsimp [W]; linarith
    exact (mul_le_mul hU_W hlog_le (Real.log_nonneg hx1) (by positivity)).trans_eq (mul_comm _ _)
  obtain ⟨b₁, r₁, hr₁, hbr₁, hr₁_lo, hr₁_hi, hθ₁⟩ :=
    exists_coprime_rat_approx_mul_of_sq hq hd haq hθ
  have hlogr₁ : 1 + Real.log r₁ ≤ 2 * (1 + Real.log x) :=
    one_add_log_le_two_mul_bp (Nat.one_le_cast.mpr hr₁) hx (by linarith)
  have hmain₁ : x / ((d : ℝ) * (r₁ : ℝ)) + U * U + (r₁ : ℝ) ≤ 2 * W := by
    have hdr₁ : (q : ℝ) / 2 ≤ (d : ℝ) * (r₁ : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hr₁_lo]
    have hxdr₁ : x / ((d : ℝ) * (r₁ : ℝ)) ≤ 2 * (x / (q : ℝ)) :=
      (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdr₁).trans_eq (by ring)
    dsimp [W]; linarith [show 0 ≤ x ^ (4 / 5 : ℝ) by positivity]
  have hI1 : ‖ArithmeticFunction.vaughanSumTypeIOne U U x f‖ ≤ 100 * (1 + Real.log x) ^ 3 * W := by
    have hb := norm_vaughanSumTypeIOne_ap_le hU1 hU1 hx (hUU.symm ▸ h45_le_x) hd hcd hr₁ hbr₁ hθ₁
    calc _ ≤ 25 * (1 + Real.log x) ^ 2 * (2 * (1 + Real.log x)) * (2 * W) := hb.trans (by gcongr)
      _ = 100 * (1 + Real.log x) ^ 3 * W := by ring
  have hI2 : ‖ArithmeticFunction.vaughanSumTypeITwo U x f‖ ≤ 200 * (1 + Real.log x) ^ 3 * W := by
    have hb := norm_vaughanSumTypeITwo_ap_le hU1 hx hUx hd hcd hr₁ hbr₁ hθ₁
    have hmain₁' : x / ((d : ℝ) * (r₁ : ℝ)) + U + (r₁ : ℝ) ≤ 2 * W := by linarith
    calc _ ≤ 50 * (1 + Real.log x) ^ 2 * (2 * (1 + Real.log x)) * (2 * W) := hb.trans (by gcongr)
      _ = 200 * (1 + Real.log x) ^ 3 * W := by ring
  obtain ⟨b₂, r₂, hr₂, hbr₂, hr₂_lo, hr₂_hi, hθ₂⟩ :=
    exists_coprime_rat_approx_mul_of_sq hq (D := d ^ 2) (one_le_pow₀ hd) haq hθ
  have hT2 : typeIIMainTerm U U x d r₂ ≤ 2 * W := by
    have hUd : x / (U * (d : ℝ)) ^ (1 / 2 : ℝ) ≤ x ^ (4 / 5 : ℝ) := by
      have h1 : U ^ (1 / 2 : ℝ) ≤ (U * (d : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hd)) (by norm_num)
      exact (div_le_div_of_nonneg_left hx_pos.le (by positivity) h1).trans_eq (by
        dsimp [U]; rw [← Real.rpow_mul hx_pos.le, div_eq_iff (by positivity),
          ← Real.rpow_add hx_pos]; norm_num)
    have hdr₂ : x / ((d : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ)) ≤ 2 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hsq : ((q : ℝ) / (2 * (d : ℝ) ^ 2)) ^ (1 / 2 : ℝ) ≤ (r₂ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Nat.cast_pow] using hr₂_lo) (by norm_num)
      have hden : (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) ≤
          (d : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ) := by
        have hrew : (d : ℝ) * ((q : ℝ) / (2 * (d : ℝ) ^ 2)) ^ (1 / 2 : ℝ) =
            (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.div_rpow (Nat.cast_nonneg q) (by positivity),
            Real.mul_rpow zero_le_two (sq_nonneg (d : ℝ)),
            ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg d)]
          norm_num
          have : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
          have : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
          field_simp
        rw [← hrew]; exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg d)
      exact ((div_le_div_of_nonneg_left hx_pos.le (by positivity) hden).trans_eq (by
        rw [Real.rpow_neg (Nat.cast_nonneg q)]; field_simp)).trans
          (mul_le_mul_of_nonneg_right two_rpow_half_le_two (by positivity))
    have hxr₂ : x ^ (1 / 2 : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * (x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
      have hr2_sq : (r₂ : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg r₂) hr₂_hi (by norm_num)).trans
          (by rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg q)]
              exact mul_le_mul_of_nonneg_right two_rpow_half_le_two (by positivity))
      linarith [mul_le_mul_of_nonneg_left hr2_sq (by positivity : 0 ≤ x ^ (1 / 2 : ℝ))]
    dsimp only [typeIIMainTerm, W]; linarith
  have hII : ‖ArithmeticFunction.vaughanSumTypeII U U x f‖ ≤ 2000 * (1 + Real.log x) ^ 3 * W := by
    have hb := norm_vaughanSumTypeII_ap_le hx hU1 hU1 (hUU.symm ▸ h45_le_x) hd hcd hr₂
      (by linarith) hbr₂ (by simpa [Nat.cast_pow] using hθ₂)
    change ‖ArithmeticFunction.vaughanSumTypeII U U x f‖ ≤
      1000 * (1 + Real.log x) ^ 3 * typeIIMainTerm U U x d r₂ at hb
    calc _ ≤ 1000 * (1 + Real.log x) ^ 3 * (2 * W) := hb.trans (by gcongr)
      _ = 2000 * (1 + Real.log x) ^ 3 * W := by ring
  have hlog_conv : (1 + Real.log x) ^ 3 ≤ 27 * (Real.log x) ^ 3 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log x :=
      half_lt_log_two_and_lt_one_bp.1.trans_le (Real.log_le_log two_pos hx)
    calc (1 + Real.log x) ^ 3 ≤ (3 * Real.log x) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 27 * (Real.log x) ^ 3 := by ring
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have htot : ‖primeAPExpSum x d c θ‖ ≤ 2301 * (1 + Real.log x) ^ 3 * W := by linarith
  calc ‖primeAPExpSum x d c θ‖
      ≤ 2301 * (27 * (Real.log x) ^ 3) * W := htot.trans (by gcongr)
    _ ≤ 65000 * (Real.log x) ^ 3 * W := by
        nlinarith [show 0 ≤ (Real.log x) ^ 3 * W by positivity]

/-- **Uniform Balog--Perelli Estimate (Hyperbolic Denominator)**: for all $x > 1$, $d \ge 1$
with $\gcd(c, d) = 1$, and a reduced rational approximation $|\theta - a / q| \le (q x)^{-1}$
with $q \ge 1$,
$\bigl|S(x; d, c, \theta)\bigr| \le
65000\,(\log x)^3\,(x q^{-1/2} + x^{1/2} q^{1/2} + x^{4/5})$. -/
theorem norm_primeAPExpSum_le_of_rat_approx {x θ : ℝ} {d q : ℕ} {c a : ℤ}
    (hx : 1 < x) (hd : 1 ≤ d) (hcd : IsCoprime c (d : ℤ))
    (hq : 1 ≤ q) (haq : IsCoprime a (q : ℤ))
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * x)) :
    ‖primeAPExpSum x d c θ‖ ≤
      65000 * (Real.log x) ^ 3 *
        (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) +
          x ^ (4 / 5 : ℝ)) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hfl : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using hx.le, by norm_num; linarith⟩
    have hzero : primeAPExpSum x d c θ = 0 := by
      rw [primeAPExpSum_def, hfl]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : n = 1 := by omega
      simp [hn1, ArithmeticFunction.vonMangoldt_apply_one]
    rw [hzero, norm_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    positivity
  · rcases lt_or_ge x (q : ℝ) with hxq | hqx
    · exact norm_primeAPExpSum_triv_of_lt_q hx2 hxq
    · exact norm_primeAPExpSum_le_of_rat_approx_sq hx2 hd hcd hq haq
        (hθ.trans (one_div_le_one_div_of_le (by positivity)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hqx (Nat.cast_nonneg q))))

/-- **Shifted-Progression $d\theta$-Approximation Bound**: for $M \ge 2$, $d \ge 1$, $0 \le c < d$
with $\gcd(c, d) = 1$, and a reduced rational approximation $|d\theta - a / q| \le q^{-2}$ with
$q \ge 1$,
$\bigl|S(d M + c; d, c, \theta)\bigr| \le
4200\,(1 + \log(d M + c))^3\bigl(M^{4/5} d^{2/5} + M d^{1/2} q^{-1/2} + (d M q)^{1/2} + q\bigr)$.
-/
theorem norm_primeAPExpSum_le_of_mul_rat_approx_sq {M d c q : ℕ} {a : ℤ} {θ : ℝ}
    (hM : 2 ≤ M) (hd : 1 ≤ d) (hcd : c < d) (hcop_cd : Nat.Coprime c d)
    (hq : 1 ≤ q) (haq : IsCoprime a (q : ℤ))
    (hθ : |(d : ℝ) * θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeAPExpSum ((d * M + c : ℕ) : ℝ) d (c : ℤ) θ‖ ≤
      4200 * (1 + Real.log ((d * M + c : ℕ) : ℝ)) ^ 3 *
        ((M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) +
          (M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) + (q : ℝ)) := by
  set x : ℝ := ((d * M + c : ℕ) : ℝ)
  set W₂ : ℝ := (M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) +
    (M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
    ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) + (q : ℝ)
  have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast (show 2 ≤ d * M + c by nlinarith)
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM_pos : (0 : ℝ) < M := by positivity
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hx_le_2dM : x ≤ 2 * (d : ℝ) * (M : ℝ) := by
    dsimp only [x]; exact_mod_cast (show d * M + c ≤ 2 * d * M by nlinarith)
  have hL1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
  have hW₂_nn : 0 ≤ W₂ := by dsimp [W₂]; positivity
  rcases lt_or_ge M q with hMq | hqM
  · have htriv := norm_primeAPExpSum_triv_div hx1 hd (c : ℤ) θ
    have hxdiv : x / (d : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have hxd : x + (d : ℝ) ≤ 2 * (d : ℝ) * (M : ℝ) := by
        dsimp only [x]; exact_mod_cast (show d * M + c + d ≤ 2 * d * M by nlinarith)
      rw [show x / (d : ℝ) + 1 = (x + (d : ℝ)) / (d : ℝ) by field_simp, div_le_iff₀ hd_pos]
      linarith
    have hM_le_sqrt : (M : ℝ) ≤ ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) := by
      have hsq : (M : ℝ) ^ 2 ≤ (d : ℝ) * (M : ℝ) * (q : ℝ) := by
        have hnat : M * M ≤ d * M * q :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_left M hd) hMq.le
        have hcast : (M : ℝ) * (M : ℝ) ≤ (d : ℝ) * (M : ℝ) * (q : ℝ) := by exact_mod_cast hnat
        linarith [sq (M : ℝ)]
      calc (M : ℝ) = ((M : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
        _ ≤ ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
    have hlog_cube : Real.log x ≤ (1 + Real.log x) ^ 3 := by
      linarith [le_self_pow₀ hL1 (by norm_num : 3 ≠ 0)]
    have hp1 : 0 ≤ (M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) := by positivity
    have hp2 : 0 ≤ (M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have h2M_le : x / (d : ℝ) + 1 ≤ 2 * W₂ := by dsimp [W₂]; linarith
    calc ‖primeAPExpSum x d (c : ℤ) θ‖
        ≤ (2 * W₂) * (1 + Real.log x) ^ 3 :=
          htriv.trans (mul_le_mul h2M_le hlog_cube (Real.log_nonneg hx1) (by positivity))
      _ ≤ 4200 * (1 + Real.log x) ^ 3 * W₂ := by
          nlinarith [show 0 ≤ (1 + Real.log x) ^ 3 * W₂ by positivity]
  · have hcdZ : IsCoprime (c : ℤ) (d : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_cd)
    set U : ℝ := (M : ℝ) ^ (2 / 5 : ℝ) * (d : ℝ) ^ (1 / 5 : ℝ)
    have hU1 : 1 ≤ U := (mul_le_mul (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M))
      (by norm_num)) (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by norm_num)) zero_le_one
      (by positivity)).trans_eq' (one_mul 1)
    have hUU : U * U = (M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) := by
      dsimp [U]
      rw [show (M : ℝ) ^ (2 / 5 : ℝ) * (d : ℝ) ^ (1 / 5 : ℝ) *
          ((M : ℝ) ^ (2 / 5 : ℝ) * (d : ℝ) ^ (1 / 5 : ℝ)) =
        ((M : ℝ) ^ (2 / 5 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) *
          ((d : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (1 / 5 : ℝ)) by ring,
        ← Real.rpow_add hM_pos, ← Real.rpow_add hd_pos]; norm_num
    have hUU_x : U * U ≤ x := by
      have hM45 : (M : ℝ) ^ (4 / 5 : ℝ) ≤ M := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num : (4 / 5 : ℝ) ≤ 1)
      have hd25 : (d : ℝ) ^ (2 / 5 : ℝ) ≤ d := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (Nat.one_le_cast.mpr hd) (by norm_num : (2 / 5 : ℝ) ≤ 1)
      have hMd_x : (M : ℝ) * (d : ℝ) ≤ x := by
        dsimp only [x]; exact_mod_cast (show M * d ≤ d * M + c by nlinarith)
      rw [hUU]; exact (mul_le_mul hM45 hd25 (by positivity) (by positivity)).trans hMd_x
    have hU_UU : U ≤ U * U := le_mul_of_one_le_right (by positivity) hU1
    have hUx : U ≤ x := hU_UU.trans hUU_x
    set f : ℕ → ℂ := fun n ↦ if (n : ℤ) ≡ (c : ℤ) [ZMOD (d : ℤ)] then stdExp ((n : ℝ) * θ) else 0
    have htri := norm_primeAPExpSum_vaughan_tri_le (d := d) (c := (c : ℤ)) (θ := θ) hU1 hx1 hUx
    have h0 : U * Real.log x ≤ (1 + Real.log x) ^ 3 * W₂ := by
      have hp1 : 0 ≤ (M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hp2 : 0 ≤ ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) + (q : ℝ) := by positivity
      have hU_W₂ : U ≤ W₂ := hU_UU.trans (by dsimp [W₂]; rw [hUU]; linarith)
      have hlog_le : Real.log x ≤ (1 + Real.log x) ^ 3 := by
        linarith [le_self_pow₀ hL1 (by norm_num : 3 ≠ 0)]
      exact (mul_le_mul hU_W₂ hlog_le (Real.log_nonneg hx1) (by positivity)).trans_eq (mul_comm _ _)
    have hq_le_x : (q : ℝ) ≤ x := by
      dsimp only [x]; exact_mod_cast (show q ≤ d * M + c by nlinarith)
    have hlogq : 1 + Real.log q ≤ 1 + Real.log x :=
      add_le_add_right (Real.log_le_log hq_pos hq_le_x) 1
    have hmain₁ : x / ((d : ℝ) * (q : ℝ)) + U * U + (q : ℝ) ≤ 2 * W₂ := by
      have hxdq : x / ((d : ℝ) * (q : ℝ)) ≤
          2 * ((M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have h1 : x / ((d : ℝ) * (q : ℝ)) ≤ 2 * (M : ℝ) * (q : ℝ)⁻¹ := by
          rw [show 2 * (M : ℝ) * (q : ℝ)⁻¹ = (2 * (d : ℝ) * (M : ℝ)) / ((d : ℝ) * (q : ℝ)) by
            field_simp [hd_pos.ne', hq_pos.ne']]
          exact div_le_div_of_nonneg_right hx_le_2dM (by positivity)
        have h2 : (q : ℝ)⁻¹ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
          (inv_le_rpow_neg_half_bp hq).trans (le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by norm_num)))
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
      have hp1 : 0 ≤ (M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) := by positivity
      have hp2 : 0 ≤ ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) := by positivity
      dsimp [W₂]; rw [hUU] at *; linarith
    have hI1 : ‖ArithmeticFunction.vaughanSumTypeIOne U U x f‖ ≤
        50 * (1 + Real.log x) ^ 3 * W₂ := by
      have hb := norm_vaughanSumTypeIOne_ap_le hU1 hU1 hx2 hUU_x hd hcdZ hq haq hθ
      calc _ ≤ 25 * (1 + Real.log x) ^ 2 * (1 + Real.log x) * (2 * W₂) := hb.trans (by gcongr)
        _ = 50 * (1 + Real.log x) ^ 3 * W₂ := by ring
    have hI2 : ‖ArithmeticFunction.vaughanSumTypeITwo U x f‖ ≤
        100 * (1 + Real.log x) ^ 3 * W₂ := by
      have hb := norm_vaughanSumTypeITwo_ap_le hU1 hx2 hUx hd hcdZ hq haq hθ
      have hmain₁' : x / ((d : ℝ) * (q : ℝ)) + U + (q : ℝ) ≤ 2 * W₂ := by linarith
      calc _ ≤ 50 * (1 + Real.log x) ^ 2 * (1 + Real.log x) * (2 * W₂) := hb.trans (by gcongr)
        _ = 100 * (1 + Real.log x) ^ 3 * W₂ := by ring
    obtain ⟨b₂, r₂, hr₂, hbr₂, hr₂_lo, hr₂_hi, hθ₂⟩ :=
      exists_coprime_rat_approx_mul_of_sq hq hd haq hθ
    have hT2 : typeIIMainTerm U U x d r₂ ≤ 4 * W₂ := by
      have hUd : x / (U * (d : ℝ)) ^ (1 / 2 : ℝ) ≤
          2 * ((M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ)) := by
        have hden : (U * (d : ℝ)) ^ (1 / 2 : ℝ) =
            (M : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (3 / 5 : ℝ) := by
          dsimp [U]
          rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hM_pos.le,
            show (d : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) = (d : ℝ) ^ (6 / 5 : ℝ) by
              nth_rw 2 [← Real.rpow_one (d : ℝ)]; rw [← Real.rpow_add hd_pos]; norm_num,
            ← Real.rpow_mul hd_pos.le]; norm_num
        have hquot : (2 * (d : ℝ) * (M : ℝ)) / ((M : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (3 / 5 : ℝ)) =
            2 * ((M : ℝ) ^ (4 / 5 : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ)) := by
          rw [div_eq_iff (by positivity)]
          calc 2 * (d : ℝ) * (M : ℝ)
              = 2 * ((M : ℝ) ^ (4 / 5 : ℝ) * (M : ℝ) ^ (1 / 5 : ℝ)) *
                  ((d : ℝ) ^ (2 / 5 : ℝ) * (d : ℝ) ^ (3 / 5 : ℝ)) := by
                rw [← Real.rpow_add hM_pos, ← Real.rpow_add hd_pos]; norm_num; ring
            _ = _ := by ring
        rw [hden, ← hquot]; exact div_le_div_of_nonneg_right hx_le_2dM (by positivity)
      have hdr₂ : x / ((d : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ)) ≤
          4 * ((M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have hsq : ((q : ℝ) / (2 * (d : ℝ))) ^ (1 / 2 : ℝ) ≤ (r₂ : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hr₂_lo (by norm_num)
        have hhd : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) :=
          (rpow_half_mul_self_bp hd_pos.le).symm
        have h2_ne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hd2_ne : (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hq2_ne : (q : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hden : (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) ≤
            (d : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ) := by
          have hrew : (d : ℝ) * ((q : ℝ) / (2 * (d : ℝ))) ^ (1 / 2 : ℝ) =
              (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow hq_pos.le (by positivity), Real.mul_rpow zero_le_two hd_pos.le]
            nth_rw 1 [hhd]; field_simp
          rw [← hrew]; exact mul_le_mul_of_nonneg_left hsq hd_pos.le
        have hstep : x / ((d : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ)) ≤
            (2 * (d : ℝ) * (M : ℝ)) /
              ((d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) :=
          (div_le_div_of_nonneg_right hx_le_2dM (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have heq : (2 * (d : ℝ) * (M : ℝ)) /
              ((d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) =
            2 * (2 : ℝ) ^ (1 / 2 : ℝ) *
              ((M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_neg hq_pos.le]; nth_rw 1 [hhd]; field_simp
        exact (hstep.trans_eq heq).trans (by
          have := mul_le_mul_of_nonneg_right two_rpow_half_le_two
            (show 0 ≤ (M : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) by positivity)
          linarith)
      have hxr₂ : x ^ (1 / 2 : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ) ≤
          2 * ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) := by
        calc x ^ (1 / 2 : ℝ) * (r₂ : ℝ) ^ (1 / 2 : ℝ)
            = (x * (r₂ : ℝ)) ^ (1 / 2 : ℝ) :=
              (Real.mul_rpow hx_pos.le (Nat.cast_nonneg r₂)).symm
          _ ≤ (4 * ((d : ℝ) * (M : ℝ) * (q : ℝ))) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity)
                ((mul_le_mul hx_le_2dM hr₂_hi (Nat.cast_nonneg r₂) (by positivity)).trans_eq
                  (by ring))
                (by norm_num)
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 * ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul zero_le_two]; norm_num
      dsimp only [typeIIMainTerm, W₂]
      linarith [show 0 ≤ ((d : ℝ) * (M : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) by positivity]
    have hII : ‖ArithmeticFunction.vaughanSumTypeII U U x f‖ ≤
        4000 * (1 + Real.log x) ^ 3 * W₂ := by
      have hb := norm_vaughanSumTypeII_ap_le hx2 hU1 hU1 hUU_x hd hcdZ hr₂ (by linarith) hbr₂
        (by simpa [sq, mul_assoc] using hθ₂)
      change ‖ArithmeticFunction.vaughanSumTypeII U U x f‖ ≤
        1000 * (1 + Real.log x) ^ 3 * typeIIMainTerm U U x d r₂ at hb
      calc _ ≤ 1000 * (1 + Real.log x) ^ 3 * (4 * W₂) := hb.trans (by gcongr)
        _ = 4000 * (1 + Real.log x) ^ 3 * W₂ := by ring
    have : 0 ≤ (1 + Real.log x) ^ 3 * W₂ := by positivity
    linarith

/-- Non-vacuity witness for the Balog--Perelli estimate: at $(x, d, c, \theta, a, q) =
(5, 3, 2, 0, 0, 1)$, all hypotheses of `CircleMethod.norm_primeAPExpSum_le_of_rat_approx_sq` hold
with strictly positive sum modulus `0 < ‖primeAPExpSum 5 3 2 0‖`. -/
theorem exists_norm_primeAPExpSum_witness :
    ∃ (x θ : ℝ) (d q : ℕ) (c a : ℤ),
      2 ≤ x ∧ 1 ≤ d ∧ IsCoprime c (d : ℤ) ∧ 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 ∧
        0 < ‖primeAPExpSum x d c θ‖ ∧
        ‖primeAPExpSum x d c θ‖ ≤
          65000 * (Real.log x) ^ 3 *
            (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) +
              x ^ (4 / 5 : ℝ)) := by
  have hcd : IsCoprime (2 : ℤ) ((3 : ℕ) : ℤ) := ⟨-1, 1, by norm_num⟩
  have haq : IsCoprime (0 : ℤ) ((1 : ℕ) : ℤ) := isCoprime_one_right
  have hθ : |(0 : ℝ) - ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)| ≤ 1 / ((1 : ℕ) : ℝ) ^ 2 := by norm_num
  have hval : primeAPExpSum 5 3 2 0 = ((Real.log 2 + Real.log 5 : ℝ) : ℂ) := by
    rw [primeAPExpSum_zero_freq, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
    have hfilt : (Finset.Icc 1 5).filter (fun n : ℕ ↦ (n : ℤ) ≡ (2 : ℤ) [ZMOD ((3 : ℕ) : ℤ)]) =
        {2, 5} := by decide
    rw [hfilt, Finset.sum_pair (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
    push_cast; rfl
  have hpos : 0 < ‖primeAPExpSum 5 3 2 0‖ := by
    have hsum_pos : 0 < Real.log 2 + Real.log 5 :=
      add_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsum_pos]; exact hsum_pos
  exact ⟨5, 0, 3, 1, 2, 0, by norm_num, by norm_num, hcd, le_rfl, haq, hθ, hpos,
    norm_primeAPExpSum_le_of_rat_approx_sq (by norm_num) (by norm_num) hcd le_rfl haq hθ⟩

end CircleMethod
