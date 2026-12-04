module

public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import PaperLib.Analysis.BanachLocalTheory.GaussianCotype
import Mathlib.Probability.Moments.Basic

/-!
# Talagrand's `(r, 1)`-Summing Cotype Theorem via Gaussian-to-Rademacher Comparison
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open PaperLib.BanachLocalTheory

namespace TauCeti

private abbrev pG (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

private abbrev lW (q : ℝ) (m : ℕ) : ℝ :=
  √(Real.log (2 * ((2 ^ (m - 2) : ℕ) : ℝ) + 1)) / ((2 ^ (m - 2) : ℕ) : ℝ) ^ (1 / q)

private lemma rpow_inv_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a ^ (1 / q) ≤ b ↔ a ≤ b ^ q := by
  rw [one_div, rpow_inv_le_iff_of_pos ha hb hq]

private lemma expect_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    (𝔼 a : α, f (e a)) = 𝔼 b : β, f b := by
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_congr e, Equiv.sum_comp e f]

private def bernRad {n : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    (u : X) (x : Fin n → X) (q p : ℝ) : ℝ :=
  ∑ b : Fin n → Bool, (∏ i, if b i then p else 1 - p) *
    𝔼 ε : Fin n → ℤˣ, ‖u + ∑ i, if b i then ε i • x i else 0‖ ^ q

private lemma expect_dec {n M : ℕ} (hM : 0 < M) (r : Fin M) (f : (Fin n → Bool) → ℝ) :
    𝔼 ξ : Fin n → Fin M, f (fun i ↦ decide (ξ i = r)) =
      ∑ b : Fin n → Bool, (∏ i, if b i then (M : ℝ)⁻¹ else 1 - (M : ℝ)⁻¹) * f b := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, ← sum_fiberwise univ (fun ξ i ↦ decide (ξ i = r)), sum_div]
  refine sum_congr rfl fun b _ ↦ ?_
  have hfib : univ.filter (fun ξ : Fin n → Fin M ↦ (fun i ↦ decide (ξ i = r)) = b) =
      Fintype.piFinset fun i ↦ if b i then {r} else univ.erase r := by
    ext ξ; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact forall_congr' fun i ↦ by cases b i <;> simp
  rw [sum_congr rfl fun ξ hξ ↦ congrArg f (mem_filter.1 hξ).2, sum_const, hfib,
    Fintype.card_piFinset, nsmul_eq_mul, mul_div_right_comm]
  congr 1
  rw [Nat.cast_prod, show (M : ℝ) ^ n = ∏ _ : Fin n, (M : ℝ) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  cases b i
  · simp only [Bool.false_eq_true, ↓reduceIte, card_erase_of_mem (mem_univ r), card_univ,
      Fintype.card_fin, Nat.cast_sub hM, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.2 hM.ne']
  · simp

private lemma int_dec {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A) [DecidablePred (· ∈ A)]
    (f : (Fin n → Bool) → ℝ) :
    Integrable (fun g : Fin n → ℝ ↦ f (fun i ↦ decide (g i ∈ A))) (pG n) ∧
      ∫ g : Fin n → ℝ, f (fun i ↦ decide (g i ∈ A)) ∂pG n =
        ∑ b : Fin n → Bool,
          (∏ i, if b i then (gaussianReal 0 1).real A
            else 1 - (gaussianReal 0 1).real A) * f b := by
  let C : (Fin n → Bool) → Set (Fin n → ℝ) := fun b ↦ Set.univ.pi fun i ↦ if b i then A else Aᶜ
  have hCm (b : Fin n → Bool) : MeasurableSet (C b) :=
    MeasurableSet.univ_pi fun i ↦ by cases b i <;> [exact hA.compl; exact hA]
  have hpt (g : Fin n → ℝ) :
      f (fun i ↦ decide (g i ∈ A)) = ∑ b, (C b).indicator (fun _ ↦ f b) g := by
    rw [sum_eq_single (fun i ↦ decide (g i ∈ A))]
    · rw [Set.indicator_of_mem fun i _ ↦ by by_cases h : g i ∈ A <;> simp [h]]
    · exact fun b _ hb ↦ Set.indicator_of_notMem (fun hg ↦ hb (funext fun i ↦ by
        have := hg i trivial; cases h : b i <;> simp_all)) _
    · exact fun h ↦ (h (mem_univ _)).elim
  have hi (b : Fin n → Bool) := (integrable_const (μ := pG n) (f b)).indicator (hCm b)
  simp_rw [hpt]
  refine ⟨integrable_finsetSum univ fun b _ ↦ hi b, ?_⟩
  rw [integral_finsetSum univ fun b _ ↦ hi b]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator_const _ (hCm b), smul_eq_mul, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  congr 1
  exact prod_congr rfl fun i _ ↦ by
    cases b i <;> simp [← measureReal_def, probReal_compl_eq_one_sub hA]

private lemma bernRad_mono {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℝ} (hq : 1 ≤ q) :
    ∀ (n : ℕ) (u : X) (x : Fin n → X) {p₁ p₂ : ℝ}, 0 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ 1 →
      bernRad u x q p₁ ≤ bernRad u x q p₂ := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _; simp [bernRad]
  | succ m ih =>
    intro u x p₁ p₂ hp₁ hp₁₂ hp₂
    let x' : Fin m → X := fun j ↦ x j.succ
    have hcons (f : (Fin (m + 1) → ℤˣ) → ℝ) :
        𝔼 ε, f ε = (𝔼 ε', f (Fin.cons 1 ε') + 𝔼 ε', f (Fin.cons (-1) ε')) / 2 := by
      rw [← expect_equiv (Fin.consEquiv _), Fintype.expect_eq_sum_div_card,
        Fintype.sum_prod_type, show (univ : Finset ℤˣ) = {1, -1} by decide,
        sum_pair (by decide : (1 : ℤˣ) ≠ -1), Fintype.card_prod, Nat.cast_mul,
        show (Fintype.card ℤˣ : ℝ) = 2 by norm_num]
      simp only [Fin.consEquiv_apply, Fintype.expect_eq_sum_div_card]; ring
    have hsplit (p : ℝ) : bernRad u x q p =
        (1 - p) * bernRad u x' q p +
          p * ((bernRad (u + x 0) x' q p + bernRad (u - x 0) x' q p) / 2) := by
      unfold bernRad
      rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [hcons]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.sum_univ_succ, ↓reduceIte, Bool.false_eq_true, zero_add, one_smul, Units.neg_smul,
        sub_eq_add_neg, add_assoc]
      simp_rw [mul_assoc, ← mul_sum, ← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib]
      dsimp only [x']; ring
    have hconv :
        bernRad u x' q p₁ ≤ (bernRad (u + x 0) x' q p₁ + bernRad (u - x 0) x' q p₁) / 2 := by
      unfold bernRad
      rw [← sum_add_distrib, sum_div]
      refine sum_le_sum fun b _ ↦ ?_
      rw [← mul_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ ↦ by cases b i <;> simp <;> linarith)
      rw [← expect_add_distrib, expect_div]
      refine expect_le_expect fun ε' _ ↦ ?_
      set s : X := ∑ j, if b j then ε' j • x' j else 0
      have h := norm_rpow_le_half_add_sub hq (u + s) (x 0)
      rw [show (u + s) + x 0 = (u + x 0) + s by abel,
        show (u + s) - x 0 = (u - x 0) + s by abel] at h
      linarith
    rw [hsplit p₁, hsplit p₂]
    nlinarith [ih u x' hp₁ hp₁₂ hp₂, ih (u + x 0) x' hp₁ hp₁₂ hp₂, ih (u - x 0) x' hp₁ hp₁₂ hp₂]

private lemma int_coord {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : Fin n → X) {q : ℝ} (hq : 0 ≤ q) :
    ∫ g : EuclideanSpace ℝ (Fin n), ‖coordLinOp x g‖ ^ q
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ g : Fin n → ℝ, ‖∑ i, g i • x i‖ ^ q ∂pG n := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp [coordLinOp_apply]

private lemma bern_inv_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q CG : ℝ} (hq : 1 ≤ q) (hCG : 0 ≤ CG)
    (hG : ∀ (m : ℕ) (y : Fin m → X),
      (∑ r : Fin m, ‖y r‖ ^ q) ^ (1 / q) ≤
        CG * (∫ g : EuclideanSpace ℝ (Fin m), ‖coordLinOp y g‖ ^ q
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q))
    {n M : ℕ} (hM : 0 < M) (x : Fin n → X) :
    (bernRad 0 x q ((M : ℝ)⁻¹)) ^ (1 / q) ≤
      CG * (q + 1) * π * rademacherMomentKhintchine q x *
        (√(Real.log (2 * (M : ℝ) + 1)) / (M : ℝ) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  set L : ℝ := CG * (q + 1) * π * √(Real.log (2 * (M : ℝ) + 1))
  let y : (Fin n → Fin M) → (Fin n → ℤˣ) → Fin M → X :=
    fun ξ ε r ↦ ∑ i, if ξ i = r then ε i • x i else 0
  have hpt (ξ : Fin n → Fin M) (ε : Fin n → ℤˣ) :
      ∑ r, ‖y ξ ε r‖ ^ q ≤ L ^ q * 𝔼 δ : Fin M → ℤˣ, ‖∑ i, (δ (ξ i) * ε i) • x i‖ ^ q := by
    have h1 := (rpow_inv_le (sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (by positivity : 0 ≤ L) (rademacherMoment_nonneg_khintchine q (y ξ ε))) hq0).1
      ((hG M (y ξ ε)).trans (by
        rw [int_coord _ hq0.le]
        exact (mul_le_mul_of_nonneg_left
          (gaussianMoment_le_sqrt_log_mul_rademacherMoment (y ξ ε) hq) hCG).trans_eq
          (by dsimp [L]; ring)))
    rw [mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine q _),
      rademacherMoment_rpow_khintchine hq0.ne'] at h1
    refine h1.trans_eq (congrArg (L ^ q * ·) (expect_congr rfl fun δ _ ↦ congrArg (‖·‖ ^ q) ?_))
    simp_rw [y, smul_sum, smul_ite, smul_zero, mul_smul]; rw [sum_comm]; simp
  have hcol (r : Fin M) : bernRad 0 x q ((M : ℝ)⁻¹) = 𝔼 ξ, 𝔼 ε, ‖y ξ ε r‖ ^ q := by
    simpa [bernRad, y] using (expect_dec hM r
      (fun b ↦ 𝔼 ε : Fin n → ℤˣ, ‖(0 : X) + ∑ i, if b i then ε i • x i else 0‖ ^ q)).symm
  have hle : (M : ℝ) * bernRad 0 x q ((M : ℝ)⁻¹) ≤ (L * rademacherMomentKhintchine q x) ^ q := by
    have hmul : (M : ℝ) * bernRad 0 x q ((M : ℝ)⁻¹) = 𝔼 ξ, 𝔼 ε, ∑ r, ‖y ξ ε r‖ ^ q := by
      rw [show (M : ℝ) * bernRad 0 x q ((M : ℝ)⁻¹) = ∑ _ : Fin M, bernRad 0 x q ((M : ℝ)⁻¹) by
          simp, sum_congr rfl fun r _ ↦ hcol r]
      simp_rw [Fintype.expect_eq_sum_div_card, ← sum_div]
      rw [sum_comm]; congr 2; exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [hmul, mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine q x)]
    refine (expect_le_expect fun ξ _ ↦ expect_le_expect fun ε _ ↦ hpt ξ ε).trans_eq ?_
    rw [expect_congr rfl fun ξ _ ↦ ?_, expect_const ⟨fun _ ↦ ⟨0, hM⟩, mem_univ _⟩]
    rw [← mul_expect, expect_comm]
    congr 1
    rw [expect_congr rfl fun δ _ ↦ ?_, expect_const univ_nonempty]
    simpa [rademacherMoment_rpow_khintchine hq0.ne' x] using
      expect_equiv (Equiv.mulLeft fun i ↦ δ (ξ i)) (fun ε ↦ ‖∑ i, ε i • x i‖ ^ q)
  have hnn : 0 ≤ bernRad 0 x q ((M : ℝ)⁻¹) :=
    hcol ⟨0, hM⟩ ▸ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ by positivity
  have hpow := (rpow_inv_le (by positivity)
    (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine q x)) hq0).2 hle
  rw [mul_rpow (Nat.cast_nonneg _) hnn] at hpow
  rw [← mul_div_assoc, le_div_iff₀' (by positivity)]
  exact hpow.trans_eq (by dsimp [L]; ring)

private lemma two_pow_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) k

private lemma gauss_tail (m : ℕ) :
    (gaussianReal 0 1).real {y : ℝ | (m : ℝ) < |y|} ≤ ((2 ^ (m - 2) : ℕ) : ℝ)⁻¹ := by
  by_cases hm : m ≤ 2
  · rw [show m - 2 = 0 by omega, pow_zero, Nat.cast_one, inv_one]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  · have h1 : (gaussianReal 0 1).real {y : ℝ | (m : ℝ) ≤ y} ≤ Real.exp (-((m : ℝ) ^ 2 / 2)) :=
      (measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := m) m m.cast_nonneg
        (integrable_exp_mul_gaussianReal m)).trans_eq
        (by rw [mgf_id_gaussianReal, ← Real.exp_add]; congr 1; simp; ring)
    have h2 : (gaussianReal 0 1).real {y : ℝ | y ≤ -(m : ℝ)} ≤ Real.exp (-((m : ℝ) ^ 2 / 2)) :=
      (measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := -m) (-m)
        (neg_nonpos.2 m.cast_nonneg) (integrable_exp_mul_gaussianReal (-m))).trans_eq
        (by rw [mgf_id_gaussianReal, ← Real.exp_add]; congr 1; simp; ring)
    have hsub : {y : ℝ | (m : ℝ) < |y|} ⊆ {y : ℝ | (m : ℝ) ≤ y} ∪ {y : ℝ | y ≤ -(m : ℝ)} :=
      fun y hy ↦ (lt_abs.1 (show (m : ℝ) < |y| from hy)).imp le_of_lt fun h ↦
        show y ≤ -(m : ℝ) by linarith
    have htail := ((measureReal_mono (μ := gaussianReal 0 1) hsub).trans
      (measureReal_union_le _ _)).trans (add_le_add h1 h2)
    rw [← two_mul] at htail
    refine htail.trans ?_
    rw [← one_div, le_div_iff₀ (by positivity), Real.exp_neg, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm (2 : ℝ), mul_assoc, ← pow_succ', show m - 2 + 1 = m - 1 by omega,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact (two_pow_exp (m - 1)).trans (Real.exp_le_exp.2 (by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; nlinarith))

private lemma summable_lW {q : ℝ} (hq : 1 ≤ q) : Summable (lW q) := by
  have hq0 : 0 < q := by linarith
  set r : ℝ := ((2 : ℝ) ^ (1 / q))⁻¹
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_rpow one_lt_two (by positivity))
  have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((hs1.add ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)).mul_left ((4 : ℝ) ^ (1 / q)))
  have h2m : 2 * ((2 ^ (m - 2) : ℕ) : ℝ) + 1 ≤ Real.exp (((m : ℝ) + 2) ^ 2) :=
    (by exact_mod_cast (show 2 * 2 ^ (m - 2) + 1 ≤ 2 ^ (m + 2) by
      have := Nat.pow_le_pow_right two_pos (Nat.sub_le m 2)
      have := Nat.one_le_two_pow (n := m); rw [pow_add]; omega) : _ ≤ (2 : ℝ) ^ (m + 2)).trans
      ((two_pow_exp (m + 2)).trans (Real.exp_le_exp.2 (by push_cast; nlinarith)))
  have hnum := (sqrt_le_sqrt (log_le_log (by positivity) h2m)).trans_eq
    (by rw [log_exp, sqrt_sq (by positivity)])
  have hden : (r ^ m)⁻¹ ≤ (4 * ((2 ^ (m - 2) : ℕ) : ℝ)) ^ (1 / q) := by
    rw [inv_pow, inv_inv, ← rpow_natCast, ← rpow_mul (by norm_num), mul_comm,
      rpow_mul (by norm_num), rpow_natCast]
    refine rpow_le_rpow (by positivity) (by exact_mod_cast (show 2 ^ m ≤ 4 * 2 ^ (m - 2) by
      have := Nat.pow_le_pow_right two_pos (show m ≤ m - 2 + 2 by omega)
      rw [pow_add] at this; omega)) (by positivity)
  rw [lW, div_le_iff₀ (by positivity)]
  have hrm := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ ((m : ℝ) + 2) * r ^ m)
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hr0.ne'), mul_one,
    mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hrm
  linarith

private def lay (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (t - (m : ℝ))) - max 0 (min 1 (-t - (m : ℝ)))

private lemma abs_lay_le (m : ℕ) (t : ℝ) : |lay m t| ≤ 1 := by
  unfold lay; rw [abs_le]
  constructor <;> linarith [max_le zero_le_one (min_le_left 1 (t - m)),
    max_le zero_le_one (min_le_left 1 (-t - m)),
    le_max_left 0 (min 1 (t - m)), le_max_left 0 (min 1 (-t - m))]

private lemma sum_lay (K : ℕ) (t : ℝ) :
    ∑ m ∈ range K, lay m t = max (-(K : ℝ)) (min (K : ℝ) t) := by
  have hnn : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → ∑ m ∈ range k, lay m s = min (k : ℝ) s := fun k ↦ by
    induction k with
    | zero => intro s hs; simp [min_eq_left hs]
    | succ k ih =>
      intro s hs
      rw [sum_range_succ, ih hs, lay, Nat.cast_succ,
        max_eq_left ((min_le_right _ _).trans (by linarith : -s - k ≤ 0)), sub_zero]
      simp only [max_def, min_def]; split_ifs <;> linarith
  rcases le_total 0 t with h | h
  · rw [hnn K h, max_eq_right (le_min (by linarith) (by linarith))]
  · have hneg : ∑ m ∈ range K, lay m t = -∑ m ∈ range K, lay m (-t) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by simp [lay]
    rw [hneg, hnn K (neg_nonneg.2 h)]
    simp only [max_def, min_def]; split_ifs <;> linarith

private lemma int_layer {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (x : Fin n → X) (m : ℕ) :
    Integrable (fun g : Fin n → ℝ ↦ ‖∑ i, lay m (g i) • x i‖ ^ q) (pG n) ∧
      ∫ g : Fin n → ℝ, ‖∑ i, lay m (g i) • x i‖ ^ q ∂pG n ≤
        bernRad 0 x q (((2 ^ (m - 2) : ℕ) : ℝ)⁻¹) := by
  classical
  have hq0 : 0 < q := by linarith
  let φ : (Fin n → ℝ) → ℝ := fun g ↦ ‖∑ i, lay m (g i) • x i‖ ^ q
  let ψ : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ := fun ε g ↦ ‖∑ i, ε i • (lay m (g i) • x i)‖ ^ q
  have hcont : Continuous φ := by unfold φ lay; fun_prop (disch := positivity)
  have hint_m : Integrable φ (pG n) :=
    (integrable_const ((∑ i, ‖x i‖) ^ q)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        refine rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_))
          hq0.le
        simpa [norm_smul] using mul_le_mul_of_nonneg_right (abs_lay_le m (g i)) (norm_nonneg _))
  refine ⟨hint_m, ?_⟩
  have hsign (ε : Fin n → ℤˣ) :
      Integrable (ψ ε) (pG n) ∧ ∫ g, φ g ∂pG n = ∫ g, ψ ε g ∂pG n := by
    have h1 (i : Fin n) :
        (gaussianReal 0 1).map (fun y : ℝ ↦ (ε i : ℝ) * y) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    have hmap : (pG n).map (fun g i ↦ (ε i : ℝ) * g i) = pG n := by
      simpa [pG, h1] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
        (f := fun i (y : ℝ) ↦ (ε i : ℝ) * y) (fun _ ↦ (measurable_const_mul _).aemeasurable)
    have hT : Measurable fun (g : Fin n → ℝ) i ↦ (ε i : ℝ) * g i := by fun_prop
    have hpt (g : Fin n → ℝ) : ψ ε g = φ (fun i ↦ (ε i : ℝ) * g i) :=
      congrArg (‖·‖ ^ q) (sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, lay, ← neg_smul])
    have hcm : AEStronglyMeasurable φ ((pG n).map fun g i ↦ (ε i : ℝ) * g i) := by
      rw [hmap]; exact hcont.aestronglyMeasurable
    refine ⟨by simpa [Function.comp_def, ← hpt] using
      (integrable_map_measure hcm hT.aemeasurable).1 (by rwa [hmap]), ?_⟩
    simp_rw [hpt]; conv_lhs => rw [← hmap]
    exact integral_map hT.aemeasurable hcm
  have hind := int_dec (n := n)
    (measurableSet_lt measurable_const continuous_abs.measurable :
      MeasurableSet {y : ℝ | (m : ℝ) < |y|})
    fun b ↦ 𝔼 ε : Fin n → ℤˣ, ‖(0 : X) + ∑ i, if b i then ε i • x i else 0‖ ^ q
  have hs1 := integrable_finsetSum univ fun ε _ ↦ (hsign ε).1
  have havg : ∫ g, φ g ∂pG n = ∫ g, 𝔼 ε, ψ ε g ∂pG n := by
    rw [← expect_const (univ_nonempty (α := Fin n → ℤˣ)) (∫ g, φ g ∂pG n),
      expect_congr rfl fun ε _ ↦ (hsign ε).2]
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [← integral_finsetSum univ fun ε _ ↦ (hsign ε).1, ← integral_const_mul]
  refine (havg.trans_le (integral_mono ?_ hind.1 fun g ↦ ?_)).trans (hind.2.trans_le ?_)
  · simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]; exact hs1.const_mul _
  · have hrew (i : Fin n) :
        lay m (g i) • x i = lay m (g i) • (if (m : ℝ) < |g i| then x i else 0) := by
      by_cases hi : (m : ℝ) < |g i|
      · simp [hi]
      · have hle := abs_le.1 (not_lt.1 hi)
        simp [hi, lay, max_eq_left ((min_le_right _ _).trans (by linarith : g i - m ≤ 0)),
          max_eq_left ((min_le_right _ _).trans (by linarith : -g i - m ≤ 0))]
    simp_rw [ψ, hrew]
    exact (rademacher_contraction_rpow_le (fun i ↦ if (m : ℝ) < |g i| then x i else 0)
      (fun i ↦ abs_lay_le m (g i)) hq).trans_eq
      (expect_congr rfl fun ε _ ↦ congrArg (‖·‖ ^ q) (by simp [smul_ite]))
  · exact bernRad_mono hq n 0 x measureReal_nonneg (gauss_tail m)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow))

private theorem cotype_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ≥0∞} (hr₂ : 2 < r) (hr_top : r ≠ ∞) {A : ℝ} (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ r.toReal) ^ (1 / r.toReal) ≤
        A * univ.sup' univ_nonempty (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)) :
    ∃ C : ℝ≥0, HasCotype X r C := by
  set q : ℝ := r.toReal
  have hq : 2 < q := by simpa [q] using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hr_top).2 hr₂
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨CG, hCG, hG⟩ := full_gaussian_cotype_of_sign_sup_summing hq hA hsum
  have hw := summable_lW hq1
  set Sw : ℝ := ∑' m, lW q m
  have : 0 ≤ Sw := tsum_nonneg fun _ ↦ by positivity
  set Cc : ℝ := CG * (q + 1) * π * Sw
  set Cval : ℝ := CG * Cc * √(max 1 (2 * (⌈q / 2⌉₊ : ℝ) - 1))
  refine ⟨Cval.toNNReal, hasCotype_iff.2 fun n x ↦ ?_⟩
  rw [PiLp.norm_eq_sum hq0, Real.coe_toNNReal _ (by positivity)]
  have hcomp : (∫ g : EuclideanSpace ℝ (Fin n), ‖coordLinOp x g‖ ^ q
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / q) ≤ Cc * rademacherMomentKhintchine q x := by
    rw [int_coord x hq0.le]
    let f : ℕ → (Fin n → ℝ) → ℝ := fun m g ↦ ‖∑ i, lay m (g i) • x i‖
    let F : ℕ → (Fin n → ℝ) → ℝ := fun K g ↦ ‖∑ i, (∑ m ∈ range K, lay m (g i)) • x i‖ ^ q
    have hFK_cont (K : ℕ) : Continuous (F K) := by unfold F lay; fun_prop (disch := positivity)
    have hL (m : ℕ) := int_layer hq1 x m
    have hFK_le (K : ℕ) : ∫ g, F K g ∂pG n ≤ (Cc * rademacherMomentKhintchine q x) ^ q := by
      have hmink := lp_integral_finsetSum_le (μ := pG n) (s := range K) (f := f) hq1
        (fun _ _ _ ↦ norm_nonneg _)
        (fun m _ ↦ (by unfold f lay; fun_prop : Continuous (f m)).aestronglyMeasurable)
        (fun m _ ↦ (hL m).1)
      have hF_le (g : Fin n → ℝ) : F K g ≤ (∑ m ∈ range K, f m g) ^ q := by
        refine rpow_le_rpow (norm_nonneg _) ?_ hq0.le
        simp_rw [sum_smul]; rw [sum_comm]; exact norm_sum_le _ _
      refine (rpow_inv_le (integral_nonneg fun _ ↦ by positivity)
        (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine q x)) hq0).1 ?_
      refine ((rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
        (integral_mono (hmink.1.mono' (hFK_cont K).aestronglyMeasurable (Eventually.of_forall
          fun g ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hF_le g)) hmink.1 hF_le)
        (one_div_nonneg.2 hq0.le)).trans hmink.2).trans ?_
      refine (sum_le_sum fun m _ ↦ (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
        (hL m).2 (one_div_nonneg.2 hq0.le)).trans
        (bern_inv_le hq1 hCG.le hG (by positivity) x)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hw.sum_le_tsum (range K) fun _ _ ↦ by positivity)
        (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine q x))).trans_eq
        (by dsimp [Cc]; ring)
    have hB_int := (lp_integral_finsetSum_le (μ := pG n) (s := univ)
      (f := fun i g ↦ |g i| * ‖x i‖) hq1 (fun _ _ _ ↦ by positivity)
      (fun i _ ↦
        (by fun_prop : Continuous fun g : Fin n → ℝ ↦ |g i| * ‖x i‖).aestronglyMeasurable)
      fun i _ ↦ by
        have hP := integrable_norm_comp_rpow_stdGaussian (EuclideanSpace.proj i) hq1
        rw [← map_pi_eq_stdGaussian] at hP
        have hp := (integrable_map_measure hP.aestronglyMeasurable (by fun_prop)).1 hP
        simpa [EuclideanSpace.proj, Function.comp_def, pG,
          mul_rpow (abs_nonneg _) (norm_nonneg _), mul_comm] using hp.const_mul (‖x i‖ ^ q)).1
    have hint_le : ∫ g, ‖∑ i, g i • x i‖ ^ q ∂pG n ≤ (Cc * rademacherMomentKhintchine q x) ^ q :=
      le_of_tendsto (tendsto_integral_of_dominated_convergence _
        (fun K ↦ (hFK_cont K).aestronglyMeasurable) hB_int
        (fun K ↦ Eventually.of_forall fun g ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          refine rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_))
            hq0.le
          rw [norm_smul, Real.norm_eq_abs, sum_lay]
          have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
          refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
          · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g i)]) (neg_abs_le _))
          · exact max_le (by linarith [abs_nonneg (g i)])
              ((min_le_right _ _).trans (le_abs_self _)))
        (Eventually.of_forall fun g ↦ by
          refine tendsto_const_nhds.congr'
            (eventually_atTop.2 ⟨univ.sup fun i ↦ ⌈|g i|⌉₊, fun K hK ↦ ?_⟩)
          refine congrArg (‖·‖ ^ q) (sum_congr rfl fun i _ ↦ congrArg (· • x i) ?_)
          have hle : |g i| ≤ (K : ℝ) := (Nat.le_ceil _).trans
            (by exact_mod_cast (le_sup (f := fun j ↦ ⌈|g j|⌉₊) (mem_univ i)).trans hK)
          rw [sum_lay, min_eq_right ((le_abs_self _).trans hle),
            max_eq_right (by linarith [(abs_le.1 hle).1])]))
        (Eventually.of_forall hFK_le)
    exact (rpow_inv_le (integral_nonneg fun _ ↦ by positivity)
      (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine q x)) hq0).2 hint_le
  have h1 := (hG n x).trans (mul_le_mul_of_nonneg_left hcomp hCG.le)
  have h2 := mul_le_mul_of_nonneg_left (kahane_rademacherMoment_bounds hq1 x).2
    (by positivity : 0 ≤ CG * Cc)
  dsimp [Cval]; linarith

/-- Talagrand's `(r, 1)`-summing cotype theorem: a normed space with `(r, 1)`-summing identity
(`2 < r < ∞`) has Rademacher cotype `r`. -/
theorem exists_hasCotype_of_isQPSumming_id {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℝ≥0∞} (hr₂ : 2 < r) (hr_top : r ≠ ∞)
    (hsum : IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∃ C : ℝ≥0, HasCotype X r C := by
  obtain ⟨A, hA, hA_sum⟩ := sign_sup_summing_of_isQPSumming_id (zero_lt_two.trans hr₂) hr_top hsum
  exact @cotype_real X _ (NormedSpace.restrictScalars ℝ 𝕜 X) r hr₂ hr_top A hA hA_sum

end TauCeti

end
