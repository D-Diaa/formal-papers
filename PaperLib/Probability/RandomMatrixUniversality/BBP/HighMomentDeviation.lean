module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# High-Moment Large Deviation Inequalities and Product-Measure Row Averaging

standard Lean axioms `L^{2q}` moment bounds for linear and quadratic forms in independent
centered complex
random variables with uniform finite moments, together with Markov tail bounds and product-measure
row-conditioning operators (`rowAvg`, `bbpRFlct`) for fluctuation averaging:

* **Linear form bound**: for independent centered complex variables `ξ j` with `r`-th absolute
  moments bounded by `M ≥ 1` (`1 ≤ r ≤ 2q`),
  `∫ ‖∑ j, a j * ξ j ω‖ ^ (2 * q) ∂P ≤ q ^ (2 * q) * M ^ q * (∑ j, ‖a j‖ ^ 2) ^ q`.
* **Diagonal quadratic form bound**:
  `∫ ‖∑ j, b j * (‖ξ j ω‖² - v)‖ ^ (2 * q) ∂P ≤ C * (∑ j, ‖b j‖²) ^ q`.
* **Off-diagonal quadratic form bound**: via exact `Finset.powerset` decoupling and weighted
  convexity (`convexOn_pow q`),
  `∫ ‖∑ i, ∑ j ≠ i, B i j * star (ξ i ω) * ξ j ω‖ ^ (2 * q) ∂P ≤ C * (∑ i, ∑ j ≠ i, ‖B i j‖²) ^ q`.
* **Full centered quadratic form bound**: combines diagonal and off-diagonal bounds into
  `∑ i, ∑ j, B i j * star (ξ i ω) * ξ j ω - v * ∑ i, B i i`.
* **Row-averaging operators on product measures**: `rowAvg`, `bbpRFlct`, orthogonality
  (`rowAvg_rowFluct_eq_zero`), Fubini (`integral_rowAvg_eq`), and `L^m` contractions.

## Main declarations

* `ProbabilityTheory.integral_norm_sum_mul_pow_two_mul_le_pi`,
  `ProbabilityTheory.bbp_int_sumMul_pow2m_le`.
* `ProbabilityTheory.integral_norm_sum_diag_sq_sub_pow_two_mul_le`.
* `ProbabilityTheory.integral_norm_offDiagQuadForm_pow_two_mul_le_pi`,
  `ProbabilityTheory.bbp_int_offDiagQF_pow2m_le`.
* `ProbabilityTheory.integral_norm_centeredQuadForm_pow_two_mul_le`.
* `ProbabilityTheory.measureReal_ge_le_of_integral_norm_pow_le`.
* `ProbabilityTheory.rowAvg`, `ProbabilityTheory.bbpRFlct`,
  `ProbabilityTheory.rowAvg_rowFluct_eq_zero`, `ProbabilityTheory.integral_rowAvg_eq`,
  `ProbabilityTheory.integral_norm_rowAvg_pow_le`,
  `ProbabilityTheory.integral_norm_rowFluct_pow_le`.
-/

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

section ElementaryPow

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have hmx : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ m
      ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) hmx m
    _ = (2 : ℝ) ^ m * max a b ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha m]
        · rw [max_eq_left h]; linarith [pow_nonneg hb m]

private lemma sum_pow_le_card_pow_mul_sum_pow {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (hf : ∀ k ∈ s, 0 ≤ f k) {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ s, f k) ^ m ≤ (s.card : ℝ) ^ m * ∑ k ∈ s, f k ^ m := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs, Finset.sum_empty, zero_pow (by omega), Finset.card_empty,
      Nat.cast_zero, zero_pow (by omega), zero_mul]
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hconv := (convexOn_pow m).map_sum_le (t := s)
      (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := fun k ↦ (s.card : ℝ) * f k)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
      (fun k hk ↦ mul_nonneg hpos.le (hf k hk))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hconv
    have h1 : (s.card : ℝ)⁻¹ * (s.card : ℝ) ^ m ≤ (s.card : ℝ) ^ m := by
      have hge1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
      nlinarith [inv_le_one_of_one_le₀ hge1, pow_nonneg hpos.le m]
    calc (∑ k ∈ s, f k) ^ m
        ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, ((s.card : ℝ) * f k) ^ m := hconv
      _ = (s.card : ℝ)⁻¹ * (s.card : ℝ) ^ m * ∑ k ∈ s, f k ^ m := by
          simp_rw [mul_pow, ← Finset.mul_sum]; ring
      _ ≤ (s.card : ℝ) ^ m * ∑ k ∈ s, f k ^ m :=
          mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun k hk ↦ pow_nonneg (hf k hk) m)

private lemma memLp_nat_iff_integrable_norm_pow {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} {m : ℕ} (hm : 1 ≤ m) :
    MemLp f (m : ℕ) P ↔ AEStronglyMeasurable f P ∧ Integrable (fun ω ↦ ‖f ω‖ ^ m) P := by
  constructor
  · intro hf
    exact ⟨hf.aestronglyMeasurable, hf.integrable_norm_pow (by omega)⟩
  · rintro ⟨haesm, hint⟩
    have hm0 : ((m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiff := integrable_norm_rpow_iff haesm hm0 (ENNReal.natCast_ne_top m)
    rw [ENNReal.toReal_natCast] at hiff
    exact hiff.mp (by simpa using hint)

private lemma sum_pow_le_sqrt_sum_sq_pow {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j)
    {m : ℕ} (hm : 2 ≤ m) :
    ∑ j : ι, f j ^ m ≤ Real.sqrt (∑ j : ι, f j ^ 2) ^ m := by
  set S := Real.sqrt (∑ j : ι, f j ^ 2)
  have hS_sq : S ^ 2 = ∑ j : ι, f j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j))
  have hle (j : ι) : f j ≤ S := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hS_sq]
    exact Finset.single_le_sum (f := fun k ↦ f k ^ 2) (fun k _ ↦ sq_nonneg (f k))
      (Finset.mem_univ j)
  have hstep : ∑ j : ι, f j ^ m ≤ ∑ j : ι, f j ^ 2 * S ^ (m - 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsplit : f j ^ m = f j ^ 2 * f j ^ (m - 2) := by rw [← pow_add, Nat.add_sub_of_le hm]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf j) (hle j) (m - 2)) (sq_nonneg _)
  calc ∑ j : ι, f j ^ m
      ≤ ∑ j : ι, f j ^ 2 * S ^ (m - 2) := hstep
    _ = (∑ j : ι, f j ^ 2) * S ^ (m - 2) := (Finset.sum_mul _ _ _).symm
    _ = S ^ 2 * S ^ (m - 2) := by rw [hS_sq]
    _ = S ^ m := by rw [← pow_add, Nat.add_sub_of_le hm]

end ElementaryPow

section HighMomentPi

variable {ι : Type*} [Fintype ι]

private lemma norm_sum_pow_two_mul_eq_re (a x : ι → ℂ) (q : ℕ) :
    ‖∑ j : ι, a j * x j‖ ^ (2 * q) =
      (∑ τ : Fin (2 * q) → ι,
        ∏ r : Fin (2 * q),
          if r.1 < q then a (τ r) * x (τ r) else star (a (τ r)) * star (x (τ r))).re := by
  have hpow : (((‖∑ j : ι, a j * x j‖ ^ (2 * q) : ℝ) : ℂ)) =
      (∑ j : ι, a j * x j) ^ q * (∑ j : ι, star (a j) * star (x j)) ^ q := by
    have h1 : (((‖∑ j : ι, a j * x j‖ ^ 2 : ℝ) : ℂ)) =
        (∑ j : ι, a j * x j) * (∑ j : ι, star (a j) * star (x j)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp
    calc (((‖∑ j : ι, a j * x j‖ ^ (2 * q) : ℝ) : ℂ))
        = ((((‖∑ j : ι, a j * x j‖ ^ 2 : ℝ) : ℂ))) ^ q := by rw [pow_mul, Complex.ofReal_pow]
      _ = ((∑ j : ι, a j * x j) * (∑ j : ι, star (a j) * star (x j))) ^ q := by rw [h1]
      _ = (∑ j : ι, a j * x j) ^ q * (∑ j : ι, star (a j) * star (x j)) ^ q := mul_pow _ _ q
  have hexpand : (∑ j : ι, a j * x j) ^ q * (∑ j : ι, star (a j) * star (x j)) ^ q =
      ∑ τ : Fin (2 * q) → ι,
        ∏ r : Fin (2 * q),
          if r.1 < q then a (τ r) * x (τ r) else star (a (τ r)) * star (x (τ r)) := by
    have hsplit : (Finset.univ : Finset (Fin (2 * q))) =
        Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q) ∪
          Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em (r.1 < q)
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q))
        (Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hcard1 : (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q)).card = q := by
      have hbij : (Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q)).card =
          (Finset.univ : Finset (Fin q)).card :=
        Finset.card_bij (fun r hr ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin q))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q)).card = q := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, Finset.card_univ, Fintype.card_fin, hcard1] at htot; omega
    have hprod : ∏ r : Fin (2 * q),
        (∑ j : ι, if r.1 < q then a j * x j else star (a j) * star (x j)) =
        (∑ j : ι, a j * x j) ^ q * (∑ j : ι, star (a j) * star (x j)) ^ q := by
      rw [hsplit, Finset.prod_union hdisj]
      have hp1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q),
          (∑ j : ι, if r.1 < q then a j * x j else star (a j) * star (x j)) =
          (∑ j : ι, a j * x j) ^ q := by
        calc ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q),
              (∑ j : ι, if r.1 < q then a j * x j else star (a j) * star (x j))
            = ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ r.1 < q), (∑ j : ι, a j * x j) :=
              Finset.prod_congr rfl fun r hr ↦ by
                have hlt : r.1 < q := (Finset.mem_filter.mp hr).2; simp [hlt]
          _ = (∑ j : ι, a j * x j) ^ q := by rw [Finset.prod_const, hcard1]
      have hp2 : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q),
          (∑ j : ι, if r.1 < q then a j * x j else star (a j) * star (x j)) =
          (∑ j : ι, star (a j) * star (x j)) ^ q := by
        calc ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q),
              (∑ j : ι, if r.1 < q then a j * x j else star (a j) * star (x j))
            = ∏ _r ∈ Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬r.1 < q),
                (∑ j : ι, star (a j) * star (x j)) :=
              Finset.prod_congr rfl fun r hr ↦ by
                have hge : ¬r.1 < q := (Finset.mem_filter.mp hr).2; simp [hge]
          _ = (∑ j : ι, star (a j) * star (x j)) ^ q := by rw [Finset.prod_const, hcard2]
      rw [hp1, hp2]
    rw [← hprod, Fintype.prod_sum]
  have hre := congrArg Complex.re (hpow.trans hexpand)
  rw [Complex.ofReal_re] at hre
  exact hre

omit [Fintype ι] in
private lemma card_image_le_of_fiber_ge_two [DecidableEq ι] {q : ℕ} (τ : Fin (2 * q) → ι)
    (hτ : ∀ u ∈ Finset.univ.image τ, 2 ≤ (Finset.univ.filter (fun r ↦ τ r = u)).card) :
    (Finset.univ.image τ).card ≤ q := by
  have hsum_fib :
      ∑ u ∈ Finset.univ.image τ, (Finset.univ.filter (fun r ↦ τ r = u)).card = 2 * q := by
    have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ)
      (t := Finset.univ.image τ) fun r _ ↦ Finset.mem_image_of_mem τ (Finset.mem_univ r)
    rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  have h2 : 2 * (Finset.univ.image τ).card ≤
      ∑ u ∈ Finset.univ.image τ, (Finset.univ.filter (fun r ↦ τ r = u)).card := by
    calc 2 * (Finset.univ.image τ).card
        = ∑ _u ∈ Finset.univ.image τ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ Finset.univ.image τ, (Finset.univ.filter (fun r ↦ τ r = u)).card :=
          Finset.sum_le_sum hτ
  omega

private lemma sum_good_prod_norm_pow_le [DecidableEq ι] {q : ℕ} (hq : 1 ≤ q) (a : ι → ℂ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin (2 * q) → ι ↦
        ∀ u ∈ Finset.univ.image τ, 2 ≤ (Finset.univ.filter (fun r ↦ τ r = u)).card),
        ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (Finset.univ.filter (fun r ↦ τ r = u)).card ≤
      (q : ℝ) ^ (2 * q) * (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
  let fiber (τ : Fin (2 * q) → ι) (u : ι) : Finset (Fin (2 * q)) :=
    Finset.univ.filter (fun r ↦ τ r = u)
  let Good : Finset (Fin (2 * q) → ι) :=
    Finset.univ.filter (fun τ ↦ ∀ u ∈ Finset.univ.image τ, 2 ≤ (fiber τ u).card)
  let GoodPat : Finset (Fin (2 * q) → Fin q) :=
    Finset.univ.filter (fun φ ↦ ∀ c ∈ Finset.univ.image φ,
      2 ≤ (Finset.univ.filter (fun r ↦ φ r = c)).card)
  let patOf (τ : Fin (2 * q) → ι) : Fin (2 * q) → Fin q :=
    if h : (Finset.univ.image τ).card ≤ q then
      fun r ↦ Fin.castLE h ((Finset.univ.image τ).equivFin
        ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩)
    else fun _ ↦ ⟨0, hq⟩
  have hpat_eq {τ : Fin (2 * q) → ι} (hτ : τ ∈ Good) {r₁ r₂ : Fin (2 * q)} :
      patOf τ r₁ = patOf τ r₂ ↔ τ r₁ = τ r₂ := by
    have hcard := card_image_le_of_fiber_ge_two τ (Finset.mem_filter.mp hτ).2
    have hpat_apply (r : Fin (2 * q)) : patOf τ r = Fin.castLE hcard ((Finset.univ.image τ).equivFin
        ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩) := by
      dsimp only [patOf]; rw [dite_eq_left hcard]
    rw [hpat_apply r₁, hpat_apply r₂, Fin.ext_iff, Fin.val_castLE, Fin.val_castLE]
    constructor
    · intro h
      exact congrArg Subtype.val (((Finset.univ.image τ).equivFin).injective (Fin.ext h))
    · intro h; simp [h]
  have hpat_mem (τ : Fin (2 * q) → ι) (hτ : τ ∈ Good) : patOf τ ∈ GoodPat := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc ↦ ?_⟩
    obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hc
    have hfib : Finset.univ.filter (fun r ↦ patOf τ r = c) = fiber τ (τ r₀) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, ← hr₀, hpat_eq hτ]
    rw [hfib]
    exact (Finset.mem_filter.mp hτ).2 (τ r₀) (Finset.mem_image_of_mem τ (Finset.mem_univ r₀))
  have hpat_bound (φ : Fin (2 * q) → Fin q) (hφ : φ ∈ GoodPat) :
      ∑ τ ∈ Good.filter (fun τ ↦ patOf τ = φ),
          ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card ≤
        (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
    let K := Finset.univ.image φ
    let mult (c : K) : ℕ := (Finset.univ.filter (fun r ↦ φ r = c.1)).card
    have hmult_ge (c : K) : 2 ≤ mult c := (Finset.mem_filter.mp hφ).2 c.1 c.2
    have hsum_mult : ∑ c : K, mult c = 2 * q := by
      have h := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := K)
        fun r _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ r)
      rw [Finset.card_univ, Fintype.card_fin] at h
      calc ∑ c : K, mult c = ∑ c ∈ K, (Finset.univ.filter (fun r ↦ φ r = c)).card :=
            Finset.sum_coe_sort K (fun c ↦ (Finset.univ.filter (fun r ↦ φ r = c)).card)
        _ = 2 * q := h.symm
    let toMap (τ : Fin (2 * q) → ι) (c : K) : ι := τ (Finset.mem_image.mp c.2).choose
    have htoMap_eq {τ : Fin (2 * q) → ι} (hτ : τ ∈ Good.filter (fun τ ↦ patOf τ = φ))
        (r : Fin (2 * q)) :
        toMap τ ⟨φ r, Finset.mem_image_of_mem φ (Finset.mem_univ r)⟩ = τ r := by
      have hτG : τ ∈ Good := (Finset.mem_filter.mp hτ).1
      have hpat : patOf τ = φ := (Finset.mem_filter.mp hτ).2
      have hr₁ : φ (Finset.mem_image.mp (Finset.mem_image_of_mem φ
          (Finset.mem_univ r))).choose = φ r :=
        (Finset.mem_image.mp (Finset.mem_image_of_mem φ (Finset.mem_univ r))).choose_spec.2
      exact (hpat_eq hτG).mp (by rw [hpat]; exact hr₁)
    have hinj : Set.InjOn toMap (Good.filter (fun τ ↦ patOf τ = φ)) := by
      intro τ₁ h₁ τ₂ h₂ hEq; ext r
      rw [← htoMap_eq h₁ r, ← htoMap_eq h₂ r, hEq]
    have hterm_eq {τ : Fin (2 * q) → ι} (hτ : τ ∈ Good.filter (fun τ ↦ patOf τ = φ)) :
        ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card =
          ∏ c : K, ‖a (toMap τ c)‖ ^ mult c := by
      have hτG : τ ∈ Good := (Finset.mem_filter.mp hτ).1
      have hpat : patOf τ = φ := (Finset.mem_filter.mp hτ).2
      refine (Finset.prod_bij (fun c _ ↦ toMap τ c)
        (fun c _ ↦ Finset.mem_image_of_mem τ (Finset.mem_univ _))
        (fun c₁ _ c₂ _ hEq ↦ ?_)
        (fun u hu ↦ ?_)
        (fun c _ ↦ ?_)).symm
      · obtain ⟨r₁, -, hr₁⟩ := Finset.mem_image.mp c₁.2
        obtain ⟨r₂, -, hr₂⟩ := Finset.mem_image.mp c₂.2
        have h1 : toMap τ c₁ = τ r₁ := by
          have : c₁ = ⟨φ r₁, Finset.mem_image_of_mem φ (Finset.mem_univ r₁)⟩ := Subtype.ext hr₁.symm
          rw [this]; exact htoMap_eq hτ r₁
        have h2 : toMap τ c₂ = τ r₂ := by
          have : c₂ = ⟨φ r₂, Finset.mem_image_of_mem φ (Finset.mem_univ r₂)⟩ := Subtype.ext hr₂.symm
          rw [this]; exact htoMap_eq hτ r₂
        rw [h1, h2] at hEq
        refine Subtype.ext ?_
        rw [← hr₁, ← hr₂, ← hpat]; exact (hpat_eq hτG).mpr hEq
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨⟨φ r, Finset.mem_image_of_mem φ (Finset.mem_univ r)⟩, Finset.mem_univ _,
          htoMap_eq hτ r⟩
      · obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp c.2
        have hc : toMap τ c = τ r₀ := by
          have : c = ⟨φ r₀, Finset.mem_image_of_mem φ (Finset.mem_univ r₀)⟩ := Subtype.ext hr₀.symm
          rw [this]; exact htoMap_eq hτ r₀
        have hfib : Finset.univ.filter (fun r ↦ φ r = c.1) = fiber τ (toMap τ c) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, hc, ← hr₀, ← hpat,
            hpat_eq hτG]
        dsimp only [mult]; rw [hfib]
    have hsum_img : ∑ τ ∈ Good.filter (fun τ ↦ patOf τ = φ), ∏ c : K, ‖a (toMap τ c)‖ ^ mult c =
        ∑ g ∈ (Good.filter (fun τ ↦ patOf τ = φ)).image toMap, ∏ c : K, ‖a (g c)‖ ^ mult c :=
      (Finset.sum_image (f := fun g : K → ι ↦ ∏ c : K, ‖a (g c)‖ ^ mult c) hinj).symm
    set R := Real.sqrt (∑ j : ι, ‖a j‖ ^ 2)
    have hprod_pow : ∏ c : K, R ^ mult c = (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_mult, pow_mul]
      dsimp only [R]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ τ ∈ Good.filter (fun τ ↦ patOf τ = φ),
            ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card
        = ∑ τ ∈ Good.filter (fun τ ↦ patOf τ = φ), ∏ c : K, ‖a (toMap τ c)‖ ^ mult c :=
          Finset.sum_congr rfl fun τ hτ ↦ hterm_eq hτ
      _ = ∑ g ∈ (Good.filter (fun τ ↦ patOf τ = φ)).image toMap, ∏ c : K, ‖a (g c)‖ ^ mult c :=
          hsum_img
      _ ≤ ∑ g : K → ι, ∏ c : K, ‖a (g c)‖ ^ mult c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      _ = ∏ c : K, ∑ j : ι, ‖a j‖ ^ mult c :=
          (Fintype.prod_sum (fun (c : K) (j : ι) ↦ ‖a j‖ ^ mult c)).symm
      _ ≤ ∏ c : K, R ^ mult c :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
            fun c _ ↦ sum_pow_le_sqrt_sum_sq_pow (fun j ↦ norm_nonneg (a j)) (hmult_ge c)
      _ = (∑ j : ι, ‖a j‖ ^ 2) ^ q := hprod_pow
  calc ∑ τ ∈ Good, ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card
      = ∑ φ ∈ GoodPat, ∑ τ ∈ Good.filter (fun τ ↦ patOf τ = φ),
          ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card :=
        (Finset.sum_fiberwise_of_maps_to (g := patOf) hpat_mem _).symm
    _ ≤ ∑ _φ ∈ GoodPat, (∑ j : ι, ‖a j‖ ^ 2) ^ q :=
        Finset.sum_le_sum fun φ hφ ↦ hpat_bound φ hφ
    _ = (GoodPat.card : ℝ) * (∑ j : ι, ‖a j‖ ^ 2) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ (2 * q) * (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
        have hcard_le : (GoodPat.card : ℝ) ≤ (q : ℝ) ^ (2 * q) := by
          have h1 : GoodPat.card ≤ Fintype.card (Fin (2 * q) → Fin q) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right hcard_le
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)

/-- `L^{2q}` moment bound for linear forms in independent centered complex variables on a product
measure `Measure.pi ν`. -/
theorem integral_norm_sum_mul_pow_two_mul_le_pi {ν : ι → Measure ℂ}
    [∀ j, IsProbabilityMeasure (ν j)] {q : ℕ} (hq : 1 ≤ q) {M : ℝ} (hM : 1 ≤ M)
    (hmean : ∀ j, ∫ z, z ∂(ν j) = 0)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q →
      Integrable (fun z : ℂ ↦ ‖z‖ ^ r) (ν j) ∧ ∫ z, ‖z‖ ^ r ∂(ν j) ≤ M)
    (a : ι → ℂ) :
    ∫ x : ι → ℂ, ‖∑ j : ι, a j * x j‖ ^ (2 * q) ∂(Measure.pi ν) ≤
      (q : ℝ) ^ (2 * q) * M ^ q * (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
  classical
  let fiber (τ : Fin (2 * q) → ι) (u : ι) : Finset (Fin (2 * q)) :=
    Finset.univ.filter (fun r ↦ τ r = u)
  let fac (τ : Fin (2 * q) → ι) (u : ι) (z : ℂ) : ℂ :=
    ∏ r ∈ fiber τ u, if r.1 < q then a u * z else star (a u) * star z
  have hfac_prod (τ : Fin (2 * q) → ι) (x : ι → ℂ) :
      ∏ r : Fin (2 * q), (if r.1 < q then a (τ r) * x (τ r) else star (a (τ r)) * star (x (τ r))) =
        ∏ u : ι, fac τ u (x u) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  have hfac_norm (τ : Fin (2 * q) → ι) (u : ι) (z : ℂ) :
      ‖fac τ u z‖ = ‖a u‖ ^ (fiber τ u).card * ‖z‖ ^ (fiber τ u).card := by
    dsimp only [fac]; rw [norm_prod]
    calc ∏ r ∈ fiber τ u, ‖if r.1 < q then a u * z else star (a u) * star z‖
        = ∏ _r ∈ fiber τ u, (‖a u‖ * ‖z‖) :=
          Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
      _ = ‖a u‖ ^ (fiber τ u).card * ‖z‖ ^ (fiber τ u).card := by
          rw [Finset.prod_const, mul_pow]
  have hfac_int (τ : Fin (2 * q) → ι) (u : ι) : Integrable (fac τ u) (ν u) := by
    have hcard_le : (fiber τ u).card ≤ 2 * q :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hcont : Continuous (fac τ u) := by
      dsimp only [fac]; refine continuous_finsetProd _ fun r _ ↦ ?_
      split_ifs <;> fun_prop
    by_cases h0 : (fiber τ u).card = 0
    · refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
      rw [hfac_norm, h0, pow_zero, pow_zero, mul_one]
    · have hpos : 1 ≤ (fiber τ u).card := Nat.one_le_iff_ne_zero.mpr h0
      refine ((hmom u (fiber τ u).card hpos hcard_le).1.const_mul (‖a u‖ ^ (fiber τ u).card)).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [hfac_norm]
  have hmain_eq : ∫ x : ι → ℂ, ‖∑ j : ι, a j * x j‖ ^ (2 * q) ∂(Measure.pi ν) =
      ∑ τ : Fin (2 * q) → ι, (∏ u : ι, ∫ z, fac τ u z ∂(ν u)).re := by
    simp_rw [norm_sum_pow_two_mul_eq_re, hfac_prod, Complex.re_sum]
    have hre_int (τ : Fin (2 * q) → ι) :
        Integrable (fun x : ι → ℂ ↦ (∏ u : ι, fac τ u (x u)).re) (Measure.pi ν) :=
      Complex.reCLM.integrable_comp (Integrable.fintype_prod (fun u ↦ hfac_int τ u))
    rw [integral_finsetSum _ fun τ _ ↦ hre_int τ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hint_τ : Integrable (fun x : ι → ℂ ↦ ∏ u : ι, fac τ u (x u)) (Measure.pi ν) :=
      Integrable.fintype_prod (fun u ↦ hfac_int τ u)
    change ∫ x : ι → ℂ, Complex.reCLM (∏ u : ι, fac τ u (x u)) ∂(Measure.pi ν) = _
    rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_τ,
      Complex.reCLM_apply, integral_fintype_prod_eq_prod]
  rw [hmain_eq]
  let Good : Finset (Fin (2 * q) → ι) :=
    Finset.univ.filter (fun τ ↦ ∀ u ∈ Finset.univ.image τ, 2 ≤ (fiber τ u).card)
  have hzero (τ : Fin (2 * q) → ι) (hτ : τ ∉ Good) :
      (∏ u : ι, ∫ z, fac τ u z ∂(ν u)).re = 0 := by
    have hnot : ∃ u ∈ Finset.univ.image τ, (fiber τ u).card < 2 := by simpa [Good] using hτ
    obtain ⟨u, hu_im, hlt⟩ := hnot
    obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hu_im
    have hpos : 0 < (fiber τ u).card :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
    obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp (by omega : (fiber τ u).card = 1)
    have hint0 : ∫ z, fac τ u z ∂(ν u) = 0 := by
      have hfac_eq : fac τ u = fun z ↦ if r₁.1 < q then a u * z else star (a u) * star z := by
        ext z; dsimp only [fac]; rw [hr₁, Finset.prod_singleton]
      rw [hfac_eq]
      split_ifs
      · rw [integral_const_mul, hmean u, mul_zero]
      · rw [integral_const_mul]
        have hstar : ∫ z : ℂ, star z ∂(ν u) = star (∫ z : ℂ, z ∂(ν u)) := by
          simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm (φ := id) (μ := ν u))
        rw [hstar, hmean u, star_zero, mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ u) hint0, Complex.zero_re]
  have hsum_good : ∑ τ : Fin (2 * q) → ι, (∏ u : ι, ∫ z, fac τ u z ∂(ν u)).re ≤
      M ^ q * ∑ τ ∈ Good, ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card := by
    rw [← Finset.sum_subset (Finset.subset_univ Good) fun τ _ hτ ↦ hzero τ hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    have hτ' : ∀ u ∈ Finset.univ.image τ, 2 ≤ (fiber τ u).card := (Finset.mem_filter.mp hτ).2
    have hcard_im : (Finset.univ.image τ).card ≤ q := card_image_le_of_fiber_ge_two τ hτ'
    have hre_le : (∏ u : ι, ∫ z, fac τ u z ∂(ν u)).re ≤ ∏ u : ι, ‖∫ z, fac τ u z ∂(ν u)‖ := by
      rw [← norm_prod]; exact Complex.re_le_norm _
    have hfac_out (u : ι) (hu : u ∉ Finset.univ.image τ) : ‖∫ z, fac τ u z ∂(ν u)‖ = 1 := by
      have hemp : fiber τ u = ∅ := by
        ext r; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hru; exact hu (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hru⟩)
      have h1 : fac τ u = fun _ ↦ (1 : ℂ) := by ext z; simp [fac, hemp]
      rw [h1, integral_const]; simp
    have hfac_in (u : ι) (hu : u ∈ Finset.univ.image τ) :
        ‖∫ z, fac τ u z ∂(ν u)‖ ≤ M * ‖a u‖ ^ (fiber τ u).card := by
      have hge2 : 2 ≤ (fiber τ u).card := hτ' u hu
      have hle2q : (fiber τ u).card ≤ 2 * q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      calc ‖∫ z, fac τ u z ∂(ν u)‖
          ≤ ∫ z, ‖fac τ u z‖ ∂(ν u) := norm_integral_le_integral_norm _
        _ = ‖a u‖ ^ (fiber τ u).card * ∫ z, ‖z‖ ^ (fiber τ u).card ∂(ν u) := by
            simp_rw [hfac_norm]; rw [integral_const_mul]
        _ ≤ ‖a u‖ ^ (fiber τ u).card * M :=
            mul_le_mul_of_nonneg_left (hmom u _ (by omega) hle2q).2 (pow_nonneg (norm_nonneg _) _)
        _ = M * ‖a u‖ ^ (fiber τ u).card := mul_comm _ _
    refine hre_le.trans ?_
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image τ))
      (fun u _ hu ↦ hfac_out u hu)]
    calc ∏ u ∈ Finset.univ.image τ, ‖∫ z, fac τ u z ∂(ν u)‖
        ≤ ∏ u ∈ Finset.univ.image τ, (M * ‖a u‖ ^ (fiber τ u).card) :=
          Finset.prod_le_prod₀ (fun u _ ↦ norm_nonneg (∫ z, fac τ u z ∂(ν u))) hfac_in
      _ = M ^ (Finset.univ.image τ).card * ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ M ^ q * ∏ u ∈ Finset.univ.image τ, ‖a u‖ ^ (fiber τ u).card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hcard_im)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  exact hsum_good.trans ((mul_le_mul_of_nonneg_left (sum_good_prod_norm_pow_le hq a)
    (by positivity)).trans_eq (by ring))

/-- `L^{2q}` moment bound for linear forms in independent centered complex random variables. -/
theorem bbp_int_sumMul_pow2m_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ι → Ω → ℂ} {q : ℕ} (hq : 1 ≤ q) {M : ℝ} (hM : 1 ≤ M)
    (hind : iIndepFun ξ P)
    (hmem : ∀ j, MemLp (ξ j) ((2 * q : ℕ) : ℝ≥0∞) P)
    (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q → ∫ ω, ‖ξ j ω‖ ^ r ∂P ≤ M)
    (a : ι → ℂ) :
    ∫ ω, ‖∑ j : ι, a j * ξ j ω‖ ^ (2 * q) ∂P ≤
      (q : ℝ) ^ (2 * q) * M ^ q * (∑ j : ι, ‖a j‖ ^ 2) ^ q := by
  have hae (j : ι) : AEMeasurable (ξ j) P := (hmem j).aestronglyMeasurable.aemeasurable
  have hmap : P.map (fun ω j ↦ ξ j ω) = Measure.pi (fun j ↦ P.map (ξ j)) :=
    hind.map_fun_eq_pi_map hae
  have hprob : ∀ j, IsProbabilityMeasure (P.map (ξ j)) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hae j)).mpr inferInstance
  have hcont : Continuous (fun x : ι → ℂ ↦ ‖∑ j : ι, a j * x j‖ ^ (2 * q)) := by fun_prop
  have hpush : ∫ ω, ‖∑ j : ι, a j * ξ j ω‖ ^ (2 * q) ∂P =
      ∫ x : ι → ℂ, ‖∑ j : ι, a j * x j‖ ^ (2 * q) ∂(Measure.pi fun j ↦ P.map (ξ j)) := by
    rw [← hmap, integral_map (AEMeasurable.of_eval hae) hcont.aestronglyMeasurable]
  rw [hpush]
  refine integral_norm_sum_mul_pow_two_mul_le_pi hq hM (fun j ↦ ?_) (fun j r hr1 hr2 ↦ ?_) a
  · change ∫ z : ℂ, id z ∂(P.map (ξ j)) = 0
    rw [integral_map (hae j) continuous_id.aestronglyMeasurable]; exact hmean j
  · have hmem_r : MemLp (ξ j) (r : ℕ) P := (hmem j).mono_exponent (by exact_mod_cast hr2)
    have hcont_r : Continuous (fun z : ℂ ↦ ‖z‖ ^ r) := by fun_prop
    refine ⟨?_, ?_⟩
    · rw [integrable_map_measure hcont_r.aestronglyMeasurable (hae j)]
      exact hmem_r.integrable_norm_pow'
    · rw [integral_map (hae j) hcont_r.aestronglyMeasurable]; exact hmom j r hr1 hr2

/-- `L^{2q}` moment bound for diagonal quadratic forms `∑ j, b j * (‖ξ j ω‖² - v)`. -/
theorem integral_norm_sum_diag_sq_sub_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ι → Ω → ℂ} {q : ℕ} (hq : 1 ≤ q) {v M : ℝ} (hv : 0 ≤ v)
    (hM : 1 ≤ M) (hind : iIndepFun ξ P) (hmem : ∀ j, MemLp (ξ j) ((4 * q : ℕ) : ℝ≥0∞) P)
    (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = v)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 4 * q → ∫ ω, ‖ξ j ω‖ ^ r ∂P ≤ M)
    (b : ι → ℂ) :
    ∫ ω, ‖∑ j : ι, b j * (((‖ξ j ω‖ ^ 2 - v : ℝ) : ℂ))‖ ^ (2 * q) ∂P ≤
      (q : ℝ) ^ (2 * q) * (2 ^ (2 * q) * (M + v ^ (2 * q) + 1)) ^ q * (∑ j : ι, ‖b j‖ ^ 2) ^ q := by
  let η : ι → Ω → ℂ := fun j ω ↦ (((‖ξ j ω‖ ^ 2 - v : ℝ) : ℂ))
  let M' : ℝ := 2 ^ (2 * q) * (M + v ^ (2 * q) + 1)
  have hM' : 1 ≤ M' := by
    have h2 : (1 : ℝ) ≤ 2 ^ (2 * q) := one_le_pow₀ (by norm_num)
    dsimp only [M']; nlinarith [pow_nonneg hv (2 * q)]
  have hind_η : iIndepFun η P :=
    hind.comp (fun _ z ↦ (((‖z‖ ^ 2 - v : ℝ) : ℂ))) fun _ ↦ by fun_prop
  have hnorm_η (j : ι) (ω : Ω) : ‖η j ω‖ ≤ ‖ξ j ω‖ ^ 2 + v := by
    dsimp only [η]; rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hv])
  have hpt_η (j : ι) (r : ℕ) (ω : Ω) : ‖η j ω‖ ^ r ≤ 2 ^ r * (‖ξ j ω‖ ^ (2 * r) + v ^ r) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_η j ω) r
    have h2 := add_pow_le_two_pow_mul (sq_nonneg ‖ξ j ω‖) hv r
    rw [← pow_mul] at h2
    exact h1.trans h2
  have hmem_η (j : ι) : MemLp (η j) ((2 * q : ℕ) : ℝ≥0∞) P := by
    have haesm : AEStronglyMeasurable (η j) P :=
      (continuous_ofReal.comp
        ((continuous_norm.pow 2).sub continuous_const)).comp_aestronglyMeasurable
        (hmem j).aestronglyMeasurable
    refine (memLp_nat_iff_integrable_norm_pow (by omega)).mpr ⟨haesm, ?_⟩
    have h4q : Integrable (fun ω ↦ ‖ξ j ω‖ ^ (4 * q)) P := (hmem j).integrable_norm_pow'
    refine ((h4q.add (integrable_const (v ^ (2 * q)))).const_mul ((2 : ℝ) ^ (2 * q))).mono'
      (haesm.norm.pow _) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    simpa [show 2 * (2 * q) = 4 * q by ring] using hpt_η j (2 * q) ω
  have hmean_η (j : ι) : ∫ ω, η j ω ∂P = 0 := by
    dsimp only [η]; rw [integral_complex_ofReal]
    have h2 : Integrable (fun ω ↦ ‖ξ j ω‖ ^ 2) P :=
      ((hmem j).mono_exponent (by exact_mod_cast (show 2 ≤ 4 * q by omega))).integrable_norm_pow'
    rw [integral_sub h2 (integrable_const v), hvar j, integral_const]; simp
  have hmom_η (j : ι) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * q) : ∫ ω, ‖η j ω‖ ^ r ∂P ≤ M' := by
    have h2r_int : Integrable (fun ω ↦ ‖ξ j ω‖ ^ (2 * r)) P :=
      ((hmem j).mono_exponent
        (by exact_mod_cast (show 2 * r ≤ 4 * q by omega))).integrable_norm_pow'
    have hηr_int : Integrable (fun ω ↦ ‖η j ω‖ ^ r) P :=
      ((hmem_η j).mono_exponent (by exact_mod_cast hr2)).integrable_norm_pow'
    calc ∫ ω, ‖η j ω‖ ^ r ∂P
        ≤ ∫ ω, 2 ^ r * (‖ξ j ω‖ ^ (2 * r) + v ^ r) ∂P :=
          integral_mono hηr_int ((h2r_int.add (integrable_const _)).const_mul _) (hpt_η j r)
      _ = 2 ^ r * (∫ ω, ‖ξ j ω‖ ^ (2 * r) ∂P + v ^ r) := by
          rw [integral_const_mul, integral_add h2r_int (integrable_const _), integral_const]; simp
      _ ≤ 2 ^ (2 * q) * (M + v ^ (2 * q) + 1) := by
          have hvr : v ^ r ≤ v ^ (2 * q) + 1 := by
            by_cases hv1 : v ≤ 1
            · exact (pow_le_one₀ hv hv1).trans (by linarith [pow_nonneg hv (2 * q)])
            · push Not at hv1
              exact (pow_le_pow_right₀ hv1.le hr2).trans (by linarith)
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr2)
            (by linarith [hmom j (2 * r) (by omega) (by omega)])
            (add_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) (pow_nonneg hv r))
            (by positivity)
  exact bbp_int_sumMul_pow2m_le hq hM' hind_η hmem_η hmean_η hmom_η b

/-! ### Off-diagonal quadratic form via subset decoupling -/

private lemma card_filter_mem_notMem [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card * 4 =
      2 ^ Fintype.card ι := by
  have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  let R : Finset ι := (Finset.univ.erase i).erase j
  have hR_card : R.card + 2 = Fintype.card ι := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ.erase i : Finset ι) :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]; omega
  have hbij : ((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card =
      R.powerset.card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
      (fun T hT ↦ ?_)
    · obtain ⟨-, -, hjS⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_powerset.mpr fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkS : k ∈ S := (Finset.mem_erase.mp hk).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ hjS (h ▸ hkS),
        Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    · rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1,
        ← Finset.insert_erase (Finset.mem_filter.mp h₂).2.1, hEq]
    · have hsub := Finset.mem_powerset.mp hT
      have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
      have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T, ?_⟩,
        Finset.erase_insert hiT⟩
      simp [hij.symm, hjT]
  rw [hbij, Finset.card_powerset, ← hR_card, pow_add]; norm_num

private lemma offDiagQuadForm_eq_avg_powerset [DecidableEq ι] (B : ι → ι → ℂ) (x : ι → ℂ) :
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j =
      ((4 : ℝ) : ℂ) * (((2 ^ Fintype.card ι : ℝ) : ℂ)⁻¹) *
        ∑ S : Finset ι, ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * star (x i) * x j := by
  have h2pow : ((2 ^ Fintype.card ι : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hswap : ∑ S : Finset ι, ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * star (x i) * x j =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card : ℂ) *
          (B i j * star (x i) * x j) := by
    calc ∑ S : Finset ι, ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * star (x i) * x j
        = ∑ S : Finset ι, ∑ i : ι, ∑ j : ι,
            if i ∈ S ∧ j ∉ S then B i j * star (x i) * x j else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
            Finset.sum_eq_zero fun j _ ↦ by simp [hi]]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun j _ hj ↦ by
            have hj' : j ∈ S := by simpa using hj
            simp [hj']]
          refine Finset.sum_congr rfl fun j hj ↦ by simp [hi, Finset.mem_compl.mp hj]
      _ = ∑ i : ι, ∑ j : ι, ∑ S : Finset ι,
            if i ∈ S ∧ j ∉ S then B i j * star (x i) * x j else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι,
            (((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card : ℂ) *
              (B i j * star (x i) * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ = ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            (((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card : ℂ) *
              (B i j * star (x i) * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (Finset.filter_subset _ _)
            fun j _ hj ↦ ?_).symm
          have hji : j = i := by simpa using hj
          subst hji; simp
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := ((Finset.mem_filter.mp hj).2).symm
  have hcard : (((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card : ℂ) * 4 =
      ((2 ^ Fintype.card ι : ℝ) : ℂ) := by exact_mod_cast card_filter_mem_notMem hij
  calc B i j * star (x i) * x j
      = (((2 ^ Fintype.card ι : ℝ) : ℂ) * ((2 ^ Fintype.card ι : ℝ) : ℂ)⁻¹) *
          (B i j * star (x i) * x j) := by rw [mul_inv_cancel₀ h2pow, one_mul]
    _ = ((4 : ℝ) : ℂ) * ((2 ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
          ((((Finset.univ : Finset (Finset ι)).filter (fun S ↦ i ∈ S ∧ j ∉ S)).card : ℂ) *
            (B i j * star (x i) * x j)) := by rw [← hcard]; push_cast; ring

/-- `L^{2q}` moment bound for off-diagonal quadratic forms on a product measure `Measure.pi ν`. -/
theorem integral_norm_offDiagQuadForm_pow_two_mul_le_pi [DecidableEq ι] {ν : ι → Measure ℂ}
    [∀ j, IsProbabilityMeasure (ν j)] {q : ℕ} (hq : 1 ≤ q) {M : ℝ} (hM : 1 ≤ M)
    (hmean : ∀ j, ∫ z, z ∂(ν j) = 0)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q →
      Integrable (fun z : ℂ ↦ ‖z‖ ^ r) (ν j) ∧ ∫ z, ‖z‖ ^ r ∂(ν j) ≤ M)
    (B : ι → ι → ℂ) :
    ∫ x : ι → ℂ,
        ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j‖ ^ (2 * q)
        ∂(Measure.pi ν) ≤
      (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2 *
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q := by
  let Cq : ℝ := (q : ℝ) ^ (2 * q) * M ^ q
  have hCq_nn : 0 ≤ Cq := by positivity
  let Y (S : Finset ι) (x : ι → ℂ) : ℂ := ∑ i ∈ S, ∑ j ∈ Sᶜ, B i j * star (x i) * x j
  have hY_all (S : Finset ι) :
      Integrable (fun x : ι → ℂ ↦ ‖Y S x‖ ^ (2 * q)) (Measure.pi ν) ∧
        ∫ x : ι → ℂ, ‖Y S x‖ ^ (2 * q) ∂(Measure.pi ν) ≤
          Cq ^ 2 * (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q := by
    set p : ι → Prop := fun i ↦ i ∈ S
    have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd ν p
    set ν₁ : Measure (Subtype p → ℂ) :=
      @Measure.pi (Subtype p) (fun _ ↦ ℂ) (Subtype.fintype p) _ (fun i ↦ ν i.1)
    set ν₂ : Measure ({j // ¬p j} → ℂ) :=
      @Measure.pi {j // ¬p j} (fun _ ↦ ℂ) (Subtype.fintype (fun j ↦ ¬p j)) _ (fun j ↦ ν j.1)
    let F (u : (Subtype p → ℂ) × ({j // ¬p j} → ℂ)) : ℝ :=
      ‖∑ j : {j // ¬p j}, (∑ i : Subtype p, B i.1 j.1 * star (u.1 i)) * u.2 j‖ ^ (2 * q)
    have hF_eq (x : ι → ℂ) :
        ‖Y S x‖ ^ (2 * q) = F (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) p x) := by
      dsimp only [Y, F]
      congr 1; congr 1
      rw [Finset.sum_comm]
      calc ∑ j ∈ Sᶜ, ∑ i ∈ S, B i j * star (x i) * x j
          = ∑ j : {j // ¬p j}, ∑ i ∈ S, B i j.1 * star (x i) * x j.1 :=
            Finset.sum_subtype (p := fun j ↦ ¬p j) Sᶜ (fun j ↦ by simp [p])
              (fun j ↦ ∑ i ∈ S, B i j * star (x i) * x j)
        _ = ∑ j : {j // ¬p j}, (∑ i : Subtype p, B i.1 j.1 * star (x i.1)) * x j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_subtype (p := p) S (fun i ↦ by simp [p])
              (fun i ↦ B i j.1 * star (x i) * x j.1)
    have hF_int : Integrable F (ν₁.prod ν₂) := by
      have hcont : Continuous F := by dsimp only [F]; fun_prop
      have hdom (u : (Subtype p → ℂ) × ({j // ¬p j} → ℂ)) :
          F u ≤ ((Fintype.card (Subtype p × {j // ¬p j}) : ℝ) ^ (2 * q)) *
            ∑ i : Subtype p, ∑ j : {j // ¬p j},
              ‖B i.1 j.1‖ ^ (2 * q) * ‖u.1 i‖ ^ (2 * q) * ‖u.2 j‖ ^ (2 * q) := by
        dsimp only [F]
        have hsum_eq : ∑ j : {j // ¬p j}, (∑ i : Subtype p, B i.1 j.1 * star (u.1 i)) * u.2 j =
            ∑ ij : Subtype p × {j // ¬p j}, B ij.1.1 ij.2.1 * star (u.1 ij.1) * u.2 ij.2 := by
          rw [Fintype.sum_prod_type_right]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
        rw [hsum_eq]
        have hle1 : ‖∑ ij : Subtype p × {j // ¬p j}, B ij.1.1 ij.2.1 * star (u.1 ij.1) * u.2 ij.2‖ ≤
            ∑ ij : Subtype p × {j // ¬p j}, ‖B ij.1.1 ij.2.1‖ * ‖u.1 ij.1‖ * ‖u.2 ij.2‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by simp)
        have h2 := sum_pow_le_card_pow_mul_sum_pow (Finset.univ : Finset (Subtype p × {j // ¬p j}))
          (fun ij ↦ ‖B ij.1.1 ij.2.1‖ * ‖u.1 ij.1‖ * ‖u.2 ij.2‖)
          (fun _ _ ↦ by positivity) (by omega : 1 ≤ 2 * q)
        refine (pow_le_pow_left₀ (norm_nonneg _) hle1 (2 * q)).trans (h2.trans_eq ?_)
        simp only [Finset.card_univ, mul_pow, Fintype.sum_prod_type]
      have hdom_int : Integrable (fun u : (Subtype p → ℂ) × ({j // ¬p j} → ℂ) ↦
          ((Fintype.card (Subtype p × {j // ¬p j}) : ℝ) ^ (2 * q)) *
            ∑ i : Subtype p, ∑ j : {j // ¬p j},
              ‖B i.1 j.1‖ ^ (2 * q) * ‖u.1 i‖ ^ (2 * q) * ‖u.2 j‖ ^ (2 * q)) (ν₁.prod ν₂) := by
        refine (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
        have h1 : Integrable (fun x : Subtype p → ℂ ↦ ‖B i.1 j.1‖ ^ (2 * q) * ‖x i‖ ^ (2 * q)) ν₁ :=
          ((@MeasureTheory.measurePreserving_eval (Subtype p) (fun _ ↦ ℂ) (Subtype.fintype p) _
            (fun k ↦ ν k.1) _ i).integrable_comp_of_integrable
            (hmom i.1 (2 * q) (by omega) le_rfl).1).const_mul _
        have h2 : Integrable (fun y : {j // ¬p j} → ℂ ↦ ‖y j‖ ^ (2 * q)) ν₂ :=
          (@MeasureTheory.measurePreserving_eval {j // ¬p j} (fun _ ↦ ℂ)
            (Subtype.fintype (fun j ↦ ¬p j)) _ (fun k ↦ ν k.1) _ j).integrable_comp_of_integrable
            (hmom j.1 (2 * q) (by omega) le_rfl).1
        simpa [mul_assoc] using h1.mul_prod h2
      refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hdom u
    have hY_int : Integrable (fun x : ι → ℂ ↦ ‖Y S x‖ ^ (2 * q)) (Measure.pi ν) := by
      simp_rw [hF_eq]; exact hmp.integrable_comp_of_integrable hF_int
    refine ⟨hY_int, ?_⟩
    have hpush : ∫ x : ι → ℂ, ‖Y S x‖ ^ (2 * q) ∂(Measure.pi ν) = ∫ u, F u ∂(ν₁.prod ν₂) := by
      simp_rw [hF_eq]; exact hmp.integral_comp' F
    rw [hpush, integral_prod F hF_int]
    have hinner (x₁ : Subtype p → ℂ) :
        ∫ x₂, F (x₁, x₂) ∂ν₂ ≤
          Cq * (∑ j : {j // ¬p j}, ‖∑ i : Subtype p, B i.1 j.1 * star (x₁ i)‖ ^ 2) ^ q :=
      integral_norm_sum_mul_pow_two_mul_le_pi (ν := fun j : {j // ¬p j} ↦ ν j.1) hq hM
        (fun j ↦ hmean j.1) (fun j r hr1 hr2 ↦ hmom j.1 r hr1 hr2)
        (fun j ↦ ∑ i : Subtype p, B i.1 j.1 * star (x₁ i))
    let v (j : {j // ¬p j}) : ℝ := ∑ i : Subtype p, ‖B i.1 j.1‖ ^ 2
    let W : ℝ := ∑ j : {j // ¬p j}, v j
    have hW_le : W ≤ ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2 := by
      have hW_eq : W = ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2 := by
        dsimp only [W, v]; rw [Finset.sum_comm]
        calc ∑ i : Subtype p, ∑ j : {j // ¬p j}, ‖B i.1 j.1‖ ^ 2
            = ∑ i : Subtype p, ∑ j ∈ Sᶜ, ‖B i.1 j‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subtype (p := fun j ↦ ¬p j) Sᶜ
                (fun j ↦ by simp [p]) (fun j ↦ ‖B i.1 j‖ ^ 2)).symm
          _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2 := (Finset.sum_subtype (p := p) S
                (fun i ↦ by simp [p]) (fun i ↦ ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2)).symm
      rw [hW_eq]
      calc ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖B i j‖ ^ 2
          ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hji ↦
                (Finset.mem_compl.mp hj) (hji ▸ hi)⟩) (fun _ _ _ ↦ sq_nonneg _)
        _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hW0 : W = 0
    · have hB0 (i : {i // p i}) (j : {j // ¬p j}) : B i.1 j.1 = 0 := by
        have hv0 : v j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hW0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv0 i (Finset.mem_univ i)))
      have hF0 : ∀ x₁, ∫ x₂, F (x₁, x₂) ∂ν₂ = 0 := fun x₁ ↦ by
        have : ∀ x₂, F (x₁, x₂) = 0 := fun x₂ ↦ by
          dsimp only [F]; simp [hB0, zero_pow (by omega : 2 * q ≠ 0)]
        simp [this]
      simp only [hF0, integral_zero]
      exact mul_nonneg (sq_nonneg Cq) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q)
    · have hW_pos : 0 < W := lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hW0)
      let Jpos : Finset {j // ¬p j} := Finset.univ.filter (fun j ↦ 0 < v j)
      have hJpos_sum : ∑ j ∈ Jpos, v j / W = 1 := by
        rw [← Finset.sum_div]
        have heq : ∑ j ∈ Jpos, v j = W :=
          Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦
            le_antisymm (by simpa [Jpos] using hj) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [heq, div_self hW_pos.ne']
      have hpt_jensen (x₁ : {i // p i} → ℂ) :
          (∑ j : {j // ¬p j}, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2) ^ q ≤
            W ^ (q - 1) * ∑ j ∈ Jpos,
              (v j)⁻¹ ^ (q - 1) * ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q) := by
        have hsum_Jpos : ∑ j : {j // ¬p j}, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2 =
            ∑ j ∈ Jpos, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
          have hv0 : v j = 0 := le_antisymm (by simpa [Jpos] using hj)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hB0 (i : {i // p i}) : B i.1 j.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv0 i (Finset.mem_univ i)))
          simp [hB0]
        rw [hsum_Jpos]
        have hconv := (convexOn_pow q).map_sum_le (t := Jpos)
          (w := fun j ↦ v j / W)
          (p := fun j ↦ (W / v j) * ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2)
          (fun j hj ↦ div_nonneg (Finset.mem_filter.mp hj).2.le hW_pos.le) hJpos_sum
          (fun j hj ↦ mul_nonneg (div_nonneg hW_pos.le (Finset.mem_filter.mp hj).2.le)
            (sq_nonneg _))
        simp only [smul_eq_mul] at hconv
        have hlhs : ∑ j ∈ Jpos,
            v j / W * (W / v j * ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2) =
            ∑ j ∈ Jpos, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2.ne'
            field_simp [hW_pos.ne', hvj]
        rw [hlhs] at hconv
        refine hconv.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2.ne'
        rw [mul_pow, div_pow, ← pow_mul, inv_pow]
        have hpow_W : W ^ q = W * W ^ (q - 1) := by
          conv_lhs => rw [← Nat.add_sub_of_le hq, pow_add, pow_one]
        have hpow_v : v j ^ q = v j * v j ^ (q - 1) := by
          conv_lhs => rw [← Nat.add_sub_of_le hq, pow_add, pow_one]
        rw [hpow_W, hpow_v]; field_simp [hW_pos.ne', hvj]
      have hterm_lin (j : {j // ¬p j}) :
          Integrable (fun x₁ : {i // p i} → ℂ ↦
              ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q)) ν₁ ∧
            ∫ x₁, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q) ∂ν₁ ≤ Cq * (v j) ^ q := by
        have hnorm_eq (x₁ : {i // p i} → ℂ) :
            ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ =
              ‖∑ i : {i // p i}, star (B i.1 j.1) * x₁ i‖ := by
          rw [← Complex.norm_conj, map_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
        simp_rw [hnorm_eq]
        have hint : Integrable (fun x₁ : Subtype p → ℂ ↦
            ‖∑ i : Subtype p, star (B i.1 j.1) * x₁ i‖ ^ (2 * q)) ν₁ := by
          have hmem_coord (i : Subtype p) :
              MemLp (fun x₁ : Subtype p → ℂ ↦ star (B i.1 j.1) * x₁ i) ((2 * q : ℕ) : ℝ≥0∞) ν₁ := by
            have hi_int : Integrable (fun x₁ : Subtype p → ℂ ↦ ‖x₁ i‖ ^ (2 * q)) ν₁ :=
              (@MeasureTheory.measurePreserving_eval (Subtype p) (fun _ ↦ ℂ) (Subtype.fintype p) _
                (fun k ↦ ν k.1) _ i).integrable_comp_of_integrable
                (hmom i.1 (2 * q) (by omega) le_rfl).1
            have hmem_x : MemLp (fun x₁ : Subtype p → ℂ ↦ x₁ i) ((2 * q : ℕ) : ℝ≥0∞) ν₁ :=
              (memLp_nat_iff_integrable_norm_pow (by omega)).mpr
                ⟨(continuous_apply i).aestronglyMeasurable, hi_int⟩
            exact hmem_x.const_mul (star (B i.1 j.1))
          exact (memLp_finsetSum Finset.univ fun i _ ↦ hmem_coord i).integrable_norm_pow'
        refine ⟨hint, ?_⟩
        have hlin := @integral_norm_sum_mul_pow_two_mul_le_pi (Subtype p) (Subtype.fintype p)
          (fun i : Subtype p ↦ ν i.1) _ q hq M hM (fun i ↦ hmean i.1)
          (fun i r hr1 hr2 ↦ hmom i.1 r hr1 hr2) (fun i ↦ star (B i.1 j.1))
        have huniv : @Finset.univ (Subtype p) (Subtype.fintype p) =
            @Finset.univ {i // p i} (Finset.Subtype.fintype S) := by ext x; simp
        rw [huniv] at hlin
        simpa [Cq, v, ν₁, norm_star] using hlin
      have hdom_int : Integrable (fun x₁ : {i // p i} → ℂ ↦
          Cq * (W ^ (q - 1) * ∑ j ∈ Jpos,
            (v j)⁻¹ ^ (q - 1) * ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q))) ν₁ :=
        ((integrable_finsetSum _ fun j _ ↦ (hterm_lin j).1.const_mul _).const_mul _).const_mul _
      calc ∫ x₁, ∫ x₂, F (x₁, x₂) ∂ν₂ ∂ν₁
          ≤ ∫ x₁, Cq * (W ^ (q - 1) * ∑ j ∈ Jpos,
              (v j)⁻¹ ^ (q - 1) * ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q)) ∂ν₁ :=
            integral_mono hF_int.integral_prod_left hdom_int fun x₁ ↦
              (hinner x₁).trans (mul_le_mul_of_nonneg_left (hpt_jensen x₁) hCq_nn)
        _ = Cq * (W ^ (q - 1) * ∑ j ∈ Jpos,
              (v j)⁻¹ ^ (q - 1) *
                ∫ x₁, ‖∑ i : {i // p i}, B i.1 j.1 * star (x₁ i)‖ ^ (2 * q) ∂ν₁) := by
            rw [integral_const_mul, integral_const_mul,
              integral_finsetSum _ fun j _ ↦ (hterm_lin j).1.const_mul _]
            simp_rw [integral_const_mul]
        _ ≤ Cq * (W ^ (q - 1) * ∑ j ∈ Jpos, (v j)⁻¹ ^ (q - 1) * (Cq * (v j) ^ q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hterm_lin j).2
                (pow_nonneg (inv_nonneg.mpr (Finset.mem_filter.mp hj).2.le) _))
              (pow_nonneg hW_pos.le _)) hCq_nn
        _ = Cq ^ 2 * W ^ q := by
            have hsum_v : ∑ j ∈ Jpos, (v j)⁻¹ ^ (q - 1) * (Cq * (v j) ^ q) = Cq * W := by
              have hterm (j : {j // ¬p j}) (hj : j ∈ Jpos) :
                  (v j)⁻¹ ^ (q - 1) * (Cq * (v j) ^ q) = Cq * v j := by
                have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2.ne'
                have hpow_v : v j ^ q = v j * v j ^ (q - 1) := by
                  conv_lhs => rw [← Nat.add_sub_of_le hq, pow_add, pow_one]
                rw [hpow_v, inv_pow]; field_simp [hvj]
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
              congr 1
              exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦
                le_antisymm (by simpa [Jpos] using hj) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [hsum_v]
            have hpow_W : W ^ q = W * W ^ (q - 1) := by
              conv_lhs => rw [← Nat.add_sub_of_le hq, pow_add, pow_one]
            rw [hpow_W]; ring
        _ ≤ Cq ^ 2 * (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hW_le q) (sq_nonneg Cq)
  have hcard : ((Finset.univ : Finset (Finset ι)).card : ℝ) = 2 ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_finset]; push_cast; rfl
  have h2pos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hpt (x : ι → ℂ) :
      ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j‖ ^ (2 * q) ≤
        (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖ ^ (2 * q)) := by
    rw [offDiagQuadForm_eq_avg_powerset]
    have hnorm : ‖((4 : ℝ) : ℂ) * ((2 ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ S : Finset ι, Y S x‖ ≤
        4 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_inv, Complex.norm_real, Real.norm_of_nonneg h2pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (by positivity)
    have hconv := (convexOn_pow (2 * q)).map_sum_le (t := (Finset.univ : Finset (Finset ι)))
      (w := fun _ ↦ (2 ^ Fintype.card ι : ℝ)⁻¹) (p := fun S ↦ ‖Y S x‖)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ h2pos.ne'])
      (fun _ _ ↦ norm_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    calc ‖((4 : ℝ) : ℂ) * ((2 ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ S : Finset ι, Y S x‖ ^ (2 * q)
        ≤ (4 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖)) ^ (2 * q) :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm (2 * q)
      _ = (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖) ^ (2 * q) :=
          mul_pow _ _ _
      _ ≤ (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖ ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
  have hY_sum_int : Integrable (fun x : ι → ℂ ↦
      (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖ ^ (2 * q)))
      (Measure.pi ν) :=
    ((integrable_finsetSum _ fun S _ ↦ (hY_all S).1).const_mul _).const_mul _
  have hlhs_int : Integrable (fun x : ι → ℂ ↦
      ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j‖ ^ (2 * q))
      (Measure.pi ν) :=
    hY_sum_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt x)
  calc ∫ x : ι → ℂ,
          ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j‖ ^ (2 * q)
          ∂(Measure.pi ν)
      ≤ ∫ x : ι → ℂ,
          (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ S : Finset ι, ‖Y S x‖ ^ (2 * q))
          ∂(Measure.pi ν) := integral_mono hlhs_int hY_sum_int hpt
    _ = (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ *
          ∑ S : Finset ι, ∫ x : ι → ℂ, ‖Y S x‖ ^ (2 * q) ∂(Measure.pi ν)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun S _ ↦ (hY_all S).1]
    _ ≤ (4 : ℝ) ^ (2 * q) * ((2 ^ Fintype.card ι : ℝ)⁻¹ *
          ∑ _S : Finset ι,
            Cq ^ 2 * (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ ↦ (hY_all S).2) (by positivity)) (by positivity)
    _ = (4 : ℝ) ^ (2 * q) * Cq ^ 2 *
          (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, ← mul_assoc,
          mul_assoc ((4 : ℝ) ^ (2 * q)), inv_mul_cancel₀ h2pos.ne', mul_one]; ring

/-- `L^{2q}` moment bound for off-diagonal quadratic forms in independent centered complex random
variables. -/
theorem bbp_int_offDiagQF_pow2m_le [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℂ} {q : ℕ} (hq : 1 ≤ q) {M : ℝ}
    (hM : 1 ≤ M) (hind : iIndepFun ξ P) (hmem : ∀ j, MemLp (ξ j) ((2 * q : ℕ) : ℝ≥0∞) P)
    (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 2 * q → ∫ ω, ‖ξ j ω‖ ^ r ∂P ≤ M)
    (B : ι → ι → ℂ) :
    ∫ ω, ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (ξ i ω) * ξ j ω‖ ^ (2 * q)
        ∂P ≤
      (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2 *
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2) ^ q := by
  have hae (j : ι) : AEMeasurable (ξ j) P := (hmem j).aestronglyMeasurable.aemeasurable
  have hmap : P.map (fun ω j ↦ ξ j ω) = Measure.pi (fun j ↦ P.map (ξ j)) :=
    hind.map_fun_eq_pi_map hae
  have hprob : ∀ j, IsProbabilityMeasure (P.map (ξ j)) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hae j)).mpr inferInstance
  have hcont : Continuous (fun x : ι → ℂ ↦
      ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (x i) * x j‖ ^ (2 * q)) := by
    fun_prop
  have hpush : ∫ ω, ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        B i j * star (ξ i ω) * ξ j ω‖ ^ (2 * q) ∂P =
      ∫ x : ι → ℂ, ‖∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        B i j * star (x i) * x j‖ ^ (2 * q) ∂(Measure.pi fun j ↦ P.map (ξ j)) := by
    rw [← hmap, integral_map (AEMeasurable.of_eval hae) hcont.aestronglyMeasurable]
  rw [hpush]
  refine integral_norm_offDiagQuadForm_pow_two_mul_le_pi hq hM (fun j ↦ ?_) (fun j r hr1 hr2 ↦ ?_) B
  · change ∫ z : ℂ, id z ∂(P.map (ξ j)) = 0
    rw [integral_map (hae j) continuous_id.aestronglyMeasurable]; exact hmean j
  · have hmem_r : MemLp (ξ j) (r : ℕ) P := (hmem j).mono_exponent (by exact_mod_cast hr2)
    have hcont_r : Continuous (fun z : ℂ ↦ ‖z‖ ^ r) := by fun_prop
    refine ⟨?_, ?_⟩
    · rw [integrable_map_measure hcont_r.aestronglyMeasurable (hae j)]
      exact hmem_r.integrable_norm_pow'
    · rw [integral_map (hae j) hcont_r.aestronglyMeasurable]; exact hmom j r hr1 hr2

/-- Combined `L^{2q}` moment bound for the full centered quadratic form
`∑ i, ∑ j, B i j * star (ξ i ω) * ξ j ω - v * ∑ i, B i i`. -/
theorem integral_norm_centeredQuadForm_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℂ} {q : ℕ} (hq : 1 ≤ q) {v M : ℝ}
    (hv : 0 ≤ v) (hM : 1 ≤ M) (hind : iIndepFun ξ P)
    (hmem : ∀ j, MemLp (ξ j) ((4 * q : ℕ) : ℝ≥0∞) P)
    (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0) (hvar : ∀ j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂P = v)
    (hmom : ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 4 * q → ∫ ω, ‖ξ j ω‖ ^ r ∂P ≤ M)
    (B : ι → ι → ℂ) :
    ∫ ω, ‖(∑ i : ι, ∑ j : ι, B i j * star (ξ i ω) * ξ j ω) - (v : ℂ) * ∑ i : ι, B i i‖ ^ (2 * q)
        ∂P ≤
      (2 : ℝ) ^ (2 * q) *
        ((q : ℝ) ^ (2 * q) * (2 ^ (2 * q) * (M + v ^ (2 * q) + 1)) ^ q +
          (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2) *
        (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) ^ q := by
  classical
  let D (ω : Ω) : ℂ := ∑ i : ι, B i i * (((‖ξ i ω‖ ^ 2 - v : ℝ) : ℂ))
  let O (ω : Ω) : ℂ :=
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (ξ i ω) * ξ j ω
  have hsplit (ω : Ω) :
      (∑ i : ι, ∑ j : ι, B i j * star (ξ i ω) * ξ j ω) - (v : ℂ) * ∑ i : ι, B i i = D ω + O ω := by
    have hdiag (i : ι) : ∑ j : ι, B i j * star (ξ i ω) * ξ j ω =
        B i i * (((‖ξ i ω‖ ^ 2 : ℝ) : ℂ)) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), B i j * star (ξ i ω) * ξ j ω := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ B i j * star (ξ i ω) * ξ j ω)
        (Finset.mem_univ i)
      rw [← h1]
      have hfilt : Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by ext j; simp
      rw [hfilt]; congr 1
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    simp_rw [hdiag, Finset.sum_add_distrib]
    dsimp only [D, O]
    rw [Finset.mul_sum, add_sub_right_comm]
    congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hmem2q : ∀ j, MemLp (ξ j) ((2 * q : ℕ) : ℝ≥0∞) P := fun j ↦
    (hmem j).mono_exponent (by exact_mod_cast (show 2 * q ≤ 4 * q by omega))
  have hD_mem : MemLp D ((2 * q : ℕ) : ℝ≥0∞) P := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have haesm : AEStronglyMeasurable (fun ω ↦ B i i * (((‖ξ i ω‖ ^ 2 - v : ℝ) : ℂ))) P :=
      (continuous_const.mul (continuous_ofReal.comp ((continuous_norm.pow 2).sub
        continuous_const))).comp_aestronglyMeasurable (hmem i).aestronglyMeasurable
    refine (memLp_nat_iff_integrable_norm_pow (by omega)).mpr ⟨haesm, ?_⟩
    have h4q : Integrable (fun ω ↦ ‖ξ i ω‖ ^ (4 * q)) P := (hmem i).integrable_norm_pow'
    refine (((h4q.add (integrable_const (v ^ (2 * q)))).const_mul ((2 : ℝ) ^ (2 * q))).const_mul
      (‖B i i‖ ^ (2 * q))).mono' (haesm.norm.pow _) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have hsub : |‖ξ i ω‖ ^ 2 - v| ≤ ‖ξ i ω‖ ^ 2 + v :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hv])
    have h2 := add_pow_le_two_pow_mul (sq_nonneg ‖ξ i ω‖) hv (2 * q)
    rw [← pow_mul, show 2 * (2 * q) = 4 * q by ring] at h2
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hsub (2 * q)).trans h2)
      (pow_nonneg (norm_nonneg _) _)
  have hO_mem : MemLp O ((2 * q : ℕ) : ℝ≥0∞) P := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ ?_
    have haesm : AEStronglyMeasurable (fun ω ↦ B i j * star (ξ i ω) * ξ j ω) P :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (hmem i).aestronglyMeasurable).const_mul (B i j)).mul (hmem j).aestronglyMeasurable
    refine (memLp_nat_iff_integrable_norm_pow (by omega)).mpr ⟨haesm, ?_⟩
    have hi4 : Integrable (fun ω ↦ ‖ξ i ω‖ ^ (4 * q)) P := (hmem i).integrable_norm_pow'
    have hj4 : Integrable (fun ω ↦ ‖ξ j ω‖ ^ (4 * q)) P := (hmem j).integrable_norm_pow'
    refine ((hi4.add hj4).const_mul (‖B i j‖ ^ (2 * q))).mono' (haesm.norm.pow _)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_mul, norm_mul, norm_star,
      mul_pow, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    dsimp only [Pi.add_apply]
    have hsq := sq_nonneg (‖ξ i ω‖ ^ (2 * q) - ‖ξ j ω‖ ^ (2 * q))
    have hi_sq : (‖ξ i ω‖ ^ (2 * q)) ^ 2 = ‖ξ i ω‖ ^ (4 * q) := by
      rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
    have hj_sq : (‖ξ j ω‖ ^ (2 * q)) ^ 2 = ‖ξ j ω‖ ^ (4 * q) := by
      rw [← pow_mul, show 2 * q * 2 = 4 * q by ring]
    nlinarith
  have hD_int : Integrable (fun ω ↦ ‖D ω‖ ^ (2 * q)) P := hD_mem.integrable_norm_pow'
  have hO_int : Integrable (fun ω ↦ ‖O ω‖ ^ (2 * q)) P := hO_mem.integrable_norm_pow'
  have hDO_int : Integrable (fun ω ↦ ‖D ω + O ω‖ ^ (2 * q)) P :=
    (hD_mem.add hO_mem).integrable_norm_pow'
  have hpt (ω : Ω) : ‖D ω + O ω‖ ^ (2 * q) ≤ 2 ^ (2 * q) * (‖D ω‖ ^ (2 * q) + ‖O ω‖ ^ (2 * q)) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) (2 * q)).trans
      (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (2 * q))
  have hD_bd := integral_norm_sum_diag_sq_sub_pow_two_mul_le hq hv hM hind hmem hvar hmom
    (fun i ↦ B i i)
  have hO_bd := bbp_int_offDiagQF_pow2m_le hq hM hind hmem2q hmean
    (fun j r hr1 hr2 ↦ hmom j r hr1 (by omega)) B
  have hdiag_le : ∑ i : ι, ‖B i i‖ ^ 2 ≤ ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun j ↦ ‖B i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hoff_le : ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), ‖B i j‖ ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  simp_rw [hsplit]
  calc ∫ ω, ‖D ω + O ω‖ ^ (2 * q) ∂P
      ≤ ∫ ω, 2 ^ (2 * q) * (‖D ω‖ ^ (2 * q) + ‖O ω‖ ^ (2 * q)) ∂P :=
        integral_mono hDO_int ((hD_int.add hO_int).const_mul _) hpt
    _ = 2 ^ (2 * q) * (∫ ω, ‖D ω‖ ^ (2 * q) ∂P + ∫ ω, ‖O ω‖ ^ (2 * q) ∂P) := by
        rw [integral_const_mul, integral_add hD_int hO_int]
    _ ≤ 2 ^ (2 * q) *
          ((q : ℝ) ^ (2 * q) * (2 ^ (2 * q) * (M + v ^ (2 * q) + 1)) ^ q *
              (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) ^ q +
            (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2 *
              (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact hD_bd.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdiag_le q) (by positivity))
        · exact hO_bd.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              hoff_le q) (by positivity))
    _ = _ := by ring

end HighMomentPi

section MarkovAndRowAvg

/-- Markov tail inequality from an `L^m` norm moment bound: for `0 < t`,
`P.real {ω | t ≤ ‖f ω‖} ≤ (∫ ω, ‖f ω‖ ^ m ∂P) / t ^ m`. -/
theorem measureReal_ge_le_of_integral_norm_pow_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → E} {m : ℕ}
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ m) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ ‖f ω‖} ≤ (∫ ω, ‖f ω‖ ^ m ∂P) / t ^ m := by
  have hsub : {ω | t ≤ ‖f ω‖} ⊆ {ω | t ^ m ≤ ‖f ω‖ ^ m} := fun ω hω ↦
    pow_le_pow_left₀ ht.le hω m
  have h1 := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
    pow_nonneg (norm_nonneg (f ω)) m) hint (t ^ m)
  rw [le_div_iff₀' (pow_pos ht m)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg ht.le m)).trans h1

/-- Product-measure row expectation `E_i[f](X)`: integrates out row `i` of `X` against `μ i`. -/
def rowAvg {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α) (i : Fin p)
    (f : (Fin p → α) → ℂ) (X : Fin p → α) : ℂ :=
  ∫ r, f (Function.update X i r) ∂(μ i)

/-- Definitional expansion of `ProbabilityTheory.rowAvg`. -/
theorem rowAvg_def {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α) (i : Fin p)
    (f : (Fin p → α) → ℂ) (X : Fin p → α) :
    rowAvg μ i f X = ∫ r, f (Function.update X i r) ∂(μ i) := (rfl)

/-- Product-measure row fluctuation `Q_i[f](X) = f(X) - E_i[f](X)`. -/
def bbpRFlct {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α) (i : Fin p)
    (f : (Fin p → α) → ℂ) (X : Fin p → α) : ℂ :=
  f X - rowAvg μ i f X

/-- Definitional expansion of `ProbabilityTheory.bbpRFlct`. -/
theorem bbpRFlct_def {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α) (i : Fin p)
    (f : (Fin p → α) → ℂ) (X : Fin p → α) :
    bbpRFlct μ i f X = f X - rowAvg μ i f X := (rfl)

/-- `rowAvg μ i f` does not depend on row `i`. -/
theorem rowAvg_update_self {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    (i : Fin p) (f : (Fin p → α) → ℂ) (X : Fin p → α) (r : α) :
    rowAvg μ i f (Function.update X i r) = rowAvg μ i f X := by
  simp only [rowAvg_def, Function.update_idem]

/-- `E_i[Q_i[f]] = 0` whenever row `i` of `f` is integrable. -/
theorem rowAvg_rowFluct_eq_zero {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (i : Fin p) (f : (Fin p → α) → ℂ) (X : Fin p → α)
    (hint : Integrable (fun r ↦ f (Function.update X i r)) (μ i)) :
    rowAvg μ i (bbpRFlct μ i f) X = 0 := by
  have heq : (fun r ↦ bbpRFlct μ i f (Function.update X i r)) =
      fun r ↦ f (Function.update X i r) - rowAvg μ i f X := by
    ext r; rw [bbpRFlct_def, rowAvg_update_self]
  rw [rowAvg_def, heq, integral_sub hint (integrable_const _), integral_const]
  simp [rowAvg_def]

/-- If `f` does not depend on row `i`, then `rowAvg μ i f X = f X`. -/
theorem rowAvg_of_indep {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (i : Fin p) (f : (Fin p → α) → ℂ) (X : Fin p → α)
    (hind : ∀ r, f (Function.update X i r) = f X) :
    rowAvg μ i f X = f X := by
  simp [rowAvg_def, hind]

/-- Pull-out property: if `g` does not depend on row `i`, then
`rowAvg μ i (fun X ↦ g X * f X) X = g X * rowAvg μ i f X`. -/
theorem rowAvg_mul_of_indep_left {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    (i : Fin p) (g f : (Fin p → α) → ℂ) (X : Fin p → α)
    (hg : ∀ r, g (Function.update X i r) = g X) :
    rowAvg μ i (fun Y ↦ g Y * f Y) X = g X * rowAvg μ i f X := by
  simp only [rowAvg_def, hg, integral_const_mul]

/-- Fubini theorem for `rowAvg` on `Measure.pi μ`:
`∫ X, rowAvg μ i f X ∂(Measure.pi μ) = ∫ X, f X ∂(Measure.pi μ)`. -/
theorem integral_rowAvg_eq {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (i : Fin p) {f : (Fin p → α) → ℂ}
    (hf : Integrable f (Measure.pi μ)) :
    ∫ X, rowAvg μ i f X ∂(Measure.pi μ) = ∫ X, f X ∂(Measure.pi μ) := by
  have hmp : MeasurePreserving (fun q : (Fin p → α) × α ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
    TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ α) μ i
  have hf_prod : Integrable (fun q : (Fin p → α) × α ↦ f (Function.update q.1 i q.2))
      ((Measure.pi μ).prod (μ i)) := hmp.integrable_comp_of_integrable hf
  calc ∫ X, rowAvg μ i f X ∂(Measure.pi μ)
      = ∫ X, ∫ r, f (Function.update X i r) ∂(μ i) ∂(Measure.pi μ) := rfl
    _ = ∫ q : (Fin p → α) × α, f (Function.update q.1 i q.2) ∂((Measure.pi μ).prod (μ i)) :=
        (integral_prod _ hf_prod).symm
    _ = ∫ X, f X ∂(Measure.pi μ) := by
        have h := integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
        rw [hmp.map_eq] at h; exact h.symm

/-- `L^m` contraction for `rowAvg`: for `1 ≤ m`,
`∫ X, ‖rowAvg μ i f X‖ ^ m ∂(Measure.pi μ) ≤ ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ)`. -/
theorem integral_norm_rowAvg_pow_le {p : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin p → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (i : Fin p) {f : (Fin p → α) → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : MemLp f (m : ℕ) (Measure.pi μ)) :
    Integrable (fun X ↦ ‖rowAvg μ i f X‖ ^ m) (Measure.pi μ) ∧
      ∫ X, ‖rowAvg μ i f X‖ ^ m ∂(Measure.pi μ) ≤ ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) := by
  have hmp : MeasurePreserving (fun q : (Fin p → α) × α ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
    TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ α) μ i
  have hf1 : Integrable f (Measure.pi μ) :=
    memLp_one_iff_integrable.mp (hf.mono_exponent (by exact_mod_cast hm))
  have hf_prod : Integrable (fun q : (Fin p → α) × α ↦ f (Function.update q.1 i q.2))
      ((Measure.pi μ).prod (μ i)) := hmp.integrable_comp_of_integrable hf1
  have hnorm_int : Integrable (fun X ↦ ‖f X‖ ^ m) (Measure.pi μ) := hf.integrable_norm_pow'
  have hprod_int : Integrable (fun q : (Fin p → α) × α ↦ ‖f (Function.update q.1 i q.2)‖ ^ m)
      ((Measure.pi μ).prod (μ i)) := hmp.integrable_comp_of_integrable hnorm_int
  have hpt : ∀ᵐ X ∂(Measure.pi μ),
      ‖rowAvg μ i f X‖ ^ m ≤ ∫ r, ‖f (Function.update X i r)‖ ^ m ∂(μ i) := by
    filter_upwards [hf_prod.prod_right_ae, hprod_int.prod_right_ae] with X hX1 hXm
    have h1 : ‖rowAvg μ i f X‖ ≤ ∫ r, ‖f (Function.update X i r)‖ ∂(μ i) :=
      norm_integral_le_integral_norm _
    have hjen : (∫ r, ‖f (Function.update X i r)‖ ∂(μ i)) ^ m ≤
        ∫ r, ‖f (Function.update X i r)‖ ^ m ∂(μ i) :=
      ConvexOn.map_integral_le (convexOn_pow m) (continuousOn_pow m) isClosed_Ici
        (ae_of_all _ fun _ ↦ norm_nonneg _) hX1.norm hXm
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 m).trans hjen
  have hdom_int : Integrable (fun X ↦ ∫ r, ‖f (Function.update X i r)‖ ^ m ∂(μ i)) (Measure.pi μ) :=
    hprod_int.integral_prod_left
  have haesm : AEStronglyMeasurable (rowAvg μ i f) (Measure.pi μ) :=
    hf_prod.aestronglyMeasurable.integral_prod_right'
  have hint : Integrable (fun X ↦ ‖rowAvg μ i f X‖ ^ m) (Measure.pi μ) :=
    hdom_int.mono' (haesm.norm.pow m) (by
      filter_upwards [hpt] with X hX
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hX)
  refine ⟨hint, ?_⟩
  calc ∫ X, ‖rowAvg μ i f X‖ ^ m ∂(Measure.pi μ)
      ≤ ∫ X, ∫ r, ‖f (Function.update X i r)‖ ^ m ∂(μ i) ∂(Measure.pi μ) :=
        integral_mono_ae hint hdom_int hpt
    _ = ∫ q : (Fin p → α) × α, ‖f (Function.update q.1 i q.2)‖ ^ m ∂((Measure.pi μ).prod (μ i)) :=
        (integral_prod _ hprod_int).symm
    _ = ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) := by
        have h := integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hnorm_int.aestronglyMeasurable)
        rw [hmp.map_eq] at h; exact h.symm

/-- `L^m` bound for `bbpRFlct`: for `1 ≤ m`,
`∫ X, ‖bbpRFlct μ i f X‖ ^ m ∂(Measure.pi μ) ≤ 2 ^ (m + 1) * ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ)`. -/
theorem integral_norm_rowFluct_pow_le {p : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin p → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (i : Fin p) {f : (Fin p → α) → ℂ}
    {m : ℕ} (hm : 1 ≤ m) (hf : MemLp f (m : ℕ) (Measure.pi μ)) :
    Integrable (fun X ↦ ‖bbpRFlct μ i f X‖ ^ m) (Measure.pi μ) ∧
      ∫ X, ‖bbpRFlct μ i f X‖ ^ m ∂(Measure.pi μ) ≤
        (2 : ℝ) ^ (m + 1) * ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) := by
  obtain ⟨havg_int, havg_le⟩ := integral_norm_rowAvg_pow_le μ i hm hf
  have hnorm_int : Integrable (fun X ↦ ‖f X‖ ^ m) (Measure.pi μ) := hf.integrable_norm_pow'
  have hmp : MeasurePreserving (fun q : (Fin p → α) × α ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
    TauCeti.measurePreserving_update_prod_pi (α := fun _ : Fin p ↦ α) μ i
  have hf1 : Integrable f (Measure.pi μ) :=
    memLp_one_iff_integrable.mp (hf.mono_exponent (by exact_mod_cast hm))
  have haesm_avg : AEStronglyMeasurable (rowAvg μ i f) (Measure.pi μ) :=
    (hmp.integrable_comp_of_integrable hf1).aestronglyMeasurable.integral_prod_right'
  have hpt (X : Fin p → α) :
      ‖bbpRFlct μ i f X‖ ^ m ≤ (2 : ℝ) ^ m * (‖f X‖ ^ m + ‖rowAvg μ i f X‖ ^ m) := by
    rw [bbpRFlct_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) m).trans
      (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) m)
  have hint : Integrable (fun X ↦ ‖bbpRFlct μ i f X‖ ^ m) (Measure.pi μ) :=
    ((hnorm_int.add havg_int).const_mul _).mono'
      ((hf.aestronglyMeasurable.sub haesm_avg).norm.pow m)
      (ae_of_all _ fun X ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt X)
  refine ⟨hint, ?_⟩
  calc ∫ X, ‖bbpRFlct μ i f X‖ ^ m ∂(Measure.pi μ)
      ≤ ∫ X, (2 : ℝ) ^ m * (‖f X‖ ^ m + ‖rowAvg μ i f X‖ ^ m) ∂(Measure.pi μ) :=
        integral_mono hint ((hnorm_int.add havg_int).const_mul _) hpt
    _ = (2 : ℝ) ^ m *
          (∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) + ∫ X, ‖rowAvg μ i f X‖ ^ m ∂(Measure.pi μ)) := by
        rw [integral_const_mul, integral_add hnorm_int havg_int]
    _ ≤ (2 : ℝ) ^ m * (∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) + ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right havg_le _) (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * ∫ X, ‖f X‖ ^ m ∂(Measure.pi μ) := by rw [pow_succ]; ring

end MarkovAndRowAvg

end ProbabilityTheory
