module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Tactic

/-!
# Mahler Measure, Weil Absolute Logarithmic Height, and Siegel's Lemma Over Number Fields

This module develops the Diophantine geometry foundations for linear forms in logarithms:

1. **Mahler measure and polynomial height inequalities**: the ℓ¹-length `polyLength`, the
   ℓ∞-height `polyHeight`, Jensen's factorization formula for `Polynomial.mahlerMeasure`,
   coefficient and length bounds (`M(P) ≤ L(P) ≤ 2^d M(P)`), and integrality lower bounds.
2. **Weil absolute logarithmic height on number fields**: `weilHeight α = logHeight₁ α / [K : ℚ]`
   and its arithmetic properties (nonnegativity, inversion, powers, products, sums, rational
   and algebraic-integer bounds).
3. **Liouville's fundamental inequality and Northcott's finiteness theorem**: archimedean
   lower bounds for nonzero algebraic numbers and integer polynomial values in terms of the
   Weil height, together with finiteness of elements of bounded height in a number field.
4. **Siegel's lemma over `ℤ` and over number fields**: Dirichlet pigeonhole bounds for
   homogeneous integer linear systems and integral-basis descent to number fields producing
   small-height nonzero solutions.
5. **Modified logarithmic heights**: `A(α, log α) = max(D · h(α), ‖log α‖, 0.16)`, basic
   positivity/monotonicity/subadditivity estimates, and the corresponding Liouville lower bound.
-/

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel

open scoped Polynomial NumberField
open Polynomial Real

/-! ### Section 1: Mahler Measure and Polynomial Height Bounds -/

/-- The ℓ¹-length of a complex polynomial `p`, defined as `∑ i, ‖p.coeff i‖`. -/
noncomputable def polyLength (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

/-- The ℓ∞-height (naive height) of a complex polynomial `p`, defined as `max_i ‖p.coeff i‖`. -/
noncomputable def polyHeight (p : ℂ[X]) : ℝ :=
  ((p.support.sup fun i => ‖p.coeff i‖₊ : NNReal) : ℝ)

lemma polyLength_zero : polyLength 0 = 0 := by
  simp [polyLength]

lemma polyHeight_zero : polyHeight 0 = 0 := by
  simp [polyHeight]

lemma polyLength_nonneg (p : ℂ[X]) : 0 ≤ polyLength p := by
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma polyHeight_nonneg (p : ℂ[X]) : 0 ≤ polyHeight p := by
  exact NNReal.coe_nonneg _

lemma norm_coeff_le_polyHeight (p : ℂ[X]) (i : ℕ) : ‖p.coeff i‖ ≤ polyHeight p := by
  by_cases hi : i ∈ p.support
  · exact_mod_cast Finset.le_sup (f := fun j => ‖p.coeff j‖₊) hi
  · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
    exact polyHeight_nonneg p

lemma polyHeight_le_polyLength (p : ℂ[X]) : polyHeight p ≤ polyLength p := by
  rw [polyHeight, polyLength]
  have h : (p.support.sup fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ p.support, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f
        := fun j => ‖p.coeff j‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.mpr h

lemma polyLength_le_natDegree_add_one_mul_polyHeight (p : ℂ[X]) :
    polyLength p ≤ (p.natDegree + 1 : ℝ) * polyHeight p := by
  have hcard : p.support.card ≤ p.natDegree + 1 := by
    calc
      p.support.card ≤ (Finset.range (p.natDegree + 1)).card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le
          (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))
      _ = p.natDegree + 1 := Finset.card_range _
  calc
    polyLength p = ∑ i ∈ p.support, ‖p.coeff i‖ := rfl
    _ ≤ ∑ _i ∈ p.support, polyHeight p :=
      Finset.sum_le_sum fun i _ => norm_coeff_le_polyHeight p i
    _ = (p.support.card : ℝ) * polyHeight p := by simp
    _ ≤ (p.natDegree + 1 : ℝ) * polyHeight p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (polyHeight_nonneg p)

lemma polyLength_mul_le (p q : ℂ[X]) :
    polyLength (p * q) ≤ polyLength p * polyLength q := by
  unfold polyLength
  set S := (p.support ×ˢ q.support).image (fun x : ℕ × ℕ => x.1 + x.2)
  have hsub : (p * q).support ⊆ S := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hk
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    refine Finset.mem_image.mpr ⟨x, Finset.mem_product.mpr ?_, Finset.mem_antidiagonal.mp hx⟩
    exact ⟨Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
      Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩
  calc
    ∑ k ∈ (p * q).support, ‖(p * q).coeff k‖
      ≤ ∑ k ∈ S, ‖(p * q).coeff k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ k ∈ S, ∑ x ∈ (p.support ×ˢ q.support).filter (fun x => x.1 + x.2 = k),
          ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Polynomial.coeff_mul]
        calc
          ‖∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2‖
            ≤ ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1 * q.coeff x.2‖ := norm_sum_le _ _
          _ = ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
              simp only [norm_mul]
          _ = ∑ x ∈ (p.support ×ˢ q.support).filter (fun x => x.1 + x.2 = k),
                ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
              symm
              refine Finset.sum_subset ?_ ?_
              · intro x hx
                exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
              · intro x hx hnot
                have hadd : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
                have hnotprod : x ∉ p.support ×ˢ q.support := fun h =>
                  hnot (Finset.mem_filter.mpr ⟨h, hadd⟩)
                rw [Finset.mem_product, not_and_or] at hnotprod
                rcases hnotprod with h1 | h2
                · simp [Polynomial.notMem_support_iff.mp h1]
                · simp [Polynomial.notMem_support_iff.mp h2]
    _ = ∑ x ∈ p.support ×ˢ q.support, ‖p.coeff x.1‖ * ‖q.coeff x.2‖ :=
        Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem _ hx) _
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, ‖p.coeff i‖ * ‖q.coeff j‖ :=
        Finset.sum_product _ _ _
    _ = (∑ i ∈ p.support, ‖p.coeff i‖) * (∑ j ∈ q.support, ‖q.coeff j‖) :=
        (Finset.sum_mul_sum _ _ _ _).symm

lemma mahlerMeasure_linear_factor (z : ℂ) :
    (X - C z).mahlerMeasure = max 1 ‖z‖ := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  simp

/-- Jensen's factorization formula: the Mahler measure of a nonzero complex polynomial equals
the modulus of its leading coefficient times the product of `max 1 ‖z‖` over its roots. -/
theorem mahlerMeasure_eq_leadingCoeff_mul_prod_roots {p : ℂ[X]} (_hp : p ≠ 0) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ * (p.roots.map fun z => max 1 ‖z‖).prod := by
  exact Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots p

lemma mahlerMeasure_pos_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : 0 < p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots hp]
  apply mul_pos
  · exact norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  · apply Multiset.prod_pos
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, -, rfl⟩
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)

/-- Every coefficient of `p` is bounded by `C(deg p, k) · M(p)`. -/
lemma norm_coeff_le_choose_mul_mahlerMeasure (p : ℂ[X]) (k : ℕ) :
    ‖p.coeff k‖ ≤ (p.natDegree.choose k : ℝ) * p.mahlerMeasure := by
  exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure k p

/-- The ℓ¹-length of a complex polynomial is bounded by `2^(deg p) · M(p)`. -/
theorem polyLength_le_two_pow_mul_mahlerMeasure (p : ℂ[X]) :
    polyLength p ≤ (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
  calc polyLength p
      = ∑ i ∈ p.support, ‖p.coeff i‖ := rfl
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => norm_nonneg _)
        exact Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
          Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), (p.natDegree.choose i : ℝ) * p.mahlerMeasure :=
        Finset.sum_le_sum fun i _ => norm_coeff_le_choose_mul_mahlerMeasure p i
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), (p.natDegree.choose i : ℝ)) * p.mahlerMeasure := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
        congr 1
        norm_cast
        exact Nat.sum_range_choose p.natDegree

/-- The Mahler measure of a nonzero complex polynomial is at most its ℓ¹-length. -/
theorem mahlerMeasure_le_polyLength {p : ℂ[X]} (hp : p ≠ 0) :
    p.mahlerMeasure ≤ polyLength p := by
  have hLpos : 0 < polyLength p := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hp
    have hpos : 0 < ‖p.coeff i‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp hi)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => norm_nonneg (p.coeff j)) hi)
  set c : ℝ := (polyLength p)⁻¹
  have hc : 0 < c := inv_pos.mpr hLpos
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  set q : ℂ[X] := C (c : ℂ) * p
  have hq : q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hp
  have hlog : q.logMahlerMeasure ≤ 0 := by
    rw [Polynomial.logMahlerMeasure, circleAverage, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    rw [neg_nonneg]
    refine Real.log_nonpos (norm_nonneg _) ?_
    have hnorm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
    have heval : ‖p.eval (circleMap 0 1 θ)‖ ≤ polyLength p := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, polyLength]
      calc ‖∑ i ∈ p.support, p.coeff i * (circleMap 0 1 θ) ^ i‖
          ≤ ∑ i ∈ p.support, ‖p.coeff i * (circleMap 0 1 θ) ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ p.support, ‖p.coeff i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_pow, hnorm, one_pow, mul_one]
    calc ‖q.eval (circleMap 0 1 θ)‖
        = ‖(c : ℂ) * p.eval (circleMap 0 1 θ)‖ := by simp [q]
      _ = c * ‖p.eval (circleMap 0 1 θ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      _ ≤ c * polyLength p := mul_le_mul_of_nonneg_left heval hc.le
      _ = 1 := inv_mul_cancel₀ hLpos.ne'
  have hq_le : q.mahlerMeasure ≤ 1 := by
    have : q.mahlerMeasure = Real.exp q.logMahlerMeasure := by
      simp [Polynomial.mahlerMeasure, hq]
    rw [this]
    exact Real.exp_le_one_iff.mpr hlog
  have hq_mm : q.mahlerMeasure = c * p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots hq,
      mahlerMeasure_eq_leadingCoeff_mul_prod_roots hp]
    have hlc : q.leadingCoeff = (c : ℂ) * p.leadingCoeff := by
      exact Polynomial.leadingCoeff_C_mul_of_isUnit hc0.isUnit p
    have hroots : q.roots = p.roots := by
      simp [q, Polynomial.roots_C_mul p hc0]
    rw [hlc, hroots, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_assoc]
  rw [hq_mm] at hq_le
  calc p.mahlerMeasure
      = polyLength p * (c * p.mahlerMeasure) := by
          simp only [c]
          field_simp [hLpos.ne']
    _ ≤ polyLength p * 1 := mul_le_mul_of_nonneg_left hq_le hLpos.le
    _ = polyLength p := mul_one _

lemma mahlerMeasure_le_natDegree_add_one_mul_polyHeight {p : ℂ[X]} (hp : p ≠ 0) :
    p.mahlerMeasure ≤ (p.natDegree + 1 : ℝ) * polyHeight p := by
  exact (mahlerMeasure_le_polyLength hp).trans
    (polyLength_le_natDegree_add_one_mul_polyHeight p)

lemma one_le_mahlerMeasure_of_intPoly {p : ℤ[X]} (hp : p ≠ 0) :
    1 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hq : p.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    exact hp (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots hq]
  have h1 : (1 : ℝ) ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    simp only [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have h2 : (1 : ℝ) ≤ ((p.map (Int.castRingHom ℂ)).roots.map fun z => max 1 ‖z‖).prod := by
    induction (p.map (Int.castRingHom ℂ)).roots using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖z‖) ih
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-! ### Section 2: Weil Absolute Logarithmic Height on Number Fields -/

section WeilHeight

variable {K : Type*} [Field K] [NumberField K]

/-- The Weil absolute logarithmic height `h(α) = (1 / [K : ℚ]) · Height.logHeight₁ α`
of an element `α` in a number field `K`. -/
noncomputable def weilHeight (α : K) : ℝ :=
  Height.logHeight₁ α / (Module.finrank ℚ K : ℝ)

lemma weilHeight_def (α : K) :
    weilHeight α = Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) :=
  rfl

lemma finrank_mul_weilHeight (α : K) :
    (Module.finrank ℚ K : ℝ) * weilHeight α = Height.logHeight₁ α := by
  have hD : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  unfold weilHeight
  field_simp [hD]

lemma weilHeight_nonneg (α : K) : 0 ≤ weilHeight α := by
  rw [weilHeight_def, Height.logHeight₁_eq_log_mulHeight₁]
  exact div_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ α)) (Nat.cast_nonneg _)

lemma weilHeight_zero : weilHeight (0 : K) = 0 := by
  simp [weilHeight, Height.logHeight₁_zero]

lemma weilHeight_one : weilHeight (1 : K) = 0 := by
  simp [weilHeight, Height.logHeight₁_one]

lemma weilHeight_inv (α : K) : weilHeight α⁻¹ = weilHeight α := by
  simp [weilHeight, Height.logHeight₁_inv]

lemma weilHeight_neg (α : K) : weilHeight (-α) = weilHeight α := by
  simp [weilHeight, Height.logHeight₁_neg]

lemma weilHeight_pow (α : K) (n : ℕ) :
    weilHeight (α ^ n) = (n : ℝ) * weilHeight α := by
  rw [weilHeight, weilHeight, Height.logHeight₁_pow]
  ring

lemma weilHeight_zpow {α : K} (_hα : α ≠ 0) (k : ℤ) :
    weilHeight (α ^ k) = (|k| : ℝ) * weilHeight α := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, weilHeight_pow]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
  | negSucc n =>
    rw [zpow_negSucc, weilHeight_inv, weilHeight_pow, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (by positivity)]

lemma weilHeight_mul_le (α β : K) :
    weilHeight (α * β) ≤ weilHeight α + weilHeight β := by
  rw [weilHeight, weilHeight, weilHeight, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le α β) (Nat.cast_nonneg _)

lemma weilHeight_div_le (α β : K) :
    weilHeight (α / β) ≤ weilHeight α + weilHeight β := by
  rw [div_eq_mul_inv]
  exact (weilHeight_mul_le α β⁻¹).trans_eq (by rw [weilHeight_inv])

lemma weilHeight_prod_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    weilHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, weilHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [weilHeight_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (weilHeight_mul_le (f a) (∏ i ∈ s, f i)).trans (by linarith)

/-- Subadditivity of the Weil absolute logarithmic height up to `log 2`. -/
theorem weilHeight_add_le (α β : K) :
    weilHeight (α + β) ≤ weilHeight α + weilHeight β + Real.log 2 := by
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h1 := Height.logHeight₁_add_le α β
  rw [NumberField.totalWeight_eq_finrank] at h1
  unfold weilHeight
  rw [div_le_iff₀ hD, add_mul, add_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
  linarith [mul_comm (Module.finrank ℚ K : ℝ) (Real.log 2)]

lemma weilHeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    weilHeight (∑ i ∈ s, f i) ≤
      (∑ i ∈ s, weilHeight (f i)) + Real.log (max 1 s.card : ℝ) := by
  have hD_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlog : Real.log (s.card : ℝ) = Real.log (max 1 (s.card : ℝ)) := by
    rcases eq_or_ne s.card 0 with h0 | hne
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      rw [max_eq_right h1]
  rw [← mul_le_mul_iff_right₀ hD_pos, finrank_mul_weilHeight, mul_add, Finset.mul_sum]
  simp_rw [finrank_mul_weilHeight]
  rw [← hlog, add_comm]
  have h := Height.logHeight₁_sum_le s f
  rwa [NumberField.totalWeight_eq_finrank] at h

lemma weilHeight_ratCast (q : ℚ) :
    weilHeight (q : K) = Real.log (max q.num.natAbs q.den : ℝ) := by
  rw [weilHeight_def, Height.logHeight₁_eq_log_mulHeight₁]
  have hD : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  let x : Fin 2 → 𝓞 K := ![(q.num : 𝓞 K), (q.den : 𝓞 K)]
  have hx_coe : (fun i : Fin 2 => (x i : K)) = ![(q.num : K), (q.den : K)] := by
    ext i
    fin_cases i <;> simp [x]
  have hx_ne : x ≠ 0 := by
    intro h
    have h1 : x 1 = 0 := congr_fun h 1
    simp [x, q.den_nz] at h1
  have hxK_ne : (fun i : Fin 2 => (x i : K)) ≠ 0 := by
    intro h
    have h1 : (x 1 : K) = 0 := congr_fun h 1
    simp [x, q.den_nz] at h1
  have hq_div : (q : K) = (q.num : K) / (q.den : K) := by
    rw [Rat.cast_def]
  have hspan : Ideal.span (Set.range x) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using q.reduced
    rcases hcop with ⟨a, b, hab⟩
    have h1 : (a : 𝓞 K) * x 0 + (b : 𝓞 K) * x 1 = 1 := by
      have hab' : ((a * q.num + b * (q.den : ℤ) : ℤ) : 𝓞 K) = 1 := by
        rw [hab, Int.cast_one]
      simpa [x] using hab'
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (x i : K)) = 1 := by
    have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx_ne
    rw [hspan, Ideal.absNorm_top, Nat.cast_one, one_mul] at h
    exact h
  have hinf : ∀ v : NumberField.InfinitePlace K,
      (⨆ i : Fin 2, v (x i : K)) = max (q.num.natAbs : ℝ) (q.den : ℝ) := by
    intro v
    have hv0 : v (x 0 : K) = (q.num.natAbs : ℝ) := by
      simp [x, NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs]
    have hv1 : v (x 1 : K) = (q.den : ℝ) := by
      have : (x 1 : K) = ((q.den : ℤ) : K) := by simp [x]
      rw [this, NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs]
      simp
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [hv0]
      · simp [hv1]
    · have hbdd : BddAbove (Set.range fun i : Fin 2 => v (x i : K)) :=
        (Set.finite_range _).bddAbove
      exact max_le (hv0 ▸ le_ciSup hbdd (0 : Fin 2))
        (hv1 ▸ le_ciSup hbdd (1 : Fin 2))
  have hmul : Height.mulHeight₁ (q : K) =
      (max (q.num.natAbs : ℝ) (q.den : ℝ)) ^ Module.finrank ℚ K := by
    rw [hq_div, Height.mulHeight₁_div_eq_mulHeight, ← hx_coe, NumberField.mulHeight_eq hxK_ne,
      hfin, mul_one]
    simp_rw [hinf]
    rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  rw [hmul, Real.log_pow, mul_div_cancel_left₀ _ hD]

lemma weilHeight_intCast_le (n : ℤ) :
    weilHeight (n : K) ≤ Real.log (max 1 (n.natAbs : ℝ)) := by
  have h := weilHeight_ratCast (K := K) (n : ℚ)
  rw [Rat.cast_intCast, Rat.num_intCast, Rat.den_intCast, Nat.cast_one, max_comm] at h
  exact h.le

/-- An algebraic integer whose conjugates are all bounded by `R ≥ 1` has Weil height at most
`log R`. -/
lemma weilHeight_of_ringOfIntegers_le (x : 𝓞 K) {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ R) :
    weilHeight (x : K) ≤ Real.log R := by
  have hD_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  rw [weilHeight_def, div_le_iff₀ hD_pos, Height.logHeight₁_eq,
    NumberField.sum_archAbsVal_eq,
    NumberField.sum_nonarchAbsVal_eq (f := fun v : AbsoluteValue K ℝ => Real.posLog (v (x : K)))]
  have hfin : ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v.val (x : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v.val (x : K))]
    change v (x : K) ≤ 1
    rw [← NumberField.FinitePlace.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one K (NumberField.FinitePlace.maximalIdeal v) x
  rw [hfin, add_zero]
  have hsum_mult : (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ)) = (Module.finrank ℚ K : ℝ)
      := by
    exact_mod_cast (NumberField.totalWeight_eq_sum_mult K).symm.trans
      (NumberField.totalWeight_eq_finrank K)
  calc
    ∑ v : NumberField.InfinitePlace K, v.mult • Real.posLog (v.val (x : K))
        ≤ ∑ v : NumberField.InfinitePlace K, v.mult • Real.log R := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [nsmul_eq_mul, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.posLog_def]
          refine max_le hlogR ?_
          have hv : v.val (x : K) ≤ R := by
            change v (x : K) ≤ R
            rw [← NumberField.InfinitePlace.norm_embedding_eq]
            exact hx v.embedding
          rcases eq_or_lt_of_le (apply_nonneg v.val (x : K)) with h0 | hpos
          · simp [← h0, hlogR]
          · exact Real.log_le_log hpos hv
    _ = (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ)) * Real.log R := by
          simp [nsmul_eq_mul, Finset.sum_mul]
    _ = Real.log R * (Module.finrank ℚ K : ℝ) := by
          rw [hsum_mult, mul_comm]

/-! ### Section 3: Liouville's Inequality and Northcott Finiteness -/

/-- Upper bound for any complex embedding of `α` in terms of the Weil height of `α`. -/
lemma norm_embedding_le_exp_finrank_mul_weilHeight (σ : K →+* ℂ) (α : K) :
    ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * weilHeight α) := by
  classical
  rw [finrank_mul_weilHeight, Height.logHeight₁,
    Real.exp_log (Height.mulHeight₁_pos α), Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq]
  have h1 : ∀ v : NumberField.InfinitePlace K, (1 : ℝ) ≤ max (v.val α) 1 ^ v.mult := fun v =>
    one_le_pow₀ (le_max_right _ _)
  have hprod_nonneg : 0 ≤ ∏ v : NumberField.InfinitePlace K, max (v.val α) 1 ^ v.mult :=
    Finset.prod_nonneg fun v _ => zero_le_one.trans (h1 v)
  have hfinprod : (1 : ℝ) ≤ ∏ᶠ (v : ↑Height.AdmissibleAbsValues.nonarchAbsVal), max (v.val α) 1 :=
    one_le_finprod fun _ => le_max_right _ _
  refine le_trans ?_ (le_mul_of_one_le_right hprod_nonneg hfinprod)
  let v₀ : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk σ
  have hv₀ : ‖σ α‖ ≤ max (v₀.val α) 1 ^ v₀.mult := by
    calc ‖σ α‖ = v₀.val α := rfl
      _ ≤ max (v₀.val α) 1 := le_max_left _ _
      _ ≤ max (v₀.val α) 1 ^ v₀.mult := le_self_pow₀ (le_max_right _ _) v₀.mult_ne_zero
  rw [← Finset.mul_prod_erase Finset.univ
    (fun v : NumberField.InfinitePlace K => max (v.val α) 1 ^ v.mult) (Finset.mem_univ v₀)]
  refine hv₀.trans (le_mul_of_one_le_right (zero_le_one.trans (h1 v₀)) ?_)
  exact Finset.prod_induction (fun v : NumberField.InfinitePlace K => max (v.val α) 1 ^ v.mult)
    (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl (fun v _ => h1 v)

/-- **Liouville's fundamental inequality**: for a nonzero element `α` of a number field `K`
of degree `D = [K : ℚ]` and any complex embedding `σ : K →+* ℂ`,
`exp(-D · h(α)) ≤ ‖σ α‖`. -/
theorem liouville_inequality (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight α) ≤ ‖σ α‖ := by
  have h := norm_embedding_le_exp_finrank_mul_weilHeight σ α⁻¹
  rw [map_inv₀, norm_inv, weilHeight_inv] at h
  have hpos : 0 < ‖σ α‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hα)
  rw [neg_mul, Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hpos).mpr h

/-- Liouville separation inequality for two distinct algebraic numbers in `K`. -/
lemma liouville_sub_inequality (σ : K →+* ℂ) {α β : K} (h : α ≠ β) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (weilHeight α + weilHeight β + Real.log 2)) ≤ ‖σ α - σ β‖ := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr h
  have hL : Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight (α - β)) ≤ ‖σ α - σ β‖ := by
    rw [← map_sub]
    exact liouville_inequality σ hsub
  have hW : weilHeight (α - β) ≤ weilHeight α + weilHeight β + Real.log 2 := by
    rw [sub_eq_add_neg]
    simpa [weilHeight_neg] using weilHeight_add_le α (-β)
  have hD : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans hL

/-- Height upper bound for a polynomial with integer coefficients evaluated at `α ∈ K`. -/
lemma weilHeight_aeval_intPoly_le (P : ℤ[X]) (α : K) :
    weilHeight (Polynomial.aeval α P) ≤
      Real.log (max 1 (polyLength (P.map (Int.castRingHom ℂ)))) +
        (P.natDegree : ℝ) * weilHeight α := by
  set L : ℝ := max 1 (polyLength (P.map (Int.castRingHom ℂ)))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hpolyLength :
      polyLength (P.map (Int.castRingHom ℂ)) = ∑ i ∈ P.support, |(P.coeff i : ℝ)| := by
    unfold polyLength
    rw [Polynomial.support_map_of_injective _ Int.cast_injective]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coeff_map]
  have hposLog_max : ∀ {x : ℝ}, 0 ≤ x → Real.log (max 1 x) = x.posLog := by
    intro x hx
    rw [Real.posLog_apply]
    rcases le_total 1 x with h1 | h1
    · rw [max_eq_right h1, max_eq_right (Real.log_nonneg h1)]
    · rw [max_eq_left h1, Real.log_one]
      have hlog : Real.log x ≤ 0 := by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · simp
        · exact Real.log_nonpos hx h1
      rw [max_eq_left hlog]
  have haeval : Polynomial.aeval α P = ∑ i ∈ P.support, (P.coeff i : K) * α ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    simp [Polynomial.sum_def]
  have hv_int : ∀ (v : AbsoluteValue K ℝ) (n : ℤ), v (n : K) ≤ |(n : ℝ)| := by
    intro v n
    have hnat : ∀ m : ℕ, v (m : K) ≤ (m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        push_cast
        calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
          _ ≤ (m : ℝ) + 1 := by simp [ih]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hnat m
    · simpa using hnat m
  have harch_bound : ∀ v : AbsoluteValue K ℝ,
      (v (Polynomial.aeval α P)).posLog ≤
        Real.log L + (P.natDegree : ℝ) * (v α).posLog := by
    intro v
    have hm1 : 1 ≤ max 1 (v α) := le_max_left _ _
    have hm_pos : 0 < max 1 (v α) := lt_of_lt_of_le zero_lt_one hm1
    have hval : v (Polynomial.aeval α P) ≤ L * (max 1 (v α)) ^ P.natDegree := by
      rw [haeval]
      calc v (∑ i ∈ P.support, (P.coeff i : K) * α ^ i)
          ≤ ∑ i ∈ P.support, v ((P.coeff i : K) * α ^ i) := v.sum_le _ _
        _ = ∑ i ∈ P.support, v (P.coeff i : K) * (v α) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, map_pow]
        _ ≤ ∑ i ∈ P.support, |(P.coeff i : ℝ)| * (max 1 (v α)) ^ P.natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hdeg : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
            have hpow : (v α) ^ i ≤ (max 1 (v α)) ^ P.natDegree := by
              calc (v α) ^ i ≤ (max 1 (v α)) ^ i :=
                    pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _
                _ ≤ (max 1 (v α)) ^ P.natDegree :=
                    pow_le_pow_right₀ hm1 hdeg
            exact mul_le_mul (hv_int v (P.coeff i)) hpow (pow_nonneg (v.nonneg _) _) (abs_nonneg _)
        _ = polyLength (P.map (Int.castRingHom ℂ)) * (max 1 (v α)) ^ P.natDegree := by
            rw [← Finset.sum_mul, hpolyLength]
        _ ≤ L * (max 1 (v α)) ^ P.natDegree :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hm_pos.le _)
    have h1le : 1 ≤ L * (max 1 (v α)) ^ P.natDegree :=
      one_le_mul_of_one_le_of_one_le hL1 (one_le_pow₀ hm1)
    calc (v (Polynomial.aeval α P)).posLog
        ≤ (L * (max 1 (v α)) ^ P.natDegree).posLog :=
          Real.posLog_le_posLog (by linarith [v.nonneg (Polynomial.aeval α P)]) hval
      _ = Real.log (L * (max 1 (v α)) ^ P.natDegree) := by
          rw [Real.posLog_apply, max_eq_right (Real.log_nonneg h1le)]
      _ = Real.log L + (P.natDegree : ℝ) * Real.log (max 1 (v α)) := by
          rw [Real.log_mul hL_pos.ne' (pow_pos hm_pos _).ne', Real.log_pow]
      _ = Real.log L + (P.natDegree : ℝ) * (v α).posLog := by
          rw [hposLog_max (v.nonneg α)]
  have hnonarch_bound : ∀ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      (v.val (Polynomial.aeval α P)).posLog ≤ (P.natDegree : ℝ) * (v.val α).posLog := by
    intro v
    have hna : IsNonarchimedean v.val :=
      Height.AdmissibleAbsValues.isNonarchimedean v.val v.prop
    have hv_int_na : ∀ n : ℤ, v.val (n : K) ≤ 1 := by
      intro n
      have hnat : ∀ m : ℕ, v.val (m : K) ≤ 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          push_cast
          exact (hna _ _).trans (max_le ih (by simp))
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa using hnat m
      · simpa using hnat m
    have hsum_na : ∀ (s : Finset ℕ) (f : ℕ → K) (B : ℝ),
        0 ≤ B → (∀ i ∈ s, v.val (f i) ≤ B) → v.val (∑ i ∈ s, f i) ≤ B := by
      intro s f B hB
      induction s using Finset.induction with
      | empty =>
        intro _
        simpa using hB
      | @insert a s ha ih =>
        intro hf
        rw [Finset.sum_insert ha]
        exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    have hm1 : 1 ≤ max 1 (v.val α) := le_max_left _ _
    have hm_pos : 0 < max 1 (v.val α) := lt_of_lt_of_le zero_lt_one hm1
    have hval : v.val (Polynomial.aeval α P) ≤ (max 1 (v.val α)) ^ P.natDegree := by
      rw [haeval]
      refine hsum_na P.support _ _ (pow_nonneg hm_pos.le _) fun i hi => ?_
      rw [map_mul, map_pow]
      have hdeg : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
      have hpow : (v.val α) ^ i ≤ (max 1 (v.val α)) ^ P.natDegree := by
        calc (v.val α) ^ i ≤ (max 1 (v.val α)) ^ i :=
              pow_le_pow_left₀ (v.val.nonneg _) (le_max_right _ _) _
          _ ≤ (max 1 (v.val α)) ^ P.natDegree :=
              pow_le_pow_right₀ hm1 hdeg
      calc v.val (P.coeff i : K) * (v.val α) ^ i
          ≤ 1 * (max 1 (v.val α)) ^ P.natDegree :=
            mul_le_mul (hv_int_na (P.coeff i)) hpow (pow_nonneg (v.val.nonneg _) _) zero_le_one
        _ = (max 1 (v.val α)) ^ P.natDegree := one_mul _
    calc (v.val (Polynomial.aeval α P)).posLog
        ≤ ((max 1 (v.val α)) ^ P.natDegree).posLog :=
          Real.posLog_le_posLog (by linarith [v.val.nonneg (Polynomial.aeval α P)]) hval
      _ = (P.natDegree : ℝ) * (max 1 (v.val α)).posLog := by
          rw [Real.posLog_pow]
      _ = (P.natDegree : ℝ) * (v.val α).posLog := by
          rw [Real.posLog_apply, max_eq_right (Real.log_nonneg hm1), hposLog_max (v.val.nonneg α)]
  have hfinSupp : ∀ x : K,
      Function.HasFiniteSupport
        (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) => (v.val x).posLog) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [Function.HasFiniteSupport]
    · refine (Height.AdmissibleAbsValues.hasFiniteMulSupport hx).subset ?_
      intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      simp only [Function.mem_mulSupport, ne_eq]
      intro h1
      apply hv
      rw [h1, Real.posLog_one]
  have harch_sum :
      (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map
        fun v => (v (Polynomial.aeval α P)).posLog).sum ≤
        (Module.finrank ℚ K : ℝ) * Real.log L +
          (P.natDegree : ℝ) *
            (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map
              fun v => (v α).posLog).sum := by
    have hle :
        ∀ s : Multiset (AbsoluteValue K ℝ),
          (s.map fun v => (v (Polynomial.aeval α P)).posLog).sum ≤
            (s.card : ℝ) * Real.log L +
              (P.natDegree : ℝ) * (s.map fun v => (v α).posLog).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons v s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith [harch_bound v]
    have hcard :
        (Height.AdmissibleAbsValues.archAbsVal (K := K)).card = Module.finrank ℚ K := by
      simpa [Height.totalWeight] using NumberField.totalWeight_eq_finrank K
    simpa [hcard] using hle (Height.AdmissibleAbsValues.archAbsVal (K := K))
  have hnonarch_sum :
      (∑ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
        (v.val (Polynomial.aeval α P)).posLog) ≤
        (P.natDegree : ℝ) *
          (∑ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), (v.val α).posLog) := by
    rw [mul_finsum]
    refine finsum_le_finsum (hfinSupp (Polynomial.aeval α P)) ?_ hnonarch_bound
    exact (hfinSupp α).subset fun v hv => by
      simp only [Function.mem_support, ne_eq] at hv ⊢
      exact fun h => hv (by simp [h])
  have hlog :
      Height.logHeight₁ (Polynomial.aeval α P) ≤
        (Module.finrank ℚ K : ℝ) * Real.log L +
          (P.natDegree : ℝ) * Height.logHeight₁ α := by
    rw [Height.logHeight₁_eq, Height.logHeight₁_eq]
    linarith
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [weilHeight_def, weilHeight_def]
  rw [div_le_iff₀ hD]
  have hrew :
      (Real.log L + (P.natDegree : ℝ) * (Height.logHeight₁ α / (Module.finrank ℚ K : ℝ))) *
          (Module.finrank ℚ K : ℝ) =
        (Module.finrank ℚ K : ℝ) * Real.log L + (P.natDegree : ℝ) * Height.logHeight₁ α := by
    field_simp [hD.ne']
  linarith

/-- **Liouville's inequality for integer polynomials**: if `P ∈ ℤ[X]` does not vanish at `α ∈ K`,
then `‖(P.map ℂ).eval (σ α)‖ ≥ exp(-D · (log max(1, L(P)) + deg(P) · h(α)))`. -/
theorem liouville_poly_inequality (σ : K →+* ℂ) (P : ℤ[X]) {α : K}
    (hP : Polynomial.aeval α P ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log (max 1 (polyLength (P.map (Int.castRingHom ℂ)))) +
        (P.natDegree : ℝ) * weilHeight α)) ≤
      ‖(P.map (Int.castRingHom ℂ)).eval (σ α)‖ := by
  have h1 : Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight (Polynomial.aeval α P)) ≤
      ‖σ (Polynomial.aeval α P)‖ :=
    liouville_inequality σ hP
  have h2 : σ (Polynomial.aeval α P) = (P.map (Int.castRingHom ℂ)).eval (σ α) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h2] at h1
  refine le_trans ?_ h1
  apply Real.exp_le_exp.mpr
  have hD : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h3 := weilHeight_aeval_intPoly_le P α
  nlinarith

/-- Every element of a number field admits a positive integer denominator `d ≤ exp(D · h(α))`
clearing it into the ring of integers `𝓞 K`. -/
lemma exists_pos_denom_mul_mem_ringOfIntegers (α : K) :
    ∃ (d : ℕ) (y : 𝓞 K), 0 < d ∧
      (d : ℝ) ≤ Real.exp ((Module.finrank ℚ K : ℝ) * weilHeight α) ∧
      (y : K) = (d : K) * α := by
  classical
  by_cases hα : α = 0
  · refine ⟨1, 0, Nat.one_pos, ?_, by simp [hα]⟩
    simp [hα, weilHeight_zero]
  have hmk_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      NumberField.FinitePlace.mk v α =
        ((WithZeroMulInt.toNNReal (by
            have hne : Ideal.absNorm v.asIdeal ≠ 0 :=
              fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
            exact_mod_cast hne : (Ideal.absNorm v.asIdeal : NNReal) ≠ 0)
          (v.valuation K α) : NNReal) : ℝ) := by
    intro v
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding']
  have hnorm_gt_one : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      1 < Ideal.absNorm v.asIdeal := by
    intro v
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 :=
      fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 :=
      fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  have hgt_iff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      1 < v.valuation K α ↔ 1 < NumberField.FinitePlace.mk v α := by
    intro v
    rw [hmk_eq v]
    have h1 : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) := by
      exact_mod_cast hnorm_gt_one v
    have hmono := WithZeroMulInt.toNNReal_strictMono h1
    rw [show (1 : ℝ) = ((1 : NNReal) : ℝ) by rfl, NNReal.coe_lt_coe]
    constructor
    · intro hv
      simpa [map_one] using hmono hv
    · intro hv
      by_contra hle
      push Not at hle
      have : WithZeroMulInt.toNNReal h1.ne_zero (v.valuation K α) ≤ 1 := by
        simpa [map_one] using hmono.monotone hle
      exact not_lt_of_ge this hv
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      1 < v.valuation K α}.Finite := by
    have hmul : (Function.mulSupport fun w : NumberField.FinitePlace K => w α).Finite :=
      NumberField.FinitePlace.hasFiniteMulSupport hα
    have hinj : Function.Injective (NumberField.FinitePlace.mk (K := K)) :=
      fun _ _ h => NumberField.FinitePlace.mk_eq_iff.mp h
    refine (hmul.preimage hinj.injOn).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_preimage, Function.mem_mulSupport]
    exact ne_of_gt ((hgt_iff v).mp hv)
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := hfin.toFinset
  let k : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => (WithZero.log (v.valuation K α)).toNat
  let d : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ k v
  have hd_pos : 0 < d := by
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact lt_trans Nat.zero_lt_one (hnorm_gt_one v)
  have hval_ne : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K α ≠ 0 := by
    intro v
    exact (Valuation.ne_zero_iff (v.valuation K)).mpr hα
  have hk_eq : ∀ v ∈ S, (k v : ℤ) = WithZero.log (v.valuation K α) := by
    intro v hv
    have hv' : 1 < v.valuation K α := hfin.mem_toFinset.mp hv
    dsimp only [k]
    refine Int.toNat_of_nonneg ?_
    have hlog : (0 : ℤ) < WithZero.log (v.valuation K α) := by
      have hexp : WithZero.exp (0 : ℤ) < WithZero.exp (WithZero.log (v.valuation K α)) := by
        simpa [WithZero.exp_log (hval_ne v)] using hv'
      exact WithZero.exp_lt_exp.mp hexp
    exact le_of_lt hlog
  have hval_le : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K ((d : K) * α) ≤ 1 := by
    intro v
    rw [map_mul]
    by_cases hv : v ∈ S
    · have hd_split : d = Ideal.absNorm v.asIdeal ^ k v *
          ∏ w ∈ S.erase v, Ideal.absNorm w.asIdeal ^ k w :=
        (Finset.mul_prod_erase S (fun w => Ideal.absNorm w.asIdeal ^ k w) hv).symm
      set d' : ℕ := ∏ w ∈ S.erase v, Ideal.absNorm w.asIdeal ^ k w
      have hcast : (d : K) =
          ((Ideal.absNorm v.asIdeal : K) ^ k v) * (d' : K) := by
        rw [hd_split]
        push_cast
        rfl
      rw [hcast, map_mul, map_pow]
      have hd'_le : v.valuation K (d' : K) ≤ 1 := by
        have hcoe : (d' : K) = algebraMap (𝓞 K) K (d' : 𝓞 K) := by simp
        rw [hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      have habs_le : v.valuation K (Ideal.absNorm v.asIdeal : K) ≤ WithZero.exp (-1 : ℤ) := by
        have hcoe : (Ideal.absNorm v.asIdeal : K) =
            algebraMap (𝓞 K) K (Ideal.absNorm v.asIdeal : 𝓞 K) := by simp
        rw [hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        have hmem : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal :=
          Ideal.absNorm_mem v.asIdeal
        have hdvd : v.asIdeal ^ 1 ∣ Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 K)} := by
          rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
          exact hmem
        simpa using (v.intValuation_le_pow_iff_dvd (Ideal.absNorm v.asIdeal : 𝓞 K) 1).mpr hdvd
      have hpow_le : v.valuation K (Ideal.absNorm v.asIdeal : K) ^ k v ≤
          WithZero.exp (-(k v : ℤ)) := by
        calc v.valuation K (Ideal.absNorm v.asIdeal : K) ^ k v
            ≤ (WithZero.exp (-1 : ℤ)) ^ k v := pow_le_pow_left' habs_le _
          _ = WithZero.exp (-(k v : ℤ)) := by
              rw [← WithZero.exp_nsmul]
              simp
      have hα_eq : v.valuation K α = WithZero.exp (k v : ℤ) := by
        rw [hk_eq v hv, WithZero.exp_log (hval_ne v)]
      calc v.valuation K (Ideal.absNorm v.asIdeal : K) ^ k v * v.valuation K (d' : K) *
            v.valuation K α
          = (v.valuation K (Ideal.absNorm v.asIdeal : K) ^ k v * v.valuation K α) *
              v.valuation K (d' : K) := mul_right_comm _ _ _
        _ ≤ (WithZero.exp (-(k v : ℤ)) * WithZero.exp (k v : ℤ)) * 1 := by
            rw [hα_eq]
            gcongr
        _ = 1 := by
            rw [← WithZero.exp_add]
            simp
    · have hv_le : v.valuation K α ≤ 1 := by
        have hnot : ¬ (1 < v.valuation K α) := fun h => hv (hfin.mem_toFinset.mpr h)
        exact le_of_not_gt hnot
      have hd_le : v.valuation K (d : K) ≤ 1 := by
        have hcoe : (d : K) = algebraMap (𝓞 K) K (d : 𝓞 K) := by simp
        rw [hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      calc v.valuation K (d : K) * v.valuation K α
          ≤ 1 * 1 := mul_le_mul' hd_le hv_le
        _ = 1 := one_mul 1
  obtain ⟨y, hy⟩ :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K ((d : K) * α) hval_le
  refine ⟨d, y, hd_pos, ?_, hy⟩
  rw [finrank_mul_weilHeight, Height.logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (Height.mulHeight₁_pos α), Height.mulHeight₁_eq,
    NumberField.prod_archAbsVal_eq,
    NumberField.prod_nonarchAbsVal_eq (f := fun v : AbsoluteValue K ℝ => max (v α) 1)]
  have harch : (1 : ℝ) ≤
      ∏ v : NumberField.InfinitePlace K, max (v.val α) 1 ^ v.mult :=
    Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun v _ => one_le_pow₀ (le_max_right _ _))
  have hnonarch :
      (∏ᶠ w : NumberField.FinitePlace K, max (w.val α) 1) = (d : ℝ) := by
    have hsub : Function.mulSupport (fun w : NumberField.FinitePlace K => max (w.val α) 1) ⊆
        ↑(S.image NumberField.FinitePlace.mk) := by
      intro w hw
      simp only [Function.mem_mulSupport] at hw
      have hgt : 1 < w α := by
        by_contra hle
        push Not at hle
        exact hw (max_eq_right hle)
      have hv_mem : NumberField.FinitePlace.maximalIdeal w ∈ S := by
        rw [hfin.mem_toFinset, Set.mem_ofPred_eq, hgt_iff,
          NumberField.FinitePlace.mk_maximalIdeal]
        exact hgt
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨NumberField.FinitePlace.maximalIdeal w, hv_mem,
        NumberField.FinitePlace.mk_maximalIdeal w⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    rw [Finset.prod_image (fun _ _ _ _ h => NumberField.FinitePlace.mk_eq_iff.mp h)]
    have hd_cast : (d : ℝ) = ∏ v ∈ S, ((Ideal.absNorm v.asIdeal : ℝ) ^ k v) := by
      dsimp only [d]
      push_cast
      rfl
    rw [hd_cast]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hgt : 1 < NumberField.FinitePlace.mk v α :=
      (hgt_iff v).mp (hfin.mem_toFinset.mp hv)
    have hval_eq : (NumberField.FinitePlace.mk v).val α = NumberField.FinitePlace.mk v α := rfl
    rw [hval_eq, max_eq_left (le_of_lt hgt), hmk_eq v]
    rw [WithZeroMulInt.toNNReal_neg_apply _ (hval_ne v)]
    rw [← hk_eq v hv, zpow_natCast]
    push_cast
    rfl
  rw [hnonarch]
  calc (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
    _ ≤ (∏ v : NumberField.InfinitePlace K, max (v.val α) 1 ^ v.mult) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right harch (Nat.cast_nonneg d)

/-- In a number field `K`, there are only finitely many algebraic integers whose conjugates
are all bounded by a given radius `R`. -/
lemma finite_ringOfIntegers_norm_le (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ R}.Finite := by
  have hfin := NumberField.canonicalEmbedding.integerLattice.inter_ball_finite K R
  refine (hfin.preimage (f := fun x : 𝓞 K => NumberField.canonicalEmbedding K (x : K)) ?_).subset ?_
  · exact ((NumberField.canonicalEmbedding_injective K).comp Subtype.val_injective).injOn
  · intro x hx
    refine ⟨⟨(x : K), ⟨x, rfl⟩, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, NumberField.canonicalEmbedding.norm_le_iff]
    exact hx

/-- **Northcott's finiteness theorem** for a number field `K`: for any real bound `B`,
the set `{α ∈ K | h(α) ≤ B}` is finite. -/
theorem northcott_finite_setOf_weilHeight_le (B : ℝ) :
    {α : K | weilHeight α ≤ B}.Finite := by
  set D : ℝ := (Module.finrank ℚ K : ℝ)
  set M : ℝ := Real.exp (D * B)
  have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
  have hM_nonneg : 0 ≤ M := Real.exp_nonneg _
  let Sd : Set ℕ := {d : ℕ | 0 < d ∧ (d : ℝ) ≤ M}
  let Sy : Set (𝓞 K) := {y : 𝓞 K | ∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ M * M}
  have hSd : Sd.Finite :=
    (Set.finite_Iic ⌊M⌋₊).subset fun d hd => Nat.le_floor hd.2
  have hSy : Sy.Finite := finite_ringOfIntegers_norm_le (M * M)
  refine ((hSd.prod hSy).image (fun p : ℕ × 𝓞 K => (p.2 : K) / (p.1 : K))).subset ?_
  intro α hα
  obtain ⟨d, y, hd_pos, hd_le, hy⟩ := exists_pos_denom_mul_mem_ringOfIntegers α
  have hexp_le : Real.exp (D * weilHeight α) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hα hD_nonneg)
  have hd_le_M : (d : ℝ) ≤ M := hd_le.trans hexp_le
  refine ⟨(d, y), ⟨⟨hd_pos, hd_le_M⟩, fun σ => ?_⟩, ?_⟩
  · rw [hy, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have hσα : ‖σ α‖ ≤ M :=
      (norm_embedding_le_exp_finrank_mul_weilHeight σ α).trans hexp_le
    exact mul_le_mul hd_le_M hσα (norm_nonneg _) hM_nonneg
  · dsimp only
    rw [hy, mul_div_cancel_left₀ α (Nat.cast_ne_zero.mpr hd_pos.ne')]

end WeilHeight

/-! ### Section 4: Siegel's Lemma Over `ℤ` and Over Number Fields -/

/-- Pigeonhole counting helper for Siegel's lemma: if `0 < m < n`, `1 ≤ B`, and
`H = ⌊(n * B)^(m / (n - m))⌋`, then `(⌊n * B * H⌋ + 1)^m < (H + 1)^n`. -/
lemma siegel_pigeonhole_card_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    {B : ℝ} (hB : 1 ≤ B) :
    (⌊(n : ℝ) * B * (⌊((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))⌋₊ : ℝ)⌋₊ + 1) ^ m <
      (⌊((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))⌋₊ + 1) ^ n := by
  set H : ℕ := ⌊((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))⌋₊
  have hnm : 0 < n - m := Nat.sub_pos_of_lt hmn
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hm.trans hmn)
  have hnB_ge : 1 ≤ (n : ℝ) * B := by nlinarith
  have hnB_pos : 0 < (n : ℝ) * B := lt_of_lt_of_le zero_lt_one hnB_ge
  have hH_gt : ((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) < (H : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : ((n : ℝ) * B) ^ m < ((H : ℝ) + 1) ^ (n - m) := by
    have h1 := pow_lt_pow_left₀ hH_gt (by positivity) hnm.ne'
    have h2 : (((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))) ^ (n - m) =
        ((n : ℝ) * B) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnB_pos.le,
        div_mul_cancel₀ _ hnm_pos.ne', Real.rpow_natCast]
    rwa [h2] at h1
  have hbase : (⌊(n : ℝ) * B * (H : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) * B * ((H : ℝ) + 1) := by
    have hfl : (⌊(n : ℝ) * B * (H : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * B * (H : ℝ) :=
      Nat.floor_le (by positivity)
    linarith
  have hreal : ((⌊(n : ℝ) * B * (H : ℝ)⌋₊ : ℝ) + 1) ^ m < ((H : ℝ) + 1) ^ n := by
    calc
      ((⌊(n : ℝ) * B * (H : ℝ)⌋₊ : ℝ) + 1) ^ m
          ≤ ((n : ℝ) * B * ((H : ℝ) + 1)) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
      _ = ((n : ℝ) * B) ^ m * ((H : ℝ) + 1) ^ m := mul_pow _ _ _
      _ < ((H : ℝ) + 1) ^ (n - m) * ((H : ℝ) + 1) ^ m :=
        mul_lt_mul_of_pos_right hpow (by positivity)
      _ = ((H : ℝ) + 1) ^ (n - m + m) := (pow_add _ _ _).symm
      _ = ((H : ℝ) + 1) ^ n := by rw [Nat.sub_add_cancel hmn.le]
  exact_mod_cast hreal

/-- **Classical Siegel's lemma over `ℤ`**: a homogeneous integer linear system `A x = 0` with
`m` equations in `n > m` unknowns and entries bounded by `B ≥ 1` has a nonzero integer solution
`x` with `|x_j| ≤ (n · B)^(m / (n - m))`. -/
theorem siegel_lemma_int {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧
      ∀ j, |(x j : ℝ)| ≤ ((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) := by
  set H : ℕ := ⌊((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))⌋₊
  set M : ℕ := ⌊(n : ℝ) * B * (H : ℝ)⌋₊
  let val (v : Fin n → Fin (H + 1)) (i : Fin m) : ℤ :=
    A.mulVec (fun j => (v j : ℤ)) i - (∑ j : Fin n, min (A i j) 0) * (H : ℤ)
  have hval_nonneg : ∀ v i, 0 ≤ val v i := by
    intro v i
    dsimp only [val]
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    have hv_le : (v j : ℤ) ≤ (H : ℤ) := by
      exact_mod_cast Nat.le_of_lt_succ (v j).isLt
    have hv_nonneg : (0 : ℤ) ≤ (v j : ℤ) := Nat.cast_nonneg _
    rcases le_total (A i j) 0 with hAij | hAij
    · rw [min_eq_left hAij]
      nlinarith
    · rw [min_eq_right hAij]
      nlinarith
  have hval_le : ∀ v i, (val v i).toNat < M + 1 := by
    intro v i
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    have hcast : ((val v i).toNat : ℝ) = (val v i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hval_nonneg v i)
    rw [hcast]
    have hint_le : val v i ≤ (∑ j : Fin n, |A i j|) * (H : ℤ) := by
      dsimp only [val]
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hv_le : (v j : ℤ) ≤ (H : ℤ) := by
        exact_mod_cast Nat.le_of_lt_succ (v j).isLt
      have hv_nonneg : (0 : ℤ) ≤ (v j : ℤ) := Nat.cast_nonneg _
      rcases le_total (A i j) 0 with hAij | hAij
      · rw [min_eq_left hAij, abs_of_nonpos hAij]
        nlinarith
      · rw [min_eq_right hAij, abs_of_nonneg hAij]
        nlinarith
    have hreal_le : (val v i : ℝ) ≤ (∑ j : Fin n, |(A i j : ℝ)|) * (H : ℝ) := by
      exact_mod_cast hint_le
    have hsum_le : (∑ j : Fin n, |(A i j : ℝ)|) ≤ (n : ℝ) * B := by
      calc ∑ j : Fin n, |(A i j : ℝ)|
          ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hA i j
        _ = (n : ℝ) * B := by simp
    exact hreal_le.trans (mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg H))
  let f : (Fin n → Fin (H + 1)) → (Fin m → Fin (M + 1)) :=
    fun v i => ⟨(val v i).toNat, hval_le v i⟩
  have hcard : Fintype.card (Fin m → Fin (M + 1)) < Fintype.card (Fin n → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact siegel_pigeonhole_card_lt hm hmn hB
  obtain ⟨u, v, huv, hfuv⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (u j : ℤ) - (v j : ℤ), ?_, ?_, ?_⟩
  · intro hzero
    apply huv
    funext j
    have hj : (u j : ℤ) - (v j : ℤ) = 0 := congr_fun hzero j
    exact Fin.ext (by omega)
  · ext i
    have hfi : (val u i).toNat = (val v i).toNat :=
      congrArg Fin.val (congr_fun hfuv i)
    have hval_eq : val u i = val v i := by
      have hu := Int.toNat_of_nonneg (hval_nonneg u i)
      have hv := Int.toNat_of_nonneg (hval_nonneg v i)
      omega
    have hmul_eq : A.mulVec (fun j => (u j : ℤ)) i = A.mulVec (fun j => (v j : ℤ)) i := by
      dsimp only [val] at hval_eq
      omega
    have hsub : (fun j => (u j : ℤ) - (v j : ℤ)) =
        (fun j => (u j : ℤ)) - (fun j => (v j : ℤ)) := rfl
    rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, hmul_eq, sub_self, Pi.zero_apply]
  · intro j
    have hB0 : 0 ≤ B := by linarith
    have hu_le : (u j : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (u j).isLt
    have hv_le : (v j : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (v j).isLt
    have hu_nonneg : (0 : ℝ) ≤ (u j : ℝ) := Nat.cast_nonneg _
    have hv_nonneg : (0 : ℝ) ≤ (v j : ℝ) := Nat.cast_nonneg _
    have habs_le : |(((u j : ℤ) - (v j : ℤ) : ℤ) : ℝ)| ≤ (H : ℝ) := by
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have hH_le : (H : ℝ) ≤ ((n : ℝ) * B) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) :=
      Nat.floor_le (by positivity)
    exact habs_le.trans hH_le

section SiegelNumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Given an integral basis `ω` of `𝓞 K` over `ℤ`, there is a positive structural constant `C`
bounding the complex embeddings of `ω_k`, the integer coordinates of `ω_a * ω_b`, and the
integer coordinates of any `x : 𝓞 K` in terms of `max_σ ‖σ x‖`. -/
lemma exists_integralBasis_structure_bound :
    ∃ (ω : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (C : ℝ),
      1 ≤ C ∧
      (∀ k (σ : K →+* ℂ), ‖σ ((ω k : 𝓞 K) : K)‖ ≤ C) ∧
      (∀ a b c, |(((ω.repr (ω a * ω b)) c : ℤ) : ℝ)| ≤ C) ∧
      (∀ (x : 𝓞 K) (R : ℝ), (∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ R) →
        ∀ a, |(((ω.repr x) a : ℤ) : ℝ)| ≤ C * R) := by
  classical
  let b₀ := NumberField.RingOfIntegers.basis K
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin (Module.finrank ℚ K) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (NumberField.integralBasis K)).symm
  let ω : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) := b₀.reindex e
  let L : ((K →+* ℂ) → ℂ) →L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
    LinearMap.toContinuousLinearMap
      (NumberField.canonicalEmbedding.latticeBasis K).equivFun.toLinearMap
  let C₁ : ℝ := ∑ k, ∑ σ : K →+* ℂ, ‖σ ((ω k : 𝓞 K) : K)‖
  let C₂ : ℝ := ∑ a, ∑ b, ∑ c, |(((ω.repr (ω a * ω b)) c : ℤ) : ℝ)|
  let C : ℝ := max 1 (max C₁ (max C₂ ‖L‖))
  refine ⟨ω, C, le_max_left _ _, ?_, ?_, ?_⟩
  · intro k σ
    have h1 : ‖σ ((ω k : 𝓞 K) : K)‖ ≤ ∑ τ : K →+* ℂ, ‖τ ((ω k : 𝓞 K) : K)‖ :=
      Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ ((ω k : 𝓞 K) : K)‖)
        (fun τ _ => norm_nonneg _) (Finset.mem_univ σ)
    have h2 : (∑ τ : K →+* ℂ, ‖τ ((ω k : 𝓞 K) : K)‖) ≤ C₁ :=
      Finset.single_le_sum (f := fun j => ∑ τ : K →+* ℂ, ‖τ ((ω j : 𝓞 K) : K)‖)
        (fun j _ => Finset.sum_nonneg fun τ _ => norm_nonneg _) (Finset.mem_univ k)
    exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro a b c
    have h1 : |(((ω.repr (ω a * ω b)) c : ℤ) : ℝ)| ≤
        ∑ c', |(((ω.repr (ω a * ω b)) c' : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun c' => |(((ω.repr (ω a * ω b)) c' : ℤ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c', |(((ω.repr (ω a * ω b)) c' : ℤ) : ℝ)|) ≤
        ∑ b', ∑ c', |(((ω.repr (ω a * ω b')) c' : ℤ) : ℝ)| :=
      Finset.single_le_sum (f := fun b' => ∑ c', |(((ω.repr (ω a * ω b')) c' : ℤ) : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have h3 : (∑ b', ∑ c', |(((ω.repr (ω a * ω b')) c' : ℤ) : ℝ)|) ≤ C₂ :=
      Finset.single_le_sum
        (f := fun a' => ∑ b', ∑ c', |(((ω.repr (ω a' * ω b')) c' : ℤ) : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    exact (h1.trans (h2.trans h3)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro x R hR a
    have hnorm : ‖NumberField.canonicalEmbedding K (x : K)‖ ≤ R :=
      (NumberField.canonicalEmbedding.norm_le_iff (x : K) R).2 hR
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hnorm
    have hcoord :
        L (NumberField.canonicalEmbedding K (x : K)) (e.symm a) =
          (((ω.repr x) a : ℤ) : ℂ) := by
      have hL :
          L (NumberField.canonicalEmbedding K (x : K)) (e.symm a) =
            (NumberField.canonicalEmbedding.latticeBasis K).repr
              (NumberField.canonicalEmbedding K (x : K)) (e.symm a) := rfl
      rw [hL, NumberField.canonicalEmbedding.integralBasis_repr_apply,
        NumberField.integralBasis_repr_apply]
      simp [ω, b₀]
    have hval :
        |(((ω.repr x) a : ℤ) : ℝ)| =
          ‖L (NumberField.canonicalEmbedding K (x : K)) (e.symm a)‖ := by
      rw [hcoord, Complex.norm_intCast]
    rw [hval]
    have hle1 : ‖L (NumberField.canonicalEmbedding K (x : K)) (e.symm a)‖ ≤
        ‖L (NumberField.canonicalEmbedding K (x : K))‖ :=
      norm_le_pi_norm _ _
    have hle2 : ‖L (NumberField.canonicalEmbedding K (x : K))‖ ≤
        ‖L‖ * ‖NumberField.canonicalEmbedding K (x : K)‖ :=
      L.le_opNorm _
    have hle3 : ‖L‖ * ‖NumberField.canonicalEmbedding K (x : K)‖ ≤ ‖L‖ * R :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)
    have hle4 : ‖L‖ * R ≤ C * R :=
      mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hR0
    exact hle1.trans (hle2.trans (hle3.trans hle4))

/-- **Siegel's lemma over a number field `K`** (Thue–Siegel / Bombieri–Vaaler form):
there exists a field constant `C_K ≥ 1` such that for any `0 < m < n` and any matrix
`A : Matrix (Fin m) (Fin n) (𝓞 K)` whose entries have all complex embeddings bounded by `B ≥ 1`,
there exists a nonzero vector `x : Fin n → K` with `A.mulVec x = 0` and Weil height bound
`h(x_j) ≤ log C_K + (m / (n - m)) * log (C_K * n * B)`. -/
theorem siegel_lemma_numberField :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {m n : ℕ} (_hm : 0 < m) (_hmn : m < n)
        (A : Matrix (Fin m) (Fin n) (𝓞 K)) {B : ℝ} (_hB : 1 ≤ B)
        (_hA : ∀ i j (σ : K →+* ℂ), ‖σ ((A i j : 𝓞 K) : K)‖ ≤ B),
        ∃ x : Fin n → K, x ≠ 0 ∧
          (A.map (algebraMap (𝓞 K) K)).mulVec x = 0 ∧
          ∀ j, weilHeight (x j) ≤
            Real.log C_K + ((m : ℝ) / ((n - m : ℕ) : ℝ)) * Real.log (C_K * (n : ℝ) * B) := by
  classical
  let D : ℕ := Module.finrank ℚ K
  obtain ⟨ω, C, hC1, hω_norm, _hω_mul, hω_repr⟩ := exists_integralBasis_structure_bound (K := K)
  have hD_pos : 0 < D := Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  set C_K : ℝ := (D : ℝ) * C ^ 2
  have hCK1 : 1 ≤ C_K := by
    have : 1 ≤ C ^ 2 := by nlinarith
    nlinarith
  refine ⟨C_K, hCK1, ?_⟩
  intro m n hm hmn A B hB hA
  let e_m : Fin (m * D) ≃ Fin m × Fin D := finProdFinEquiv.symm
  let e_n : Fin (n * D) ≃ Fin n × Fin D := finProdFinEquiv.symm
  let M : Matrix (Fin (m * D)) (Fin (n * D)) ℤ :=
    fun p q => (ω.repr (A (e_m p).1 (e_n q).1 * ω (e_n q).2)) (e_m p).2
  have hmD : 0 < m * D := Nat.mul_pos hm hD_pos
  have hmnD : m * D < n * D := Nat.mul_lt_mul_of_pos_right hmn hD_pos
  have hB' : 1 ≤ C ^ 2 * B := by
    have : 1 ≤ C ^ 2 := by nlinarith
    nlinarith
  have hM : ∀ p q, |(M p q : ℝ)| ≤ C ^ 2 * B := by
    intro p q
    have hnorm : ∀ σ : K →+* ℂ, ‖σ (((A (e_m p).1 (e_n q).1 * ω (e_n q).2 : 𝓞 K) : K))‖ ≤ C * B
        := by
      intro σ
      change ‖σ ((algebraMap (𝓞 K) K) (A (e_m p).1 (e_n q).1 * ω (e_n q).2))‖ ≤ C * B
      rw [map_mul, map_mul, norm_mul]
      have h1 := hA (e_m p).1 (e_n q).1 σ
      have h2 := hω_norm (e_n q).2 σ
      have hB0 : 0 ≤ B := by linarith
      calc
        ‖σ ((A (e_m p).1 (e_n q).1 : 𝓞 K) : K)‖ * ‖σ ((ω (e_n q).2 : 𝓞 K) : K)‖
            ≤ B * C := mul_le_mul h1 h2 (norm_nonneg _) hB0
        _ = C * B := mul_comm B C
    have hrepr := hω_repr (A (e_m p).1 (e_n q).1 * ω (e_n q).2) (C * B) hnorm (e_m p).2
    simpa [M, sq, mul_assoc] using hrepr
  obtain ⟨y, hy_ne, hMy, hy_bound⟩ := siegel_lemma_int hmD hmnD M hB' hM
  let x₀ : Fin n → 𝓞 K := fun j => ∑ k : Fin D, y (e_n.symm (j, k)) • ω k
  let x : Fin n → K := fun j => (x₀ j : K)
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy_ne
    ext q
    rcases hq : e_n q with ⟨j, k⟩
    have hxj : x₀ j = 0 := by
      have h := congr_fun hx0 j
      exact Subtype.ext h
    have hrepr : ω.equivFun (x₀ j) k = 0 := by rw [hxj, map_zero]; rfl
    have hcalc : ω.equivFun (x₀ j) k = y (e_n.symm (j, k)) := by
      have hx₀ : x₀ j = ω.equivFun.symm (fun k' => y (e_n.symm (j, k'))) := by
        rw [Module.Basis.equivFun_symm_apply]
      rw [hx₀, LinearEquiv.apply_symm_apply]
    have hq' : e_n.symm (j, k) = q := by rw [← hq, Equiv.symm_apply_apply]
    rw [hcalc, hq'] at hrepr
    exact hrepr
  have hAx : (A.map (algebraMap (𝓞 K) K)).mulVec x = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hsum_eq :
        (∑ j : Fin n, (algebraMap (𝓞 K) K) (A i j) * x j) =
          ((∑ j : Fin n, A i j * x₀ j : 𝓞 K) : K) := by
      simp [x, map_sum, map_mul]
    rw [hsum_eq]
    suffices h0 : (∑ j : Fin n, A i j * x₀ j : 𝓞 K) = 0 by
      rw [h0]; rfl
    apply ω.equivFun.injective
    ext r
    simp only [map_zero, Pi.zero_apply]
    have hexp :
        ω.equivFun (∑ j : Fin n, A i j * x₀ j) r =
          ∑ j : Fin n, ∑ k : Fin D,
            (ω.repr (A i j * ω k)) r * y (e_n.symm (j, k)) := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [x₀]
      rw [Finset.mul_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, ω.equivFun_apply, mul_comm]
    rw [hexp, ← Fintype.sum_prod_type']
    have hreindex :
        (∑ p : Fin n × Fin D, (ω.repr (A i p.1 * ω p.2)) r * y (e_n.symm p)) =
          ∑ q : Fin (n * D), M (e_m.symm (i, r)) q * y q := by
      refine Fintype.sum_equiv e_n.symm _ _ fun p => ?_
      simp [M]
    rw [hreindex]
    exact congr_fun hMy (e_m.symm (i, r))
  refine ⟨x, hx_ne, hAx, ?_⟩
  intro j
  set e : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
  have he_eq : ((m * D : ℕ) : ℝ) / (((n * D - m * D : ℕ) : ℝ)) = e := by
    have hsub : n * D - m * D = (n - m) * D := (Nat.sub_mul n m D).symm
    rw [hsub, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hD_ne]
  have hbase_eq : ((n * D : ℕ) : ℝ) * (C ^ 2 * B) = C_K * (n : ℝ) * B := by
    rw [Nat.cast_mul]
    simp only [C_K]
    ring
  set Y : ℝ := (C_K * (n : ℝ) * B) ^ e
  have hy_le : ∀ q, |(y q : ℝ)| ≤ Y := by
    intro q
    have h := hy_bound q
    rw [he_eq, hbase_eq] at h
    exact h
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hm.trans hmn)
  have hbase1 : 1 ≤ C_K * (n : ℝ) * B := by
    have h1 : 1 ≤ C_K * (n : ℝ) := by nlinarith
    nlinarith
  have he_nonneg : 0 ≤ e := by positivity
  have hY1 : 1 ≤ Y := Real.one_le_rpow hbase1 he_nonneg
  set R : ℝ := C_K * Y
  have hR1 : 1 ≤ R := by nlinarith
  have hnorm_xj : ∀ σ : K →+* ℂ, ‖σ ((x₀ j : 𝓞 K) : K)‖ ≤ R := by
    intro σ
    have hval : σ ((x₀ j : 𝓞 K) : K) =
        ∑ k : Fin D, ((y (e_n.symm (j, k)) : ℤ) : ℂ) * σ ((ω k : 𝓞 K) : K) := by
      simp [x₀, map_sum, zsmul_eq_mul, map_mul]
    rw [hval]
    calc
      ‖∑ k : Fin D, ((y (e_n.symm (j, k)) : ℤ) : ℂ) * σ ((ω k : 𝓞 K) : K)‖
          ≤ ∑ k : Fin D, ‖((y (e_n.symm (j, k)) : ℤ) : ℂ) * σ ((ω k : 𝓞 K) : K)‖ :=
        norm_sum_le _ _
      _ = ∑ k : Fin D, |(y (e_n.symm (j, k)) : ℝ)| * ‖σ ((ω k : 𝓞 K) : K)‖ := by
        simp
      _ ≤ ∑ _k : Fin D, Y * C := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul (hy_le _) (hω_norm k σ) (norm_nonneg _) (by linarith)
      _ = (D : ℝ) * (Y * C) := by simp
      _ = ((D : ℝ) * C) * Y := by ring
      _ ≤ C_K * Y := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have hC_le : C ≤ C ^ 2 := by nlinarith
        nlinarith [C_K]
  have hwh := weilHeight_of_ringOfIntegers_le (x₀ j) hR1 hnorm_xj
  have hlog : Real.log R = Real.log C_K + e * Real.log (C_K * (n : ℝ) * B) := by
    have hCK_pos : 0 < C_K := by linarith
    have hY_pos : 0 < Y := by linarith
    have hbase_pos : 0 < C_K * (n : ℝ) * B := by linarith
    rw [show R = C_K * Y from rfl, Real.log_mul hCK_pos.ne' hY_pos.ne',
      show Y = (C_K * (n : ℝ) * B) ^ e from rfl, Real.log_rpow hbase_pos]
  simpa [x, hlog] using hwh

end SiegelNumberField

/-! ### Section 5: Modified Height `A_j = max(D · h(α_j), ‖log α_j‖, 0.16)` -/

/-- The modified height `max(D · h, logAbs, 0.16)` used in linear forms in logarithms. -/
noncomputable def modifiedHeight (D h logAbs : ℝ) : ℝ :=
  max (max (D * h) logAbs) (0.16 : ℝ)

/-- The modified logarithmic height `A(α, logα) = max([K : ℚ] · h(α), ‖logα‖, 0.16)` of an
element `α` in a number field `K` with respect to a chosen complex logarithm `logα`. -/
noncomputable def modifiedLogHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) : ℝ :=
  modifiedHeight (Module.finrank ℚ K : ℝ) (weilHeight α) ‖logα‖

lemma le_modifiedHeight_left (D h logAbs : ℝ) :
    D * h ≤ modifiedHeight D h logAbs :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_modifiedHeight_mid (D h logAbs : ℝ) :
    logAbs ≤ modifiedHeight D h logAbs :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_modifiedHeight_const (D h logAbs : ℝ) :
    (0.16 : ℝ) ≤ modifiedHeight D h logAbs :=
  le_max_right _ _

lemma modifiedHeight_pos (D h logAbs : ℝ) :
    0 < modifiedHeight D h logAbs := by
  linarith [le_modifiedHeight_const D h logAbs]

lemma modifiedHeight_mono {D₁ D₂ h₁ h₂ l₁ l₂ : ℝ}
    (hD : D₁ ≤ D₂) (hD₂ : 0 ≤ D₂) (hh : h₁ ≤ h₂) (hh₁ : 0 ≤ h₁) (hl : l₁ ≤ l₂) :
    modifiedHeight D₁ h₁ l₁ ≤ modifiedHeight D₂ h₂ l₂ := by
  unfold modifiedHeight
  gcongr

section ModifiedLogHeight

variable {K : Type*} [Field K] [NumberField K]

lemma modifiedLogHeight_pos (α : K) (logα : ℂ) :
    0 < modifiedLogHeight α logα :=
  modifiedHeight_pos _ _ _

lemma le_modifiedLogHeight_const (α : K) (logα : ℂ) :
    (0.16 : ℝ) ≤ modifiedLogHeight α logα :=
  le_modifiedHeight_const _ _ _

lemma norm_log_le_modifiedLogHeight (α : K) (logα : ℂ) :
    ‖logα‖ ≤ modifiedLogHeight α logα :=
  le_modifiedHeight_mid _ _ _

lemma finrank_mul_weilHeight_le_modifiedLogHeight (α : K) (logα : ℂ) :
    (Module.finrank ℚ K : ℝ) * weilHeight α ≤ modifiedLogHeight α logα :=
  le_modifiedHeight_left _ _ _

lemma weilHeight_le_modifiedLogHeight_div (α : K) (logα : ℂ) :
    weilHeight α ≤ modifiedLogHeight α logα / (Module.finrank ℚ K : ℝ) := by
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [le_div_iff₀ hD]
  linarith [finrank_mul_weilHeight_le_modifiedLogHeight α logα]

lemma modifiedLogHeight_inv (α : K) (logα : ℂ) :
    modifiedLogHeight α⁻¹ (-logα) = modifiedLogHeight α logα := by
  simp [modifiedLogHeight, weilHeight_inv]

lemma modifiedLogHeight_pow_le (α : K) (logα : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    modifiedLogHeight (α ^ n) ((n : ℂ) * logα) ≤ (n : ℝ) * modifiedLogHeight α logα := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold modifiedLogHeight modifiedHeight
  refine max_le (max_le ?_ ?_) ?_
  · rw [weilHeight_pow]
    have h1 := finrank_mul_weilHeight_le_modifiedLogHeight α logα
    unfold modifiedLogHeight modifiedHeight at h1
    nlinarith
  · rw [norm_mul, Complex.norm_natCast]
    have h2 := norm_log_le_modifiedLogHeight α logα
    unfold modifiedLogHeight modifiedHeight at h2
    exact mul_le_mul_of_nonneg_left h2 hn0
  · have h3 := le_modifiedLogHeight_const α logα
    unfold modifiedLogHeight modifiedHeight at h3
    nlinarith

lemma modifiedLogHeight_mul_le (α β : K) (logα logβ : ℂ) :
    modifiedLogHeight (α * β) (logα + logβ) ≤
      modifiedLogHeight α logα + modifiedLogHeight β logβ := by
  unfold modifiedLogHeight modifiedHeight
  have hD0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  refine max_le (max_le ?_ ?_) ?_
  · have hmul := weilHeight_mul_le α β
    have h1 := finrank_mul_weilHeight_le_modifiedLogHeight α logα
    have h2 := finrank_mul_weilHeight_le_modifiedLogHeight β logβ
    unfold modifiedLogHeight modifiedHeight at h1 h2
    nlinarith
  · have h1 := norm_log_le_modifiedLogHeight α logα
    have h2 := norm_log_le_modifiedLogHeight β logβ
    unfold modifiedLogHeight modifiedHeight at h1 h2
    exact (norm_add_le logα logβ).trans (add_le_add h1 h2)
  · have h1 := le_modifiedLogHeight_const α logα
    have h2 := le_modifiedLogHeight_const β logβ
    unfold modifiedLogHeight modifiedHeight at h1 h2
    linarith

lemma prod_modifiedLogHeight_pos {ι : Type*} (s : Finset ι)
    (α : ι → K) (logα : ι → ℂ) :
    0 < ∏ j ∈ s, modifiedLogHeight (α j) (logα j) :=
  Finset.prod_pos fun j _ => modifiedLogHeight_pos (α j) (logα j)

/-- Liouville lower bound expressed in terms of the modified logarithmic height `A(α, logα)`. -/
theorem liouville_lower_bound_modifiedLogHeight (σ : K →+* ℂ)
    {α : K} (hα : α ≠ 0) (logα : ℂ) :
    Real.exp (-modifiedLogHeight α logα) ≤ ‖σ α‖ := by
  have h1 := liouville_inequality σ hα
  have h2 := finrank_mul_weilHeight_le_modifiedLogHeight α logα
  exact (Real.exp_le_exp.mpr (by linarith)).trans h1

end ModifiedLogHeight

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
