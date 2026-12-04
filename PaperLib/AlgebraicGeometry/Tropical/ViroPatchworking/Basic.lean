module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Univariate Real-Exponent Viro Families and Lower-Hull Subdivisions

Foundational definitions and algebraic rescaling identities for univariate real-exponent Viro
combinatorial patchworking on Mathlib's `AddMonoidAlgebra ℝ (ℕ × ℝ)`:

1. **Viro polynomial families**: `AlgebraicGeometry.ViroFamily`, `AlgebraicGeometry.viroPoly`,
   ring-homomorphism properties for `0 < t`, `AlgebraicGeometry.viroScaledX`, and
   `AlgebraicGeometry.viroLinearFactor`.
2. **Non-degenerate positive roots**: `AlgebraicGeometry.IsNondegPosRoot` and exact binomial root
   classification (`existsUnique_posRoot_of_oppositeSign_binomial`,
   `isNondegPosRoot_of_binomial_eval_eq_zero`, `not_posRoot_of_sameSign_binomial`).
3. **Convex lower-hull subdivisions**: `AlgebraicGeometry.ViroSubdivision`, `slope`, `intercept`,
   `edgeHeight`, `ofSlopes`, `IsConvex`, `facialPoly`, `remainderEval`, `remainderDerivEval`,
   `viroRescaling_eq`, `viroRescaling_deriv_eq`, `IsLowerHull`, `HasBinomialFacials`,
   `HasOppositeSignBinomialFacials`, and `sigmaFacialNondegPosRootEquivFin`.

## Main declarations

- `AlgebraicGeometry.ViroFamily`, `AlgebraicGeometry.viroPoly`, `AlgebraicGeometry.viroScaledX`,
  `AlgebraicGeometry.viroLinearFactor`
- `AlgebraicGeometry.IsNondegPosRoot`,
  `AlgebraicGeometry.existsUnique_posRoot_of_oppositeSign_binomial`,
  `AlgebraicGeometry.isNondegPosRoot_of_binomial_eval_eq_zero`,
  `AlgebraicGeometry.not_posRoot_of_sameSign_binomial`
- `AlgebraicGeometry.ViroSubdivision`, `AlgebraicGeometry.ViroSubdivision.slope`,
  `AlgebraicGeometry.ViroSubdivision.intercept`, `AlgebraicGeometry.ViroSubdivision.edgeHeight`,
  `AlgebraicGeometry.ViroSubdivision.ofSlopes`, `AlgebraicGeometry.ViroSubdivision.IsConvex`,
  `AlgebraicGeometry.ViroSubdivision.facialPoly`, `AlgebraicGeometry.ViroSubdivision.remainderEval`,
  `AlgebraicGeometry.ViroSubdivision.remainderDerivEval`,
  `AlgebraicGeometry.ViroSubdivision.viroRescaling_eq`,
  `AlgebraicGeometry.ViroSubdivision.viroRescaling_deriv_eq`,
  `AlgebraicGeometry.ViroSubdivision.IsLowerHull`,
  `AlgebraicGeometry.ViroSubdivision.HasBinomialFacials`,
  `AlgebraicGeometry.ViroSubdivision.HasOppositeSignBinomialFacials`,
  `AlgebraicGeometry.ViroSubdivision.exists_nondegPosRoot_of_oppositeSign_binomial`,
  `AlgebraicGeometry.ViroSubdivision.sigmaFacialNondegPosRootEquivFin`
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Univariate Real-Exponent Viro Polynomial Families -/

section ViroFamily

/-- A univariate real-exponent Viro polynomial family `∑ c_{p,q} t^q X^p`, represented canonically
in `AddMonoidAlgebra ℝ (ℕ × ℝ)`. -/
abbrev ViroFamily : Type := AddMonoidAlgebra ℝ (ℕ × ℝ)

/-- Evaluates a Viro polynomial family `f` at a real parameter `t`, yielding
`∑_{(p, q)} f(p, q) t^q X^p ∈ ℝ[X]`. -/
noncomputable def viroPoly (f : ViroFamily) (t : ℝ) : ℝ[X] :=
  f.coeff.sum fun pq c ↦ Polynomial.C (c * t ^ pq.2) * Polynomial.X ^ pq.1

lemma viroPoly_def (f : ViroFamily) (t : ℝ) :
    viroPoly f t = f.coeff.sum fun pq c ↦ Polynomial.C (c * t ^ pq.2) * Polynomial.X ^ pq.1 := rfl

@[simp, grind =] lemma viroPoly_zero (t : ℝ) : viroPoly 0 t = 0 := by simp [viroPoly_def]

@[simp, grind =]
lemma viroPoly_single (p : ℕ) (q c t : ℝ) :
    viroPoly (AddMonoidAlgebra.single (p, q) c) t =
      Polynomial.C (c * t ^ q) * Polynomial.X ^ p := by
  rw [viroPoly_def, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]; simp

@[simp, grind =] lemma viroPoly_one (t : ℝ) : viroPoly 1 t = 1 := by
  change viroPoly (AddMonoidAlgebra.single ((0 : ℕ), (0 : ℝ)) (1 : ℝ)) t = 1; simp

@[simp, grind =]
lemma viroPoly_add (f g : ViroFamily) (t : ℝ) :
    viroPoly (f + g) t = viroPoly f t + viroPoly g t := by
  rw [viroPoly_def, viroPoly_def, viroPoly_def, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ a b; rw [add_mul, map_add, add_mul]

@[simp, grind =] lemma viroPoly_neg (f : ViroFamily) (t : ℝ) : viroPoly (-f) t = -viroPoly f t := by
  rw [eq_neg_iff_add_eq_zero, ← viroPoly_add, neg_add_cancel, viroPoly_zero]

@[simp, grind =]
lemma viroPoly_sub (f g : ViroFamily) (t : ℝ) :
    viroPoly (f - g) t = viroPoly f t - viroPoly g t := by
  rw [sub_eq_add_neg, viroPoly_add, viroPoly_neg, sub_eq_add_neg]

lemma viroPoly_sum {ι : Type*} (s : Finset ι) (f : ι → ViroFamily) (t : ℝ) :
    viroPoly (∑ i ∈ s, f i) t = ∑ i ∈ s, viroPoly (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, viroPoly_add, ih, Finset.sum_insert ha]

lemma viroPoly_mul (f g : ViroFamily) {t : ℝ} (ht : 0 < t) :
    viroPoly (f * g) t = viroPoly f t * viroPoly g t := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
  | single pq₁ c₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
    | single pq₂ c₂ =>
      rcases pq₁ with ⟨p₁, q₁⟩; rcases pq₂ with ⟨p₂, q₂⟩
      rw [AddMonoidAlgebra.single_mul_single]
      change viroPoly (AddMonoidAlgebra.single (p₁ + p₂, q₁ + q₂) (c₁ * c₂)) t = _
      rw [viroPoly_single, viroPoly_single, viroPoly_single, Real.rpow_add ht, pow_add,
        show Polynomial.C (c₁ * c₂ * (t ^ q₁ * t ^ q₂)) =
          Polynomial.C (c₁ * t ^ q₁) * Polynomial.C (c₂ * t ^ q₂) by rw [← map_mul]; congr 1; ring]
      ring

lemma viroPoly_pow (f : ViroFamily) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    viroPoly (f ^ n) t = viroPoly f t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, viroPoly_mul _ _ ht, ih]

lemma viroPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ViroFamily) {t : ℝ} (ht : 0 < t) :
    viroPoly (∏ i ∈ s, f i) t = ∏ i ∈ s, viroPoly (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, viroPoly_mul _ _ ht, ih, Finset.prod_insert ha]

lemma eval_viroPoly (f : ViroFamily) (t y : ℝ) :
    (viroPoly f t).eval y = ∑ pq ∈ f.coeff.support, f.coeff pq * t ^ pq.2 * y ^ pq.1 := by
  rw [viroPoly_def, Finsupp.sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

lemma eval_derivative_viroPoly (f : ViroFamily) (t y : ℝ) :
    (Polynomial.derivative (viroPoly f t)).eval y =
      ∑ pq ∈ f.coeff.support, f.coeff pq * t ^ pq.2 * (pq.1 : ℝ) * y ^ (pq.1 - 1) := by
  rw [viroPoly_def, Finsupp.sum, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- The monomial Viro family `t^α X`. -/
noncomputable def viroScaledX (α : ℝ) : ViroFamily := AddMonoidAlgebra.single (1, α) 1

lemma viroScaledX_def (α : ℝ) : viroScaledX α = AddMonoidAlgebra.single (1, α) 1 := rfl

@[simp, grind =] lemma viroPoly_viroScaledX (α t : ℝ) :
    viroPoly (viroScaledX α) t = Polynomial.C (t ^ α) * Polynomial.X := by simp [viroScaledX_def]

lemma eval_viroPoly_viroScaledX (α t y : ℝ) :
    (viroPoly (viroScaledX α) t).eval y = t ^ α * y := by simp

lemma viroScaledX_pow (α : ℝ) (m : ℕ) :
    viroScaledX α ^ m = AddMonoidAlgebra.single (m, (m : ℝ) * α) 1 := by
  rw [viroScaledX_def, AddMonoidAlgebra.single_pow, one_pow]; congr 1; ext <;> simp

/-- The linear binomial Viro family `1 + t^α X`. -/
noncomputable def viroLinearFactor (α : ℝ) : ViroFamily := 1 + viroScaledX α

lemma viroLinearFactor_def (α : ℝ) : viroLinearFactor α = 1 + viroScaledX α := rfl

@[simp, grind =] lemma viroPoly_viroLinearFactor (α t : ℝ) :
    viroPoly (viroLinearFactor α) t = 1 + Polynomial.C (t ^ α) * Polynomial.X := by
  simp [viroLinearFactor_def]

lemma eval_viroPoly_viroLinearFactor (α t y : ℝ) :
    (viroPoly (viroLinearFactor α) t).eval y = 1 + t ^ α * y := by simp

lemma viroLinearFactor_pow (α : ℝ) (m : ℕ) :
    viroLinearFactor α ^ m =
      ∑ p ∈ Finset.range (m + 1),
        AddMonoidAlgebra.single (p, (p : ℝ) * α) (m.choose p : ℝ) := by
  rw [viroLinearFactor_def, add_comm, add_pow]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [one_pow, mul_one, viroScaledX_pow, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

lemma coeff_viroLinearFactor_pow (α : ℝ) (m p : ℕ) (q : ℝ) :
    (viroLinearFactor α ^ m).coeff (p, q) =
      if p ≤ m ∧ q = (p : ℝ) * α then (m.choose p : ℝ) else 0 := by
  rw [viroLinearFactor_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hp : p ≤ m
  · rw [Finset.sum_eq_single p]
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq, true_and, hp]
      by_cases hq : q = (p : ℝ) * α <;> simp [hq, eq_comm]
    · intro r _ hrp; simp [AddMonoidAlgebra.coeff_single, hrp]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hp h.1).elim]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hrp : r ≠ p := by have := Finset.mem_range.mp hr; omega
      simp [AddMonoidAlgebra.coeff_single, hrp]

lemma mem_support_viroLinearFactor_pow_iff {α : ℝ} {m : ℕ} {pq : ℕ × ℝ} :
    pq ∈ (viroLinearFactor α ^ m).coeff.support ↔ pq.1 ≤ m ∧ pq.2 = (pq.1 : ℝ) * α := by
  rw [Finsupp.mem_support_iff, coeff_viroLinearFactor_pow]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos h.1).ne'⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h').elim⟩

end ViroFamily

/-! ### 2. Non-Degenerate Positive Roots -/

section NondegPosRoot

/-- A real number `y` is a non-degenerate (simple) positive root of `P : ℝ[X]`. -/
def IsNondegPosRoot (P : ℝ[X]) (y : ℝ) : Prop :=
  0 < y ∧ P.eval y = 0 ∧ (Polynomial.derivative P).eval y ≠ 0

@[simp, grind =] lemma isNondegPosRoot_iff {P : ℝ[X]} {y : ℝ} :
    IsNondegPosRoot P y ↔ 0 < y ∧ P.eval y = 0 ∧ (Polynomial.derivative P).eval y ≠ 0 := Iff.rfl

/-- Non-vacuity witness: `1` is a non-degenerate positive root of `X - 1`. -/
theorem exists_isNondegPosRoot : ∃ (P : ℝ[X]) (y : ℝ), IsNondegPosRoot P y :=
  ⟨Polynomial.X - 1, 1, zero_lt_one, by simp, by simp⟩

/-- Non-tautology witness: `1` is a positive root of `(X - 1)^2` that is not non-degenerate. -/
theorem exists_not_isNondegPosRoot :
    ∃ (P : ℝ[X]) (y : ℝ), 0 < y ∧ P.eval y = 0 ∧ ¬ IsNondegPosRoot P y :=
  ⟨(Polynomial.X - 1) ^ 2, 1, zero_lt_one, by simp,
    fun h ↦ h.2.2 (by simp [Polynomial.derivative_pow])⟩

/-- An opposite-sign real binomial `a X^p + b X^q` (`p < q`, `a * b < 0`) has a unique positive
root `(-a / b) ^ (1 / (q - p))`. -/
theorem existsUnique_posRoot_of_oppositeSign_binomial {p q : ℕ} (hpq : p < q) {a b : ℝ}
    (hab : a * b < 0) :
    ∃! y : ℝ, 0 < y ∧
      (Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q).eval y = 0 := by
  have hb_ne : b ≠ 0 := fun hb ↦ by rw [hb, mul_zero] at hab; exact lt_irrefl 0 hab
  have hratio_pos : 0 < -a / b := div_pos_iff.mpr <| (lt_or_gt_of_ne hb_ne).elim
    (fun hb ↦ Or.inr ⟨by nlinarith, hb⟩) (fun hb ↦ Or.inl ⟨by nlinarith, hb⟩)
  have hd_pos : (0 : ℝ) < (q - p : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpq)
  let r : ℝ := (-a / b) ^ ((1 : ℝ) / ((q - p : ℕ) : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hratio_pos _
  have hr_pow : r ^ (q - p) = -a / b := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have heval_iff : ∀ {y : ℝ}, 0 < y →
      ((Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q).eval y = 0 ↔
        y ^ (q - p) = -a / b) := fun {y} hy ↦ by
    have hfact : (Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q).eval y =
        y ^ p * (a + b * y ^ (q - p)) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      conv_lhs => rw [(Nat.add_sub_cancel' hpq.le).symm, pow_add]
      ring
    rw [hfact, mul_eq_zero, or_iff_right (pow_pos hy p).ne']
    exact ⟨fun h ↦ eq_div_of_mul_eq hb_ne (by linarith),
      fun h ↦ by rw [h, mul_div_cancel₀ _ hb_ne]; ring⟩
  exact ⟨r, ⟨hr_pos, (heval_iff hr_pos).mpr hr_pow⟩, fun y ⟨hy_pos, hy_eval⟩ ↦
    (pow_left_inj₀ hy_pos.le hr_pos.le (Nat.sub_pos_of_lt hpq).ne').mp
      (((heval_iff hy_pos).mp hy_eval).trans hr_pow.symm)⟩

/-- Every positive root of a real binomial `a X^p + b X^q` with `p < q` and `a ≠ 0` is
non-degenerate. -/
theorem isNondegPosRoot_of_binomial_eval_eq_zero {p q : ℕ} (hpq : p < q) {a b y : ℝ}
    (ha : a ≠ 0) (hy : 0 < y)
    (heval : (Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q).eval y = 0) :
    IsNondegPosRoot (Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q) y := by
  refine ⟨hy, heval, fun hd0 ↦ ?_⟩
  have hby : b * y ^ q = -(a * y ^ p) := eq_neg_of_add_eq_zero_right (by simpa using heval)
  have hpow_q : y ^ (q - 1) * y = y ^ q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hderiv :
      (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ p +
          Polynomial.C b * Polynomial.X ^ q)).eval y * y = ((p : ℝ) - (q : ℝ)) * (a * y ^ p) := by
    simp only [map_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · have : b * ((q : ℝ) * y ^ (q - 1)) * y = (q : ℝ) * (b * (y ^ (q - 1) * y)) := by ring
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero, mul_one, zero_sub]
      rw [this, hpow_q, hby]; simp
    · have hpow_p : y ^ (p - 1) * y = y ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_pos]
      linear_combination (p : ℝ) * a * hpow_p + (q : ℝ) * b * hpow_q + (q : ℝ) * hby
  rw [hd0, zero_mul] at hderiv
  exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_lt.mpr hpq).ne)
    (mul_ne_zero ha (pow_pos hy p).ne') hderiv.symm

/-- A same-sign real binomial `a X^p + b X^q` (`0 < a * b`) has no positive roots. -/
theorem not_posRoot_of_sameSign_binomial {p q : ℕ} {a b y : ℝ} (hab : 0 < a * b) (hy : 0 < y) :
    (Polynomial.C a * Polynomial.X ^ p + Polynomial.C b * Polynomial.X ^ q).eval y ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (add_pos (mul_pos ha (pow_pos hy p)) (mul_pos hb (pow_pos hy q))).ne'
  · exact (add_neg (mul_neg_of_neg_of_pos ha (pow_pos hy p))
      (mul_neg_of_neg_of_pos hb (pow_pos hy q))).ne

end NondegPosRoot

/-! ### 3. Convex Lower-Hull Subdivisions and Rescaling -/

/-- A piecewise-linear lower-hull subdivision with `l` edges and `l + 1` vertices
`(p k, h k) ∈ ℕ × ℝ`. -/
@[ext]
structure ViroSubdivision (l : ℕ) where
  /-- Horizontal integer exponent coordinates `p₀, …, p_l`. -/
  p : Fin (l + 1) → ℕ
  /-- Vertical real height coordinates `h₀, …, h_l`. -/
  h : Fin (l + 1) → ℝ

namespace ViroSubdivision

section Basic

variable {l : ℕ}

/-- Slope `(h_{i+1} - h_i) / (p_{i+1} - p_i)` of the `i`-th subdivision edge. -/
noncomputable def slope (S : ViroSubdivision l) (i : Fin l) : ℝ :=
  (S.h i.succ - S.h i.castSucc) / ((S.p i.succ : ℝ) - (S.p i.castSucc : ℝ))

lemma slope_def (S : ViroSubdivision l) (i : Fin l) :
    S.slope i = (S.h i.succ - S.h i.castSucc) / ((S.p i.succ : ℝ) - (S.p i.castSucc : ℝ)) := rfl

/-- Vertical intercept `h_i - slope_i * p_i` of the affine line extending the `i`-th edge. -/
noncomputable def intercept (S : ViroSubdivision l) (i : Fin l) : ℝ :=
  S.h i.castSucc - S.slope i * (S.p i.castSucc : ℝ)

lemma intercept_def (S : ViroSubdivision l) (i : Fin l) :
    S.intercept i = S.h i.castSucc - S.slope i * (S.p i.castSucc : ℝ) := rfl

/-- Affine height `slope_i * x + intercept_i` of the `i`-th edge at coordinate `x`. -/
noncomputable def edgeHeight (S : ViroSubdivision l) (i : Fin l) (x : ℝ) : ℝ :=
  S.slope i * x + S.intercept i

lemma edgeHeight_def (S : ViroSubdivision l) (i : Fin l) (x : ℝ) :
    S.edgeHeight i x = S.slope i * x + S.intercept i := rfl

lemma edgeHeight_eq_sub_castSucc (S : ViroSubdivision l) (i : Fin l) (x : ℝ) :
    S.edgeHeight i x = S.h i.castSucc + S.slope i * (x - (S.p i.castSucc : ℝ)) := by
  rw [edgeHeight_def, intercept_def]; ring

@[simp, grind =] lemma edgeHeight_castSucc (S : ViroSubdivision l) (i : Fin l) :
    S.edgeHeight i (S.p i.castSucc : ℝ) = S.h i.castSucc := by
  rw [edgeHeight_eq_sub_castSucc, sub_self, mul_zero, add_zero]

lemma edgeHeight_succ {S : ViroSubdivision l} {i : Fin l} (hplt : S.p i.castSucc < S.p i.succ) :
    S.edgeHeight i (S.p i.succ : ℝ) = S.h i.succ := by
  rw [edgeHeight_eq_sub_castSucc, slope_def,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Nat.cast_lt.mpr hplt).ne')]; ring

lemma edgeHeight_eq_sub_succ {S : ViroSubdivision l} {i : Fin l}
    (hplt : S.p i.castSucc < S.p i.succ) (x : ℝ) :
    S.edgeHeight i x = S.h i.succ + S.slope i * (x - (S.p i.succ : ℝ)) := by
  have hmul : S.slope i * ((S.p i.succ : ℝ) - (S.p i.castSucc : ℝ)) =
      S.h i.succ - S.h i.castSucc := by
    rw [slope_def, div_mul_cancel₀ _ (sub_ne_zero.mpr (Nat.cast_lt.mpr hplt).ne')]
  rw [edgeHeight_eq_sub_castSucc]; linarith

/-- Constructs a `ViroSubdivision l` from horizontal coordinates `p`, initial height `h₀`, and
prescribed edge slopes `a`. -/
noncomputable def ofSlopes (p : Fin (l + 1) → ℕ) (h₀ : ℝ) (a : Fin l → ℝ) : ViroSubdivision l where
  p := p
  h k := h₀ + ∑ j : Fin l with j.1 < k.1, a j * ((p j.succ : ℝ) - (p j.castSucc : ℝ))

@[simp, grind =] lemma ofSlopes_p (p : Fin (l + 1) → ℕ) (h₀ : ℝ) (a : Fin l → ℝ) :
    (ofSlopes p h₀ a).p = p := rfl

@[simp, grind =] lemma ofSlopes_h_zero (p : Fin (l + 1) → ℕ) (h₀ : ℝ) (a : Fin l → ℝ) :
    (ofSlopes p h₀ a).h 0 = h₀ := by simp [ofSlopes]

private lemma filter_lt_succ_eq_insert {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun j : Fin k ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter fun j : Fin k ↦ j.1 < i.castSucc.1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega

lemma ofSlopes_h_succ_sub_castSucc (p : Fin (l + 1) → ℕ) (h₀ : ℝ) (a : Fin l → ℝ) (i : Fin l) :
    (ofSlopes p h₀ a).h i.succ - (ofSlopes p h₀ a).h i.castSucc =
      a i * ((p i.succ : ℝ) - (p i.castSucc : ℝ)) := by
  dsimp only [ofSlopes]; rw [filter_lt_succ_eq_insert, Finset.sum_insert (by simp)]; ring

lemma ofSlopes_slope {p : Fin (l + 1) → ℕ} (h₀ : ℝ) (a : Fin l → ℝ) {i : Fin l}
    (hplt : p i.castSucc < p i.succ) : (ofSlopes p h₀ a).slope i = a i := by
  rw [slope_def, ofSlopes_h_succ_sub_castSucc, ofSlopes_p,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Nat.cast_lt.mpr hplt).ne')]

/-- Strict convexity of a Viro subdivision: strictly increasing horizontal coordinates and strictly
increasing edge slopes. -/
def IsConvex (S : ViroSubdivision l) : Prop := StrictMono S.p ∧ StrictMono S.slope

@[simp, grind =] lemma isConvex_iff (S : ViroSubdivision l) :
    S.IsConvex ↔ StrictMono S.p ∧ StrictMono S.slope := Iff.rfl

lemma IsConvex.p_castSucc_lt_succ {S : ViroSubdivision l} (hS : S.IsConvex) (i : Fin l) :
    S.p i.castSucc < S.p i.succ := hS.1 Fin.castSucc_lt_succ

lemma isConvex_ofSlopes {p : Fin (l + 1) → ℕ} (hp : StrictMono p) (h₀ : ℝ) {a : Fin l → ℝ}
    (ha : StrictMono a) : (ofSlopes p h₀ a).IsConvex := by
  refine ⟨hp, fun i j hij ↦ ?_⟩
  rw [ofSlopes_slope h₀ a (hp Fin.castSucc_lt_succ), ofSlopes_slope h₀ a (hp Fin.castSucc_lt_succ)]
  exact ha hij

/-- Facial subpolynomial `f^{(i)}(X)` collecting all terms `(p, q)` of `f` lying on the `i`-th
edge segment `[(p_i, h_i), (p_{i+1}, h_{i+1})]`. -/
noncomputable def facialPoly (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) : ℝ[X] := by
  classical
  exact ∑ pq ∈ f.coeff.support.filter (fun pq ↦
      S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1),
    Polynomial.C (f.coeff pq) * Polynomial.X ^ pq.1

lemma facialPoly_def (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) :
    S.facialPoly f i =
      ∑ pq ∈ f.coeff.support.filter (fun pq ↦
          S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1),
        Polynomial.C (f.coeff pq) * Polynomial.X ^ pq.1 := by
  classical unfold facialPoly; congr

@[simp, grind =] lemma facialPoly_zero (S : ViroSubdivision l) (i : Fin l) :
    S.facialPoly 0 i = 0 := by classical rw [facialPoly_def]; simp

lemma coeff_facialPoly (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) (m : ℕ) :
    (S.facialPoly f i).coeff m =
      if S.p i.castSucc ≤ m ∧ m ≤ S.p i.succ then f.coeff (m, S.edgeHeight i m) else 0 := by
  classical
  rw [facialPoly_def, Polynomial.finsetSum_coeff]
  by_cases hm : S.p i.castSucc ≤ m ∧ m ≤ S.p i.succ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    by_cases hmem : (m, S.edgeHeight i m) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (m, S.edgeHeight i m)]
      · simp
      · intro pq hpq hne; rw [Finset.mem_filter] at hpq
        have hne1 : m ≠ pq.1 := fun h ↦
          hne (Prod.ext h.symm (hpq.2.2.2.trans (by rw [← h])))
        simp [hne1]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hm.1, hm.2, rfl⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun pq hpq ↦ by
        rw [Finset.mem_filter] at hpq
        have hne1 : m ≠ pq.1 := fun h ↦ by
          have hpq_eq : pq = (m, S.edgeHeight i m) :=
            Prod.ext h.symm (hpq.2.2.2.trans (by rw [← h]))
          exact hmem (hpq_eq ▸ hpq.1)
        simp [hne1]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact Finset.sum_eq_zero fun pq hpq ↦ by
      rw [Finset.mem_filter] at hpq
      simp [show m ≠ pq.1 from fun h ↦ hm (h.symm ▸ ⟨hpq.2.1, hpq.2.2.1⟩)]

/-- Rescaled remainder `g^{(i)}(y, t)` collecting all non-facial terms of `f` after the
substitution `y ↦ y t^{-slope_i}` and division by `t^{intercept_i}`. -/
noncomputable def remainderEval (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l)
    (y t : ℝ) : ℝ := by
  classical
  exact ∑ pq ∈ f.coeff.support.filter (fun pq ↦
      ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1)),
    f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * y ^ pq.1

lemma remainderEval_def (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) (y t : ℝ) :
    S.remainderEval f i y t =
      ∑ pq ∈ f.coeff.support.filter (fun pq ↦
          ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1)),
        f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * y ^ pq.1 := by
  classical unfold remainderEval; congr

/-- Derivative of `S.remainderEval f i y t` with respect to `y`. -/
noncomputable def remainderDerivEval (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l)
    (y t : ℝ) : ℝ := by
  classical
  exact ∑ pq ∈ f.coeff.support.filter (fun pq ↦
      ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1)),
    f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * (pq.1 : ℝ) * y ^ (pq.1 - 1)

lemma remainderDerivEval_def (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) (y t : ℝ) :
    S.remainderDerivEval f i y t =
      ∑ pq ∈ f.coeff.support.filter (fun pq ↦
          ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1)),
        f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * (pq.1 : ℝ) * y ^ (pq.1 - 1) := by
  classical unfold remainderDerivEval; congr

/-- **Viro rescaling decomposition**: for `0 < t` and every edge `i : Fin l`,
`(viroPoly f t).eval (y * t ^ (-S.slope i)) / t ^ (S.intercept i)` equals
`(S.facialPoly f i).eval y + S.remainderEval f i y t`. -/
theorem viroRescaling_eq (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    (viroPoly f t).eval (y * t ^ (-S.slope i)) / t ^ S.intercept i =
      (S.facialPoly f i).eval y + S.remainderEval f i y t := by
  classical
  let P : ℕ × ℝ → Prop := fun pq ↦
    S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1
  have hterm : ∀ pq : ℕ × ℝ,
      f.coeff pq * t ^ pq.2 * (y * t ^ (-S.slope i)) ^ pq.1 / t ^ S.intercept i =
        f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * y ^ pq.1 := fun pq ↦ by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-S.slope i)), ← Real.rpow_mul ht.le]
    have hpow : t ^ pq.2 * t ^ (-S.slope i * (pq.1 : ℝ)) / t ^ S.intercept i =
        t ^ (pq.2 - S.edgeHeight i pq.1) := by
      rw [← Real.rpow_add ht, ← Real.rpow_sub ht, edgeHeight_def]; congr 1; ring
    rw [← hpow]; ring
  rw [eval_viroPoly, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
  rw [← Finset.sum_filter_add_sum_filter_not f.coeff.support P]; congr 1
  · rw [facialPoly_def, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun pq hpq ↦ by
      rw [hterm pq, (Finset.mem_filter.mp hpq).2.2.2, sub_self, Real.rpow_zero, mul_one]; simp
  · rw [remainderEval_def]; exact Finset.sum_congr rfl fun pq _ ↦ hterm pq

/-- Derivative version of `viroRescaling_eq` with respect to the rescaled variable `y`. -/
theorem viroRescaling_deriv_eq (S : ViroSubdivision l) (f : ViroFamily) (i : Fin l) {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    (Polynomial.derivative (viroPoly f t)).eval (y * t ^ (-S.slope i)) *
        t ^ (-S.slope i) / t ^ S.intercept i =
      (Polynomial.derivative (S.facialPoly f i)).eval y + S.remainderDerivEval f i y t := by
  classical
  let P : ℕ × ℝ → Prop := fun pq ↦
    S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1
  have hterm : ∀ pq : ℕ × ℝ,
      f.coeff pq * t ^ pq.2 * (pq.1 : ℝ) * (y * t ^ (-S.slope i)) ^ (pq.1 - 1) *
          t ^ (-S.slope i) / t ^ S.intercept i =
        f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * (pq.1 : ℝ) * y ^ (pq.1 - 1) :=
    fun pq ↦ by
      rcases Nat.eq_zero_or_pos pq.1 with hp0 | hp_pos
      · simp [hp0]
      · rw [mul_pow, ← Real.rpow_natCast (t ^ (-S.slope i)), ← Real.rpow_mul ht.le]
        have hsub : ((pq.1 - 1 : ℕ) : ℝ) + 1 = (pq.1 : ℝ) := by
          rw [Nat.cast_sub hp_pos, Nat.cast_one, sub_add_cancel]
        have hpow : t ^ pq.2 * t ^ (-S.slope i * ((pq.1 - 1 : ℕ) : ℝ)) * t ^ (-S.slope i) /
            t ^ S.intercept i = t ^ (pq.2 - S.edgeHeight i pq.1) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_sub ht, edgeHeight_def]
          congr 1; linear_combination -S.slope i * hsub
        rw [← hpow]; ring
  rw [eval_derivative_viroPoly, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  rw [← Finset.sum_filter_add_sum_filter_not f.coeff.support P]; congr 1
  · rw [facialPoly_def, map_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun pq hpq ↦ by
      rw [hterm pq, (Finset.mem_filter.mp hpq).2.2.2, sub_self, Real.rpow_zero, mul_one]
      simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  · rw [remainderDerivEval_def]; exact Finset.sum_congr rfl fun pq _ ↦ hterm pq

/-- `S` is the lower convex hull subdivision of `f` if `S` is strictly convex, every support point
`(p, q)` of `f` lies in `[p₀, p_l]` and weakly above every edge line `S.edgeHeight i p` (attaining
equality on edge `i` only inside `[p_i, p_{i+1}]`), every vertex `(S.p k, S.h k)` belongs to the
support of `f`, and at `p = S.p 0` every support point satisfies `S.h 0 ≤ q`. -/
def IsLowerHull (S : ViroSubdivision l) (f : ViroFamily) : Prop :=
  S.IsConvex ∧
    (∀ pq ∈ f.coeff.support, S.p 0 ≤ pq.1 ∧ pq.1 ≤ S.p (Fin.last l)) ∧
    (∀ q : ℝ, (S.p 0, q) ∈ f.coeff.support → S.h 0 ≤ q) ∧
    (∀ (i : Fin l), ∀ pq ∈ f.coeff.support,
      S.edgeHeight i pq.1 ≤ pq.2 ∧
        (pq.2 = S.edgeHeight i pq.1 → S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ)) ∧
    (∀ k : Fin (l + 1), (S.p k, S.h k) ∈ f.coeff.support)

@[simp, grind =] lemma isLowerHull_iff (S : ViroSubdivision l) (f : ViroFamily) :
    S.IsLowerHull f ↔
      S.IsConvex ∧
        (∀ pq ∈ f.coeff.support, S.p 0 ≤ pq.1 ∧ pq.1 ≤ S.p (Fin.last l)) ∧
        (∀ q : ℝ, (S.p 0, q) ∈ f.coeff.support → S.h 0 ≤ q) ∧
        (∀ (i : Fin l), ∀ pq ∈ f.coeff.support,
          S.edgeHeight i pq.1 ≤ pq.2 ∧
            (pq.2 = S.edgeHeight i pq.1 → S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ)) ∧
        (∀ k : Fin (l + 1), (S.p k, S.h k) ∈ f.coeff.support) := Iff.rfl

lemma IsLowerHull.vertex_coeff_ne_zero {S : ViroSubdivision l} {f : ViroFamily}
    (h : S.IsLowerHull f) (k : Fin (l + 1)) : f.coeff (S.p k, S.h k) ≠ 0 :=
  Finsupp.mem_support_iff.mp (h.2.2.2.2 k)

lemma IsLowerHull.strict_gap_of_not_on_edge {S : ViroSubdivision l} {f : ViroFamily}
    (h : S.IsLowerHull f) (i : Fin l) {pq : ℕ × ℝ} (hpq : pq ∈ f.coeff.support)
    (hnot : ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1)) :
    0 < pq.2 - S.edgeHeight i pq.1 :=
  sub_pos.mpr (lt_of_le_of_ne (h.2.2.2.1 i pq hpq).1 fun heq ↦
    hnot ⟨((h.2.2.2.1 i pq hpq).2 heq.symm).1, ((h.2.2.2.1 i pq hpq).2 heq.symm).2, heq.symm⟩)

/-- Strict convexity and weak edge inequalities automatically imply segment localization whenever
equality holds on an edge. -/
theorem isLowerHull_of_edgeHeight_le {S : ViroSubdivision l} {f : ViroFamily}
    (hconv : S.IsConvex)
    (hbounds : ∀ pq ∈ f.coeff.support, S.p 0 ≤ pq.1 ∧ pq.1 ≤ S.p (Fin.last l))
    (hzero : ∀ q : ℝ, (S.p 0, q) ∈ f.coeff.support → S.h 0 ≤ q)
    (hedge : ∀ (i : Fin l), ∀ pq ∈ f.coeff.support, S.edgeHeight i pq.1 ≤ pq.2)
    (hvert : ∀ k : Fin (l + 1), (S.p k, S.h k) ∈ f.coeff.support) : S.IsLowerHull f := by
  refine ⟨hconv, hbounds, hzero, fun i pq hpq ↦ ⟨hedge i pq hpq, fun heq ↦ ⟨?_, ?_⟩⟩, hvert⟩
  · by_contra hlt; push Not at hlt
    have hi_pos : 0 < i.1 := by_contra fun hi0 ↦
      not_lt_of_ge (hbounds pq hpq).1 ((Fin.ext (by simp; omega) : i.castSucc = 0) ▸ hlt)
    let j : Fin l := ⟨i.1 - 1, by omega⟩
    have hj_le := hedge j pq hpq
    rw [edgeHeight_eq_sub_succ (hconv.p_castSucc_lt_succ j),
      show j.succ = i.castSucc by ext; simp [j]; omega] at hj_le
    rw [edgeHeight_eq_sub_castSucc] at heq
    have hsl := hconv.2 (show j < i from Fin.mk_lt_mk.mpr (by omega))
    have : (pq.1 : ℝ) < (S.p i.castSucc : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith
  · by_contra hgt; push Not at hgt
    have hi_lt : i.1 + 1 < l := by_contra fun hge ↦
      not_lt_of_ge (hbounds pq hpq).2 ((Fin.ext (by simp; omega) : i.succ = Fin.last l) ▸ hgt)
    let j : Fin l := ⟨i.1 + 1, hi_lt⟩
    have hj_le := hedge j pq hpq
    rw [edgeHeight_eq_sub_castSucc, show j.castSucc = i.succ by ext; simp [j]] at hj_le
    rw [edgeHeight_eq_sub_succ (hconv.p_castSucc_lt_succ i)] at heq
    have hsl := hconv.2 (show i < j from Fin.mk_lt_mk.mpr (by omega))
    have : (S.p i.succ : ℝ) < (pq.1 : ℝ) := Nat.cast_lt.mpr hgt
    nlinarith

/-- When `0 < l`, the condition at `S.p 0` is implied by the `0`-th edge inequality. -/
theorem isLowerHull_of_pos {S : ViroSubdivision l} {f : ViroFamily} (hl : 0 < l)
    (hconv : S.IsConvex)
    (hbounds : ∀ pq ∈ f.coeff.support, S.p 0 ≤ pq.1 ∧ pq.1 ≤ S.p (Fin.last l))
    (hedge : ∀ (i : Fin l), ∀ pq ∈ f.coeff.support, S.edgeHeight i pq.1 ≤ pq.2)
    (hvert : ∀ k : Fin (l + 1), (S.p k, S.h k) ∈ f.coeff.support) : S.IsLowerHull f :=
  isLowerHull_of_edgeHeight_le hconv hbounds
    (fun q hq ↦ by
      have h0 := hedge ⟨0, hl⟩ (S.p 0, q) hq
      have hc : (⟨0, hl⟩ : Fin l).castSucc = 0 := rfl
      rwa [← hc, edgeHeight_castSucc] at h0)
    hedge hvert

/-- Every facial subpolynomial `S.facialPoly f i` is a binomial supported on the two endpoints
`(S.p i.castSucc, S.h i.castSucc)` and `(S.p i.succ, S.h i.succ)`. -/
def HasBinomialFacials (S : ViroSubdivision l) (f : ViroFamily) : Prop :=
  ∀ i : Fin l,
    S.facialPoly f i =
      Polynomial.C (f.coeff (S.p i.castSucc, S.h i.castSucc)) * Polynomial.X ^ S.p i.castSucc +
        Polynomial.C (f.coeff (S.p i.succ, S.h i.succ)) * Polynomial.X ^ S.p i.succ

@[simp, grind =] lemma hasBinomialFacials_iff (S : ViroSubdivision l) (f : ViroFamily) :
    S.HasBinomialFacials f ↔
      ∀ i : Fin l,
        S.facialPoly f i =
          Polynomial.C (f.coeff (S.p i.castSucc, S.h i.castSucc)) * Polynomial.X ^ S.p i.castSucc +
            Polynomial.C (f.coeff (S.p i.succ, S.h i.succ)) * Polynomial.X ^ S.p i.succ := Iff.rfl

/-- Every facial subpolynomial is a binomial whose endpoint coefficients have opposite signs. -/
def HasOppositeSignBinomialFacials (S : ViroSubdivision l) (f : ViroFamily) : Prop :=
  S.HasBinomialFacials f ∧
    ∀ i : Fin l, f.coeff (S.p i.castSucc, S.h i.castSucc) * f.coeff (S.p i.succ, S.h i.succ) < 0

@[simp, grind =] lemma hasOppositeSignBinomialFacials_iff (S : ViroSubdivision l) (f : ViroFamily) :
    S.HasOppositeSignBinomialFacials f ↔
      S.HasBinomialFacials f ∧
        ∀ i : Fin l,
          f.coeff (S.p i.castSucc, S.h i.castSucc) * f.coeff (S.p i.succ, S.h i.succ) < 0 := Iff.rfl

/-- On an opposite-sign binomial face of a lower-hull subdivision, `S.facialPoly f i` has a unique
positive root, and it is non-degenerate. -/
theorem exists_nondegPosRoot_of_oppositeSign_binomial {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (hOpp : S.HasOppositeSignBinomialFacials f) (i : Fin l) :
    ∃! y : ℝ, IsNondegPosRoot (S.facialPoly f i) y := by
  rw [hOpp.1 i]
  obtain ⟨r, ⟨hr_pos, hr_eval⟩, hr_uniq⟩ :=
    existsUnique_posRoot_of_oppositeSign_binomial (hS.1.p_castSucc_lt_succ i) (hOpp.2 i)
  exact ⟨r, isNondegPosRoot_of_binomial_eval_eq_zero (hS.1.p_castSucc_lt_succ i)
    (hS.vertex_coeff_ne_zero i.castSucc) hr_pos hr_eval, fun y hy ↦ hr_uniq y ⟨hy.1, hy.2.1⟩⟩

/-- Canonical equivalence `(Σ i : Fin l, {y // IsNondegPosRoot (S.facialPoly f i) y}) ≃ Fin l` for
opposite-sign binomial facials. -/
noncomputable def sigmaFacialNondegPosRootEquivFin {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (hOpp : S.HasOppositeSignBinomialFacials f) :
    (Σ i : Fin l, {y : ℝ // IsNondegPosRoot (S.facialPoly f i) y}) ≃ Fin l where
  toFun x := x.1
  invFun i := ⟨i, ⟨(exists_nondegPosRoot_of_oppositeSign_binomial hS hOpp i).choose,
    (exists_nondegPosRoot_of_oppositeSign_binomial hS hOpp i).choose_spec.1⟩⟩
  left_inv x := by
    rcases x with ⟨i, ⟨y, hy⟩⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext
      ((exists_nondegPosRoot_of_oppositeSign_binomial hS hOpp i).choose_spec.2 y hy).symm))
  right_inv _ := rfl

end Basic

end ViroSubdivision

end AlgebraicGeometry
