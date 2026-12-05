module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.Basic
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.FlagValuation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomial Fraction-Field Valuations for Cutkosky's Theorem

For a field `k` and a natural number `d`, let `R = MvPolynomial (Fin d) k` and
`F = FractionRing R`. This module constructs:

1. `lexFlagValFrac k d`: the fraction-field extension of `MvPolynomial.lexFlagValuation k d` to `F`,
   whose residue field is `k` and whose coordinates on nonzero polynomials lie in
   `[0, totalDegree]`.
2. `degInfSubring k d : ValuationSubring F`: the total-degree valuation subring at infinity,
   consisting of rational functions `p / q` with `totalDegree p ≤ totalDegree q`, together with
   the denominator-clearing lemma `exists_pow_inv_X_mul_mem_integralClosure_degInfSubring`.

## Main declarations

- `AlgebraicGeometry.CutkoskyProof.lexFlagValFrac`, `lexFlagValFrac_algebraMap`,
  `lexFlagValFrac_surjective`, `lexFlagValFrac_coord_bound`, `lexFlagValFrac_exists_sub_gt_zero`:
  extension of the lexicographic flag valuation to `FractionRing (MvPolynomial (Fin d) k)`.
- `AlgebraicGeometry.CutkoskyProof.degInfSubring`, `algebraMap_mem_degInfSubring`,
  `inv_X_mem_degInfSubring`, `totalDegree_le_of_inv_X_pow_mul_mem`, `X_notMem_degInfSubring`,
  `exists_pow_inv_X_mul_mem_degInfSubring`,
  `exists_pow_inv_X_mul_mem_integralClosure_degInfSubring`: total-degree valuation subring at
  infinity and denominator-clearing into its integral closure.
-/

public section

open MvPolynomial Polynomial

universe u

namespace AlgebraicGeometry.CutkoskyProof

/-! ### Part 1: Lexicographic Flag Valuation on `FractionRing (MvPolynomial (Fin d) k)` -/

private abbrev PolyR (k : Type u) [CommSemiring k] (d : ℕ) := MvPolynomial (Fin d) k

private abbrev FracF (k : Type u) [Field k] (d : ℕ) := FractionRing (MvPolynomial (Fin d) k)

section LexFlagFrac

variable (k : Type u) [Field k] (d : ℕ)

private lemma exists_coe_lexFlag {p : MvPolynomial (Fin d) k} (hp : p ≠ 0) :
    ∃ γ : Lex (Fin d →₀ ℤ),
      MvPolynomial.lexFlagValuation k d p = (γ : WithTop (Lex (Fin d →₀ ℤ))) :=
  (MvPolynomial.lexFlagValuation k d).toLinearValuation.exists_coe_eq_of_ne_zero hp

private noncomputable def lexFlagValPoly (p : MvPolynomial (Fin d) k) : Lex (Fin d →₀ ℤ) := by
  classical
  exact if hp : p = 0 then 0 else Classical.choose (exists_coe_lexFlag k d hp)

private lemma lexFlagValuation_eq_coe_valPoly {p : MvPolynomial (Fin d) k} (hp : p ≠ 0) :
    MvPolynomial.lexFlagValuation k d p =
      (lexFlagValPoly k d p : WithTop (Lex (Fin d →₀ ℤ))) := by
  classical
  simp only [lexFlagValPoly, hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_coe_lexFlag k d hp)

private lemma lexFlagValPoly_mul {p q : MvPolynomial (Fin d) k} (hp : p ≠ 0) (hq : q ≠ 0) :
    lexFlagValPoly k d (p * q) = lexFlagValPoly k d p + lexFlagValPoly k d q := by
  have h1 := lexFlagValuation_eq_coe_valPoly k d (mul_ne_zero hp hq)
  rw [(MvPolynomial.lexFlagValuation k d).map_mul, lexFlagValuation_eq_coe_valPoly k d hp,
    lexFlagValuation_eq_coe_valPoly k d hq, ← WithTop.coe_add] at h1
  exact WithTop.coe_eq_coe.mp h1.symm

private lemma lexFlagValPoly_one : lexFlagValPoly k d 1 = 0 := by
  have h1 := lexFlagValuation_eq_coe_valPoly k d (one_ne_zero : (1 : MvPolynomial (Fin d) k) ≠ 0)
  rw [(MvPolynomial.lexFlagValuation k d).map_one, ← WithTop.coe_zero] at h1
  exact WithTop.coe_eq_coe.mp h1.symm

private lemma lexFlagValPoly_C {c : k} (hc : c ≠ 0) :
    lexFlagValPoly k d (MvPolynomial.C c) = 0 := by
  have h1 := lexFlagValuation_eq_coe_valPoly k d (MvPolynomial.C_ne_zero.mpr hc)
  have h2 : MvPolynomial.lexFlagValuation k d (MvPolynomial.C c) = 0 :=
    (MvPolynomial.lexFlagValuation k d).map_algebraMap_of_ne_zero hc
  rw [h2, ← WithTop.coe_zero] at h1
  exact WithTop.coe_eq_coe.mp h1.symm

private lemma lexFlagValPoly_sub_eq_of_frac_eq {p₁ p₂ q₁ q₂ : MvPolynomial (Fin d) k}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : p₁ * q₂ = p₂ * q₁) :
    lexFlagValPoly k d p₁ - lexFlagValPoly k d q₁ =
      lexFlagValPoly k d p₂ - lexFlagValPoly k d q₂ := by
  have h := congrArg (lexFlagValPoly k d) heq
  rw [lexFlagValPoly_mul k d hp₁ hq₂, lexFlagValPoly_mul k d hp₂ hq₁] at h
  exact sub_eq_sub_iff_add_eq_add.mpr h

private noncomputable def lexFlagValFracFun (x : FracF k d) : WithTop (Lex (Fin d →₀ ℤ)) := by
  classical
  exact if hx : x = 0 then ⊤
  else
    let pq := Classical.choose (IsLocalization.surj (nonZeroDivisors (PolyR k d)) x)
    ((lexFlagValPoly k d pq.1 - lexFlagValPoly k d pq.2.1 : Lex (Fin d →₀ ℤ)) :
      WithTop (Lex (Fin d →₀ ℤ)))

private lemma lexFlagValFracFun_eq_of_mul_eq {x : FracF k d} {p q : PolyR k d}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : x * algebraMap (PolyR k d) (FracF k d) q = algebraMap (PolyR k d) (FracF k d) p) :
    lexFlagValFracFun k d x =
      ((lexFlagValPoly k d p - lexFlagValPoly k d q : Lex (Fin d →₀ ℤ)) :
        WithTop (Lex (Fin d →₀ ℤ))) := by
  classical
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact hp ((IsFractionRing.injective (PolyR k d) (FracF k d)) (h.symm.trans (map_zero _).symm))
  simp only [lexFlagValFracFun, hx, ↓reduceDIte]
  set pq := Classical.choose (IsLocalization.surj (nonZeroDivisors (PolyR k d)) x)
  have hpq : x * algebraMap (PolyR k d) (FracF k d) pq.2.1 =
      algebraMap (PolyR k d) (FracF k d) pq.1 :=
    Classical.choose_spec (IsLocalization.surj (nonZeroDivisors (PolyR k d)) x)
  have hq' : pq.2.1 ≠ 0 := nonZeroDivisors.ne_zero pq.2.2
  have hp' : pq.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpq
    exact mul_ne_zero hx (fun hq0 ↦ hq'
      ((IsFractionRing.injective (PolyR k d) (FracF k d)) (hq0.trans (map_zero _).symm))) hpq
  have hmul : pq.1 * q = p * pq.2.1 := by
    apply IsFractionRing.injective (PolyR k d) (FracF k d)
    rw [map_mul, map_mul, ← hpq, ← h]
    ring
  exact congrArg WithTop.some (lexFlagValPoly_sub_eq_of_frac_eq k d hp' hp hq' hq hmul)

private lemma min_sub_le_of_min_add_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a b c d s : G} (h : min (a + d) (b + c) ≤ s) :
    min (a - c) (b - d) ≤ s - (c + d) := by
  have h1 : min (a - c) (b - d) + (c + d) ≤ min (a + d) (b + c) := by
    refine le_min ?_ ?_
    · refine (add_le_add (min_le_left _ _) le_rfl).trans_eq ?_
      abel
    · refine (add_le_add (min_le_right _ _) le_rfl).trans_eq ?_
      abel
  exact le_sub_iff_add_le.mpr (h1.trans h)

/-- Extension of `MvPolynomial.lexFlagValuation k d` to
`FractionRing (MvPolynomial (Fin d) k)`. -/
noncomputable def lexFlagValFrac :
    AlgebraValuation k (FractionRing (MvPolynomial (Fin d) k)) (Lex (Fin d →₀ ℤ)) where
  toFun := lexFlagValFracFun k d
  map_zero' := by
    classical
    simp [lexFlagValFracFun]
  eq_zero_of_map_eq_top' {x} hx := by
    classical
    by_contra hne
    simp only [lexFlagValFracFun, hne, ↓reduceDIte] at hx
    exact WithTop.coe_ne_top hx
  min_le_map_add' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx, lexFlagValFracFun]
    by_cases hy : y = 0
    · simp [hy, lexFlagValFracFun]
    by_cases hxy : x + y = 0
    · simp [hxy, lexFlagValFracFun]
    obtain ⟨⟨p₁, q₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    obtain ⟨⟨p₂, q₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) y
    have hq₁ : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq₂ : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hp₁ : p₁ ≠ 0 := fun h0 ↦ hx <| by
      rw [h0, map_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right fun hq0 ↦
        hq₁ ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hp₂ : p₂ ≠ 0 := fun h0 ↦ hy <| by
      rw [h0, map_zero] at h₂
      exact (mul_eq_zero.mp h₂).resolve_right fun hq0 ↦
        hq₂ ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hsum : (x + y) * algebraMap (PolyR k d) (FracF k d) (q₁.1 * q₂.1) =
        algebraMap (PolyR k d) (FracF k d) (p₁ * q₂.1 + p₂ * q₁.1) := by
      rw [map_add, map_mul, map_mul, map_mul, add_mul]
      linear_combination algebraMap (PolyR k d) (FracF k d) q₂.1 * h₁ +
        algebraMap (PolyR k d) (FracF k d) q₁.1 * h₂
    have hp₁₂ : p₁ * q₂.1 + p₂ * q₁.1 ≠ 0 := fun h0 ↦ hxy <| by
      rw [h0, map_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right fun hq0 ↦
        mul_ne_zero hq₁ hq₂ ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    rw [lexFlagValFracFun_eq_of_mul_eq k d hp₁ hq₁ h₁,
      lexFlagValFracFun_eq_of_mul_eq k d hp₂ hq₂ h₂,
      lexFlagValFracFun_eq_of_mul_eq k d hp₁₂ (mul_ne_zero hq₁ hq₂) hsum]
    have hadd_le := (MvPolynomial.lexFlagValuation k d).min_le_map_add (p₁ * q₂.1) (p₂ * q₁.1)
    rw [lexFlagValuation_eq_coe_valPoly k d (mul_ne_zero hp₁ hq₂),
      lexFlagValuation_eq_coe_valPoly k d (mul_ne_zero hp₂ hq₁),
      lexFlagValuation_eq_coe_valPoly k d hp₁₂,
      lexFlagValPoly_mul k d hp₁ hq₂, lexFlagValPoly_mul k d hp₂ hq₁,
      ← WithTop.coe_min, WithTop.coe_le_coe] at hadd_le
    rw [← WithTop.coe_min, WithTop.coe_le_coe, lexFlagValPoly_mul k d hq₁ hq₂]
    exact min_sub_le_of_min_add_le hadd_le
  map_smul_ne_zero' {c} hc x := by
    classical
    by_cases hx : x = 0
    · simp [hx, lexFlagValFracFun]
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hp : p ≠ 0 := fun h0 ↦ hx <| by
      rw [h0, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right fun hq0 ↦
        hq ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hsmul : (c • x) * algebraMap (PolyR k d) (FracF k d) q.1 =
        algebraMap (PolyR k d) (FracF k d) (MvPolynomial.C c * p) := by
      rw [Algebra.smul_def, mul_assoc, h, map_mul, IsScalarTower.algebraMap_apply k (PolyR k d)]
      rfl
    rw [lexFlagValFracFun_eq_of_mul_eq k d
        (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc) hp) hq hsmul,
      lexFlagValFracFun_eq_of_mul_eq k d hp hq h,
      lexFlagValPoly_mul k d (MvPolynomial.C_ne_zero.mpr hc) hp, lexFlagValPoly_C k d hc, zero_add]
  map_one' := by
    rw [lexFlagValFracFun_eq_of_mul_eq k d (p := 1) (q := 1) one_ne_zero one_ne_zero (by simp),
      sub_self]
    rfl
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx, lexFlagValFracFun]
    by_cases hy : y = 0
    · simp [hy, lexFlagValFracFun]
    obtain ⟨⟨p₁, q₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    obtain ⟨⟨p₂, q₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) y
    have hq₁ : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq₂ : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hp₁ : p₁ ≠ 0 := fun h0 ↦ hx <| by
      rw [h0, map_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right fun hq0 ↦
        hq₁ ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hp₂ : p₂ ≠ 0 := fun h0 ↦ hy <| by
      rw [h0, map_zero] at h₂
      exact (mul_eq_zero.mp h₂).resolve_right fun hq0 ↦
        hq₂ ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hprod : (x * y) * algebraMap (PolyR k d) (FracF k d) (q₁.1 * q₂.1) =
        algebraMap (PolyR k d) (FracF k d) (p₁ * p₂) := by
      rw [map_mul, map_mul]
      calc (x * y) * (algebraMap _ _ q₁.1 * algebraMap _ _ q₂.1)
          = (x * algebraMap _ _ q₁.1) * (y * algebraMap _ _ q₂.1) := by ring
        _ = algebraMap _ _ p₁ * algebraMap _ _ p₂ := by rw [h₁, h₂]
    rw [lexFlagValFracFun_eq_of_mul_eq k d hp₁ hq₁ h₁,
      lexFlagValFracFun_eq_of_mul_eq k d hp₂ hq₂ h₂,
      lexFlagValFracFun_eq_of_mul_eq k d (mul_ne_zero hp₁ hp₂) (mul_ne_zero hq₁ hq₂) hprod,
      ← WithTop.coe_add, lexFlagValPoly_mul k d hp₁ hp₂, lexFlagValPoly_mul k d hq₁ hq₂]
    exact congrArg WithTop.some (by abel)

/-- `lexFlagValFrac k d` restricts along `algebraMap` to `MvPolynomial.lexFlagValuation k d`. -/
@[simp, grind =]
theorem lexFlagValFrac_algebraMap (p : MvPolynomial (Fin d) k) :
    lexFlagValFrac k d (algebraMap (MvPolynomial (Fin d) k)
        (FractionRing (MvPolynomial (Fin d) k)) p) =
      MvPolynomial.lexFlagValuation k d p := by
  by_cases hp : p = 0
  · simp [hp]
  change lexFlagValFracFun k d _ = _
  rw [lexFlagValFracFun_eq_of_mul_eq k d (p := p) (q := 1) hp one_ne_zero (by simp),
    lexFlagValPoly_one k d, sub_zero, lexFlagValuation_eq_coe_valPoly k d hp]

/-- `lexFlagValFrac k d` is surjective onto `Lex (Fin d →₀ ℤ)`. -/
theorem lexFlagValFrac_surjective (γ : Lex (Fin d →₀ ℤ)) :
    ∃ x : FractionRing (MvPolynomial (Fin d) k),
      lexFlagValFrac k d x = (γ : WithTop (Lex (Fin d →₀ ℤ))) := by
  let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (max (ofLex γ i) 0).toNat
  let β : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (max (-ofLex γ i) 0).toNat
  have hsub : MvPolynomial.lexExponent d α - MvPolynomial.lexExponent d β = γ := by
    apply ofLex.injective
    ext i
    change ((α i : ℤ) - (β i : ℤ)) = ofLex γ i
    have hα : α i = (max (ofLex γ i) 0).toNat := by
      simp [α]
    have hβ : β i = (max (-ofLex γ i) 0).toNat := by
      simp [β]
    rw [hα, hβ]
    omega
  let p : PolyR k d := MvPolynomial.monomial α 1
  let q : PolyR k d := MvPolynomial.monomial β 1
  have hp : p ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hq : q ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hqF : algebraMap (PolyR k d) (FracF k d) q ≠ 0 := fun h0 ↦
    hq ((IsFractionRing.injective _ _) (h0.trans (map_zero _).symm))
  refine ⟨algebraMap (PolyR k d) (FracF k d) p / algebraMap (PolyR k d) (FracF k d) q, ?_⟩
  change lexFlagValFracFun k d _ = _
  rw [lexFlagValFracFun_eq_of_mul_eq k d hp hq (div_mul_cancel₀ _ hqF)]
  have hvp : lexFlagValPoly k d p = MvPolynomial.lexExponent d α := by
    have h1 := lexFlagValuation_eq_coe_valPoly k d hp
    rw [MvPolynomial.lexFlagValuation_monomial k d α one_ne_zero] at h1
    exact WithTop.coe_eq_coe.mp h1.symm
  have hvq : lexFlagValPoly k d q = MvPolynomial.lexExponent d β := by
    have h1 := lexFlagValuation_eq_coe_valPoly k d hq
    rw [MvPolynomial.lexFlagValuation_monomial k d β one_ne_zero] at h1
    exact WithTop.coe_eq_coe.mp h1.symm
  rw [hvp, hvq, hsub]

/-- Every coordinate of `lexFlagValFrac k d` on a nonzero polynomial lies in
`[0, totalDegree]`. -/
theorem lexFlagValFrac_coord_bound {p : MvPolynomial (Fin d) k} (hp : p ≠ 0)
    {γ : Lex (Fin d →₀ ℤ)}
    (hγ : lexFlagValFrac k d (algebraMap (MvPolynomial (Fin d) k)
      (FractionRing (MvPolynomial (Fin d) k)) p) = (γ : WithTop _))
    (i : Fin d) :
    0 ≤ ofLex γ i ∧ ofLex γ i ≤ (p.totalDegree : ℤ) := by
  rw [lexFlagValFrac_algebraMap] at hγ
  have hmem : γ ∈ (MvPolynomial.lexFlagValuation k d).semigroup := ⟨p, hγ⟩
  have hnonneg : 0 ≤ ofLex γ i := (MvPolynomial.mem_semigroup_lexFlagValuation_iff k d).mp hmem i
  obtain ⟨α, hα_supp, hmin⟩ :=
    p.support.exists_min_image (fun β ↦ MvPolynomial.lexExponent d β)
      (MvPolynomial.support_nonempty.mpr hp)
  have hinf : MvPolynomial.lexFlagValuation k d p =
      (MvPolynomial.lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) := by
    rw [MvPolynomial.lexFlagValuation_def]
    refine le_antisymm
      (Finset.inf_le (f := fun β ↦ (MvPolynomial.lexExponent d β : WithTop (Lex (Fin d →₀ ℤ))))
        hα_supp)
      (Finset.le_inf fun β hβ ↦ WithTop.coe_le_coe.mpr (hmin β hβ))
  have hγeq : γ = MvPolynomial.lexExponent d α := WithTop.coe_eq_coe.mp (hγ.symm.trans hinf)
  refine ⟨hnonneg, ?_⟩
  rw [hγeq]
  change (α i : ℤ) ≤ (p.totalDegree : ℤ)
  exact_mod_cast (MvPolynomial.monomial_le_degreeOf i hα_supp).trans
    (MvPolynomial.degreeOf_le_totalDegree p i)

/-- Every element of `(lexFlagValFrac k d).valuationSubring` is congruent modulo its maximal ideal
to an element of `k`. -/
theorem lexFlagValFrac_exists_sub_gt_zero {x : FractionRing (MvPolynomial (Fin d) k)}
    (hx : x ∈ (lexFlagValFrac k d).valuationSubring) :
    ∃ c : k, 0 < lexFlagValFrac k d
      (x - algebraMap k (FractionRing (MvPolynomial (Fin d) k)) c) := by
  classical
  have hx0 : 0 ≤ lexFlagValFrac k d x :=
    (lexFlagValFrac k d).mem_valuationSubring_iff.mp hx
  rcases eq_or_lt_of_le hx0 with heq | hlt
  · have hxne : x ≠ 0 := fun h0 ↦ by simp [h0] at heq
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hp : p ≠ 0 := fun h0 ↦ hxne <| by
      rw [h0, map_zero] at hpq
      exact (mul_eq_zero.mp hpq).resolve_right fun hq0 ↦
        hq ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
    have hvx : lexFlagValFrac k d x =
        ((lexFlagValPoly k d p - lexFlagValPoly k d q.1 : Lex (Fin d →₀ ℤ)) : WithTop _) :=
      lexFlagValFracFun_eq_of_mul_eq k d hp hq hpq
    rw [hvx, eq_comm, ← WithTop.coe_zero, WithTop.coe_eq_coe, sub_eq_zero] at heq
    obtain ⟨α, hα_supp, hα_min⟩ :=
      p.support.exists_min_image (fun β ↦ MvPolynomial.lexExponent d β)
        (MvPolynomial.support_nonempty.mpr hp)
    obtain ⟨β, hβ_supp, hβ_min⟩ :=
      q.1.support.exists_min_image (fun γ ↦ MvPolynomial.lexExponent d γ)
        (MvPolynomial.support_nonempty.mpr hq)
    have hvp : MvPolynomial.lexFlagValuation k d p =
        (MvPolynomial.lexExponent d α : WithTop (Lex (Fin d →₀ ℤ))) := by
      rw [MvPolynomial.lexFlagValuation_def]
      exact le_antisymm
        (Finset.inf_le (f := fun γ ↦ (MvPolynomial.lexExponent d γ : WithTop (Lex (Fin d →₀ ℤ))))
          hα_supp)
        (Finset.le_inf fun γ hγ ↦ WithTop.coe_le_coe.mpr (hα_min γ hγ))
    have hvq : MvPolynomial.lexFlagValuation k d q.1 =
        (MvPolynomial.lexExponent d β : WithTop (Lex (Fin d →₀ ℤ))) := by
      rw [MvPolynomial.lexFlagValuation_def]
      exact le_antisymm
        (Finset.inf_le (f := fun γ ↦ (MvPolynomial.lexExponent d γ : WithTop (Lex (Fin d →₀ ℤ))))
          hβ_supp)
        (Finset.le_inf fun γ hγ ↦ WithTop.coe_le_coe.mpr (hβ_min γ hγ))
    have hαβ_lex : MvPolynomial.lexExponent d α = MvPolynomial.lexExponent d β := by
      have h1 : lexFlagValPoly k d p = MvPolynomial.lexExponent d α :=
        WithTop.coe_eq_coe.mp ((lexFlagValuation_eq_coe_valPoly k d hp).symm.trans hvp)
      have h2 : lexFlagValPoly k d q.1 = MvPolynomial.lexExponent d β :=
        WithTop.coe_eq_coe.mp ((lexFlagValuation_eq_coe_valPoly k d hq).symm.trans hvq)
      rw [← h1, ← h2, heq]
    have hαβ : α = β := by
      ext i
      have hi : (α i : ℤ) = (β i : ℤ) :=
        congrFun (congrArg Finsupp.toFun (congrArg ofLex hαβ_lex)) i
      exact Nat.cast_inj.mp hi
    subst hαβ
    let c : k := p.coeff α / q.1.coeff α
    refine ⟨c, ?_⟩
    have hcq : q.1.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hβ_supp
    have hdiff_mul : (x - algebraMap k (FracF k d) c) * algebraMap (PolyR k d) (FracF k d) q.1 =
        algebraMap (PolyR k d) (FracF k d) (p - MvPolynomial.C c * q.1) := by
      rw [sub_mul, hpq, map_sub, map_mul, IsScalarTower.algebraMap_apply k (PolyR k d)]
      rfl
    have hlt_poly : (MvPolynomial.lexExponent d α : WithTop _) <
        MvPolynomial.lexFlagValuation k d (p - MvPolynomial.C c * q.1) := by
      rw [MvPolynomial.lexFlagValuation_def,
        Finset.lt_inf_iff (WithTop.coe_lt_top (MvPolynomial.lexExponent d α))]
      intro γ hγ
      have hγ_ne : γ ≠ α := by
        intro h0
        rw [h0] at hγ
        have hzero : (p - MvPolynomial.C c * q.1).coeff α = 0 := by
          simp [c, MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ hcq]
        exact MvPolynomial.mem_support_iff.mp hγ hzero
      have hle_γ : MvPolynomial.lexExponent d α ≤ MvPolynomial.lexExponent d γ := by
        have hsupp : γ ∈ p.support ∪ (MvPolynomial.C c * q.1).support :=
          Finsupp.support_sub hγ
        rcases Finset.mem_union.mp hsupp with hγp | hγq
        · exact hα_min γ hγp
        · have hγq' : γ ∈ q.1.support := by
            rw [MvPolynomial.mem_support_iff] at hγq ⊢
            rw [MvPolynomial.coeff_C_mul] at hγq
            exact right_ne_zero_of_mul hγq
          exact hβ_min γ hγq'
      refine WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle_γ fun heq' ↦ hγ_ne ?_)
      ext i
      have hi : (α i : ℤ) = (γ i : ℤ) :=
        congrFun (congrArg Finsupp.toFun (congrArg ofLex heq')) i
      exact (Nat.cast_inj.mp hi).symm
    by_cases hsub0 : p - MvPolynomial.C c * q.1 = 0
    · have hx_eq : x - algebraMap k (FracF k d) c = 0 := by
        rw [hsub0, map_zero] at hdiff_mul
        exact (mul_eq_zero.mp hdiff_mul).resolve_right fun hq0 ↦
          hq ((IsFractionRing.injective _ _) (hq0.trans (map_zero _).symm))
      rw [hx_eq, (lexFlagValFrac k d).map_zero]
      exact WithTop.coe_lt_top 0
    · rw [show lexFlagValFrac k d (x - algebraMap k (FracF k d) c) =
          lexFlagValFracFun k d (x - algebraMap k (FracF k d) c) from rfl,
        lexFlagValFracFun_eq_of_mul_eq k d hsub0 hq hdiff_mul]
      rw [lexFlagValuation_eq_coe_valPoly k d hsub0, WithTop.coe_lt_coe] at hlt_poly
      have h2 : lexFlagValPoly k d q.1 = MvPolynomial.lexExponent d α :=
        WithTop.coe_eq_coe.mp ((lexFlagValuation_eq_coe_valPoly k d hq).symm.trans hvq)
      rw [h2, ← WithTop.coe_zero, WithTop.coe_lt_coe, sub_pos]
      exact hlt_poly
  · exact ⟨0, by simpa using hlt⟩

end LexFlagFrac

/-! ### Part 2: Total-Degree Valuation Subring at Infinity -/

section DegInf

variable (k : Type u) [Field k] (d : ℕ)

private def memDegInf (x : FracF k d) : Prop :=
  ∀ (p : PolyR k d) (q : nonZeroDivisors (PolyR k d)),
    x * algebraMap (PolyR k d) (FracF k d) q.1 = algebraMap (PolyR k d) (FracF k d) p →
    p = 0 ∨ p.totalDegree ≤ q.1.totalDegree

private lemma memDegInf_of_exists {x : FracF k d} {p q : PolyR k d} (hq : q ≠ 0)
    (h : x * algebraMap (PolyR k d) (FracF k d) q = algebraMap (PolyR k d) (FracF k d) p)
    (hdeg : p = 0 ∨ p.totalDegree ≤ q.totalDegree) :
    memDegInf k d x := by
  intro p' q' h'
  have hq' : q'.1 ≠ 0 := nonZeroDivisors.ne_zero q'.2
  have hmul : p' * q = p * q'.1 := by
    apply IsFractionRing.injective (PolyR k d) (FracF k d)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  rcases hdeg with rfl | hle
  · left
    rw [zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hq
  · by_cases hp' : p' = 0
    · exact Or.inl hp'
    · right
      have hp : p ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact hp' ((mul_eq_zero.mp hmul).resolve_right hq)
      have ht := congrArg MvPolynomial.totalDegree hmul
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp' hq,
        MvPolynomial.totalDegree_mul_of_isDomain hp hq'] at ht
      omega

/-- The total-degree valuation subring at infinity on `FractionRing (MvPolynomial (Fin d) k)`. -/
noncomputable def degInfSubring :
    ValuationSubring (FractionRing (MvPolynomial (Fin d) k)) where
  carrier := {x | memDegInf k d x}
  zero_mem' p q h := by
    left
    rw [zero_mul] at h
    exact IsFractionRing.injective (PolyR k d) (FracF k d) (h.symm.trans (map_zero _).symm)
  one_mem' p q h := by
    right
    rw [one_mul] at h
    have hpq : q.1 = p := IsFractionRing.injective (PolyR k d) (FracF k d) h
    rw [hpq]
  mul_mem' {x y} hx hy := by
    obtain ⟨⟨p₁, q₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    obtain ⟨⟨p₂, q₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) y
    have hq₁ : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq₂ : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hprod : (x * y) * algebraMap (PolyR k d) (FracF k d) (q₁.1 * q₂.1) =
        algebraMap (PolyR k d) (FracF k d) (p₁ * p₂) := by
      rw [map_mul, map_mul]
      calc (x * y) * (algebraMap _ _ q₁.1 * algebraMap _ _ q₂.1)
          = (x * algebraMap _ _ q₁.1) * (y * algebraMap _ _ q₂.1) := by ring
        _ = algebraMap _ _ p₁ * algebraMap _ _ p₂ := by rw [h₁, h₂]
    refine memDegInf_of_exists k d (mul_ne_zero hq₁ hq₂) hprod ?_
    rcases hx p₁ q₁ h₁ with rfl | hd₁
    · left; simp
    rcases hy p₂ q₂ h₂ with rfl | hd₂
    · left; simp
    right
    rw [MvPolynomial.totalDegree_mul_of_isDomain hq₁ hq₂]
    exact (MvPolynomial.totalDegree_mul p₁ p₂).trans (Nat.add_le_add hd₁ hd₂)
  add_mem' {x y} hx hy := by
    obtain ⟨⟨p₁, q₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    obtain ⟨⟨p₂, q₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) y
    have hq₁ : q₁.1 ≠ 0 := nonZeroDivisors.ne_zero q₁.2
    have hq₂ : q₂.1 ≠ 0 := nonZeroDivisors.ne_zero q₂.2
    have hsum : (x + y) * algebraMap (PolyR k d) (FracF k d) (q₁.1 * q₂.1) =
        algebraMap (PolyR k d) (FracF k d) (p₁ * q₂.1 + p₂ * q₁.1) := by
      rw [map_add, map_mul, map_mul, map_mul, add_mul]
      linear_combination algebraMap (PolyR k d) (FracF k d) q₂.1 * h₁ +
        algebraMap (PolyR k d) (FracF k d) q₁.1 * h₂
    refine memDegInf_of_exists k d (mul_ne_zero hq₁ hq₂) hsum ?_
    right
    rw [MvPolynomial.totalDegree_mul_of_isDomain hq₁ hq₂]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rcases hx p₁ q₁ h₁ with rfl | hd₁
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right hd₁ _)
    · rcases hy p₂ q₂ h₂ with rfl | hd₂
      · simp
      · rw [Nat.add_comm q₁.1.totalDegree]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right hd₂ _)
  neg_mem' {x} hx p q h := by
    have hneg : x * algebraMap (PolyR k d) (FracF k d) q.1 =
        algebraMap (PolyR k d) (FracF k d) (-p) := by
      rw [map_neg, ← h, neg_mul, neg_neg]
    rcases hx (-p) q hneg with h0 | hd
    · exact Or.inl (neg_eq_zero.mp h0)
    · right; simpa only [MvPolynomial.totalDegree_neg] using hd
  mem_or_inv_mem' x := by
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
    have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    by_cases hp : p = 0
    · left
      exact memDegInf_of_exists k d hq h (Or.inl hp)
    · rcases le_total p.totalDegree q.1.totalDegree with hle | hle
      · left
        exact memDegInf_of_exists k d hq h (Or.inr hle)
      · right
        have hx0 : x ≠ 0 := fun h0 ↦ hp <| by
          rw [h0, zero_mul] at h
          exact IsFractionRing.injective (PolyR k d) (FracF k d) (h.symm.trans (map_zero _).symm)
        have hinv : x⁻¹ * algebraMap (PolyR k d) (FracF k d) p =
            algebraMap (PolyR k d) (FracF k d) q.1 := by
          rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        exact memDegInf_of_exists k d hp hinv (Or.inr hle)

/-- Constants from `k` belong to `degInfSubring k d`. -/
theorem algebraMap_mem_degInfSubring (c : k) :
    algebraMap k (FractionRing (MvPolynomial (Fin d) k)) c ∈ degInfSubring k d := by
  refine memDegInf_of_exists k d (p := MvPolynomial.C c) (q := 1) one_ne_zero (by
    rw [map_one, mul_one, IsScalarTower.algebraMap_apply k (PolyR k d)]; rfl) ?_
  right; simp

/-- The inverse `(X 0)⁻¹` belongs to `degInfSubring k d`. -/
theorem inv_X_mem_degInfSubring (hd : 0 < d) :
    (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
      (MvPolynomial.X ⟨0, hd⟩))⁻¹ ∈ degInfSubring k d := by
  have hX0 : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin d ↦ (1 : k))) h0
    simp at h1
  have hXF : algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩) ≠ 0 := fun h0 ↦
    hX0 ((IsFractionRing.injective _ _) (h0.trans (map_zero _).symm))
  refine memDegInf_of_exists k d hX0 (p := 1) ?_ ?_
  · rw [map_one]; exact inv_mul_cancel₀ hXF
  · right; simp

/-- If `(X 0)⁻ᴹ * p ∈ degInfSubring k d`, then `p.totalDegree ≤ M`. -/
theorem totalDegree_le_of_inv_X_pow_mul_mem {hd : 0 < d} {M : ℕ} {p : MvPolynomial (Fin d) k}
    (h : ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
        (MvPolynomial.X ⟨0, hd⟩))⁻¹) ^ M *
      algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) p ∈
        degInfSubring k d) :
    p.totalDegree ≤ M := by
  have hX0 : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ≠ 0 := MvPolynomial.X_ne_zero _
  have hXM : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ M ≠ 0 := pow_ne_zero M hX0
  have hXMF : algebraMap (PolyR k d) (FracF k d) ((MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ M) ≠ 0 :=
    fun h0 ↦ hXM ((IsFractionRing.injective _ _) (h0.trans (map_zero _).symm))
  have hmul : (((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩))⁻¹) ^ M *
      algebraMap (PolyR k d) (FracF k d) p) *
      algebraMap (PolyR k d) (FracF k d) ((MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ M) =
      algebraMap (PolyR k d) (FracF k d) p := by
    rw [map_pow, inv_pow]
    calc ((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ M)⁻¹ *
          algebraMap (PolyR k d) (FracF k d) p *
          (algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ M
        = (((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ M)⁻¹ *
            (algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ M) *
          algebraMap (PolyR k d) (FracF k d) p := by ring
      _ = algebraMap (PolyR k d) (FracF k d) p := by
          rw [inv_mul_cancel₀ (by rwa [← map_pow]), one_mul]
  rcases h p ⟨(MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ M, mem_nonZeroDivisors_of_ne_zero hXM⟩ hmul
    with rfl | hle
  · simp
  · refine hle.trans ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

/-- The generator `X 0` does not belong to `degInfSubring k d`, showing it is a proper valuation
subring of `FractionRing (MvPolynomial (Fin d) k)`. -/
theorem X_notMem_degInfSubring (hd : 0 < d) :
    algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
      (MvPolynomial.X ⟨0, hd⟩) ∉ degInfSubring k d := by
  intro hmem
  have hle := totalDegree_le_of_inv_X_pow_mul_mem k d (hd := hd) (M := 0)
    (p := MvPolynomial.X ⟨0, hd⟩) (by simpa only [pow_zero, one_mul] using hmem)
  simp at hle

/-- Every element of `FractionRing (MvPolynomial (Fin d) k)` enters `degInfSubring k d` after
multiplying by a sufficiently large power of `(X 0)⁻¹`. -/
theorem exists_pow_inv_X_mul_mem_degInfSubring (hd : 0 < d)
    (x : FractionRing (MvPolynomial (Fin d) k)) :
    ∃ N : ℕ, ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
        (MvPolynomial.X ⟨0, hd⟩))⁻¹) ^ N * x ∈ degInfSubring k d := by
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PolyR k d)) x
  have hq : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
  let N := p.totalDegree
  have hX0 : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ≠ 0 := MvPolynomial.X_ne_zero _
  have hXN : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ N ≠ 0 := pow_ne_zero N hX0
  have hXNF : (algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ N ≠ 0 := fun h0 ↦
    hXN ((IsFractionRing.injective _ _) ((map_pow _ _ _).trans (h0.trans (map_zero _).symm)))
  refine ⟨N, memDegInf_of_exists k d (mul_ne_zero hXN hq) (p := p) ?_ ?_⟩
  · rw [map_mul, map_pow, inv_pow]
    calc (((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ N)⁻¹ * x) *
          ((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ N *
            algebraMap (PolyR k d) (FracF k d) q.1)
        = (((algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ N)⁻¹ *
            (algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩)) ^ N) *
          (x * algebraMap (PolyR k d) (FracF k d) q.1) := by ring
      _ = algebraMap (PolyR k d) (FracF k d) p := by rw [inv_mul_cancel₀ hXNF, one_mul, h]
  · right
    rw [MvPolynomial.totalDegree_mul_of_isDomain hXN hq]
    have hdegXN : ((MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ N).totalDegree = N := by
      have : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ^ N =
          MvPolynomial.monomial (Finsupp.single ⟨0, hd⟩ N) (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [this, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0)]
      simp
    rw [hdegXN]
    exact Nat.le_add_right N q.1.totalDegree

/-- In any finite extension `K / F`, every element `y : K` becomes integral over
`degInfSubring k d` after multiplying by a sufficiently high power of `(X 0)⁻¹`. -/
theorem exists_pow_inv_X_mul_mem_integralClosure_degInfSubring (hd : 0 < d)
    {K : Type u} [Field K] [Algebra (FractionRing (MvPolynomial (Fin d) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) K] (y : K) :
    ∃ D : ℕ, (algebraMap (FractionRing (MvPolynomial (Fin d) k)) K
        ((algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
          (MvPolynomial.X ⟨0, hd⟩))⁻¹)) ^ D * y ∈
      integralClosure (degInfSubring k d) K := by
  let t : FracF k d := (algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩))⁻¹
  have ht_mem : t ∈ degInfSubring k d := by
    have hX0 : (MvPolynomial.X ⟨0, hd⟩ : PolyR k d) ≠ 0 := MvPolynomial.X_ne_zero _
    have hXF : algebraMap (PolyR k d) (FracF k d) (MvPolynomial.X ⟨0, hd⟩) ≠ 0 := fun h0 ↦
      hX0 ((IsFractionRing.injective _ _) (h0.trans (map_zero _).symm))
    refine memDegInf_of_exists k d hX0 (p := 1) ?_ ?_
    · rw [map_one]; exact inv_mul_cancel₀ hXF
    · right; simp
  have hint : _root_.IsIntegral (FracF k d) y := Algebra.IsIntegral.isIntegral y
  obtain ⟨P, hPmonic, hPeval⟩ := hint
  let n : ℕ := P.natDegree
  have hPaeval : Polynomial.aeval y P = 0 := hPeval
  have hex : ∀ j : Fin n, ∃ N : ℕ, t ^ N * P.coeff j.1 ∈ degInfSubring k d :=
    fun j ↦ exists_pow_inv_X_mul_mem_degInfSubring k d hd (P.coeff j.1)
  choose N hN using hex
  let D : ℕ := (Finset.univ : Finset (Fin n)).sup N
  refine ⟨D, ?_⟩
  let Q_coeff : ℕ → degInfSubring k d := fun j ↦
    if hj : j < n then
      ⟨t ^ ((n - j) * D) * P.coeff j, by
        have hDge : N ⟨j, hj⟩ ≤ D := Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin n))
        have hle : N ⟨j, hj⟩ ≤ (n - j) * D :=
          hDge.trans (Nat.le_mul_of_pos_left D (Nat.sub_pos_of_lt hj))
        have hpow : t ^ ((n - j) * D) * P.coeff j =
            t ^ ((n - j) * D - N ⟨j, hj⟩) * (t ^ N ⟨j, hj⟩ * P.coeff j) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hpow]
        exact (degInfSubring k d).toSubring.mul_mem
          ((degInfSubring k d).toSubring.pow_mem ht_mem _) (hN ⟨j, hj⟩)⟩
    else if j = n then 1 else 0
  let Q : Polynomial (degInfSubring k d) :=
    Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.C (Q_coeff j) * Polynomial.X ^ j
  refine ⟨Q, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (n : WithBot ℕ))]
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    exact (Polynomial.degree_C_mul_X_pow_le j _).trans_lt (WithBot.coe_lt_coe.mpr hjn)
  · change Polynomial.aeval ((algebraMap (FracF k d) K t) ^ D * y) Q = 0
    have haeval : Polynomial.aeval ((algebraMap (FracF k d) K t) ^ D * y) Q =
        (algebraMap (FracF k d) K t) ^ (n * D) * Polynomial.aeval y P := by
      have hmap_sum : Polynomial.aeval ((algebraMap (FracF k d) K t) ^ D * y) Q =
          ((algebraMap (FracF k d) K t) ^ D * y) ^ n +
          ∑ j ∈ Finset.range n,
            algebraMap (degInfSubring k d) K (Q_coeff j) *
              ((algebraMap (FracF k d) K t) ^ D * y) ^ j := by
        simp [Q, map_add, map_sum, map_pow, map_mul]
      rw [hmap_sum, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree,
        one_smul, add_comm (∑ _ ∈ _, _), mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← pow_mul, Nat.mul_comm D n]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hQ : algebraMap (degInfSubring k d) K (Q_coeff j) =
            algebraMap (FracF k d) K (t ^ ((n - j) * D) * P.coeff j) := by
          simp only [Q_coeff, hjn, ↓reduceDIte]
          rfl
        rw [hQ, map_mul, map_pow, mul_pow, ← pow_mul]
        have hexp : (n - j) * D + D * j = n * D := by
          rw [Nat.mul_comm D j, ← Nat.add_mul, Nat.sub_add_cancel hjn.le]
        calc (algebraMap (FracF k d) K t ^ ((n - j) * D) * algebraMap (FracF k d) K (P.coeff j)) *
              (algebraMap (FracF k d) K t ^ (D * j) * y ^ j)
            = (algebraMap (FracF k d) K t ^ ((n - j) * D) *
                algebraMap (FracF k d) K t ^ (D * j)) *
              (algebraMap (FracF k d) K (P.coeff j) * y ^ j) := by ring
          _ = algebraMap (FracF k d) K t ^ (n * D) *
              (algebraMap (FracF k d) K (P.coeff j) * y ^ j) := by rw [← pow_add, hexp]
          _ = algebraMap (FracF k d) K t ^ (n * D) * (P.coeff j • y ^ j) := by
              rw [Algebra.smul_def]
    rw [haeval, hPaeval, mul_zero]

end DegInf

end AlgebraicGeometry.CutkoskyProof
