module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import PaperLib.AlgebraicGeometry.SupersingularK3Unirationality.HasseInvariant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre

/-!
# Supersingular Elliptic Curve Mass Bound, Small-Characteristic Connectedness, and Automorphisms

This module proves, under standard Lean axioms, structural properties of supersingular elliptic
curves over an algebraically closed field `Ω` of prime characteristic `p`.

## Main definitions

- `PaperLib.WeierstrassCurve.hasseLegendrePoly`: the integral Hasse–Legendre polynomial
  `∑_{i=0}^{(p-1)/2} C((p-1)/2, i)^2 X^i`.

## Main results

- `PaperLib.WeierstrassCurve.nonempty_isogeny_of_isSupersingular_of_char_two` and
  `PaperLib.WeierstrassCurve.nonempty_isogeny_of_isSupersingular_of_char_three`: any two
  supersingular elliptic curves over `Ω` in characteristic `2` or `3` are isogenous.
- `PaperLib.WeierstrassCurve.exists_variableChange_freyCurve_one_of_isElliptic` and
  `PaperLib.WeierstrassCurve.aeval_hasseLegendrePoly_eq_zero_of_isSupersingular_freyCurve`:
  Legendre normal form and Hasse–Legendre root criterion in odd characteristic `p`.
- `PaperLib.WeierstrassCurve.autGroup_natCard_of_isAlgClosed`: pointed automorphism orders
  `|Aut(E)| ∈ {2, 4, 6}` for `p ≥ 5`.
- `PaperLib.WeierstrassCurve.finite_supersingularJ`: finiteness of the supersingular `j`-set.
- `PaperLib.WeierstrassCurve.sum_inv_natCard_autGroup_isSupersingular_le`: Deuring's mass
  upper bound `∑_{j ∈ S} |Aut(E_j)|⁻¹ ≤ (p - 1) / 24` for `p ≥ 5`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open Polynomial TauCeti

universe u

/-! ### Section 1: Connectedness in characteristics `2` and `3` -/

section SmallCharConnected

/-- Over an algebraically closed field `Ω` of characteristic `2`, any two supersingular elliptic
curves are isogenous (in fact isomorphic via an admissible change of variables). -/
theorem nonempty_isogeny_of_isSupersingular_of_char_two
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2]
    (E F : WeierstrassCurve Ω) [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular 2) (hF : F.IsSupersingular 2) :
    Nonempty (TauCeti.Isogeny E.toAffine F.toAffine) := by
  have hj : E.j = F.j :=
    (isSupersingular_iff_j_eq_zero_of_char_two.mp hE).trans
      (isSupersingular_iff_j_eq_zero_of_char_two.mp hF).symm
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E F hj
  exact ⟨TauCeti.Isogeny.variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)⟩

/-- Over an algebraically closed field `Ω` of characteristic `3`, any two supersingular elliptic
curves are isogenous (in fact isomorphic via an admissible change of variables). -/
theorem nonempty_isogeny_of_isSupersingular_of_char_three
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
    (E F : WeierstrassCurve Ω) [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular 3) (hF : F.IsSupersingular 3) :
    Nonempty (TauCeti.Isogeny E.toAffine F.toAffine) := by
  have hj : E.j = F.j :=
    (isSupersingular_iff_j_eq_zero_of_char_three.mp hE).trans
      (isSupersingular_iff_j_eq_zero_of_char_three.mp hF).symm
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E F hj
  exact ⟨TauCeti.Isogeny.variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC)⟩

end SmallCharConnected

/-! ### Section 2: Hasse–Legendre polynomial and Legendre model -/

section HasseLegendre

/-- The integral Hasse–Legendre polynomial `∑_{i=0}^{(p-1)/2} C((p-1)/2, i)^2 X^i`
for `p ≥ 1` (and `0` for `p = 0`). -/
noncomputable def hasseLegendrePoly (p : ℕ) : Polynomial ℤ :=
  if p = 0 then 0 else
    ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
      Polynomial.C ((((p - 1) / 2).choose i : ℤ) ^ 2) * Polynomial.X ^ i

/-- Definitional unfolding of `hasseLegendrePoly` for `p ≥ 1`. -/
theorem hasseLegendrePoly_def (p : ℕ) (hp : 1 ≤ p) :
    hasseLegendrePoly p =
      ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
        Polynomial.C ((((p - 1) / 2).choose i : ℤ) ^ 2) * Polynomial.X ^ i := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hp)

/-- Coefficient formula for `hasseLegendrePoly p` (`p ≥ 1`). -/
theorem hasseLegendrePoly_coeff (p : ℕ) (hp : 1 ≤ p) (i : ℕ) :
    (hasseLegendrePoly p).coeff i =
      if i ≤ (p - 1) / 2 then (((p - 1) / 2).choose i : ℤ) ^ 2 else 0 := by
  rw [hasseLegendrePoly_def p hp]
  change (Polynomial.lcoeff ℤ i) (∑ j ∈ Finset.range ((p - 1) / 2 + 1), _) = _
  rw [map_sum]
  by_cases hi : i ≤ (p - 1) / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single i]
    · change (Polynomial.C ((((p - 1) / 2).choose i : ℤ) ^ 2) * Polynomial.X ^ i).coeff i = _
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro j _ hji
      change (Polynomial.C ((((p - 1) / 2).choose j : ℤ) ^ 2) * Polynomial.X ^ j).coeff i = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < (p - 1) / 2 + 1 := Finset.mem_range.mp hj
    change (Polynomial.C ((((p - 1) / 2).choose j : ℤ) ^ 2) * Polynomial.X ^ j).coeff i = 0
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- The constant coefficient of `hasseLegendrePoly p` is `1` for `p ≥ 1`. -/
@[simp]
theorem hasseLegendrePoly_coeff_zero (p : ℕ) (hp : 1 ≤ p) :
    (hasseLegendrePoly p).coeff 0 = 1 := by
  rw [hasseLegendrePoly_coeff p hp, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h)]
  simp

/-- Degree upper bound `natDegree (hasseLegendrePoly p) ≤ (p - 1) / 2` for `p ≥ 1`. -/
theorem hasseLegendrePoly_natDegree_le (p : ℕ) (hp : 1 ≤ p) :
    (hasseLegendrePoly p).natDegree ≤ (p - 1) / 2 := by
  rw [hasseLegendrePoly_def p hp]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have him : i ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans him

/-- Exact degree `natDegree (hasseLegendrePoly p) = (p - 1) / 2` for `p ≥ 1`. -/
theorem hasseLegendrePoly_natDegree (p : ℕ) (hp : 1 ≤ p) :
    (hasseLegendrePoly p).natDegree = (p - 1) / 2 := by
  refine le_antisymm (hasseLegendrePoly_natDegree_le p hp) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [hasseLegendrePoly_coeff p hp, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.choose_self]
  norm_num

/-- `hasseLegendrePoly p` is nonzero in `ℤ[X]` for `p ≥ 1`. -/
theorem hasseLegendrePoly_ne_zero (p : ℕ) (hp : 1 ≤ p) : hasseLegendrePoly p ≠ 0 := by
  intro h0
  have h := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) h0
  rw [hasseLegendrePoly_coeff_zero p hp, Polynomial.coeff_zero] at h
  exact one_ne_zero h

/-- `hasseLegendrePoly p` remains nonzero after base change to any nontrivial ring `R`
(in particular in characteristic `p`) for `p ≥ 1`. -/
theorem hasseLegendrePoly_map_ne_zero (p : ℕ) (hp : 1 ≤ p) {R : Type*} [Ring R] [Nontrivial R] :
    (hasseLegendrePoly p).map (algebraMap ℤ R) ≠ 0 := by
  intro h0
  have h := congrArg (fun f : Polynomial R ↦ f.coeff 0) h0
  rw [Polynomial.coeff_map, hasseLegendrePoly_coeff_zero p hp, map_one, Polynomial.coeff_zero] at h
  exact one_ne_zero h

/-- Over an algebraically closed field `Ω` with `2 ≠ 0`, every elliptic curve `E / Ω` is
isomorphic via a `VariableChange Ω` to a Legendre curve `TauCeti.freyCurve 1 (-l)` with
`l ≠ 0` and `l ≠ 1`. -/
theorem exists_variableChange_freyCurve_one_of_isElliptic
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (h2 : (2 : Ω) ≠ 0)
    (E : WeierstrassCurve Ω) [E.IsElliptic] :
    ∃ l : Ω, l ≠ 0 ∧ l ≠ 1 ∧
      Nonempty { C : VariableChange Ω // C • E = TauCeti.freyCurve 1 (-l) } := by
  set P := E.twoTorsionPolynomial
  have hPa : P.a = 4 := rfl
  have ha : P.a ≠ 0 := by
    rw [hPa, show (4 : Ω) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hsplit : (Polynomial.map (RingHom.id Ω) P.toPoly).Splits := by
    rw [Polynomial.map_id]
    exact IsAlgClosed.splits P.toPoly
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hsplit
  have hdisc : P.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    exact mul_ne_zero (by rw [show (16 : Ω) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2)
      E.isUnit_Δ.ne_zero
  obtain ⟨h12, h13, h23⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hdisc
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e₂ - e₁) (by norm_num : 0 < 2)
  have h3' : E.twoTorsionPolynomial.toPoly =
      Polynomial.C 4 * (Polynomial.X - Polynomial.C e₁) * (Polynomial.X - Polynomial.C e₂) *
        (Polynomial.X - Polynomial.C e₃) := by
    have hprod := Cubic.eq_prod_three_roots ha h3
    rw [Cubic.map_toPoly, Polynomial.map_id] at hprod
    simpa [P, hPa] using hprod
  obtain ⟨C, hC⟩ :=
    WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one h2 h3' h12.symm hu
  refine ⟨(e₃ - e₁) / (e₂ - e₁),
    div_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h12.symm), ?_, ⟨⟨C, ?_⟩⟩⟩
  · intro heq
    rw [div_eq_one_iff_eq (sub_ne_zero.mpr h12.symm)] at heq
    exact h23.symm (by linear_combination heq)
  · have hl_eq : -((e₃ - e₁) / (e₂ - e₁)) = (e₁ - e₃) / (e₂ - e₁) := by ring
    rw [hl_eq]
    exact hC

private lemma hassePoly_eq_sum {Ω : Type u} [Field Ω] (p : ℕ) :
    AlgebraicGeometry.SupersingularK3.hassePoly p (k := Ω) =
      ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
        Polynomial.C (((-1 : Ω) ^ ((p - 1) / 2)) *
          ((Nat.choose ((p - 1) / 2) i : Ω) ^ 2)) * Polynomial.X ^ i :=
  rfl

private lemma eval_hassePoly_eq_mul_aeval_hasseLegendrePoly
    {Ω : Type u} [Field Ω] (p : ℕ) (hp : 1 ≤ p) (l : Ω) :
    (AlgebraicGeometry.SupersingularK3.hassePoly p (k := Ω)).eval l =
      (-1 : Ω) ^ ((p - 1) / 2) * Polynomial.aeval l (hasseLegendrePoly p) := by
  rw [hassePoly_eq_sum, hasseLegendrePoly_def p hp, ← Polynomial.coe_evalRingHom, map_sum,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Polynomial.eval l
      (Polynomial.C ((-1 : Ω) ^ ((p - 1) / 2) * ((Nat.choose ((p - 1) / 2) i : Ω) ^ 2)) *
        Polynomial.X ^ i) =
    (-1 : Ω) ^ ((p - 1) / 2) *
      Polynomial.aeval l
        (Polynomial.C ((((p - 1) / 2).choose i : ℤ) ^ 2) * Polynomial.X ^ i)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_intCast]
  push_cast
  ring

/-- In odd prime characteristic `p`, a Legendre elliptic curve `TauCeti.freyCurve 1 (-l)` is
supersingular if and only if `l` is a root of `hasseLegendrePoly p`. -/
theorem isSupersingular_freyCurve_iff_aeval_hasseLegendrePoly_eq_zero
    {Ω : Type u} [Field Ω] (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [CharP Ω p]
    (l : Ω) [(TauCeti.freyCurve (1 : Ω) (-l)).IsElliptic] :
    (TauCeti.freyCurve (1 : Ω) (-l)).IsSupersingular p ↔
      Polynomial.aeval l (hasseLegendrePoly p) = 0 := by
  rw [AlgebraicGeometry.SupersingularK3.isSupersingular_iff_coeff_invariantDifferential_eq_zero p,
    AlgebraicGeometry.SupersingularK3.coeff_invariantDifferential_freyCurve_eq_hassePoly p hp2 l,
    eval_hassePoly_eq_mul_aeval_hasseLegendrePoly p (Nat.Prime.one_le Fact.out)]
  have hsign : (-1 : Ω) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_eq_zero_iff_left hsign

/-- In odd prime characteristic `p`, every supersingular Legendre parameter `l` is a root of
`hasseLegendrePoly p`. -/
theorem aeval_hasseLegendrePoly_eq_zero_of_isSupersingular_freyCurve
    {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [CharP Ω p]
    {l : Ω} [(TauCeti.freyCurve (1 : Ω) (-l)).IsElliptic]
    (hss : (TauCeti.freyCurve (1 : Ω) (-l)).IsSupersingular p) :
    Polynomial.aeval l (hasseLegendrePoly p) = 0 :=
  (isSupersingular_freyCurve_iff_aeval_hasseLegendrePoly_eq_zero p hp2 l).mp hss

end HasseLegendre

/-! ### Section 3: Automorphism orders, finiteness of supersingular `j`, and mass bound -/

section AutomorphismsAndMass

private lemma ne_zero_two_of_charP_ge_five {Ω : Type u} [Field Ω] {p : ℕ}
    (hp5 : 5 ≤ p) [CharP Ω p] : (2 : Ω) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff Ω p 2).mp (by simpa using h)
  exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)

private lemma ne_zero_three_of_charP_ge_five {Ω : Type u} [Field Ω] {p : ℕ}
    (hp5 : 5 ≤ p) [CharP Ω p] : (3 : Ω) ≠ 0 := by
  intro h
  have hd : p ∣ 3 := (CharP.cast_eq_zero_iff Ω p 3).mp (by simpa using h)
  exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)

private lemma exists_sq_add_self_add_one_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω] :
    ∃ ζ : Ω, ζ ^ 2 + ζ + 1 = 0 := by
  set f : Polynomial Ω := X ^ 2 + (X + 1)
  have hdeg : f.degree ≠ 0 := by
    have hlt : (X + 1 : Polynomial Ω).degree < (X ^ 2 : Polynomial Ω).degree :=
      (degree_add_le _ _).trans_lt (by
        rw [degree_X_pow, max_lt_iff, degree_X, degree_one]
        exact ⟨by norm_num, by norm_num⟩)
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    norm_num
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hdeg
  have h0 : ζ ^ 2 + (ζ + 1) = 0 := by simpa [f] using hζ
  exact ⟨ζ, by linear_combination h0⟩

/-- Over an algebraically closed field `Ω` with `2 ≠ 0` and `3 ≠ 0`, the pointed automorphism
group of any elliptic curve `E / Ω` has order `6` if `E.j = 0`, `4` if `E.j = 1728`, and `2`
otherwise. -/
theorem autGroup_natCard_of_ne_two_of_ne_three
    {Ω : Type u} [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] (h2 : (2 : Ω) ≠ 0) (h3 : (3 : Ω) ≠ 0)
    (E : WeierstrassCurve Ω) [E.IsElliptic] :
    Nat.card E.autGroup = if E.j = 0 then 6 else if E.j = 1728 then 4 else 2 := by
  by_cases hj0 : E.j = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
    let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
    let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
    set E' := E.toShortNF • E with hE'
    rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer hE').toEquiv, ← shortCurve_a₄_a₆ E']
    have hΔ : E'.Δ ≠ 0 := E'.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at hΔ
    have hc4 : E'.c₄ = 0 := E'.j_eq_zero_iff.mp (by simpa [hE'] using hj0)
    rw [c₄_of_isShortNF] at hc4
    have h48 : (-48 : Ω) ≠ 0 := fun h48 ↦ mul_ne_zero (pow_ne_zero 4 h2) h3 (by
      have h16 : (2 : Ω) ^ 4 * 3 = 48 := by norm_num
      linear_combination h16 - h48)
    have ha4 : E'.a₄ = 0 := (mul_eq_zero.mp hc4).resolve_left h48
    have ha6 : E'.a₆ ≠ 0 := fun h ↦ hΔ (by rw [ha4, h]; norm_num)
    rw [ha4]
    obtain ⟨ζ, hζ⟩ := exists_sq_add_self_add_one_of_isAlgClosed (Ω := Ω)
    exact (natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one h2 h3 ha6 hζ).1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
    by_cases hj1728 : E.j = 1728
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1728 h)]
      let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
      let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
      set E' := E.toShortNF • E with hE'
      rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer hE').toEquiv, ← shortCurve_a₄_a₆ E']
      have hΔ : E'.Δ ≠ 0 := E'.isUnit_Δ.ne_zero
      rw [Δ_of_isShortNF] at hΔ
      have hc6 : E'.c₆ = 0 := E'.j_eq_1728_iff.mp (by simpa [hE'] using hj1728)
      rw [c₆_of_isShortNF] at hc6
      have h864 : (-864 : Ω) ≠ 0 := fun h864 ↦
        mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3) (by
          have hprod : (2 : Ω) ^ 5 * 3 ^ 3 = 864 := by norm_num
          linear_combination hprod - h864)
      have ha6 : E'.a₆ = 0 := (mul_eq_zero.mp hc6).resolve_left h864
      have ha4 : E'.a₄ ≠ 0 := fun h ↦ hΔ (by rw [h, ha6]; norm_num)
      rw [ha6]
      obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) (by decide)
      exact (natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one h2 h3 ha4 hi).1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1728),
        Nat.card_congr (E.autGroupMulEquiv hj0 hj1728).toEquiv, Nat.card_eq_fintype_card]
      decide

/-- Over an algebraically closed field `Ω` of prime characteristic `p ≥ 5`, the pointed
automorphism group of any elliptic curve `E / Ω` has order `6` if `E.j = 0`, `4` if `E.j = 1728`,
and `2` otherwise. -/
theorem autGroup_natCard_of_isAlgClosed
    {Ω : Type u} [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] {p : ℕ} (hp5 : 5 ≤ p)
    [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic] :
    Nat.card E.autGroup = if E.j = 0 then 6 else if E.j = 1728 then 4 else 2 :=
  autGroup_natCard_of_ne_two_of_ne_three
    (ne_zero_two_of_charP_ge_five hp5) (ne_zero_three_of_charP_ge_five hp5) E

private lemma isSupersingular_j_pow_sq_local {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  have hp0 : (p : ℤ) ≠ 0 := mod_cast expChar_ne_zero K p
  set φ := Isogeny.mulByIntIsogenyOfNeZero W.toAffine (n := p) hp0
  have hsep : φ.separableDegree = 1 :=
    (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p W).mp hW
  have hins : φ.inseparableDegree = p ^ 2 := by
    have hmul := φ.separableDegree_mul_inseparableDegree
    rw [hsep, one_mul, show φ.degree = p ^ 2 by simp [φ]] at hmul
    exact hmul
  obtain ⟨χ, hχ, -⟩ := Isogeny.existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have _ := Isogeny.isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins hχ
  have hχdeg : χ.degree = 1 := by
    rw [Isogeny.degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hsep]
  have _ : (W.toAffine.map (iterateFrobenius K p 2)).IsElliptic :=
    inferInstanceAs (W.map (iterateFrobenius K p 2)).IsElliptic
  obtain ⟨C, hC, -⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  have hj' : (C • W.map (iterateFrobenius K p 2)).j = W.j := by
    have : C • W.map (iterateFrobenius K p 2) = W := hC
    congr 1
  rw [variableChange_j, map_j] at hj'
  simpa [iterateFrobenius_def] using hj'

/-- In any prime characteristic `p`, the set of supersingular `j`-invariants over a field `Ω`
is finite (as a subset of the roots of `X ^ (p ^ 2) - X`). -/
theorem finite_supersingularJ
    {Ω : Type u} [Field Ω] (p : ℕ) (hp : p.Prime) [CharP Ω p] :
    { j : Ω | ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic),
      E.IsSupersingular p ∧ E.j = j }.Finite := by
  let _ : ExpChar Ω p := ExpChar.prime hp
  have hp2 : 2 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hf_ne : (Polynomial.X ^ (p ^ 2) - Polynomial.X : Polynomial Ω) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Polynomial Ω ↦ f.coeff 1) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
      Polynomial.coeff_X_one, zero_sub, Polynomial.coeff_zero] at h1
    exact neg_ne_zero.mpr one_ne_zero h1
  refine (Polynomial.finite_setOfPred_isRoot hf_ne).subset ?_
  rintro j ⟨E, hEll, hss, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, sub_eq_zero]
  exact isSupersingular_j_pow_sq_local E hss

private noncomputable def jLegendre {Ω : Type u} [Field Ω] (l : Ω) : Ω :=
  256 * (1 - l + l ^ 2) ^ 3 / (l ^ 2 * (1 - l) ^ 2)

private lemma j_eq_of_eq {Ω : Type u} [Field Ω] {W₁ W₂ : WeierstrassCurve Ω}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  cases h
  rfl

private lemma freyCurve_one_neg_j_eq_jLegendre {Ω : Type u} [Field Ω]
    (l : Ω) [(TauCeti.freyCurve (1 : Ω) (-l)).IsElliptic] :
    (TauCeti.freyCurve (1 : Ω) (-l)).j = jLegendre l := by
  rw [TauCeti.freyCurve_j, jLegendre]
  congr 1 <;> ring

private lemma jLegendre_one_sub {Ω : Type u} [Field Ω] (l : Ω) :
    jLegendre (1 - l) = jLegendre l := by
  dsimp [jLegendre]
  congr 1 <;> ring

private lemma jLegendre_inv {Ω : Type u} [Field Ω] {l : Ω} (hl0 : l ≠ 0) :
    jLegendre l⁻¹ = jLegendre l := by
  dsimp [jLegendre]
  field_simp [hl0]
  ring

private lemma jLegendre_neg_one {Ω : Type u} [Field Ω] (h2 : (2 : Ω) ≠ 0) :
    jLegendre (-1 : Ω) = 1728 := by
  have h4 : (4 : Ω) ≠ 0 := by
    rw [show (4 : Ω) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  dsimp [jLegendre]
  rw [show (-1 : Ω) ^ 2 * (1 - (-1 : Ω)) ^ 2 = 4 by ring,
    show 256 * (1 - (-1 : Ω) + (-1 : Ω) ^ 2) ^ 3 = 4 * 1728 by norm_num,
    mul_div_cancel_left₀ _ h4]

private lemma jLegendre_two {Ω : Type u} [Field Ω] (h2 : (2 : Ω) ≠ 0) :
    jLegendre (2 : Ω) = 1728 := by
  have h4 : (4 : Ω) ≠ 0 := by
    rw [show (4 : Ω) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  dsimp [jLegendre]
  rw [show (2 : Ω) ^ 2 * (1 - (2 : Ω)) ^ 2 = 4 by norm_num,
    show 256 * (1 - (2 : Ω) + (2 : Ω) ^ 2) ^ 3 = 4 * 1728 by norm_num,
    mul_div_cancel_left₀ _ h4]

private lemma jLegendre_two_inv {Ω : Type u} [Field Ω] (h2 : (2 : Ω) ≠ 0) :
    jLegendre ((2 : Ω)⁻¹) = 1728 := by
  rw [jLegendre_inv h2, jLegendre_two h2]

private lemma jLegendre_sub_1728_eq {Ω : Type u} [Field Ω] {l : Ω} (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    jLegendre l - 1728 =
      64 * ((l + 1) * (l - 2) * (2 * l - 1)) ^ 2 / (l ^ 2 * (1 - l) ^ 2) := by
  dsimp [jLegendre]
  have h1l : (1 - l : Ω) ≠ 0 := sub_ne_zero.mpr hl1.symm
  field_simp [hl0, h1l]
  ring

private lemma mem_roots_hasseLegendrePoly_of_jLegendre_eq
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) [CharP Ω p]
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hss : E.IsSupersingular p)
    {l : Ω} (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hjl : jLegendre l = E.j) :
    l ∈ ((hasseLegendrePoly p).map (algebraMap ℤ Ω)).roots := by
  have h2 : (2 : Ω) ≠ 0 := ne_zero_two_of_charP_ge_five hp5
  have hp2 : p ≠ 2 := by omega
  let _ : (TauCeti.freyCurve (1 : Ω) (-l)).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hl0) (sub_ne_zero.mpr hl1)).isUnit
  have hj_eq : E.j = (TauCeti.freyCurve (1 : Ω) (-l)).j := by
    rw [freyCurve_one_neg_j_eq_jLegendre l, hjl]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E (TauCeti.freyCurve (1 : Ω) (-l)) hj_eq
  have hss_l : (TauCeti.freyCurve (1 : Ω) (-l)).IsSupersingular p := by
    rw [← hC, isSupersingular_variableChange_iff]
    exact hss
  have hroot : Polynomial.aeval l (hasseLegendrePoly p) = 0 :=
    aeval_hasseLegendrePoly_eq_zero_of_isSupersingular_freyCurve hp2 hss_l
  rw [Polynomial.mem_roots (hasseLegendrePoly_map_ne_zero p (by omega)), Polynomial.IsRoot,
    Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hroot

private lemma six_le_card_fiber_of_j_ne_zero_ne_1728
    {Ω : Type u} [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] (h2 : (2 : Ω) ≠ 0)
    {E : WeierstrassCurve Ω} [E.IsElliptic] (hj0 : E.j ≠ 0) (hj1728 : E.j ≠ 1728)
    (R : Finset Ω) (hR : ∀ l, l ≠ 0 → l ≠ 1 → jLegendre l = E.j → l ∈ R) :
    6 ≤ (R.filter (fun l ↦ jLegendre l = E.j)).card := by
  obtain ⟨l, hl0, hl1, ⟨⟨C, hC⟩⟩⟩ :=
    exists_variableChange_freyCurve_one_of_isElliptic h2 E
  let _ : (TauCeti.freyCurve (1 : Ω) (-l)).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hl0) (sub_ne_zero.mpr hl1)).isUnit
  have hjl : jLegendre l = E.j := by
    rw [← freyCurve_one_neg_j_eq_jLegendre l, ← j_eq_of_eq hC, variableChange_j]
  have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
  have hl_sub_1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hquad : 1 - l + l ^ 2 ≠ 0 := by
    intro hq
    apply hj0
    rw [← hjl]
    dsimp [jLegendre]
    rw [hq, zero_pow (by decide), mul_zero, zero_div]
  have h1728_fac : (l + 1) * (l - 2) * (2 * l - 1) ≠ 0 := by
    intro hfac
    apply hj1728
    rw [← hjl, ← sub_eq_zero, jLegendre_sub_1728_eq hl0 hl1, hfac, zero_pow (by decide),
      mul_zero, zero_div]
  have hl_m1 : l + 1 ≠ 0 := fun h ↦ h1728_fac (by simp [h])
  have hl_2 : l - 2 ≠ 0 := fun h ↦ h1728_fac (by simp [h])
  have hl_half : 2 * l - 1 ≠ 0 := fun h ↦ h1728_fac (by simp [h])
  let t1 : Ω := l
  let t2 : Ω := 1 - l
  let t3 : Ω := l⁻¹
  let t4 : Ω := (1 - l)⁻¹
  let t5 : Ω := 1 - l⁻¹
  let t6 : Ω := l / (l - 1)
  have ht1_ne0 : t1 ≠ 0 := hl0
  have ht1_ne1 : t1 ≠ 1 := hl1
  have ht2_ne0 : t2 ≠ 0 := h1l
  have ht2_ne1 : t2 ≠ 1 := fun h ↦ hl0 (by linear_combination -h)
  have ht3_ne0 : t3 ≠ 0 := inv_ne_zero hl0
  have ht3_ne1 : t3 ≠ 1 := fun h ↦ hl1 (inv_eq_one.mp h)
  have ht4_ne0 : t4 ≠ 0 := inv_ne_zero h1l
  have ht4_ne1 : t4 ≠ 1 := fun h ↦ hl0 (by linear_combination -(inv_eq_one.mp h))
  have ht5_ne0 : t5 ≠ 0 := sub_ne_zero.mpr ht3_ne1.symm
  have ht5_ne1 : t5 ≠ 1 := fun h ↦ ht3_ne0 (by linear_combination -h)
  have ht6_ne0 : t6 ≠ 0 := div_ne_zero hl0 hl_sub_1
  have ht6_ne1 : t6 ≠ 1 := fun h ↦ one_ne_zero (α := Ω) (by
    rw [div_eq_one_iff_eq hl_sub_1] at h
    linear_combination h)
  have hj1 : jLegendre t1 = E.j := hjl
  have hj2 : jLegendre t2 = E.j := (jLegendre_one_sub l).trans hjl
  have hj3 : jLegendre t3 = E.j := (jLegendre_inv hl0).trans hjl
  have hj4 : jLegendre t4 = E.j := (jLegendre_inv h1l).trans ((jLegendre_one_sub l).trans hjl)
  have hj5 : jLegendre t5 = E.j := (jLegendre_one_sub l⁻¹).trans hj3
  have hj6 : jLegendre t6 = E.j := by
    have ht6_eq : t6 = t5⁻¹ := by
      dsimp [t6, t5]
      field_simp [hl0, hl_sub_1]
    rw [ht6_eq, jLegendre_inv ht5_ne0]
    exact hj5
  have h12 : t1 ≠ t2 := fun h ↦ hl_half (by dsimp [t1, t2] at h; linear_combination h)
  have h13 : t1 ≠ t3 := fun h ↦ by
    dsimp [t1, t3] at h
    have hsq : l ^ 2 = 1 := by field_simp [hl0] at h; linear_combination h
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hl1 rfl
    · exact hl_m1 (by ring)
  have h14 : t1 ≠ t4 := fun h ↦ hquad (by
    dsimp [t1, t4] at h; field_simp [h1l] at h; linear_combination -h)
  have h15 : t1 ≠ t5 := fun h ↦ hquad (by
    dsimp [t1, t5] at h; field_simp [hl0] at h; linear_combination h)
  have h16 : t1 ≠ t6 := fun h ↦ by
    dsimp [t1, t6] at h
    field_simp [hl_sub_1] at h
    exact hl_2 (by linear_combination h)
  have h23 : t2 ≠ t3 := fun h ↦ hquad (by
    dsimp [t2, t3] at h; field_simp [hl0] at h; linear_combination -h)
  have h24 : t2 ≠ t4 := fun h ↦ by
    dsimp [t2, t4] at h
    have hsq : (1 - l) ^ 2 = 1 := by field_simp [h1l] at h; linear_combination h
    rcases sq_eq_one_iff.mp hsq with h0 | h2'
    · exact hl0 (by linear_combination -h0)
    · exact hl_2 (by linear_combination -h2')
  have h25 : t2 ≠ t5 := fun h ↦ by
    dsimp [t2, t5] at h
    exact h13 (by change l = l⁻¹; linear_combination -h)
  have h26 : t2 ≠ t6 := fun h ↦ hquad (by
    dsimp [t2, t6] at h; field_simp [hl_sub_1] at h; linear_combination -h)
  have h34 : t3 ≠ t4 := fun h ↦ h12 (inv_injective h)
  have h35 : t3 ≠ t5 := fun h ↦ hl_2 (by
    dsimp [t3, t5] at h; field_simp [hl0] at h; linear_combination -h)
  have h36 : t3 ≠ t6 := fun h ↦ hquad (by
    dsimp [t3, t6] at h; field_simp [hl0, hl_sub_1] at h; linear_combination -h)
  have h45 : t4 ≠ t5 := fun h ↦ hquad (by
    dsimp [t4, t5] at h; field_simp [hl0, h1l] at h; linear_combination h)
  have h46 : t4 ≠ t6 := fun h ↦ mul_ne_zero hl_m1 hl_sub_1 (by
    dsimp [t4, t6] at h; field_simp [h1l, hl_sub_1] at h; linear_combination h)
  have h56 : t5 ≠ t6 := fun h ↦ hl_half (by
    dsimp [t5, t6] at h; field_simp [hl0, hl_sub_1] at h; linear_combination -h)
  let S6 : Finset Ω := {t1, t2, t3, t4, t5, t6}
  have hS6_card : S6.card = 6 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h12, h13, h14, h15, h16⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h23, h24, h25, h26⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h34, h35, h36⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h45, h46⟩),
      Finset.card_pair h56]
  have hsub : S6 ⊆ R.filter (fun x ↦ jLegendre x = E.j) := by
    intro x hx
    simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hR t1 ht1_ne0 ht1_ne1 hj1, hj1⟩
    · exact ⟨hR t2 ht2_ne0 ht2_ne1 hj2, hj2⟩
    · exact ⟨hR t3 ht3_ne0 ht3_ne1 hj3, hj3⟩
    · exact ⟨hR t4 ht4_ne0 ht4_ne1 hj4, hj4⟩
    · exact ⟨hR t5 ht5_ne0 ht5_ne1 hj5, hj5⟩
    · exact ⟨hR t6 ht6_ne0 ht6_ne1 hj6, hj6⟩
  calc 6 = S6.card := hS6_card.symm
    _ ≤ (R.filter (fun x ↦ jLegendre x = E.j)).card := Finset.card_le_card hsub

/-- **Deuring's supersingular mass upper bound (`p ≥ 5`)**: over an algebraically closed field
`Ω` of prime characteristic `p ≥ 5`, for any finite set `S` of supersingular `j`-invariants and
any choice of supersingular curves `E j` with `(E j).j = j`,
`∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ ≤ (p - 1) / 24`. -/
theorem sum_inv_natCard_autGroup_isSupersingular_le
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    [CharP Ω p] (S : Finset Ω) (E : Ω → WeierstrassCurve Ω)
    (hEll : ∀ j ∈ S, (E j).IsElliptic)
    (hss : ∀ j ∈ S, (E j).IsSupersingular p)
    (hj : ∀ (j : Ω) (hjS : j ∈ S), let _ := hEll j hjS; (E j).j = j) :
    ∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ ≤ ((p : ℚ) - 1) / 24 := by
  classical
  have h2 : (2 : Ω) ≠ 0 := ne_zero_two_of_charP_ge_five hp5
  have h3 : (3 : Ω) ≠ 0 := ne_zero_three_of_charP_ge_five hp5
  have hp2 : p ≠ 2 := by omega
  set H : Polynomial Ω := (hasseLegendrePoly p).map (algebraMap ℤ Ω)
  set R : Finset Ω := H.roots.toFinset.filter (fun l ↦ l ≠ 0 ∧ l ≠ 1)
  let Fiber : Ω → Finset Ω := fun j ↦ R.filter (fun l ↦ jLegendre l = j)
  have hR_card : R.card ≤ (p - 1) / 2 := by
    calc R.card ≤ H.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ H.roots.card := Multiset.toFinset_card_le _
      _ ≤ (hasseLegendrePoly p).natDegree := Polynomial.card_roots_map_le_natDegree _
      _ ≤ (p - 1) / 2 := hasseLegendrePoly_natDegree_le p (by omega)
  have hdisj : (S : Set Ω).PairwiseDisjoint Fiber := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_filter] at hl₁ hl₂
    exact hne (hl₁.2.symm.trans hl₂.2)
  have hsum_card : ∑ j ∈ S, (Fiber j).card ≤ R.card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro l hl
    rw [Finset.mem_biUnion] at hl
    rcases hl with ⟨j, _, hlj⟩
    exact (Finset.mem_filter.mp hlj).1
  have hterm : ∀ j ∈ S, (12 : ℚ) * (Nat.card (E j).autGroup : ℚ)⁻¹ ≤ ((Fiber j).card : ℚ) := by
    intro j hjS
    let _ : (E j).IsElliptic := hEll j hjS
    have hEj : (E j).j = j := hj j hjS
    have hmem_R : ∀ l : Ω, l ≠ 0 → l ≠ 1 → jLegendre l = j → l ∈ R := by
      intro l hl0 hl1 hjl
      rw [Finset.mem_filter, Multiset.mem_toFinset]
      refine ⟨mem_roots_hasseLegendrePoly_of_jLegendre_eq hp5 (hss j hjS) hl0 hl1
        (hjl.trans hEj.symm), hl0, hl1⟩
    rw [autGroup_natCard_of_isAlgClosed hp5 (E j), hEj]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
      norm_num
      have hfib : 2 ≤ (Fiber j).card := by
        set P₀ : Polynomial Ω := Polynomial.X ^ 2 - Polynomial.X + 1
        have hdeg : P₀.degree ≠ 0 := by
          have hn : P₀.natDegree = 2 := by dsimp [P₀]; compute_degree!
          rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hn), hn]
          decide
        obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root P₀ hdeg
        have hω_eq : 1 - ω + ω ^ 2 = 0 := by
          have h0 : ω ^ 2 - ω + 1 = 0 := by simpa [P₀] using hω
          linear_combination h0
        have hω0 : ω ≠ 0 := fun h ↦ one_ne_zero (α :=
          Ω) (by rw [h] at hω_eq; linear_combination hω_eq)
        have hω1 : ω ≠ 1 := fun h ↦ one_ne_zero (α :=
          Ω) (by rw [h] at hω_eq; linear_combination hω_eq)
        have hω'0 : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
        have hω'1 : 1 - ω ≠ 1 := fun h ↦ hω0 (by linear_combination -h)
        have hne : ω ≠ 1 - ω := fun h ↦ h3 (by
          have h2ω : 2 * ω = 1 := by linear_combination h
          linear_combination 4 * hω_eq - (2 * ω - 1) * h2ω)
        have hjω : jLegendre ω = j := by
          dsimp [jLegendre]; rw [hω_eq, zero_pow (by decide), mul_zero, zero_div, hj0]
        have hjω' : jLegendre (1 - ω) = j := by
          rw [jLegendre_one_sub]; exact hjω
        have hsub : ({ω, 1 - ω} : Finset Ω) ⊆ Fiber j := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx1 | hx2
          · rw [hx1]
            exact Finset.mem_filter.mpr ⟨hmem_R ω hω0 hω1 hjω, hjω⟩
          · rw [hx2]
            exact Finset.mem_filter.mpr ⟨hmem_R (1 - ω) hω'0 hω'1 hjω', hjω'⟩
        calc 2 = ({ω, 1 - ω} : Finset Ω).card := (Finset.card_pair hne).symm
          _ ≤ (Fiber j).card := Finset.card_le_card hsub
      exact_mod_cast hfib
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
      by_cases hj1728 : j = 1728
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1728 h)]
        norm_num
        have hfib : 3 ≤ (Fiber j).card := by
          have hm1_0 : (-1 : Ω) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          have hm1_1 : (-1 : Ω) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
          have h2_1 : (2 : Ω) ≠ 1 := fun h ↦ one_ne_zero (α := Ω) (by linear_combination h)
          have h2i_0 : (2 : Ω)⁻¹ ≠ 0 := inv_ne_zero h2
          have h2i_1 : (2 : Ω)⁻¹ ≠ 1 := fun h ↦ h2_1 (inv_eq_one.mp h)
          have hne_1 : (-1 : Ω) ≠ 2 := fun h ↦ h3 (by linear_combination -h)
          have hne_2 : (-1 : Ω) ≠ (2 : Ω)⁻¹ := fun h ↦ h3 (by
            have hm2 : (-1 : Ω) * 2 = (2 : Ω)⁻¹ * 2 := congrArg (· * 2) h
            rw [inv_mul_cancel₀ h2] at hm2
            linear_combination -hm2)
          have hne_3 : (2 : Ω) ≠ (2 : Ω)⁻¹ := fun h ↦ h3 (by
            have h4 : (2 : Ω) * 2 = (2 : Ω)⁻¹ * 2 := congrArg (· * 2) h
            rw [inv_mul_cancel₀ h2] at h4
            linear_combination h4)
          have hjm1 : jLegendre (-1 : Ω) = j := (jLegendre_neg_one h2).trans hj1728.symm
          have hj2 : jLegendre (2 : Ω) = j := (jLegendre_two h2).trans hj1728.symm
          have hj2i : jLegendre ((2 : Ω)⁻¹) = j := (jLegendre_two_inv h2).trans hj1728.symm
          have hsub : ({-1, 2, (2 : Ω)⁻¹} : Finset Ω) ⊆ Fiber j := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hmem_R (-1) hm1_0 hm1_1 hjm1, hjm1⟩
            · exact Finset.mem_filter.mpr ⟨hmem_R 2 h2 h2_1 hj2, hj2⟩
            · exact Finset.mem_filter.mpr ⟨hmem_R (2⁻¹) h2i_0 h2i_1 hj2i, hj2i⟩
          have hcard3 : ({-1, 2, (2 : Ω)⁻¹} : Finset Ω).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_1, hne_2]),
              Finset.card_pair hne_3]
          calc 3 = ({-1, 2, (2 : Ω)⁻¹} : Finset Ω).card := hcard3.symm
            _ ≤ (Fiber j).card := Finset.card_le_card hsub
        exact_mod_cast hfib
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1728)]
        norm_num
        have hj0' : (E j).j ≠ 0 := by rwa [hEj]
        have hj1728' : (E j).j ≠ 1728 := by rwa [hEj]
        have hfib : 6 ≤ (Fiber j).card := by
          have h6 := six_le_card_fiber_of_j_ne_zero_ne_1728 h2 hj0' hj1728' R
            fun l hl0 hl1 hjl ↦ hmem_R l hl0 hl1 (hjl.trans hEj)
          simpa [Fiber, hEj] using h6
        exact_mod_cast hfib
  have h12sum : (12 : ℚ) * ∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ ≤ ((p - 1) / 2 : ℕ) := by
    calc (12 : ℚ) * ∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹
        = ∑ j ∈ S, (12 : ℚ) * (Nat.card (E j).autGroup : ℚ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ S, ((Fiber j).card : ℚ) := Finset.sum_le_sum hterm
      _ = ((∑ j ∈ S, (Fiber j).card : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (R.card : ℚ) := by exact_mod_cast hsum_card
      _ ≤ (((p - 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hR_card
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two hp2
    omega
  have hq_eq : (((p - 1) / 2 : ℕ) : ℚ) = ((p : ℚ) - 1) / 2 := by
    have hp1 : 1 ≤ p := by omega
    have h2m : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      exact_mod_cast (show (2 * ((p - 1) / 2) : ℕ) = p - 1 from hm2) ▸
        (Nat.cast_sub hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1)
    linarith
  linarith

end AutomorphismsAndMass

/-! ### Section 4: Non-degenerate witness at `p = 7`, `j = 1728` -/

section Witness

/-- Local primality witness `Fact (Nat.Prime 7)` providing `Field (ZMod 7)` for the
characteristic-`7` supersingular mass witness. -/
local instance instSupersingularCurveMassFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/- Non-degenerate witness at `p = 7` and `j = 1728`: over `AlgebraicClosure (ZMod 7)`, the
short Weierstrass curve `y² = x³ + x` is elliptic and supersingular with `j`-invariant `1728`,
automorphism group of order `4`, and equality in Deuring's mass bound
`1 / |Aut(E)| = (7 - 1) / 24 = 1 / 4`. -/
example :
    let Ω := AlgebraicClosure (ZMod 7)
    let E : WeierstrassCurve Ω := shortCurve 1 0
    ∃ _ : E.IsElliptic,
      E.IsSupersingular 7 ∧
      E.j = 1728 ∧
      Nat.card E.autGroup = 4 ∧
      ∑ _j ∈ ({(1728 : Ω)} : Finset Ω), (Nat.card E.autGroup : ℚ)⁻¹ = ((7 : ℚ) - 1) / 24 := by
  classical
  let Ω := AlgebraicClosure (ZMod 7)
  let E : WeierstrassCurve Ω := shortCurve 1 0
  have h2 : (2 : Ω) ≠ 0 := ne_zero_two_of_charP_ge_five (Ω := Ω) (p := 7) (by decide)
  have h3 : (3 : Ω) ≠ 0 := ne_zero_three_of_charP_ge_five (Ω := Ω) (p := 7) (by decide)
  have h4 : (4 : Ω) ≠ 0 := by
    rw [show (4 : Ω) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hΔ : E.Δ ≠ 0 := by
    rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
    intro h64
    have h63 : (63 : Ω) = 0 := by
      have : (63 : Ω) = ((9 * 7 : ℕ) : Ω) := by norm_num
      rw [this, Nat.cast_mul, CharP.cast_eq_zero Ω 7, mul_zero]
    exact one_ne_zero (α := Ω) (by linear_combination h64 - h63)
  let hEll : E.IsElliptic := (isElliptic_iff E).mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hj : E.j = 1728 := by
    rw [j_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
    rw [show (6912 : Ω) = 4 * 1728 by norm_num, mul_div_cancel_left₀ _ h4]
  have hm1_0 : (-1 : Ω) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_1 : (-1 : Ω) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  let _ : (TauCeti.freyCurve (1 : Ω) (-(-1))).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hm1_0) (sub_ne_zero.mpr hm1_1)).isUnit
  have hj_l : (TauCeti.freyCurve (1 : Ω) (-(-1))).j = E.j := by
    rw [freyCurve_one_neg_j_eq_jLegendre (-1), jLegendre_neg_one h2, hj]
  have haeval_Ω : Polynomial.aeval (-1 : Ω) (hasseLegendrePoly 7) = 0 := by
    rw [hasseLegendrePoly_def 7 (by decide)]
    simp [Finset.sum_range_succ]
    norm_num
  have hss_l : (TauCeti.freyCurve (1 : Ω) (-(-1))).IsSupersingular 7 :=
    (isSupersingular_freyCurve_iff_aeval_hasseLegendrePoly_eq_zero 7 (by decide) (-1)).mpr haeval_Ω
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E (TauCeti.freyCurve (1 : Ω) (-(-1))) hj_l.symm
  have hss : E.IsSupersingular 7 := by
    rw [← isSupersingular_variableChange_iff C, hC]
    exact hss_l
  have hj_ne0 : E.j ≠ 0 := by
    rw [hj]
    have h1728 : (1728 : Ω) = (2 : Ω) ^ 6 * (3 : Ω) ^ 3 := by norm_num
    rw [h1728]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have haut : Nat.card E.autGroup = 4 := by
    rw [autGroup_natCard_of_isAlgClosed (p := 7) (by decide) E,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  refine ⟨hEll, hss, hj, haut, ?_⟩
  rw [Finset.sum_singleton, haut]
  norm_num

end Witness

end PaperLib.WeierstrassCurve
