/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import PaperLib.AlgebraicGeometry.EllipticCurve.HurwitzTraceBound
import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Finite-Field Elliptic-Curve Isomorphism Classes and Lenstra's Isogeny-Class Bound

This module develops isomorphism classes of elliptic curves over finite fields, the automorphism-
order bounds $2 \le \lvert\mathrm{Aut}_F(E)\rvert \le 6$ in characteristic different from $2$
and $3$, exact orbit-size formulas for short Weierstrass parameter pairs $(A, B) \in F^2$, the
elliptic-curve mass formula $\sum_{E/F} \lvert\mathrm{Aut}_F(E)\rvert^{-1} = \lvert F\rvert$, and
H. W. Lenstra's 1987 upper bound on automorphism-weighted counts of isomorphism classes whose
rational point counts lie in a prescribed Hasse-interval subset, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `WeierstrassCurve.isomSetoid`, `WeierstrassCurve.IsomClass`, `WeierstrassCurve.IsomClass.mk`,
  `WeierstrassCurve.IsomClass.pointCount`, `WeierstrassCurve.IsomClass.autCard`: isomorphism
  classes of elliptic Weierstrass curves over a field $F$, with invariant projective point count
  and automorphism-group cardinality.
* `WeierstrassCurve.shortOrbit`, `WeierstrassCurve.ellipticShortParams`: $F^\times$-orbits on
  short Weierstrass parameter pairs and the finite set of elliptic short parameter pairs over a
  finite field $F$.
* `WeierstrassCurve.weightedIsomClassCount`: automorphism-weighted count
  $\sum_{[E],\, \lvert E(F)\rvert \in N} \lvert\mathrm{Aut}_F(E)\rvert^{-1}$ of isomorphism
  classes with rational point count in $N \subseteq \mathbb{Z}$.

## Main results

* `WeierstrassCurve.isElliptic_shortCurve_iff`,
  `WeierstrassCurve.variableChange_eq_of_smul_shortCurve`,
  `WeierstrassCurve.smul_shortCurve_eq_shortCurve_iff`: short Weierstrass ellipticity criterion
  and rigidity of variable changes between short normal forms over fields with $2, 3 \ne 0$.
* `WeierstrassCurve.two_le_natCard_autGroup`,
  `WeierstrassCurve.natCard_autGroup_le_six`,
  `WeierstrassCurve.two_le_natCard_autGroup_and_le_six`: general bounds
  $2 \le \lvert\mathrm{Aut}_F(W)\rvert \le 6$ for elliptic curves over fields with $2, 3 \ne 0$.
* `WeierstrassCurve.card_shortOrbit_mul_natCard_autGroup`,
  `WeierstrassCurve.card_shortOrbit`, `WeierstrassCurve.card_shortOrbit_le`,
  `WeierstrassCurve.card_ellipticShortParams`: exact orbit-stabilizer sizes for $F^\times$-orbits
  on short Weierstrass parameters and the exact count $\lvert F\rvert(\lvert F\rvert - 1)$ of
  elliptic short Weierstrass pairs.
* `WeierstrassCurve.card_ellipticShortParams_filter_pointCount_eq`,
  `WeierstrassCurve.weightedIsomClassCount_hasse_eq_card`: exact partition identity against short
  Weierstrass parameters and the elliptic-curve mass formula $\mathcal{W}(F; N) = \lvert F\rvert$.
* `WeierstrassCurve.lenstra_weightedIsomClassCount_le`,
  `WeierstrassCurve.exists_const_card_shortCurve_pointCount_mem_le`,
  `WeierstrassCurve.exists_const_weightedIsomClassCount_le_unrestricted`,
  `WeierstrassCurve.exists_const_card_shortCurve_pointCount_mem_le_unrestricted`:
  H. W. Lenstra Jr. (1987), Proposition 1.9(a), with unweighted short Weierstrass and
  unrestricted-target consequences over $\mathbb{F}_p$ ($p > 3$).
* `WeierstrassCurve.ellipticShortParams_zmod_five_card`,
  `WeierstrassCurve.shortOrbit_zmod_five_witnesses`,
  `WeierstrassCurve.weightedIsomClassCount_zmod_five_full`,
  `WeierstrassCurve.autGroup_and_shortOrbit_sharpness_char_two_three`,
  `WeierstrassCurve.real_log_log_neg_at_two`: base-case witnesses over $\mathbb{F}_5$ and
  sharpness witnesses in characteristics $2$ and $3$ and at $p = 2$.

## References

* H. W. Lenstra Jr., *Factoring integers with elliptic curves*, Ann. of Math. (2) **126**
  (1987), no. 3, 649–673, Proposition 1.9(a), doi:10.2307/1971363.
* [N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*][katz_mazur] (1985), Annals of
  Mathematics Studies **108**, Princeton University Press, Ch. 1–2, doi:10.1515/9781400881710,
  ISBN 0-691-08349-5, MR772569.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009] (2009), 2nd ed., Graduate
  Texts in Mathematics **106**, Springer, Ch. III, §§1, 10 and Ch. V, §1,
  doi:10.1007/978-0-387-09494-6, ISBN 978-0-387-09493-9.

## Tags

elliptic curves, finite fields, short Weierstrass form, automorphism group, Lenstra bound
-/

public section

namespace WeierstrassCurve

/-! ### Short normal form rigidity and general automorphism bounds -/

section ShortRigidityAndAutBounds

variable {F : Type*} [Field F]

/-- Over a field $F$ with $2 \ne 0$, the short Weierstrass curve $y^2 = x^3 + a x + b$ is
elliptic if and only if $4 a^3 + 27 b^2 \ne 0$. -/
theorem isElliptic_shortCurve_iff (h2 : (2 : F) ≠ 0) (a b : F) :
    (shortCurve a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  have h16 : (-16 : F) ≠ 0 := by
    have hpow : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [hpow, neg_ne_zero]
    exact pow_ne_zero 4 h2
  rw [ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h16, h⟩⟩

/-- Over a field $F$ with $2 \ne 0$ and $3 \ne 0$, any admissible change of variables carrying
$y^2 = x^3 + a x + b$ to $y^2 = x^3 + a' x + b'$ is a pure scaling $(u, 0, 0, 0)$ with
$a' = u^{-4} a$ and $b' = u^{-6} b$. -/
theorem variableChange_eq_of_smul_shortCurve (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {a b a' b' : F} {C : VariableChange F} (h : C • shortCurve a b = shortCurve a' b') :
    C = ⟨C.u, 0, 0, 0⟩ ∧ a' = (C.u : F)⁻¹ ^ 4 * a ∧ b' = (C.u : F)⁻¹ ^ 6 * b := by
  have h2reg : IsRegular (2 : F) := isRegular_iff_ne_zero.mpr h2
  have h3reg : IsRegular (3 : F) := isRegular_iff_ne_zero.mpr h3
  have hshort : (C • shortCurve a b).IsShortNF := h ▸ inferInstance
  have hC : C = ⟨C.u, 0, 0, 0⟩ := C.eq_mk_u_of_isShortNF (shortCurve a b) h2reg h3reg
  have ha4 := congrArg a₄ h
  rw [variableChange_a₄_of_isShortNF (shortCurve a b) C h2reg, shortCurve_a₄, shortCurve_a₄,
    Units.val_inv_eq_inv_val] at ha4
  have ha6 := congrArg a₆ h
  rw [variableChange_a₆_of_isShortNF (shortCurve a b) C h2reg h3reg, shortCurve_a₆, shortCurve_a₆,
    Units.val_inv_eq_inv_val] at ha6
  exact ⟨hC, ha4.symm, ha6.symm⟩

/-- Characterization of admissible variable changes between two short Weierstrass curves over a
field with $2 \ne 0$ and $3 \ne 0$. -/
theorem smul_shortCurve_eq_shortCurve_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (a b a' b' : F) (C : VariableChange F) :
    C • shortCurve a b = shortCurve a' b' ↔
      C = ⟨C.u, 0, 0, 0⟩ ∧ a' = (C.u : F)⁻¹ ^ 4 * a ∧ b' = (C.u : F)⁻¹ ^ 6 * b := by
  constructor
  · exact variableChange_eq_of_smul_shortCurve h2 h3
  · rintro ⟨hC, rfl, rfl⟩
    rw [hC, smul_shortCurve, Units.val_inv_eq_inv_val]

/-- Every elliptic Weierstrass curve over any field $F$ has at least $2$ pointed automorphisms
(namely $1$ and $[-1]$). -/
theorem two_le_natCard_autGroup (W : WeierstrassCurve F) [W.IsElliptic] :
    2 ≤ Nat.card W.autGroup := by
  have hpos : 0 < Nat.card W.autGroup := Nat.card_pos
  exact Nat.le_of_dvd hpos (two_dvd_natCard_autGroup W)

/-- Over any field $F$ with $2 \ne 0$ and $3 \ne 0$, every elliptic Weierstrass curve has at most
$6$ pointed automorphisms. -/
theorem natCard_autGroup_le_six (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] : Nat.card W.autGroup ≤ 6 := by
  -- Step 1: reduce `W` to an isomorphic short Weierstrass curve `W₁`.
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  let _ : Invertible (3 : F) := invertibleOfNonzero h3
  set W₁ := W.toShortNF • W
  have hW₁_short : W₁.IsShortNF := W.toShortNF_spec
  rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer (rfl : W₁ = W.toShortNF • W)).toEquiv]
  have hΔ : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  have h427 : 4 * W₁.a₄ ^ 3 + 27 * W₁.a₆ ^ 2 ≠ 0 := fun h ↦ hΔ (by rw [h, mul_zero])
  -- Step 2: branch on `j = 0` (`a₄ = 0`), `j = 1728` (`a₆ = 0`), and `j ∉ {0, 1728}`.
  by_cases ha4 : W₁.a₄ = 0
  · have ha6 : W₁.a₆ ≠ 0 := fun h ↦ h427 (by rw [ha4, h]; norm_num)
    have hW_eq : shortCurve (0 : F) W₁.a₆ = W₁ := by
      rw [← ha4, shortCurve_a₄_a₆ W₁]
    rw [← hW_eq]
    by_cases hζ : ∃ ζ : F, ζ ^ 2 + ζ + 1 = 0
    · obtain ⟨ζ, hζ⟩ := hζ
      rw [(natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one h2 h3 ha6 hζ).1]
    · push Not at hζ
      rw [natCard_autGroup_shortCurve_zero_left_of_forall_ne_zero h2 h3 ha6 hζ]
      decide
  · by_cases ha6 : W₁.a₆ = 0
    · have hW_eq : shortCurve W₁.a₄ (0 : F) = W₁ := by
        rw [← ha6, shortCurve_a₄_a₆ W₁]
      rw [← hW_eq]
      by_cases hi : IsSquare (-1 : F)
      · obtain ⟨i, hi⟩ := hi
        have hi2 : i ^ 2 = -1 := by linear_combination -hi
        rw [(natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one h2 h3 ha4 hi2).1]
        decide
      · rw [natCard_autGroup_shortCurve_zero_right_of_not_isSquare h2 h3 ha4 hi]
        decide
    · have h48 : (-48 : F) ≠ 0 := by
        have hprod : (-48 : F) = -(2 ^ 4 * 3) := by norm_num
        rw [hprod, neg_ne_zero]
        exact mul_ne_zero (pow_ne_zero 4 h2) h3
      have h864 : (-864 : F) ≠ 0 := by
        have hprod : (-864 : F) = -(2 ^ 5 * 3 ^ 3) := by norm_num
        rw [hprod, neg_ne_zero]
        exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
      have hc4 : W₁.c₄ ≠ 0 := by
        rw [c₄_of_isShortNF]
        exact mul_ne_zero h48 ha4
      have hc6 : W₁.c₆ ≠ 0 := by
        rw [c₆_of_isShortNF]
        exact mul_ne_zero h864 ha6
      have hj0 : W₁.j ≠ 0 := W₁.j_eq_zero_iff.not.mpr hc4
      have hj1728 : W₁.j ≠ 1728 := W₁.j_eq_1728_iff.not.mpr hc6
      rw [Nat.card_congr (W₁.autGroupMulEquiv hj0 hj1728).toEquiv, Nat.card_eq_fintype_card]
      decide

/-- Over a field $F$ with $2 \ne 0$ and $3 \ne 0$, every elliptic Weierstrass curve satisfies
$2 \le \lvert\mathrm{Aut}_F(W)\rvert \le 6$. -/
theorem two_le_natCard_autGroup_and_le_six (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    2 ≤ Nat.card W.autGroup ∧ Nat.card W.autGroup ≤ 6 :=
  ⟨two_le_natCard_autGroup W, natCard_autGroup_le_six h2 h3 W⟩

end ShortRigidityAndAutBounds

/-! ### Isomorphism classes of elliptic Weierstrass curves -/

section IsomClasses

variable (F : Type*) [Field F]

/-- The equivalence relation of $F$-isomorphism (via `VariableChange F`) on elliptic Weierstrass
curves over a field $F$. -/
@[expose] def isomSetoid : Setoid {W : WeierstrassCurve F // W.IsElliptic} where
  r W₁ W₂ := ∃ C : VariableChange F, C • W₁.1 = W₂.1
  iseqv :=
    { refl W := ⟨1, one_smul _ _⟩
      symm := fun ⟨C, hC⟩ ↦ ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩
      trans := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- Unfolding lemma for the isomorphism relation `isomSetoid`. -/
@[simp]
theorem isomSetoid_r_iff (W₁ W₂ : {W : WeierstrassCurve F // W.IsElliptic}) :
    (isomSetoid F).r W₁ W₂ ↔ ∃ C : VariableChange F, C • W₁.1 = W₂.1 :=
  Iff.rfl

/-- The type of $F$-isomorphism classes of elliptic Weierstrass curves over a field $F$. -/
@[expose] def IsomClass : Type _ :=
  Quotient (isomSetoid F)

namespace IsomClass

variable {F}

/-- The isomorphism class of an elliptic Weierstrass curve $W$ over $F$. -/
@[expose] def mk (W : WeierstrassCurve F) [hW : W.IsElliptic] : IsomClass F :=
  Quotient.mk (isomSetoid F) ⟨W, hW⟩

/-- Two elliptic Weierstrass curves define the same isomorphism class over $F$ if and only if they
are related by an admissible change of variables in `VariableChange F`. -/
theorem mk_eq_mk_iff (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] :
    mk W₁ = mk W₂ ↔ ∃ C : VariableChange F, C • W₁ = W₂ :=
  Quotient.eq (r := isomSetoid F)

/-- Induction principle on `IsomClass F` yielding an elliptic curve representative. -/
@[elab_as_elim]
theorem ind {motive : IsomClass F → Prop}
    (h : ∀ (W : WeierstrassCurve F) [W.IsElliptic], motive (mk W)) (c : IsomClass F) :
    motive c :=
  Quotient.ind (fun W ↦ @h W.1 W.2) c

instance instFinite [Finite F] : Finite (IsomClass F) := by
  let e : WeierstrassCurve F ≃ F × F × F × F × F :=
    { toFun W := (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
      invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have : Finite (WeierstrassCurve F) := Finite.of_equiv _ e.symm
  exact Quotient.finite (isomSetoid F)

/-- The projective rational point count $\lvert E(F)\rvert$ of an isomorphism class over $F$. -/
@[expose] noncomputable def pointCount (c : IsomClass F) : ℕ :=
  Quotient.lift (s := isomSetoid F)
    (fun W : {W : WeierstrassCurve F // W.IsElliptic} ↦ W.1.pointCount)
    (fun W₁ W₂ h ↦ by
      obtain ⟨C, hC⟩ := (isomSetoid_r_iff F W₁ W₂).mp h
      rw [← hC, variableChange_pointCount]) c

/-- Evaluating `IsomClass.pointCount` on `IsomClass.mk W` recovers `W.pointCount`. -/
@[simp]
theorem pointCount_mk (W : WeierstrassCurve F) [W.IsElliptic] :
    (mk W).pointCount = W.pointCount :=
  rfl

/-- The cardinality $\lvert\mathrm{Aut}_F(E)\rvert$ of the pointed automorphism group of an
isomorphism class over $F$. -/
@[expose] noncomputable def autCard (c : IsomClass F) : ℕ :=
  Quotient.lift (s := isomSetoid F)
    (fun W : {W : WeierstrassCurve F // W.IsElliptic} ↦ Nat.card W.1.autGroup)
    (fun W₁ W₂ h ↦ by
      obtain ⟨C, hC⟩ := (isomSetoid_r_iff F W₁ W₂).mp h
      exact Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv) c

/-- Evaluating `IsomClass.autCard` on `IsomClass.mk W` recovers `Nat.card W.autGroup`. -/
@[simp]
theorem autCard_mk (W : WeierstrassCurve F) [W.IsElliptic] :
    (mk W).autCard = Nat.card W.autGroup :=
  rfl

/-- Every isomorphism class of elliptic curves over $F$ has at least $2$ automorphisms. -/
theorem two_le_autCard (c : IsomClass F) : 2 ≤ c.autCard := by
  induction c using IsomClass.ind with
  | h W => exact two_le_natCard_autGroup W

/-- When $2 \ne 0$ and $3 \ne 0$ in $F$, every isomorphism class of elliptic curves over $F$ has
at most $6$ automorphisms. -/
theorem autCard_le_six (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (c : IsomClass F) :
    c.autCard ≤ 6 := by
  induction c using IsomClass.ind with
  | h W => exact natCard_autGroup_le_six h2 h3 W

end IsomClass

end IsomClasses

/-! ### Short Weierstrass parameter orbits, counts, and weighted isomorphism sums -/

section OrbitAndMass

variable (F : Type*) [Field F]

private lemma unit_inv_pow_mul_pow_mul (u : Fˣ) (k : ℕ) (x : F) :
    (u : F)⁻¹ ^ k * ((u : F) ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ u.ne_zero, one_pow, one_mul]

private def shortStab (a b : F) : Subgroup Fˣ where
  carrier := {u : Fˣ | (u : F) ^ 4 * a = a ∧ (u : F) ^ 6 * b = b}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow]
    exact ⟨by rw [mul_assoc, hv.1, hu.1], by rw [mul_assoc, hv.2, hu.2]⟩
  inv_mem' {u} hu := by
    obtain ⟨hu4, hu6⟩ := hu
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val]
    have hinv (k : ℕ) (x : F) (hx : (u : F) ^ k * x = x) : (u : F)⁻¹ ^ k * x = x := by
      calc (u : F)⁻¹ ^ k * x = (u : F)⁻¹ ^ k * ((u : F) ^ k * x) := by rw [hx]
        _ = x := unit_inv_pow_mul_pow_mul F u k x
    exact ⟨hinv 4 a hu4, hinv 6 b hu6⟩

private def autGroupShortCurveEquivStab (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F) :
    (shortCurve a b).autGroup ≃* shortStab F a b where
  toFun C := ⟨C.1.u, by
    have hC := (variableChange_eq_of_smul_shortCurve h2 h3
      (MulAction.mem_stabilizer_iff.mp C.2)).2
    have hinv : C.1.u⁻¹ ∈ shortStab F a b := by
      refine ⟨?_, ?_⟩
      · simpa only [Units.val_inv_eq_inv_val] using hC.1.symm
      · simpa only [Units.val_inv_eq_inv_val] using hC.2.symm
    simpa only [inv_inv] using (shortStab F a b).inv_mem hinv⟩
  invFun u := ⟨⟨u.1, 0, 0, 0⟩, by
    rw [MulAction.mem_stabilizer_iff, smul_shortCurve]
    have hinv := (shortStab F a b).inv_mem u.2
    have h4 : ((u.1⁻¹ : Fˣ) : F) ^ 4 * a = a := by
      simpa [shortStab, Units.val_inv_eq_inv_val] using hinv.1
    have h6 : ((u.1⁻¹ : Fˣ) : F) ^ 6 * b = b := by
      simpa [shortStab, Units.val_inv_eq_inv_val] using hinv.2
    rw [h4, h6]⟩
  left_inv C := by
    have hC := (variableChange_eq_of_smul_shortCurve h2 h3
      (MulAction.mem_stabilizer_iff.mp C.2)).1
    exact Subtype.ext hC.symm
  right_inv _ := Subtype.ext rfl
  map_mul' C₁ C₂ := by
    apply Subtype.ext
    change (C₁.1 * C₂.1).u = C₁.1.u * C₂.1.u
    rw [VariableChange.mul_def]

private noncomputable def nonEllipticShortParamEquiv (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ {p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic} where
  toFun s := ⟨(-3 * s ^ 2, 2 * s ^ 3), by
    rw [isElliptic_shortCurve_iff h2, not_not]
    ring⟩
  invFun p :=
    let _ := Classical.propDecidable (p.1.1 = 0)
    if p.1.1 = 0 then 0 else -(3 * p.1.2) / (2 * p.1.1)
  left_inv s := by
    by_cases hs : s = 0
    · subst hs; simp
    · have ha : -3 * s ^ 2 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hs)
      simp only [ha, ↓reduceIte]
      field_simp
  right_inv p := by
    have h0 := (isElliptic_shortCurve_iff h2 p.1.1 p.1.2).not.mp p.2
    rw [not_not] at h0
    apply Subtype.ext
    by_cases ha : p.1.1 = 0
    · have hb2 : 27 * p.1.2 ^ 2 = 0 := by rw [ha] at h0; linear_combination h0
      have h27 : (27 : F) ≠ 0 := by
        have hp : (27 : F) = 3 ^ 3 := by norm_num
        rw [hp]
        exact pow_ne_zero 3 h3
      have hb : p.1.2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hb2).resolve_left h27)
      ext <;> simp [ha, hb]
    · simp only [ha, ↓reduceIte]
      ext
      · dsimp only
        field_simp
        linear_combination -h0
      · dsimp only
        field_simp
        linear_combination -p.1.2 * h0

private lemma exists_shortCurve_eq_mk (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c : IsomClass F) :
    ∃ a b : F, ∃ h : (shortCurve a b).IsElliptic, @IsomClass.mk F _ (shortCurve a b) h = c := by
  induction c using IsomClass.ind with
  | h W =>
    let _ : Invertible (2 : F) := invertibleOfNonzero h2
    let _ : Invertible (3 : F) := invertibleOfNonzero h3
    set W₁ := W.toShortNF • W
    have hW₁_short : W₁.IsShortNF := W.toShortNF_spec
    have hW₁_eq : shortCurve W₁.a₄ W₁.a₆ = W₁ := shortCurve_a₄_a₆ W₁
    have hW₁_ell : (shortCurve W₁.a₄ W₁.a₆).IsElliptic := by rw [hW₁_eq]; infer_instance
    refine ⟨W₁.a₄, W₁.a₆, hW₁_ell, ?_⟩
    rw [IsomClass.mk_eq_mk_iff]
    exact ⟨W.toShortNF⁻¹, by rw [hW₁_eq, inv_smul_smul]⟩

variable [Finite F]

/-- The $F^\times$-orbit $\{(u^4 a, u^6 b) : u \in F^\times\}$ of a short Weierstrass parameter
pair $(a, b) \in F \times F$. -/
noncomputable def shortOrbit (a b : F) : Finset (F × F) := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  exact Finset.image (fun u : Fˣ ↦ ((u : F) ^ 4 * a, (u : F) ^ 6 * b)) Finset.univ

/-- Membership in `shortOrbit F a b`. -/
@[simp]
theorem mem_shortOrbit {a b : F} {p : F × F} :
    p ∈ shortOrbit F a b ↔ ∃ u : Fˣ, p = ((u : F) ^ 4 * a, (u : F) ^ 6 * b) := by
  classical
  simp only [shortOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩

private noncomputable def shortOrbitEquivQuotient (a b : F) :
    (shortOrbit F a b : Set (F × F)) ≃ Fˣ ⧸ shortStab F a b := by
  classical
  refine Equiv.symm (Equiv.ofBijective
    (Quotient.lift
      (fun u : Fˣ ↦ (⟨((u : F) ^ 4 * a, (u : F) ^ 6 * b),
        (mem_shortOrbit F).mpr ⟨u, rfl⟩⟩ : (shortOrbit F a b : Set (F × F))))
      (fun u₁ u₂ hrel ↦ by
        have hu : u₁⁻¹ * u₂ ∈ shortStab F a b := (QuotientGroup.leftRel_apply).mp hrel
        apply Subtype.ext
        ext
        · calc (u₁ : F) ^ 4 * a = (u₁ : F) ^ 4 * (((u₁⁻¹ * u₂ : Fˣ) : F) ^ 4 * a) := by
                rw [hu.1]
            _ = ((u₁ * (u₁⁻¹ * u₂) : Fˣ) : F) ^ 4 * a := by
                simp only [Units.val_mul, mul_pow, mul_assoc]
            _ = (u₂ : F) ^ 4 * a := by simp
        · calc (u₁ : F) ^ 6 * b = (u₁ : F) ^ 6 * (((u₁⁻¹ * u₂ : Fˣ) : F) ^ 6 * b) := by
                rw [hu.2]
            _ = ((u₁ * (u₁⁻¹ * u₂) : Fˣ) : F) ^ 6 * b := by
                simp only [Units.val_mul, mul_pow, mul_assoc]
            _ = (u₂ : F) ^ 6 * b := by simp)) ?_)
  constructor
  · intro x y hxy
    induction x using QuotientGroup.induction_on with | _ u₁ =>
    induction y using QuotientGroup.induction_on with | _ u₂ =>
    have hp := Subtype.ext_iff.mp hxy
    simp only [Quotient.lift_mk, Prod.mk.injEq] at hp
    apply QuotientGroup.eq.mpr
    change (u₁⁻¹ * u₂ : Fˣ) ∈ shortStab F a b
    have hstab (k : ℕ) (z : F) (hz : (u₁ : F) ^ k * z = (u₂ : F) ^ k * z) :
        ((u₁⁻¹ * u₂ : Fˣ) : F) ^ k * z = z := by
      calc ((u₁⁻¹ * u₂ : Fˣ) : F) ^ k * z
          = (u₁ : F)⁻¹ ^ k * ((u₂ : F) ^ k * z) := by
            simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, mul_assoc]
        _ = (u₁ : F)⁻¹ ^ k * ((u₁ : F) ^ k * z) := by rw [← hz]
        _ = z := unit_inv_pow_mul_pow_mul F u₁ k z
    exact ⟨hstab 4 a hp.1, hstab 6 b hp.2⟩
  · rintro ⟨p, hp⟩
    obtain ⟨u, rfl⟩ := (mem_shortOrbit F).mp hp
    exact ⟨(u : Fˣ ⧸ shortStab F a b), rfl⟩

/-- Orbit-stabilizer product identity for short Weierstrass parameters over a finite field of
characteristic different from $2$ and $3$:
$\lvert\mathrm{Orb}_{F^\times}(a, b)\rvert \cdot \lvert\mathrm{Aut}_F(W_{a,b})\rvert =
\lvert F\rvert - 1$. -/
theorem card_shortOrbit_mul_natCard_autGroup (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (a b : F) :
    (shortOrbit F a b).card * Nat.card (shortCurve a b).autGroup = Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq,
    Nat.card_congr (shortOrbitEquivQuotient F a b),
    Nat.card_congr (autGroupShortCurveEquivStab F h2 h3 a b).toEquiv,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.card_eq_fintype_card]

/-- Exact cardinality of the $F^\times$-orbit of $(a, b)$ over a finite field of characteristic
different from $2$ and $3$. -/
theorem card_shortOrbit (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F) :
    (shortOrbit F a b).card = (Nat.card F - 1) / Nat.card (shortCurve a b).autGroup := by
  have hpos : 0 < Nat.card (shortCurve a b).autGroup := by
    let e : VariableChange F ≃ Fˣ × F × F × F :=
      { toFun C := (C.u, C.r, C.s, C.t)
        invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have : Finite (VariableChange F) := Finite.of_equiv _ e.symm
    exact Nat.card_pos
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_shortOrbit_mul_natCard_autGroup F h2 h3 a b)

/-- Upper bound $\lvert\mathrm{Orb}_{F^\times}(a, b)\rvert \le (\lvert F\rvert - 1) / 2$ for any
elliptic short Weierstrass curve over a finite field with $2, 3 \ne 0$. -/
theorem card_shortOrbit_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F)
    [(shortCurve a b).IsElliptic] :
    (shortOrbit F a b).card ≤ (Nat.card F - 1) / 2 := by
  rw [card_shortOrbit F h2 h3 a b]
  exact Nat.div_le_div_left (two_le_natCard_autGroup (shortCurve a b)) (by decide)

/-- The finite set of elliptic short Weierstrass parameter pairs $(a, b) \in F \times F$. -/
noncomputable def ellipticShortParams : Finset (F × F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  exact Finset.univ.filter fun p : F × F ↦ (shortCurve p.1 p.2).IsElliptic

/-- Membership in `ellipticShortParams F`. -/
@[simp]
theorem mem_ellipticShortParams {p : F × F} :
    p ∈ ellipticShortParams F ↔ (shortCurve p.1 p.2).IsElliptic := by
  classical
  simp [ellipticShortParams]

/-- Over any finite field $F$ with $2 \ne 0$ and $3 \ne 0$, there are exactly
$\lvert F\rvert (\lvert F\rvert - 1)$ elliptic short Weierstrass pairs $(a, b) \in F^2$. -/
theorem card_ellipticShortParams (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (ellipticShortParams F).card = Nat.card F * (Nat.card F - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcompl :
      (Finset.univ \ ellipticShortParams F).card = Nat.card F := by
    have heq : ((Finset.univ \ ellipticShortParams F : Finset (F × F)) : Set (F × F)) =
        {p : F × F | ¬ (shortCurve p.1 p.2).IsElliptic} := by
      ext p
      simp [mem_ellipticShortParams]
    rw [← Set.ncard_coe_finset, heq, ← Nat.card_coe_set_eq]
    change Nat.card {p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic} = Nat.card F
    rw [Nat.card_congr (nonEllipticShortParamEquiv F h2 h3).symm]
  have hsub : ellipticShortParams F ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcompl, Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card] at hsum
  have hpos : 0 < Nat.card F := Nat.card_pos
  zify [hpos] at hsum ⊢
  linarith

/-- The automorphism-weighted count of $F$-isomorphism classes of elliptic curves over $F$ whose
rational point count belongs to $N \subseteq \mathbb{Z}$:
$\sum_{[E],\; \lvert E(F)\rvert \in N} \lvert\mathrm{Aut}_F(E)\rvert^{-1}$. -/
noncomputable def weightedIsomClassCount (N : Finset ℤ) : ℝ := by
  classical
  let _ : Fintype (IsomClass F) := Fintype.ofFinite (IsomClass F)
  exact ∑ c ∈ Finset.univ.filter (fun c : IsomClass F ↦ (c.pointCount : ℤ) ∈ N),
    (c.autCard : ℝ)⁻¹

/-- Definitional unfolding of `weightedIsomClassCount` using an explicit `Fintype (IsomClass F)`
instance. -/
theorem weightedIsomClassCount_eq_sum [Fintype (IsomClass F)] (N : Finset ℤ) :
    weightedIsomClassCount F N =
      ∑ c ∈ Finset.univ.filter (fun c : IsomClass F ↦ (c.pointCount : ℤ) ∈ N),
        (c.autCard : ℝ)⁻¹ := by
  classical
  dsimp [weightedIsomClassCount]
  convert rfl

/-- Over the empty set $N = \emptyset$, `weightedIsomClassCount` vanishes. -/
@[simp]
theorem weightedIsomClassCount_empty : weightedIsomClassCount F ∅ = 0 := by
  classical
  let _ : Fintype (IsomClass F) := Fintype.ofFinite (IsomClass F)
  rw [weightedIsomClassCount_eq_sum]
  simp

/-- `weightedIsomClassCount` is nonnegative for every $N$. -/
theorem weightedIsomClassCount_nonneg (N : Finset ℤ) :
    0 ≤ weightedIsomClassCount F N := by
  classical
  let _ : Fintype (IsomClass F) := Fintype.ofFinite (IsomClass F)
  rw [weightedIsomClassCount_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- `weightedIsomClassCount` is monotone in $N$. -/
theorem weightedIsomClassCount_mono {N₁ N₂ : Finset ℤ} (hN : N₁ ⊆ N₂) :
    weightedIsomClassCount F N₁ ≤ weightedIsomClassCount F N₂ := by
  classical
  let _ : Fintype (IsomClass F) := Fintype.ofFinite (IsomClass F)
  rw [weightedIsomClassCount_eq_sum, weightedIsomClassCount_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hN hc.2⟩

private lemma card_fiber_shortCurve_eq_card_shortOrbit (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (N : Finset ℤ) {a₀ b₀ : F} (h₀ : (shortCurve a₀ b₀).IsElliptic)
    {c : IsomClass F} (hmk : @IsomClass.mk F _ (shortCurve a₀ b₀) h₀ = c)
    (hc_mem : (c.pointCount : ℤ) ∈ N)
    {s : Finset (F × F)}
    (hs_ell : ∀ ab ∈ s, (shortCurve ab.1 ab.2).IsElliptic)
    (hs_mem : ∀ ab, (shortCurve ab.1 ab.2).IsElliptic →
      ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N → ab ∈ s)
    {f : {ab : F × F // ab ∈ s} → IsomClass F}
    (hf : ∀ (x : {ab : F × F // ab ∈ s}) (h : (shortCurve x.1.1 x.1.2).IsElliptic),
      f x = @IsomClass.mk F _ (shortCurve x.1.1 x.1.2) h)
    [DecidablePred fun x ↦ f x = c] :
    (s.attach.filter fun x ↦ f x = c).card = (shortOrbit F a₀ b₀).card := by
  classical
  have hc_pts : c.pointCount = (shortCurve a₀ b₀).pointCount := by
    rw [← hmk, IsomClass.pointCount_mk]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    have hx_ell : (shortCurve x.1.1 x.1.2).IsElliptic := hs_ell x.1 x.2
    have hfx : @IsomClass.mk F _ (shortCurve x.1.1 x.1.2) hx_ell = c := by
      have h := (Finset.mem_filter.mp hx).2
      rwa [hf x hx_ell] at h
    have hmk_eq : @IsomClass.mk F _ (shortCurve x.1.1 x.1.2) hx_ell =
        @IsomClass.mk F _ (shortCurve a₀ b₀) h₀ := hfx.trans hmk.symm
    obtain ⟨C, hC⟩ := (IsomClass.mk_eq_mk_iff _ _).mp hmk_eq
    have hCinv : C⁻¹ • shortCurve a₀ b₀ = shortCurve x.1.1 x.1.2 := by
      rw [← hC, inv_smul_smul]
    have hpar := (variableChange_eq_of_smul_shortCurve h2 h3 hCinv).2
    rw [mem_shortOrbit]
    exact ⟨C⁻¹.u⁻¹, by
      ext
      · simpa only [Units.val_inv_eq_inv_val] using hpar.1
      · simpa only [Units.val_inv_eq_inv_val] using hpar.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨u, rfl⟩ := (mem_shortOrbit F).mp hp
    have hsmul : (⟨u⁻¹, 0, 0, 0⟩ : VariableChange F) • shortCurve a₀ b₀ =
        shortCurve ((u : F) ^ 4 * a₀) ((u : F) ^ 6 * b₀) := by
      rw [smul_shortCurve]
      simp only [inv_inv]
    have hp_ell : (shortCurve ((u : F) ^ 4 * a₀) ((u : F) ^ 6 * b₀)).IsElliptic := by
      rw [← hsmul]
      infer_instance
    have hp_pts : (shortCurve ((u : F) ^ 4 * a₀) ((u : F) ^ 6 * b₀)).pointCount =
        c.pointCount := by
      rw [← hsmul, variableChange_pointCount, hc_pts]
    have hp_s : ((u : F) ^ 4 * a₀, (u : F) ^ 6 * b₀) ∈ s :=
      hs_mem _ hp_ell (hp_pts.symm ▸ hc_mem)
    refine ⟨⟨((u : F) ^ 4 * a₀, (u : F) ^ 6 * b₀), hp_s⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    rw [hf _ hp_ell, ← hmk, IsomClass.mk_eq_mk_iff]
    refine ⟨⟨u, 0, 0, 0⟩, ?_⟩
    rw [smul_shortCurve, Units.val_inv_eq_inv_val]
    dsimp only
    rw [unit_inv_pow_mul_pow_mul F u 4 a₀, unit_inv_pow_mul_pow_mul F u 6 b₀]

/-- Exact orbit-weighted partition formula over any finite field $F$ with $2, 3 \ne 0$:
the number of elliptic short Weierstrass pairs $(a, b) \in F^2$ with
$\lvert E_{a,b}(F)\rvert \in N$ equals
$(\lvert F\rvert - 1) \cdot \sum_{[E],\; \lvert E(F)\rvert \in N}$
$\lvert\mathrm{Aut}_F(E)\rvert^{-1}$. -/
theorem card_ellipticShortParams_filter_pointCount_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (N : Finset ℤ) :
    (((ellipticShortParams F).filter
        fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N).card : ℝ) =
      ((Nat.card F : ℝ) - 1) * weightedIsomClassCount F N := by
  classical
  -- Step 1: partition elliptic short parameter pairs by their isomorphism class.
  let _ : Fintype (IsomClass F) := Fintype.ofFinite (IsomClass F)
  set s := (ellipticShortParams F).filter fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N
  set t := Finset.univ.filter fun c : IsomClass F ↦ (c.pointCount : ℤ) ∈ N
  let f : {ab : F × F // ab ∈ s} → IsomClass F := fun x ↦
    have hell : (shortCurve x.1.1 x.1.2).IsElliptic :=
      (mem_ellipticShortParams F).mp (Finset.mem_filter.mp x.2).1
    @IsomClass.mk F _ (shortCurve x.1.1 x.1.2) hell
  have hf_mem : ∀ x ∈ s.attach, f x ∈ t := by
    intro x _
    have hx := Finset.mem_filter.mp x.2
    have hell : (shortCurve x.1.1 x.1.2).IsElliptic := (mem_ellipticShortParams F).mp hx.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((@IsomClass.mk F _ (shortCurve x.1.1 x.1.2) hell).pointCount : ℤ) ∈ N
    rw [IsomClass.pointCount_mk]
    exact hx.2
  have hfib : s.card = ∑ c ∈ t, (s.attach.filter fun x ↦ f x = c).card := by
    rw [← Finset.card_attach (s := s)]
    exact Finset.card_eq_sum_card_fiberwise hf_mem
  -- Step 2: equate each fiber cardinality to the corresponding `Fˣ`-orbit size.
  have hfib_eq : ∀ c ∈ t,
      ((s.attach.filter fun x ↦ f x = c).card : ℝ) =
        ((Nat.card F : ℝ) - 1) * (c.autCard : ℝ)⁻¹ := by
    intro c hc
    have hc_mem : (c.pointCount : ℤ) ∈ N := (Finset.mem_filter.mp hc).2
    obtain ⟨a₀, b₀, h₀, hmk⟩ := exists_shortCurve_eq_mk F h2 h3 c
    have hc_aut : c.autCard = Nat.card (shortCurve a₀ b₀).autGroup := by
      rw [← hmk, IsomClass.autCard_mk]
    have hcard_nat :
        (s.attach.filter fun x ↦ f x = c).card = (shortOrbit F a₀ b₀).card :=
      card_fiber_shortCurve_eq_card_shortOrbit F h2 h3 N h₀ hmk hc_mem
        (fun _ h ↦ (mem_ellipticShortParams F).mp (Finset.mem_filter.mp h).1)
        (fun _ h1 h2 ↦ Finset.mem_filter.mpr ⟨(mem_ellipticShortParams F).mpr h1, h2⟩)
        (fun _ _ ↦ rfl)
    have hprod := card_shortOrbit_mul_natCard_autGroup F h2 h3 a₀ b₀
    rw [← hc_aut] at hprod
    have hprodR : ((shortOrbit F a₀ b₀).card : ℝ) * (c.autCard : ℝ) = (Nat.card F : ℝ) - 1 := by
      have h1 : 1 ≤ Nat.card F := Nat.card_pos
      exact_mod_cast (by zify [h1] at hprod ⊢; exact hprod)
    have haut_ne : (c.autCard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := c.two_le_autCard; omega)
    rw [hcard_nat]
    exact eq_mul_inv_iff_mul_eq₀ haut_ne |>.mpr hprodR
  -- Step 3: sum the reciprocal automorphism counts over the target classes.
  rw [weightedIsomClassCount_eq_sum]
  calc (s.card : ℝ)
      = ∑ c ∈ t, ((s.attach.filter fun x ↦ f x = c).card : ℝ) := by exact_mod_cast hfib
    _ = ∑ c ∈ t, ((Nat.card F : ℝ) - 1) * (c.autCard : ℝ)⁻¹ :=
        Finset.sum_congr rfl hfib_eq
    _ = ((Nat.card F : ℝ) - 1) * ∑ c ∈ t, (c.autCard : ℝ)⁻¹ := by
        rw [Finset.mul_sum]

/-- **Elliptic curve mass formula**: over any finite field $F$ with $2, 3 \ne 0$, for any integer
interval $N \supseteq [1, 2\lvert F\rvert + 1]$, the total automorphism-weighted count of
isomorphism classes equals $\lvert F\rvert$. -/
theorem weightedIsomClassCount_hasse_eq_card (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {N : Finset ℤ} (hN : Finset.Icc (1 : ℤ) (2 * (Nat.card F : ℤ) + 1) ⊆ N) :
    weightedIsomClassCount F N = (Nat.card F : ℝ) := by
  have hfilter :
      (ellipticShortParams F).filter (fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N) =
        ellipticShortParams F := by
    rw [Finset.filter_eq_self]
    intro ab _
    have hhasse := (shortCurve ab.1 ab.2).frobeniusTrace_sq_le_four_mul_card
    rw [frobeniusTrace_def] at hhasse
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hpts1 : 1 ≤ (shortCurve ab.1 ab.2).pointCount := by
      rw [pointCount_def]
      exact Nat.le_add_left 1 _
    apply hN
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ofNat_le.mpr hpts1
    · nlinarith [sq_nonneg ((Nat.card F : ℤ) - 1)]
  have hmass := card_ellipticShortParams_filter_pointCount_eq F h2 h3 N
  rw [hfilter, card_ellipticShortParams F h2 h3] at hmass
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq1 : 1 ≤ Nat.card F := by omega
  have hsub_ne : (Nat.card F : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast hq2
    linarith
  have hcast : ((Nat.card F * (Nat.card F - 1) : ℕ) : ℝ) =
      ((Nat.card F : ℝ) - 1) * (Nat.card F : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, mul_comm]
  rw [hcast] at hmass
  exact (mul_left_cancel₀ hsub_ne hmass).symm

end OrbitAndMass

/-! ### Lenstra's 1987 isogeny-class bound -/

section LenstraBound

private noncomputable def isomClassEquivBurnside (F : Type*) [Field F] :
    IsomClass F ≃ TauCeti.BurnsideMass.IsoClass F where
  toFun := Quotient.lift (s := isomSetoid F)
    (fun W ↦ Quotient.mk (TauCeti.BurnsideMass.isoSetoid F) W)
    (fun _ _ h ↦ Quotient.sound h)
  invFun := Quotient.lift (s := TauCeti.BurnsideMass.isoSetoid F)
    (fun W ↦ Quotient.mk (isomSetoid F) W)
    (fun _ _ h ↦ Quotient.sound h)
  left_inv c := Quotient.inductionOn c fun _ ↦ rfl
  right_inv c := Quotient.inductionOn c fun _ ↦ rfl

private lemma isomClassEquivBurnside_autCard {F : Type*} [Field F] (c : IsomClass F) :
    (isomClassEquivBurnside F c).autCard = c.autCard := by
  induction c using IsomClass.ind with
  | h W =>
    rw [IsomClass.autCard_mk]
    exact TauCeti.BurnsideMass.IsoClass.autCard_mk ⟨W, inferInstance⟩

private lemma isomClassEquivBurnside_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (c : IsomClass F) :
    (Nat.card F : ℤ) + 1 - (isomClassEquivBurnside F c).frobeniusTrace = (c.pointCount : ℤ) := by
  induction c using IsomClass.ind with
  | h W =>
    rw [IsomClass.pointCount_mk]
    have htr :
        (isomClassEquivBurnside F (IsomClass.mk W)).frobeniusTrace = W.frobeniusTrace :=
      TauCeti.BurnsideMass.IsoClass.frobeniusTrace_mk ⟨W, inferInstance⟩
    rw [htr, frobeniusTrace_def]
    ring

/-- **Lenstra's Isogeny-Class Bound** (H. W. Lenstra Jr., *Factoring integers with elliptic
curves*, Ann. of Math. (2) **126** (1987), no. 3, 649–673, Proposition 1.9(a)):
there exists an absolute constant $c > 0$ such that for every prime $p > 3$ and every finite set of
integers $N \subseteq \{n \in \mathbb{Z} : \lvert n - (p + 1)\rvert \le 2\sqrt{p}\}$ inside the
Hasse interval, the automorphism-weighted count of $\mathbb{F}_p$-isomorphism classes of elliptic
curves $E/\mathbb{F}_p$ with $\lvert E(\mathbb{F}_p)\rvert \in N$ satisfies
\[
  \sum_{\substack{[E/\mathbb{F}_p] \\ \lvert E(\mathbb{F}_p)\rvert \in N}}
    \frac{1}{\lvert\mathrm{Aut}_{\mathbb{F}_p}(E)\rvert}
  \le c\,\lvert N\rvert\,\sqrt{p}\,\log p\,(\log\log p)^2.
\]
-/
theorem lenstra_weightedIsomClassCount_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (N : Finset ℤ),
      (∀ n ∈ N, |(n : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt p) →
      weightedIsomClassCount (ZMod p) N ≤
        c * (N.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2 := by
  obtain ⟨c, hc_pos, hc⟩ := exists_weightedTraceSum_image_sub_le
  refine ⟨c, hc_pos, fun p _ hp3 N hN ↦ ?_⟩
  have hbound := hc p hp3 N hN
  set T : Finset ℤ := N.image fun n : ℤ ↦ (p : ℤ) + 1 - n
  have hsum_eq : weightedIsomClassCount (ZMod p) N = weightedTraceSum (ZMod p) T := by
    let _ : Fintype (IsomClass (ZMod p)) := Fintype.ofFinite (IsomClass (ZMod p))
    have _ : Finite (TauCeti.BurnsideMass.IsoClass (ZMod p)) :=
      TauCeti.BurnsideMass.finite_isoClass (ZMod p)
    rw [weightedIsomClassCount_eq_sum, weightedTraceSum_eq_sum]
    refine Finset.sum_equiv (isomClassEquivBurnside (ZMod p)) (fun x ↦ ?_) (fun x _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, T, Finset.mem_image]
      have htr := isomClassEquivBurnside_frobeniusTrace x
      rw [Nat.card_zmod] at htr
      exact ⟨fun hx ↦ ⟨(x.pointCount : ℤ), hx, by omega⟩,
        fun ⟨n, hn, heq⟩ ↦ by
          have hnx : n = (x.pointCount : ℤ) := by omega
          rwa [← hnx]⟩
    · rw [isomClassEquivBurnside_autCard]
  rwa [hsum_eq]

end LenstraBound

/-! ### Corollaries for unweighted short Weierstrass curves and unrestricted integer sets -/

section Corollaries

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

private lemma zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h3
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

private lemma mul_sqrt_eq_rpow_three_halves {p : ℕ} (hp_pos : (0 : ℝ) < p) :
    (p : ℝ) * Real.sqrt p = (p : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  calc (p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)
      = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    _ = (p : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hp_pos 1 (1 / 2)).symm
    _ = (p : ℝ) ^ (3 / 2 : ℝ) := by norm_num

private lemma card_shortCurve_pointCount_mem_le_of_weighted {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (N : Finset ℤ) {c : ℝ}
    (hw : weightedIsomClassCount (ZMod p) N ≤
      c * (N.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2) :
    (((ellipticShortParams (ZMod p)).filter
        fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N).card : ℝ) ≤
      c * (N.card : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * Real.log p * (Real.log (Real.log p)) ^ 2 := by
  have h2 := zmod_two_ne_zero hp
  have h3 := zmod_three_ne_zero hp
  rw [card_ellipticShortParams_filter_pointCount_eq (ZMod p) h2 h3 N, Nat.card_zmod]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  calc ((p : ℝ) - 1) * weightedIsomClassCount (ZMod p) N
      ≤ (p : ℝ) * weightedIsomClassCount (ZMod p) N :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
          (weightedIsomClassCount_nonneg (ZMod p) N)
    _ ≤ (p : ℝ) * (c * (N.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2) :=
        mul_le_mul_of_nonneg_left hw hp_pos.le
    _ = c * (N.card : ℝ) * ((p : ℝ) * Real.sqrt p) *
          Real.log p * (Real.log (Real.log p)) ^ 2 := by ring
    _ = c * (N.card : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * Real.log p * (Real.log (Real.log p)) ^ 2 := by
        rw [mul_sqrt_eq_rpow_three_halves hp_pos]

/-- Unweighted short Weierstrass curve corollary of Lenstra's bound: there exists an absolute
constant $C > 0$ such that for every prime $p > 3$ and every Hasse-interval subset
$N \subseteq \mathbb{Z}$, the number of elliptic short Weierstrass curves
$y^2 = x^3 + a x + b$ over $\mathbb{F}_p$ with $\lvert E_{a,b}(\mathbb{F}_p)\rvert \in N$ is
bounded above by $C\,\lvert N\rvert\,p^{3/2}\,\log p\,(\log\log p)^2$. -/
theorem exists_const_card_shortCurve_pointCount_mem_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (N : Finset ℤ),
      (∀ n ∈ N, |(n : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt p) →
      (((ellipticShortParams (ZMod p)).filter
          fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N).card : ℝ) ≤
        C * (N.card : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * Real.log p * (Real.log (Real.log p)) ^ 2 := by
  obtain ⟨c, hc_pos, hc⟩ := lenstra_weightedIsomClassCount_le
  exact ⟨c, hc_pos, fun p _ hp N hN ↦
    card_shortCurve_pointCount_mem_le_of_weighted hp N (hc p hp N hN)⟩

/-- Unrestricted-set form of Lenstra's weighted bound: intersecting any finite
$N \subseteq \mathbb{Z}$ with the Hasse interval preserves `weightedIsomClassCount` and yields
the same upper bound without requiring $N$ to lie inside the Hasse interval. -/
theorem exists_const_weightedIsomClassCount_le_unrestricted :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (N : Finset ℤ),
      weightedIsomClassCount (ZMod p) N ≤
        c * (N.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2 := by
  classical
  obtain ⟨c, hc_pos, hc⟩ := lenstra_weightedIsomClassCount_le
  refine ⟨c, hc_pos, fun p _ hp N ↦ ?_⟩
  let _ : Fintype (IsomClass (ZMod p)) := Fintype.ofFinite (IsomClass (ZMod p))
  let N' := N.filter fun n : ℤ ↦ (n - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ)
  have hN' : ∀ n ∈ N', |(n : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt p := by
    intro n hn
    have hsq : (n - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) := (Finset.mem_filter.mp hn).2
    have hsqR : ((n : ℝ) - ((p : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      calc ((n : ℝ) - ((p : ℝ) + 1)) ^ 2
          ≤ 4 * (p : ℝ) := by exact_mod_cast hsq
        _ = 4 * (Real.sqrt p) ^ 2 := by rw [Real.sq_sqrt hp0]
        _ = (2 * Real.sqrt p) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsqR (by positivity))
  have hweq : weightedIsomClassCount (ZMod p) N = weightedIsomClassCount (ZMod p) N' := by
    rw [weightedIsomClassCount_eq_sum, weightedIsomClassCount_eq_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext cl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, N']
    constructor
    · intro hmem
      refine ⟨hmem, ?_⟩
      induction cl using IsomClass.ind with
      | h W =>
        rw [IsomClass.pointCount_mk]
        have hhasse := W.frobeniusTrace_sq_le_four_mul_card
        rw [frobeniusTrace_def, Nat.card_zmod] at hhasse
        rw [sub_sq_comm]
        exact hhasse
    · exact fun h ↦ h.1
  have hcard : (N'.card : ℝ) ≤ (N.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le N _)
  have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hfac_nonneg : 0 ≤ c * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)) hlog_nonneg)
      (sq_nonneg _)
  calc weightedIsomClassCount (ZMod p) N
      = weightedIsomClassCount (ZMod p) N' := hweq
    _ ≤ c * (N'.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2 :=
        hc p hp N' hN'
    _ = (N'.card : ℝ) * (c * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2) := by ring
    _ ≤ (N.card : ℝ) * (c * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard hfac_nonneg
    _ = c * (N.card : ℝ) * Real.sqrt p * Real.log p * (Real.log (Real.log p)) ^ 2 := by ring

/-- Unrestricted-set form of the short Weierstrass curve bound over $\mathbb{F}_p$. -/
theorem exists_const_card_shortCurve_pointCount_mem_le_unrestricted :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (N : Finset ℤ),
      (((ellipticShortParams (ZMod p)).filter
          fun ab ↦ ((shortCurve ab.1 ab.2).pointCount : ℤ) ∈ N).card : ℝ) ≤
        C * (N.card : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * Real.log p * (Real.log (Real.log p)) ^ 2 := by
  obtain ⟨c, hc_pos, hc⟩ := exists_const_weightedIsomClassCount_le_unrestricted
  exact ⟨c, hc_pos, fun p _ hp N ↦
    card_shortCurve_pointCount_mem_le_of_weighted hp N (hc p hp N)⟩

end Corollaries

/-! ### Base-case witnesses over $\mathbb{F}_5$ and characteristic-$2,3$ sharpness -/

section BaseCaseAndSharpness

/-- Over $\mathbb{F}_5$, there are exactly $20$ elliptic short Weierstrass parameter pairs
$(a, b) \in \mathbb{F}_5^2$. -/
theorem ellipticShortParams_zmod_five_card :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (ellipticShortParams (ZMod 5)).card = 20 := by
  intro _
  rw [card_ellipticShortParams (ZMod 5) (by decide) (by decide), Nat.card_zmod]

/-- Concrete automorphism orders and orbit sizes over $\mathbb{F}_5$:
1. $y^2 = x^3 + x$ ($j = 1728$) has $4$ automorphisms and orbit size $1$;
2. $y^2 = x^3 + 1$ ($j = 0$, $X^2 + X + 1$ irreducible mod $5$) has $2$ automorphisms and orbit
   size $2$;
3. $y^2 = x^3 + x + 1$ ($j \notin \{0, 1728\}$) has $2$ automorphisms and orbit size $2$. -/
theorem shortOrbit_zmod_five_witnesses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.card (shortCurve (1 : ZMod 5) 0).autGroup = 4 ∧
      (shortOrbit (ZMod 5) 1 0).card = 1 ∧
      Nat.card (shortCurve (0 : ZMod 5) 1).autGroup = 2 ∧
      (shortOrbit (ZMod 5) 0 1).card = 2 ∧
      Nat.card (shortCurve (1 : ZMod 5) 1).autGroup = 2 ∧
      (shortOrbit (ZMod 5) 1 1).card = 2 := by
  intro _
  have h10 : Nat.card (shortCurve (1 : ZMod 5) 0).autGroup = 4 :=
    natCard_autGroup_shortCurve_one_zero_int_and_zmod_five.2
  have h01 : Nat.card (shortCurve (0 : ZMod 5) 1).autGroup = 2 :=
    natCard_autGroup_shortCurve_zero_left_of_forall_ne_zero (by decide) (by decide)
      one_ne_zero (fun x hx ↦ by revert hx; fin_cases x <;> decide)
  have h11_ell : (shortCurve (1 : ZMod 5) 1).IsElliptic :=
    (isElliptic_shortCurve_iff (by decide) (1 : ZMod 5) 1).mpr (by decide)
  have hj0 : (shortCurve (1 : ZMod 5) 1).j ≠ 0 := by
    intro h
    rw [j_eq_zero_iff, c₄_of_isShortNF, shortCurve_a₄] at h
    revert h; decide
  have hj1728 : (shortCurve (1 : ZMod 5) 1).j ≠ 1728 := by
    intro h
    rw [j_eq_1728_iff, c₆_of_isShortNF, shortCurve_a₆] at h
    revert h; decide
  have h11 : Nat.card (shortCurve (1 : ZMod 5) 1).autGroup = 2 := by
    rw [Nat.card_congr ((shortCurve (1 : ZMod 5) 1).autGroupMulEquiv hj0 hj1728).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  refine ⟨h10, ?_, h01, ?_, h11, ?_⟩
  · rw [card_shortOrbit (ZMod 5) (by decide) (by decide) 1 0, h10, Nat.card_zmod]
  · rw [card_shortOrbit (ZMod 5) (by decide) (by decide) 0 1, h01, Nat.card_zmod]
  · rw [card_shortOrbit (ZMod 5) (by decide) (by decide) 1 1, h11, Nat.card_zmod]

/-- Base-case mass and Hasse-interval witness over $\mathbb{F}_5$:
every $n \in [2, 10]$ satisfies the Hasse bound $\lvert n - 6\rvert \le 2\sqrt{5}$, the total
weighted count over $[2, 10]$ is $5$, and the outside-Hasse singleton $\{0\}$ has weighted count
$0$. -/
theorem weightedIsomClassCount_zmod_five_full :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (∀ n ∈ Finset.Icc (2 : ℤ) 10, |(n : ℝ) - ((5 : ℝ) + 1)| ≤ 2 * Real.sqrt 5) ∧
      weightedIsomClassCount (ZMod 5) (Finset.Icc (2 : ℤ) 10) = 5 ∧
      weightedIsomClassCount (ZMod 5) {0} = 0 := by
  classical
  intro _
  let _ : Fintype (IsomClass (ZMod 5)) := Fintype.ofFinite (IsomClass (ZMod 5))
  have hhasse : ∀ n ∈ Finset.Icc (2 : ℤ) 10,
      |(n : ℝ) - ((5 : ℝ) + 1)| ≤ 2 * Real.sqrt 5 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hsqR : ((n : ℝ) - ((5 : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt 5) ^ 2 := by
      have hn' : (-4 : ℝ) ≤ (n : ℝ) - 6 ∧ (n : ℝ) - 6 ≤ 4 := by
        refine ⟨?_, ?_⟩
        · exact_mod_cast (by omega : (-4 : ℤ) ≤ n - 6)
        · exact_mod_cast (by omega : n - 6 ≤ 4)
      have h16 : ((n : ℝ) - ((5 : ℝ) + 1)) ^ 2 ≤ 16 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsqR (by positivity))
  have hfull : weightedIsomClassCount (ZMod 5) (Finset.Icc (1 : ℤ) 11) = 5 := by
    have hsub : Finset.Icc (1 : ℤ) (2 * (Nat.card (ZMod 5) : ℤ) + 1) ⊆ Finset.Icc (1 : ℤ) 11 := by
      rw [Nat.card_zmod]
      norm_num
    have hs := weightedIsomClassCount_hasse_eq_card (ZMod 5) (by decide) (by decide) hsub
    simpa [Nat.card_zmod] using hs
  have h210 : weightedIsomClassCount (ZMod 5) (Finset.Icc (2 : ℤ) 10) = 5 := by
    rw [weightedIsomClassCount_eq_sum] at hfull ⊢
    rw [← hfull]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext cl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    induction cl using IsomClass.ind with
    | h W =>
      rw [IsomClass.pointCount_mk]
      have hW := W.frobeniusTrace_sq_le_four_mul_card
      rw [frobeniusTrace_def, Nat.card_zmod] at hW
      change (6 - (W.pointCount : ℤ)) ^ 2 ≤ 20 at hW
      constructor
      · intro h
        refine ⟨?_, ?_⟩ <;> nlinarith
      · intro h
        refine ⟨?_, ?_⟩ <;> nlinarith
  have hzero : weightedIsomClassCount (ZMod 5) {0} = 0 := by
    rw [weightedIsomClassCount_eq_sum]
    apply Finset.sum_eq_zero
    intro cl hcl
    exfalso
    have hz : (cl.pointCount : ℤ) = 0 := by
      simpa [Finset.mem_filter, Finset.mem_singleton] using hcl
    induction cl using IsomClass.ind with
    | h W =>
      rw [IsomClass.pointCount_mk, pointCount_def] at hz
      omega
  exact ⟨hhasse, h210, hzero⟩

/-- Hypothesis-sharpness witnesses showing why characteristic $2$ and $3$ must be excluded in
general short-model rigidity, orbit-size formulas, and the $6$-bound on $\mathrm{Aut}_F(W)$:
1. Over $\mathbb{F}_2$, no short Weierstrass curve is elliptic, whereas $y^2 + y = x^3$ is elliptic,
   and over $\mathbb{F}_4$ it has $24 > 6$ automorphisms.
2. Over $\mathbb{F}_3$, $C = (1, 1, 0, 0)$ fixes $y^2 = x^3 - x$ with $C.r = 1 \ne 0$,
   $\lvert\mathrm{Aut}_{\mathbb{F}_3}(E_3)\rvert = 6 > 3 - 1$, and over $\mathbb{F}_9$ it has
   $12 > 6$ automorphisms. -/
theorem autGroup_and_shortOrbit_sharpness_char_two_three :
    (∀ a b : ZMod 2, ¬ (shortCurve a b).IsElliptic) ∧
      (deuringNormalForm (0 : ZMod 2)).IsElliptic ∧
      Nat.card (deuringNormalForm (0 : GaloisField 2 2)).autGroup = 24 ∧
      (⟨1, 1, 0, 0⟩ : VariableChange (ZMod 3)) • shortCurve (-1 : ZMod 3) 0 =
        shortCurve (-1 : ZMod 3) 0 ∧
      Nat.card (TauCeti.CurveX3SubX.curve (ZMod 3)).autGroup = 6 ∧
      Nat.card (TauCeti.CurveX3SubX.curve (GaloisField 3 2)).autGroup = 12 := by
  refine ⟨fun a b h ↦ ?_, isElliptic_deuringNormalForm_zero_of_char_two,
    natCard_autGroup_deuringNormalForm_zero_galoisField_two_two, ?_,
    natCard_autGroup_curveX3SubX_zmod_three,
    natCard_autGroup_curveX3SubX_galoisField_three_two⟩
  · have hΔ : (shortCurve a b).Δ ≠ 0 := h.isUnit.ne_zero
    rw [Δ_of_isShortNF] at hΔ
    have h16 : (-16 : ZMod 2) = 0 := by decide
    exact hΔ (by rw [h16, zero_mul])
  · ext
    · simp only [variableChange_a₁, shortCurve_a₁]; decide
    · simp only [variableChange_a₂, shortCurve_a₁, shortCurve_a₂]; decide
    · simp only [variableChange_a₃, shortCurve_a₁, shortCurve_a₃]; decide
    · simp only [variableChange_a₄, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄]
      decide
    · simp only [variableChange_a₆, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
        shortCurve_a₆]
      decide

/-- Sharpness of $3 < p$ in the logarithmic factor of Lenstra's bound: $\log\log 2 < 0$,
whereas for every prime $p > 3$ one has $0 < \log\log p$. -/
theorem real_log_log_neg_at_two :
    Real.log (Real.log (2 : ℕ)) < 0 ∧
      ∀ {p : ℕ} [Fact p.Prime], 3 < p → 0 < Real.log (Real.log p) := by
  constructor
  · have h2 : ((2 : ℕ) : ℝ) < Real.exp 1 := by
      norm_num
      linarith [Real.exp_one_gt_d9]
    have hlog2 : Real.log (2 : ℕ) < 1 := by
      have := Real.log_lt_log (by norm_num) h2
      simpa using this
    exact Real.log_neg (Real.log_pos (by norm_num)) hlog2
  · intro p _ hp
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hexp : Real.exp 1 < (p : ℝ) :=
      Real.exp_one_lt_d9.trans (by linarith)
    have h1 : 1 < Real.log (p : ℝ) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    exact Real.log_pos h1

end BaseCaseAndSharpness

end WeierstrassCurve

end
