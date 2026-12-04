module

public import PaperLib.NumberTheory.ClassFieldHecke.SchoofCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Legendre Isomorphism Fibers, Quadratic Twists, and Halvable Two-Torsion

This module establishes the isomorphism-class fiber counts of the Legendre elliptic family
`y² = x (x - 1) (x - λ)` (`TauCeti.freyCurve 1 (-λ)`) over finite fields of odd characteristic:
the quadratic-twist involution `twistIso` on `BurnsideMass.IsoClass F`, the halvable `2`-torsion
count `halvableCount` (`[8 ∣ #E(F)] + 2 [E(F)[4] ≃ (ZMod 4)²]`), and the level-4 and level-8
fiber formulas `legendreFiber4_add_twistIso` and `legendreFiber8_eq`.
-/

public noncomputable section

open Finset Polynomial TauCeti WeierstrassCurve WeierstrassCurve.Affine
open TauCeti.BurnsideMass TauCeti.SchoofCount
open scoped BigOperators Polynomial

namespace ModularForm

/-! ### Section 1: Quadratic Twist Involution and Normal Forms -/

section QuadraticTwistIso

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {s₁ s₂ : Σ a : α, {b : β // P a b}} (ha : s₁.1 = s₂.1) (hb : s₁.2.1 = s₂.2.1) :
    s₁ = s₂ := by
  rcases s₁ with ⟨a₁, b₁, h₁⟩; rcases s₂ with ⟨a₂, b₂, h₂⟩
  dsimp only at ha hb
  subst ha; subst hb; rfl

private def completeSqVC {F : Type*} [Field F] (W : WeierstrassCurve F) : VariableChange F :=
  ⟨1, 0, -W.a₁ * (2 : F)⁻¹, -W.a₃ * (2 : F)⁻¹⟩

private lemma completeSqVC_a₁_a₃ {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W : WeierstrassCurve F) :
    (completeSqVC W • W).a₁ = 0 ∧ (completeSqVC W • W).a₃ = 0 := by
  have hi : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨?_, ?_⟩
  · rw [variableChange_a₁]; simp only [completeSqVC, inv_one, Units.val_one, one_mul]
    linear_combination -W.a₁ * hi
  · rw [variableChange_a₃]; simp only [completeSqVC, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, add_zero]
    linear_combination -W.a₃ * hi

private lemma exists_normal_rep {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (c : IsoClass F) :
    ∃ E : EllipticCurveF F, Quotient.mk (isoSetoid F) E = c ∧ E.1.a₁ = 0 ∧ E.1.a₃ = 0 := by
  obtain ⟨E₀, rfl⟩ := Quotient.exists_rep c
  let _ := E₀.2
  let W₁ := completeSqVC E₀.1 • E₀.1
  have hW₁ : W₁.IsElliptic := inferInstance
  exact ⟨⟨W₁, hW₁⟩, Quotient.sound ⟨(completeSqVC E₀.1)⁻¹, inv_smul_smul _ _⟩,
    (completeSqVC_a₁_a₃ h2 E₀.1).1, (completeSqVC_a₁_a₃ h2 E₀.1).2⟩

private def twistCurve {F : Type*} [CommRing F] (d : F) (W : WeierstrassCurve F) :
    WeierstrassCurve F := W.quadraticTwistOf 0 (-d)

private def twistVC {F : Type*} [CommRing F] (d : F) (C : VariableChange F) :
    VariableChange F := ⟨C.u, 4 * d * C.r, 0, 0⟩

private lemma twistVC_smul {F : Type*} [CommRing F] (d : F) (C : VariableChange F)
    (W : WeierstrassCurve F) :
    twistVC d C • twistCurve d W = twistCurve d (C • W) := by
  rw [variableChange_def, variableChange_def]
  ext <;> simp only [twistCurve, twistVC, a₁_quadraticTwistOf, a₂_quadraticTwistOf,
    a₃_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

private lemma isElliptic_twistCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F}
    (hd : d ≠ 0) (W : WeierstrassCurve F) [W.IsElliptic] :
    (twistCurve d W).IsElliptic := by
  have h4d : (0 : F) ^ 2 - 4 * (-d) ≠ 0 := by
    rw [show (0 : F) ^ 2 - 4 * (-d) = 2 * 2 * d by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) hd
  exact (W.isElliptic_quadraticTwistOf_iff 0 (-d)).mpr ⟨h4d.isUnit, inferInstance⟩

private def twistMap {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    IsoClass F → IsoClass F :=
  Quotient.lift
    (fun E : EllipticCurveF F ↦
      let _ := E.2
      Quotient.mk (isoSetoid F) ⟨twistCurve d E.1, isElliptic_twistCurve h2 hd E.1⟩)
    fun E₁ E₂ ⟨C, hC⟩ ↦ Quotient.sound ⟨twistVC d C, by dsimp; rw [twistVC_smul, hC]⟩

private lemma twistMap_involutive {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F}
    (hd : d ≠ 0) : Function.Involutive (twistMap h2 hd) := fun c ↦ by
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  change Quotient.mk (isoSetoid F)
    ⟨twistCurve d (twistCurve d E.1), _⟩ = Quotient.mk (isoSetoid F) E
  have hsq : twistCurve d (twistCurve d E.1) = E.1.quadraticTwistOf 0 (-4 * d ^ 2) := by
    dsimp [twistCurve]
    rw [quadraticTwistOf_quadraticTwistOf]
    congr 1 <;> ring
  have h4d : IsUnit ((2 * d : F) - (-2 * d)) := by
    rw [show (2 * d : F) - (-2 * d) = 2 * 2 * d by ring]
    exact (mul_ne_zero (mul_ne_zero h2 h2) hd).isUnit
  obtain ⟨C, hC⟩ := E.1.exists_smul_eq_quadraticTwistOf_add_mul (-2 * d) (2 * d) h4d
  refine Quotient.sound ⟨C⁻¹, ?_⟩
  dsimp
  rw [hsq, inv_smul_eq_iff, hC]
  congr 1 <;> ring

/-- Quadratic-twist involution on `BurnsideMass.IsoClass F` associated to `d ≠ 0` (`2 ≠ 0`). -/
def twistIso {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    IsoClass F ≃ IsoClass F :=
  ⟨twistMap h2 hd, twistMap h2 hd, twistMap_involutive h2 hd, twistMap_involutive h2 hd⟩

private lemma twistIso_mk {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0)
    (E : EllipticCurveF F) :
    let _ := E.2
    twistIso h2 hd (Quotient.mk (isoSetoid F) E) =
      Quotient.mk (isoSetoid F) ⟨twistCurve d E.1, isElliptic_twistCurve h2 hd E.1⟩ :=
  rfl

@[simp]
private lemma twistIso_twistIso {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0)
    (c : IsoClass F) :
    twistIso h2 hd (twistIso h2 hd c) = c :=
  (twistIso h2 hd).left_inv c

private lemma aut_s_t_eq_zero_of_normal {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {C : VariableChange F}
    {W' : WeierstrassCurve F} (ha₁' : W'.a₁ = 0) (ha₃' : W'.a₃ = 0) (hCW : C • W = W') :
    C.s = 0 ∧ C.t = 0 := by
  have h1 : (C • W).a₁ = 0 := by rw [hCW, ha₁']
  have h3 : (C • W).a₃ = 0 := by rw [hCW, ha₃']
  rw [variableChange_a₁, ha₁, zero_add, Units.mul_right_eq_zero] at h1
  rw [variableChange_a₃, ha₁, ha₃, mul_zero, add_zero, zero_add] at h3
  have hu3 : ((C.u⁻¹ : Fˣ) : F) ^ 3 ≠ 0 := pow_ne_zero 3 C.u⁻¹.ne_zero
  exact ⟨(mul_eq_zero.mp h1).resolve_left h2,
    (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hu3)).resolve_left h2⟩

/-- Quadratic twisting preserves the `F`-automorphism group order `autCard`. -/
theorem autCard_twistIso {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) {d : F}
    (hd : d ≠ 0) (c : IsoClass F) :
    (twistIso h2 hd c).autCard = c.autCard := by
  have hle : ∀ c' : IsoClass F, c'.autCard ≤ (twistIso h2 hd c').autCard := fun c' ↦ by
    obtain ⟨E, rfl, ha₁, ha₃⟩ := exists_normal_rep h2 c'
    let _ := E.2
    have _ : Finite (VariableChange F) :=
      Finite.of_equiv (Fˣ × F × F × F)
        { toFun := fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
          invFun := fun C ↦ (C.u, C.r, C.s, C.t)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [twistIso_mk, IsoClass.autCard_mk, IsoClass.autCard_mk]
    let f : E.1.autGroup → (twistCurve d E.1).autGroup := fun A ↦
      ⟨twistVC d A.1, by
        rw [MulAction.mem_stabilizer_iff, twistVC_smul, MulAction.mem_stabilizer_iff.mp A.2]⟩
    refine Nat.card_le_card_of_injective f fun A₁ A₂ h ↦ Subtype.ext <| by
      have hv := congrArg Subtype.val h
      dsimp only [f, twistVC] at hv
      obtain ⟨hs₁, ht₁⟩ := aut_s_t_eq_zero_of_normal h2 ha₁ ha₃ ha₁ ha₃ A₁.2
      obtain ⟨hs₂, ht₂⟩ := aut_s_t_eq_zero_of_normal h2 ha₁ ha₃ ha₁ ha₃ A₂.2
      have h4d : (4 * d : F) ≠ 0 :=
        mul_ne_zero (by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hd
      have hu : A₁.1.u = A₂.1.u := by simpa using congrArg VariableChange.u hv
      have hr : A₁.1.r = A₂.1.r :=
        mul_left_cancel₀ h4d (by simpa using congrArg VariableChange.r hv)
      ext : 1
      · exact hu
      · exact hr
      · exact hs₁.trans hs₂.symm
      · exact ht₁.trans ht₂.symm
  refine le_antisymm ?_ (hle c)
  have h := hle (twistIso h2 hd c)
  rwa [twistIso_twistIso] at h

private def cubicEval {F : Type*} [CommRing F] (W : WeierstrassCurve F) (x : F) : F :=
  x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆

private lemma equation_iff_sq_eq_cubicEval {F : Type*} [CommRing F] {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = cubicEval W x := by
  rw [Affine.equation_iff, ha₁, ha₃]
  dsimp [cubicEval]
  constructor <;> intro h <;> linear_combination h

private lemma cubicEval_twistCurve {F : Type*} [CommRing F] (d : F) {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (x : F) :
    cubicEval (twistCurve d W) (4 * d * x) = (8 * d) ^ 2 * (d * cubicEval W x) := by
  dsimp [cubicEval, twistCurve]
  simp only [a₂_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf, ha₁, ha₃]
  ring

/-- Over `ZMod p` (`p ≠ 2`), quadratic twisting by a non-square negates `frobeniusTrace`. -/
theorem frobeniusTrace_twistIso {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h2 : (2 : ZMod p) ≠ 0) {d : ZMod p} (hd : d ≠ 0)
    (hnsq : ¬ IsSquare d) (c : IsoClass (ZMod p)) :
    (twistIso h2 hd c).frobeniusTrace = -c.frobeniusTrace := by
  obtain ⟨E, rfl, ha₁, ha₃⟩ := exists_normal_rep h2 c
  let _ := E.2
  rw [twistIso_mk, IsoClass.frobeniusTrace_mk, IsoClass.frobeniusTrace_mk,
    frobeniusTrace_def, frobeniusTrace_def, pointCount_def, pointCount_def, Nat.card_zmod]
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h4d : (4 * d : ZMod p) ≠ 0 :=
    mul_ne_zero (by rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hd
  have h8d : (8 * d : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * (2 * 2) by ring]
    exact mul_ne_zero (mul_ne_zero h2 (mul_ne_zero h2 h2)) hd
  have ha₁' : (twistCurve d E.1).a₁ = 0 := by simp [twistCurve, ha₁]
  have ha₃' : (twistCurve d E.1).a₃ = 0 := by simp [twistCurve, ha₃]
  let eqv0 : {q : ZMod p × ZMod p // E.1.toAffine.Equation q.1 q.2} ≃
      Σ x : ZMod p, {y : ZMod p // y ^ 2 = cubicEval E.1 x} :=
    { toFun := fun q ↦ ⟨q.1.1, ⟨q.1.2, (equation_iff_sq_eq_cubicEval ha₁ ha₃ _ _).mp q.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), (equation_iff_sq_eq_cubicEval ha₁ ha₃ _ _).mpr s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let eqv1 : {q : ZMod p × ZMod p // (twistCurve d E.1).toAffine.Equation q.1 q.2} ≃
      Σ x : ZMod p, {z : ZMod p // z ^ 2 = d * cubicEval E.1 x} :=
    { toFun := fun q ↦ ⟨(4 * d)⁻¹ * q.1.1, ⟨(8 * d)⁻¹ * q.1.2, by
        have hq := (equation_iff_sq_eq_cubicEval ha₁' ha₃' q.1.1 q.1.2).mp q.2
        have hx : 4 * d * ((4 * d)⁻¹ * q.1.1) = q.1.1 := mul_inv_cancel_left₀ h4d q.1.1
        have hc := cubicEval_twistCurve d ha₁ ha₃ ((4 * d)⁻¹ * q.1.1)
        rw [hx, ← hq] at hc
        rw [mul_pow, hc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h8d, one_pow, one_mul]⟩⟩
      invFun := fun ⟨x, z, hz⟩ ↦ ⟨(4 * d * x, 8 * d * z),
        (equation_iff_sq_eq_cubicEval ha₁' ha₃' _ _).mpr <| by
          dsimp only; rw [cubicEval_twistCurve d ha₁ ha₃ x, ← hz]; ring⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext
        (mul_inv_cancel_left₀ h4d x) (mul_inv_cancel_left₀ h8d y))
      right_inv := fun ⟨x, ⟨z, _⟩⟩ ↦
        sigma_subtype_ext (inv_mul_cancel_left₀ h4d x) (inv_mul_cancel_left₀ h8d z) }
  have hfib (a : ZMod p) :
      (Fintype.card {y : ZMod p // y ^ 2 = a} : ℤ) = quadraticChar (ZMod p) a + 1 := by
    let e : {y : ZMod p // y ^ 2 = a} ≃ ↑{y : ZMod p | y ^ 2 = a} :=
      ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, ← Set.toFinset_card]
    exact quadraticChar_card_sqrts hchar a
  have hqd : quadraticChar (ZMod p) d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
  have hsum :
      (Nat.card {q : ZMod p × ZMod p // E.1.toAffine.Equation q.1 q.2} : ℤ) +
      (Nat.card {q : ZMod p × ZMod p // (twistCurve d E.1).toAffine.Equation q.1 q.2} : ℤ) =
        2 * (p : ℤ) := by
    rw [Nat.card_congr eqv0, Nat.card_congr eqv1, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
    push_cast
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x : ZMod p,
        (Fintype.card {y : ZMod p // y ^ 2 = cubicEval E.1 x} : ℤ) +
        (Fintype.card {z : ZMod p // z ^ 2 = d * cubicEval E.1 x} : ℤ) = 2 := fun x ↦ by
      rw [hfib, hfib, map_mul, hqd]
      ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  push_cast
  omega

end QuadraticTwistIso

/-! ### Section 2: Two-Torsion Roots, Halving Criterion, and `halvableCount` -/

section HalvableTwoTorsion

private lemma y_eq_zero_of_add_self {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {x y : F} {hxy : W.toAffine.Nonsingular x y}
    (h2P : Point.some x y hxy + Point.some x y hxy = 0) :
    y = 0 ∧ cubicEval W x = 0 := by
  have hneg := eq_neg_of_add_eq_zero_left h2P
  rw [Point.neg_some, Point.some.injEq] at hneg
  have hy0 : y = 0 := by
    have hy' : y = -y := by simpa [Affine.negY, ha₁, ha₃] using hneg.2
    exact (mul_eq_zero.mp (by linear_combination hy' : (2 : F) * y = 0)).resolve_left h2
  exact ⟨hy0, by subst hy0; simpa using ((equation_iff_sq_eq_cubicEval ha₁ ha₃ x 0).mp hxy.1).symm⟩

private lemma cubic_factor_of_three_roots {F : Type*} [Field F]
    {W : WeierstrassCurve F} {e₁ e₂ e₃ : F} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : cubicEval W e₁ = 0) (he₂ : cubicEval W e₂ = 0) (he₃ : cubicEval W e₃ = 0) (x : F) :
    cubicEval W x = (x - e₁) * (x - e₂) * (x - e₃) := by
  classical
  let P : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ -
    (X - C e₁) * (X - C e₂) * (X - C e₃)
  have hdeg : P.natDegree ≤ 2 := by
    have h : P = C (W.a₂ + e₁ + e₂ + e₃) * X ^ 2 +
        C (W.a₄ - (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)) * X + C (W.a₆ + e₁ * e₂ * e₃) := by
      dsimp [P]; simp only [map_add, map_sub, map_mul]; ring
    rw [h]; compute_degree!
  have hP0 : P = 0 := by
    by_contra hPne
    have hcard : ({e₁, e₂, e₃} : Finset F).card ≤ P.roots.card := by
      refine (Finset.card_le_card fun z hz ↦ ?_).trans (Multiset.toFinset_card_le _)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      simp only [P, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · dsimp [cubicEval] at he₁; linear_combination he₁
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · dsimp [cubicEval] at he₂; linear_combination he₂
        · rw [Finset.mem_singleton.mp hz]; dsimp [cubicEval] at he₃; linear_combination he₃
    have h3 : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h23),
        Finset.card_singleton]
    have hle := P.card_roots'
    omega
  have hev := congrArg (Polynomial.eval x) hP0
  simp only [P, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at hev
  exact sub_eq_zero.mp hev

private lemma kleinFour_equiv_of_three_roots {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {W : WeierstrassCurve F} [W.IsElliptic] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {e₁ e₂ e₃ : F} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : cubicEval W e₁ = 0) (he₂ : cubicEval W e₂ = 0) (he₃ : cubicEval W e₃ = 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)) := by
  have hpoly : ∀ x : F, cubicEval W x = (x - e₁) * (x - e₂) * (x - e₃) :=
    cubic_factor_of_three_roots h12 h13 h23 he₁ he₂ he₃
  have hns : ∀ e : F, cubicEval W e = 0 → W.toAffine.Nonsingular e 0 := fun e he ↦ by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero,
      equation_iff_sq_eq_cubicEval ha₁ ha₃, he, sq, zero_mul]
  have hmem2 : ∀ (e : F) (h : W.toAffine.Nonsingular e 0),
      Point.some e 0 h ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := fun e h ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [two_nsmul]; exact Point.add_self_of_Y_eq (by rw [Affine.negY, ha₁, ha₃]; ring)
  let g₁ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    ⟨Point.some e₁ 0 (hns e₁ he₁), hmem2 _ _⟩
  let g₂ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    ⟨Point.some e₂ 0 (hns e₂ he₂), hmem2 _ _⟩
  let g₃ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    ⟨Point.some e₃ 0 (hns e₃ he₃), hmem2 _ _⟩
  have hmem_all : ∀ g : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ),
      g = 0 ∨ g = g₁ ∨ g = g₂ ∨ g = g₃ := by
    rintro ⟨P, hP⟩
    rcases P with _ | @⟨x, y, hxy⟩
    · exact Or.inl (Subtype.ext rfl)
    · have h2P := AddSubgroup.torsionBy.nsmul_iff.mp hP
      rw [two_nsmul] at h2P
      obtain ⟨rfl, hcub⟩ := y_eq_zero_of_add_self h2 ha₁ ha₃ h2P
      rw [hpoly x] at hcub
      rcases mul_eq_zero.mp hcub with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · obtain rfl := sub_eq_zero.mp h1'; exact Or.inr (Or.inl (Subtype.ext rfl))
        · obtain rfl := sub_eq_zero.mp h2'; exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
      · obtain rfl := sub_eq_zero.mp h3'; exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
  have hexp : ∀ g : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ), g + g = 0 := fun g ↦
    Subtype.ext (by simpa [two_nsmul] using AddSubgroup.torsionBy.nsmul_iff.mp g.2)
  have hg10 : g₁ ≠ 0 := fun h ↦ Point.some_ne_zero _ (congrArg Subtype.val h)
  have hg20 : g₂ ≠ 0 := fun h ↦ Point.some_ne_zero _ (congrArg Subtype.val h)
  have hg30 : g₃ ≠ 0 := fun h ↦ Point.some_ne_zero _ (congrArg Subtype.val h)
  have hg12 : g₁ ≠ g₂ := fun h ↦ h12 (Point.some.inj (congrArg Subtype.val h)).1
  have hg13 : g₁ ≠ g₃ := fun h ↦ h13 (Point.some.inj (congrArg Subtype.val h)).1
  have hg23 : g₂ ≠ g₃ := fun h ↦ h23 (Point.some.inj (congrArg Subtype.val h)).1
  have hsum12 : g₁ + g₂ = g₃ := by
    rcases hmem_all (g₁ + g₂) with h0 | h1 | h2' | h3
    · exfalso; apply hg12
      calc g₁ = g₁ + (g₁ + g₂) := by rw [h0, add_zero]
        _ = (g₁ + g₁) + g₂ := (add_assoc _ _ _).symm
        _ = g₂ := by rw [hexp, zero_add]
    · exfalso; exact hg20 (add_left_cancel (h1.trans (add_zero g₁).symm))
    · exfalso; exact hg10 (add_right_cancel (h2'.trans (zero_add g₂).symm))
    · exact h3
  let φ : ZMod 2 × ZMod 2 → AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    fun u ↦ (u.1.val) • g₁ + (u.2.val) • g₂
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hsmul (g : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) (a b : ZMod 2) :
      (a + b).val • g = a.val • g + b.val • g := by
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
      simp only [hv0, hv1, zero_add, add_zero, show (1 + 1 : ZMod 2) = 0 by decide,
        zero_nsmul, one_nsmul, hexp g]
  have hadd : ∀ u v, φ (u + v) = φ u + φ v := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    dsimp only [φ, Prod.fst_add, Prod.snd_add]
    rw [hsmul g₁ a₁ a₂, hsmul g₂ b₁ b₂]
    abel
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rcases hz2 a₁ with rfl | rfl <;> rcases hz2 b₁ with rfl | rfl <;>
        rcases hz2 a₂ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl <;>
        simp only [φ, hv0, hv1, zero_nsmul, one_nsmul, zero_add, add_zero, hsum12] at h
      all_goals first
        | rfl
        | exact absurd h hg10 | exact absurd h.symm hg10
        | exact absurd h hg20 | exact absurd h.symm hg20
        | exact absurd h hg30 | exact absurd h.symm hg30
        | exact absurd h hg12 | exact absurd h.symm hg12
        | exact absurd h hg13 | exact absurd h.symm hg13
        | exact absurd h hg23 | exact absurd h.symm hg23
    · intro g
      rcases hmem_all g with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), by simp [φ, hv0]⟩
      · exact ⟨(1, 0), by simp [φ, hv0, hv1]⟩
      · exact ⟨(0, 1), by simp [φ, hv0, hv1]⟩
      · exact ⟨(1, 1), by simp [φ, hv1, hsum12]⟩
  let φHom : (ZMod 2 × ZMod 2) →+ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    { toFun := φ, map_zero' := by simp [φ, hv0], map_add' := hadd }
  exact ⟨(AddEquiv.ofBijective φHom hbij).symm⟩

private lemma exists_three_roots_of_hasFullTwoTorsion {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {W : WeierstrassCurve F} [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (htors : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2))) :
    ∃ e₁ e₂ e₃ : F, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      Finset.univ.filter (fun x : F ↦ cubicEval W x = 0) = {e₁, e₂, e₃} ∧
      ∀ x : F, cubicEval W x = (x - e₁) * (x - e₂) * (x - e₃) := by
  obtain ⟨ev⟩ := htors
  have hns : ∀ e : F, cubicEval W e = 0 → W.toAffine.Nonsingular e 0 := fun e he ↦ by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero,
      equation_iff_sq_eq_cubicEval ha₁ ha₃, he, sq, zero_mul]
  let eqvR : {x : F // cubicEval W x = 0} ≃
      {g : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) // g ≠ 0} :=
    { toFun := fun x ↦ ⟨⟨Point.some x.1 0 (hns x.1 x.2),
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [two_nsmul]; exact Point.add_self_of_Y_eq (by simp [Affine.negY, ha₁, ha₃]))⟩,
        fun h ↦ Point.some_ne_zero _ (congrArg Subtype.val h)⟩
      invFun := fun g ↦ by
        rcases hP : g.1.1 with _ | @⟨x, y, hxy⟩
        · exact False.elim (g.2 (Subtype.ext hP))
        · have h2P := AddSubgroup.torsionBy.nsmul_iff.mp g.1.2
          rw [hP, two_nsmul] at h2P
          exact ⟨x, (y_eq_zero_of_add_self h2 ha₁ ha₃ h2P).2⟩
      left_inv := fun ⟨x, _⟩ ↦ rfl
      right_inv := fun ⟨⟨P, hP⟩, hne⟩ ↦ by
        rcases P with _ | @⟨x, y, hxy⟩
        · exact False.elim (hne (Subtype.ext rfl))
        · have h2P := AddSubgroup.torsionBy.nsmul_iff.mp hP
          rw [two_nsmul] at h2P
          obtain ⟨rfl, -⟩ := y_eq_zero_of_add_self h2 ha₁ ha₃ h2P
          rfl }
  have _ : Finite (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) :=
    Finite.of_equiv _ ev.symm.toEquiv
  let _ : Fintype (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) := Fintype.ofFinite _
  have hcard3 : (Finset.univ.filter (fun x : F ↦ cubicEval W x = 0)).card = 3 := by
    rw [← Fintype.card_coe]
    let e0 : ↥(Finset.univ.filter (fun x : F ↦ cubicEval W x = 0)) ≃
        {x : F // cubicEval W x = 0} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eZ : {g : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) // g ≠ 0} ≃
        {u : ZMod 2 × ZMod 2 // u ≠ 0} :=
      { toFun := fun g ↦ ⟨ev g.1, fun h0 ↦ g.2 (ev.injective (h0.trans (map_zero ev).symm))⟩
        invFun := fun u ↦
          ⟨ev.symm u.1, fun h0 ↦ u.2 (ev.symm.injective (h0.trans (map_zero ev.symm).symm))⟩
        left_inv := fun g ↦ Subtype.ext (ev.symm_apply_apply g.1)
        right_inv := fun u ↦ Subtype.ext (ev.apply_symm_apply u.1) }
    rw [Fintype.card_congr ((e0.trans eqvR).trans eZ)]
    decide
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard3
  have hm₁ : e₁ ∈ Finset.univ.filter (fun x : F ↦ cubicEval W x = 0) := by rw [hset]; simp
  have hm₂ : e₂ ∈ Finset.univ.filter (fun x : F ↦ cubicEval W x = 0) := by rw [hset]; simp
  have hm₃ : e₃ ∈ Finset.univ.filter (fun x : F ↦ cubicEval W x = 0) := by rw [hset]; simp
  exact ⟨e₁, e₂, e₃, h12, h13, h23, hset,
    cubic_factor_of_three_roots h12 h13 h23 (Finset.mem_filter.mp hm₁).2
      (Finset.mem_filter.mp hm₂).2 (Finset.mem_filter.mp hm₃).2⟩

/-- Quadratic twisting preserves full rational `2`-torsion. -/
theorem hasFullTwoTorsion_twistIso_iff {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) (c : IsoClass F) :
    hasFullNTorsion 2 (twistIso h2 hd c) ↔ hasFullNTorsion 2 c := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hf : ∀ c' : IsoClass F, hasFullNTorsion 2 c' → hasFullNTorsion 2 (twistIso h2 hd c') := by
    intro c' hc'
    obtain ⟨E, rfl, ha₁, ha₃⟩ := exists_normal_rep h2 c'
    let _ := E.2
    let _ : (twistCurve d E.1).IsElliptic := isElliptic_twistCurve h2 hd E.1
    rw [hasFullNTorsion_mk_iff] at hc'
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, -, hfac⟩ :=
      exists_three_roots_of_hasFullTwoTorsion h2 ha₁ ha₃ hc'
    have h4d : (4 * d : F) ≠ 0 :=
      mul_ne_zero (by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hd
    have ha₁' : (twistCurve d E.1).a₁ = 0 := by simp [twistCurve, ha₁]
    have ha₃' : (twistCurve d E.1).a₃ = 0 := by simp [twistCurve, ha₃]
    have hr (e : F) (he : cubicEval E.1 e = 0) :
        cubicEval (twistCurve d E.1) (4 * d * e) = 0 := by
      rw [cubicEval_twistCurve d ha₁ ha₃, he, mul_zero, mul_zero]
    rw [twistIso_mk, hasFullNTorsion_mk_iff]
    exact kleinFour_equiv_of_three_roots h2 ha₁' ha₃'
      (fun h ↦ h12 (mul_left_cancel₀ h4d h))
      (fun h ↦ h13 (mul_left_cancel₀ h4d h))
      (fun h ↦ h23 (mul_left_cancel₀ h4d h))
      (hr e₁ (by rw [hfac]; ring)) (hr e₂ (by rw [hfac]; ring)) (hr e₃ (by rw [hfac]; ring))
  refine ⟨fun h ↦ ?_, hf c⟩
  have h' := hf (twistIso h2 hd c) h
  rwa [twistIso_twistIso] at h'

/-- Two-descent halving criterion for a nonzero `2`-torsion point on a normal-form curve. -/
private lemma halvable_twoTorsion_iff {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {W : WeierstrassCurve F} [W.IsElliptic] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {e₁ e₂ e₃ : F} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (hfac : ∀ x : F, cubicEval W x = (x - e₁) * (x - e₂) * (x - e₃))
    (hns₁ : W.toAffine.Nonsingular e₁ 0) :
    (∃ Q : W.toAffine.Point, Q + Q = Point.some e₁ 0 hns₁) ↔
      IsSquare (e₁ - e₂) ∧ IsSquare (e₁ - e₃) := by
  have ha₂ : W.a₂ = -(e₁ + e₂ + e₃) := by
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
    dsimp [cubicEval] at h0 h1 hm1
    apply mul_left_cancel₀ h2
    linear_combination h1 + hm1 - 2 * h0
  have ha₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := by
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
    dsimp [cubicEval] at h0 h1 hm1
    apply mul_left_cancel₀ h2
    linear_combination h1 - hm1
  have hWX : W.toAffine.polynomialX.evalEval e₁ 0 = -((e₁ - e₂) * (e₁ - e₃)) := by
    rw [Affine.evalEval_polynomialX, ha₁, ha₂, ha₄]; ring
  have hψ₁ : W.toAffine.polynomialY.evalEval e₁ 0 = 0 := by
    rw [Affine.evalEval_polynomialY, ha₁, ha₃]; ring
  constructor
  · rintro ⟨Q, hQ⟩
    rcases Q with _ | @⟨x, y, hxy⟩
    · exact False.elim (Point.some_ne_zero _ hQ.symm)
    · have hψ : W.toAffine.polynomialY.evalEval x y ≠ 0 := fun h0 ↦ by
        rw [(Point.some_add_self_eq_zero_iff hxy).mpr h0] at hQ
        exact Point.some_ne_zero _ hQ.symm
      have hy0 : y ≠ 0 := fun hy0 ↦ hψ (by rw [Affine.evalEval_polynomialY, ha₁, ha₃, hy0]; ring)
      have hdbl := Point.xCoord_add_self_sub_mul_sq hns₁.1 hψ₁ hxy hψ
      rw [hQ, Point.xCoord_some, sub_self, zero_mul, hWX] at hdbl
      have hsq_z : (x - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) := by
        linear_combination sq_eq_zero_iff.mp hdbl.symm
      have heq_y : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
        rw [(equation_iff_sq_eq_cubicEval ha₁ ha₃ x y).mp hxy.1, hfac x]
      have hprod₂ : (e₁ - e₂) * y ^ 2 = ((x - e₁) * (x - e₂)) ^ 2 := by
        linear_combination (e₁ - e₂) * heq_y - (x - e₁) * (x - e₂) * hsq_z
      have hprod₃ : (e₁ - e₃) * y ^ 2 = ((x - e₁) * (x - e₃)) ^ 2 := by
        linear_combination (e₁ - e₃) * heq_y - (x - e₁) * (x - e₃) * hsq_z
      exact ⟨⟨(x - e₁) * (x - e₂) / y, by field_simp [hy0]; linear_combination hprod₂⟩,
             ⟨(x - e₁) * (x - e₃) / y, by field_simp [hy0]; linear_combination hprod₃⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have hr' : r ^ 2 = e₁ - e₂ := by rw [sq, ← hr]
    have hs' : s ^ 2 = e₁ - e₃ := by rw [sq, ← hs]
    have hrs_ne : r + s ≠ 0 ∨ r - s ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hr0' : r = 0 :=
        (mul_eq_zero.mp (by linear_combination hboth.1 + hboth.2 : (2 : F) * r = 0)).resolve_left h2
      exact h12 (sub_eq_zero.mp (by rw [← hr', hr0', zero_pow two_ne_zero]))
    obtain ⟨s₀, hs₀, hsum_ne⟩ : ∃ s₀ : F, s₀ ^ 2 = e₁ - e₃ ∧ r + s₀ ≠ 0 := by
      rcases hrs_ne with hpos | hneg
      · exact ⟨s, hs', hpos⟩
      · exact ⟨-s, by rw [neg_sq]; exact hs', by simpa [sub_eq_add_neg] using hneg⟩
    have hr0 : r ≠ 0 := fun h0 ↦ sub_ne_zero.mpr h12 (by rw [← hr', h0, zero_pow two_ne_zero])
    have hs₀0 : s₀ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr h13 (by rw [← hs₀, h0, zero_pow two_ne_zero])
    let x₀ : F := e₁ + r * s₀
    let y₀ : F := r * s₀ * (r + s₀)
    have hy₀0 : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hs₀0) hsum_ne
    have heq₀ : W.toAffine.Equation x₀ y₀ := by
      rw [equation_iff_sq_eq_cubicEval ha₁ ha₃, hfac x₀]
      dsimp [x₀, y₀]
      have h2_eq : e₁ + r * s₀ - e₂ = r * (s₀ + r) := by linear_combination -hr'
      have h3_eq : e₁ + r * s₀ - e₃ = s₀ * (r + s₀) := by linear_combination -hs₀
      rw [show e₁ + r * s₀ - e₁ = r * s₀ by ring, h2_eq, h3_eq]
      ring
    have hns₀ : W.toAffine.Nonsingular x₀ y₀ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp heq₀
    have hψ₀ : W.toAffine.polynomialY.evalEval x₀ y₀ ≠ 0 := by
      rw [Affine.evalEval_polynomialY, ha₁, ha₃]; simp [mul_ne_zero h2 hy₀0]
    have hneY : y₀ ≠ W.toAffine.negY x₀ y₀ :=
      mt Affine.evalEval_polynomialY_eq_zero_iff.2 hψ₀
    refine ⟨Point.some x₀ y₀ hns₀, ?_⟩
    have hdbl := Point.xCoord_add_self_sub_mul_sq hns₁.1 hψ₁ hns₀ hψ₀
    have hzx : (x₀ - e₁) ^ 2 + W.toAffine.polynomialX.evalEval e₁ 0 = 0 := by
      rw [hWX]; dsimp [x₀]; linear_combination s₀ ^ 2 * hr' + (e₁ - e₂) * hs₀
    rw [hzx, zero_pow two_ne_zero] at hdbl
    have hx_eq : (Point.some x₀ y₀ hns₀ + Point.some x₀ y₀ hns₀).xCoord = e₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdbl).resolve_right (pow_ne_zero 2 hψ₀))
    rw [Point.add_self_of_Y_ne hneY] at hx_eq ⊢
    rw [Point.xCoord_some] at hx_eq
    have hns₂ := Affine.nonsingular_add hns₀ hns₀ (fun hxy ↦ hneY hxy.2)
    have hy₂ : W.toAffine.addY x₀ x₀ y₀ (W.toAffine.slope x₀ x₀ y₀ y₀) = 0 := by
      have heq₂ := (equation_iff_sq_eq_cubicEval ha₁ ha₃ _ _).mp hns₂.1
      rw [hx_eq, hfac e₁, sub_self, zero_mul, zero_mul, sq_eq_zero_iff] at heq₂
      exact heq₂
    rw [Point.some.injEq]
    exact ⟨hx_eq, hy₂⟩

/-- Number of nonzero rational `2`-torsion points on `c : IsoClass F` lying in `2 E(F)`. -/
def halvableCount {F : Type*} [Field F] : IsoClass F → ℕ := by
  classical
  exact Quotient.lift (s := isoSetoid F)
    (fun E : EllipticCurveF F ↦
      let _ := E.2
      Nat.card {P : E.1.toAffine.Point //
        P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : E.1.toAffine.Point, Q + Q = P})
    fun E₁ E₂ ⟨C, hC⟩ ↦ by
      rcases E₁ with ⟨W₁, hW₁⟩; rcases E₂ with ⟨W₂, hW₂⟩
      dsimp only at hC ⊢; subst hC
      let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W₁ C
      refine (Nat.card_congr
        { toFun := fun P ↦
            ⟨e P.1, fun h0 ↦ P.2.1 (e.injective (h0.trans (map_zero e).symm)),
              by rw [← map_add, P.2.2.1, map_zero],
              let ⟨Q, hQ⟩ := P.2.2.2; ⟨e Q, by rw [← map_add, hQ]⟩⟩
          invFun := fun P ↦
            ⟨e.symm P.1, fun h0 ↦ P.2.1 (e.symm.injective (h0.trans (map_zero e.symm).symm)),
              by rw [← map_add, P.2.2.1, map_zero],
              let ⟨Q, hQ⟩ := P.2.2.2; ⟨e.symm Q, by rw [← map_add, hQ]⟩⟩
          left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.1)
          right_inv := fun P ↦ Subtype.ext (e.apply_symm_apply P.1) }).symm

@[simp]
theorem halvableCount_mk {F : Type*} [Field F] [DecidableEq F] (E : EllipticCurveF F) :
    let _ := E.2
    halvableCount (Quotient.mk (isoSetoid F) E) =
      Nat.card {P : E.1.toAffine.Point //
        P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : E.1.toAffine.Point, Q + Q = P} := by
  dsimp only [halvableCount]
  have hdec : Classical.decEq F = ‹DecidableEq F› := Subsingleton.elim _ _
  cases hdec; rfl

private lemma card_halvable_of_kleinFour {G : Type*} [AddCommGroup G] [Finite G]
    (ev : AddSubgroup.torsionBy G (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)) :
    (Nonempty (AddSubgroup.torsionBy G (4 : ℤ) ≃+ (ZMod 4 × ZMod 4)) →
      Nat.card {P : G // P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : G, Q + Q = P} =
        (if 8 ∣ Nat.card G then 1 else 0) + 2) ∧
    (¬ Nonempty (AddSubgroup.torsionBy G (4 : ℤ) ≃+ (ZMod 4 × ZMod 4)) →
      Nat.card {P : G // P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : G, Q + Q = P} =
        if 8 ∣ Nat.card G then 1 else 0) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K : AddSubgroup G := AddSubgroup.torsionBy G (2 : ℤ)
  let H : AddSubgroup G := AddSubgroup.torsionBy G (4 : ℤ)
  have hmemK (x : G) : x ∈ K ↔ x + x = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.trans (by rw [two_nsmul])
  have hmemH (x : G) : x ∈ H ↔ (x + x) + (x + x) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.trans
      (by change (2 + 2) • x = 0 ↔ _; rw [add_nsmul, two_nsmul])
  have hK4 : Nat.card K = 4 := by
    rw [Nat.card_congr ev.toEquiv, Nat.card_prod, Nat.card_zmod]
  let dbl : H →+ K :=
    { toFun := fun x ↦ ⟨x.1 + x.1, (hmemK _).mpr ((hmemH x.1).mp x.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun x y ↦ Subtype.ext (by dsimp; abel) }
  have hker4 : Nat.card dbl.ker = 4 := by
    rw [← hK4]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (hmemK x.1.1).mpr (congrArg Subtype.val x.2)⟩
        invFun := fun y ↦ ⟨⟨y.1, (hmemH y.1).mpr (by rw [(hmemK y.1).mp y.2, add_zero])⟩,
          Subtype.ext ((hmemK y.1).mp y.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hH_card : 4 * Nat.card dbl.range = Nat.card H := by
    have hk := AddSubgroup.card_mul_index dbl.ker
    have hquot : dbl.ker.index = Nat.card dbl.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange dbl).toEquiv
    rw [hker4, hquot] at hk
    exact hk
  let eqvHalv : {P : G // P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : G, Q + Q = P} ≃
      {z : dbl.range // z ≠ 0} :=
    { toFun := fun P ↦
        let Q := P.2.2.2.choose
        have hQ : Q + Q = P.1 := P.2.2.2.choose_spec
        have hQH : Q ∈ H := (hmemH Q).mpr (by rw [hQ]; exact P.2.2.1)
        ⟨⟨⟨P.1, (hmemK P.1).mpr P.2.2.1⟩, ⟨⟨Q, hQH⟩, Subtype.ext hQ⟩⟩,
          fun h0 ↦ P.2.1 (congrArg (fun u : dbl.range ↦ u.1.1) h0)⟩
      invFun := fun z ↦
        ⟨z.1.1.1, fun h0 ↦ z.2 (Subtype.ext (Subtype.ext h0)),
          (hmemK z.1.1.1).mp z.1.1.2,
          z.1.2.choose.1, congrArg Subtype.val z.1.2.choose_spec⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hhalv_eq :
      Nat.card {P : G // P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : G, Q + Q = P} = Nat.card dbl.range - 1 := by
    rw [Nat.card_congr eqvHalv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have herase : Finset.univ.filter (fun z : dbl.range ↦ z ≠ 0) = Finset.univ.erase 0 := by
      ext z; simp [Finset.mem_erase, and_comm]
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hr_mul := AddSubgroup.card_mul_index dbl.range
  rw [hK4] at hr_mul
  have hr_pos : 0 < Nat.card dbl.range := Nat.card_pos
  have hr_le : Nat.card dbl.range ≤ 4 := Nat.le_of_dvd (by decide) ⟨dbl.range.index, hr_mul.symm⟩
  have hr_cases : Nat.card dbl.range = 1 ∨ Nat.card dbl.range = 2 ∨ Nat.card dbl.range = 4 := by
    interval_cases hr : Nat.card dbl.range <;> omega
  have h8_iff : 2 ≤ Nat.card dbl.range ↔ 8 ∣ Nat.card G := by
    constructor
    · intro hge2
      have h2r : 2 ∣ Nat.card dbl.range := by
        rcases hr_cases with hr | hr | hr <;> omega
      have h8H : 8 ∣ Nat.card H := by
        obtain ⟨m, hm⟩ := h2r
        exact ⟨m, by linarith⟩
      exact h8H.trans ⟨H.index, (AddSubgroup.card_mul_index H).symm⟩
    · intro h8G
      have hKG := AddSubgroup.index_mul_card K
      rw [hK4] at hKG
      have h2quot : 2 ∣ Fintype.card (G ⧸ K) := by
        rw [← Nat.card_eq_fintype_card]
        change 2 ∣ K.index
        omega
      obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 h2quot
      obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hq_ne : (QuotientAddGroup.mk Q : G ⧸ K) ≠ 0 := fun h0 ↦ by
        rw [h0, addOrderOf_zero] at hq; omega
      have hq_2 : 2 • (QuotientAddGroup.mk Q : G ⧸ K) = 0 := by
        rw [← hq]; exact addOrderOf_nsmul_eq_zero _
      have hQ_notK : Q ∉ K := mt (QuotientAddGroup.eq_zero_iff Q).mpr hq_ne
      have hQQ_ne : Q + Q ≠ 0 := mt (hmemK Q).mpr hQ_notK
      have hQQ_K : Q + Q ∈ K :=
        (QuotientAddGroup.eq_zero_iff (Q + Q)).mp (by simpa [two_nsmul] using hq_2)
      have hQ_H : Q ∈ H := (hmemH Q).mpr ((hmemK (Q + Q)).mp hQQ_K)
      let z₁ : dbl.range := ⟨dbl ⟨Q, hQ_H⟩, ⟨⟨Q, hQ_H⟩, rfl⟩⟩
      have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hQQ_ne (congrArg (fun u : dbl.range ↦ u.1.1) h0)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨0, z₁, hz₁_ne.symm⟩
  have h4_iff : Nat.card dbl.range = 4 ↔ Nonempty (H ≃+ (ZMod 4 × ZMod 4)) := by
    constructor
    · intro hr4
      have hbij_inc : Function.Bijective dbl.range.subtype :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hr4, hK4]⟩
      obtain ⟨z₁, hz₁⟩ := hbij_inc.2 (ev.symm (1, 0))
      obtain ⟨h₁, hh₁⟩ := z₁.2
      have hdbl₁ : dbl h₁ = ev.symm (1, 0) := hh₁.trans hz₁
      obtain ⟨z₂, hz₂⟩ := hbij_inc.2 (ev.symm (0, 1))
      obtain ⟨h₂, hh₂⟩ := z₂.2
      have hdbl₂ : dbl h₂ = ev.symm (0, 1) := hh₂.trans hz₂
      have h4_smul (h : H) : 4 • h = 0 :=
        Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp h.2)
      have hval_nsmul (h : H) (a b : ZMod 4) :
          (a + b).val • h = a.val • h + b.val • h := by
        rw [← add_nsmul, ZMod.val_add]
        conv_rhs =>
          rw [← Nat.div_add_mod (a.val + b.val) 4, add_nsmul, mul_comm 4 _, mul_nsmul',
            h4_smul h, nsmul_zero, zero_add]
      let ψ : (ZMod 4 × ZMod 4) →+ H :=
        { toFun := fun p ↦ p.1.val • h₁ + p.2.val • h₂
          map_zero' := by simp
          map_add' := fun p q ↦ by
            dsimp
            rw [hval_nsmul h₁ p.1 q.1, hval_nsmul h₂ p.2 q.2]
            abel }
      have h2dbl (h : H) : 2 • h = 0 → dbl h = 0 := fun h0 ↦
        Subtype.ext (by dsimp [dbl]; rw [← two_nsmul]; exact congrArg Subtype.val h0)
      have hinj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, b⟩ hψ
        have hev0 : a.val • ((1, 0) : ZMod 2 × ZMod 2) + b.val • (0, 1) = 0 := by
          have h := congrArg (ev.toAddMonoidHom.comp dbl) hψ
          simpa [ψ, hdbl₁, hdbl₂] using h
        fin_cases a <;> fin_cases b <;> try (exfalso; revert hev0; decide)
        · rfl
        · exfalso
          change (0 : ℕ) • h₁ + (2 : ℕ) • h₂ = 0 at hψ
          rw [zero_nsmul, zero_add] at hψ
          have h0 : dbl h₂ = 0 := h2dbl h₂ hψ
          have : ((0, 1) : ZMod 2 × ZMod 2) = 0 := by simpa [hdbl₂] using congrArg ev h0
          revert this; decide
        · exfalso
          change (2 : ℕ) • h₁ + (0 : ℕ) • h₂ = 0 at hψ
          rw [zero_nsmul, add_zero] at hψ
          have h0 : dbl h₁ = 0 := h2dbl h₁ hψ
          have : ((1, 0) : ZMod 2 × ZMod 2) = 0 := by simpa [hdbl₁] using congrArg ev h0
          revert this; decide
        · exfalso
          change (2 : ℕ) • h₁ + (2 : ℕ) • h₂ = 0 at hψ
          rw [← nsmul_add] at hψ
          have h0 : dbl (h₁ + h₂) = 0 := h2dbl (h₁ + h₂) hψ
          have : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = 0 := by
            simpa [map_add, hdbl₁, hdbl₂] using congrArg ev h0
          revert this; decide
      have hcardH16 : Fintype.card H = 16 := by
        rw [← Nat.card_eq_fintype_card, ← hH_card, hr4]
      have hbij : Function.Bijective ψ :=
        (Fintype.bijective_iff_injective_and_card ψ).mpr
          ⟨hinj, by rw [Fintype.card_prod, ZMod.card, hcardH16]⟩
      exact ⟨(AddEquiv.ofBijective ψ hbij).symm⟩
    · rintro ⟨eH⟩
      have h16 : Nat.card H = 16 := by
        rw [Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_zmod]
      omega
  rw [hhalv_eq]
  refine ⟨fun h4 ↦ ?_, fun hn4 ↦ ?_⟩
  · have hr4 : Nat.card dbl.range = 4 := h4_iff.mpr h4
    have h8 : 8 ∣ Nat.card G := h8_iff.mp (by omega)
    rw [hr4, ite_eq_left h8]
  · rcases hr_cases with hr | hr | hr
    · have hn8 : ¬ 8 ∣ Nat.card G := mt h8_iff.mpr (by omega)
      rw [hr, ite_eq_right hn8]
    · have h8 : 8 ∣ Nat.card G := h8_iff.mp (by omega)
      rw [hr, ite_eq_left h8]
    · exact (hn4 (h4_iff.mp hr)).elim

/-- Explicit formula for `halvableCount c` whenever `c` has full rational `2`-torsion. -/
theorem halvableCount_eq_of_hasFullTwoTorsion {F : Type*} [Field F] [Fintype F]
    {c : IsoClass F} (htors : hasFullNTorsion 2 c) :
    (hasFullNTorsion 4 c →
      halvableCount c =
        (if (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - c.frobeniusTrace then 1 else 0) + 2) ∧
    (¬ hasFullNTorsion 4 c →
      halvableCount c =
        if (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - c.frobeniusTrace then 1 else 0) := by
  classical
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  rw [hasFullNTorsion_mk_iff] at htors
  obtain ⟨ev⟩ := htors
  have _ : Finite E.1.toAffine.Point :=
    Nat.finite_of_card_ne_zero (by rw [← E.1.pointCount_eq_card_point, pointCount_def]; omega)
  have hc := card_halvable_of_kleinFour ev
  rw [halvableCount_mk, hasFullNTorsion_mk_iff, IsoClass.frobeniusTrace_mk]
  have hcard :
      (Fintype.card F : ℤ) + 1 - E.1.frobeniusTrace = (Nat.card E.1.toAffine.Point : ℤ) := by
    rw [E.1.frobeniusTrace_eq_card_point, Nat.card_eq_fintype_card]; ring
  have hdvd : ((8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - E.1.frobeniusTrace) ↔
      8 ∣ Nat.card E.1.toAffine.Point := by
    rw [hcard]; exact Int.natCast_dvd_natCast
  simp only [hdvd]
  exact hc

end HalvableTwoTorsion

/-! ### Section 3: Tournament Sign Identity and Legendre Fiber Counts -/

section LegendreFibers

private lemma card_outHalvable_eq_inHalvable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : Fin 3 → F} (he : Function.Injective e) :
    (Finset.univ.filter (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e j - e i))).card =
      (Finset.univ.filter (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e i - e j))).card := by
  have hne (i j : Fin 3) (hij : i ≠ j) : e i - e j ≠ 0 := sub_ne_zero.mpr (he.ne hij)
  let q := quadraticChar F
  set ε : ℤ := q (-1)
  set u : ℤ := q (e 0 - e 1)
  set v : ℤ := q (e 1 - e 2)
  set w : ℤ := q (e 2 - e 0)
  have hε : ε = 1 ∨ ε = -1 := quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  have hu : u = 1 ∨ u = -1 := quadraticChar_dichotomy (hne 0 1 (by decide))
  have hv : v = 1 ∨ v = -1 := quadraticChar_dichotomy (hne 1 2 (by decide))
  have hw : w = 1 ∨ w = -1 := quadraticChar_dichotomy (hne 2 0 (by decide))
  have hflip (x y : F) : q (y - x) = ε * q (x - y) := by
    rw [show y - x = (-1) * (x - y) by ring, map_mul]
  have hprod_ind {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      4 * (if a = 1 ∧ b = 1 then (1 : ℤ) else 0) = (1 + a) * (1 + b) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hmul_pm {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      a * b = 1 ∨ a * b = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hsq_iff (i j : Fin 3) (hij : i ≠ j) : IsSquare (e i - e j) ↔ q (e i - e j) = 1 :=
    (quadraticChar_one_iff_isSquare (hne i j hij)).symm
  have hfin3 (P : Fin 3 → Prop) [DecidablePred P] :
      (4 : ℤ) * ((Finset.univ.filter P).card : ℤ) =
        4 * (if P 0 then 1 else 0) + 4 * (if P 1 then 1 else 0) +
          4 * (if P 2 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]; push_cast; ring
  have hforall0 (f : Fin 3 → Prop) : (∀ j : Fin 3, j ≠ 0 → f j) ↔ f 1 ∧ f 2 :=
    ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩, fun h j hj ↦ by
      fin_cases j
      · exact (hj rfl).elim
      · exact h.1
      · exact h.2⟩
  have hforall1 (f : Fin 3 → Prop) : (∀ j : Fin 3, j ≠ 1 → f j) ↔ f 0 ∧ f 2 :=
    ⟨fun h ↦ ⟨h 0 (by decide), h 2 (by decide)⟩, fun h j hj ↦ by
      fin_cases j
      · exact h.1
      · exact (hj rfl).elim
      · exact h.2⟩
  have hforall2 (f : Fin 3 → Prop) : (∀ j : Fin 3, j ≠ 2 → f j) ↔ f 0 ∧ f 1 :=
    ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun h j hj ↦ by
      fin_cases j
      · exact h.1
      · exact h.2
      · exact (hj rfl).elim⟩
  have hout :
      (4 : ℤ) * ((Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e j - e i))).card : ℤ) =
        (1 + ε * u) * (1 + w) + (1 + u) * (1 + ε * v) + (1 + ε * w) * (1 + v) := by
    rw [hfin3]
    simp only [hforall0, hforall1, hforall2,
      hsq_iff 1 0 (by decide), hsq_iff 2 0 (by decide),
      hsq_iff 0 1 (by decide), hsq_iff 2 1 (by decide),
      hsq_iff 0 2 (by decide), hsq_iff 1 2 (by decide)]
    rw [show q (e 1 - e 0) = ε * u from hflip (e 0) (e 1),
      show q (e 2 - e 1) = ε * v from hflip (e 1) (e 2),
      show q (e 0 - e 2) = ε * w from hflip (e 2) (e 0),
      hprod_ind (hmul_pm hε hu) hw, hprod_ind hu (hmul_pm hε hv),
      hprod_ind (hmul_pm hε hw) hv]
  have hin :
      (4 : ℤ) * ((Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e i - e j))).card : ℤ) =
        (1 + u) * (1 + ε * w) + (1 + ε * u) * (1 + v) + (1 + w) * (1 + ε * v) := by
    rw [hfin3]
    simp only [hforall0, hforall1, hforall2,
      hsq_iff 0 1 (by decide), hsq_iff 0 2 (by decide),
      hsq_iff 1 0 (by decide), hsq_iff 1 2 (by decide),
      hsq_iff 2 0 (by decide), hsq_iff 2 1 (by decide)]
    rw [show q (e 1 - e 0) = ε * u from hflip (e 0) (e 1),
      show q (e 2 - e 1) = ε * v from hflip (e 1) (e 2),
      show q (e 0 - e 2) = ε * w from hflip (e 2) (e 0),
      hprod_ind hu (hmul_pm hε hw), hprod_ind (hmul_pm hε hu) hv,
      hprod_ind hw (hmul_pm hε hv)]
  have heqZ :
      (4 : ℤ) * ((Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e j - e i))).card : ℤ) =
        (4 : ℤ) * ((Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e i - e j))).card : ℤ) := by
    rw [hout, hin]; ring
  omega

/-- Nonsingular Legendre parameters `l ∈ F \ {0, 1}`. -/
@[expose]
def legSet4 (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter fun l : F ↦ l ≠ 0 ∧ l ≠ 1

/-- Nonsingular square Legendre parameters `l ∈ (Fˣ)² \ {1}`. -/
@[expose]
def legSet8 (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.filter fun l : F ↦ l ≠ 0 ∧ l ≠ 1 ∧ IsSquare l

/-- Ellipticity of `freyCurve 1 (-l)` for `l ≠ 0, 1` away from characteristic `2`. -/
lemma isElliptic_legCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {l : F}
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) : (freyCurve 1 (-l)).IsElliptic :=
  isElliptic_freyCurve_one_neg_iff.mpr
    (mul_ne_zero (mul_ne_zero h2 hl0) (sub_ne_zero.mpr hl1)).isUnit

/-- Isomorphism class of the Legendre curve `freyCurve 1 (-l)` (`l ≠ 0, 1`). -/
@[expose]
def legClass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (l : F) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    IsoClass F :=
  Quotient.mk (isoSetoid F) ⟨freyCurve 1 (-l), isElliptic_legCurve h2 hl0 hl1⟩

@[simp]
theorem legClass_frobeniusTrace {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (l : F) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    (legClass h2 l hl0 hl1).frobeniusTrace = (freyCurve 1 (-l)).frobeniusTrace :=
  IsoClass.frobeniusTrace_mk _

/-- Number of parameters `l ∈ legSet4 F` whose Legendre curve lies in `c`. -/
@[expose]
def legendreFiber4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (c : IsoClass F) : ℕ :=
  Nat.card {l : ↥(legSet4 F) //
    legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2 = c}

/-- Number of square parameters `l ∈ legSet8 F` whose Legendre curve lies in `c`. -/
@[expose]
def legendreFiber8 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (c : IsoClass F) : ℕ :=
  Nat.card {l : ↥(legSet8 F) //
    legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2.1 = c}

private def thirdIdx : Fin 3 → Fin 3 → Fin 3
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 0
  | i, _ => i

private lemma thirdIdx_ne {i j : Fin 3} (hij : i ≠ j) :
    thirdIdx i j ≠ i ∧ thirdIdx i j ≠ j := by
  revert hij; decide +revert

private lemma sum_three_eq_thirdIdx {R : Type*} [AddCommMonoid R] (e : Fin 3 → R)
    {i j : Fin 3} (hij : i ≠ j) :
    e 0 + e 1 + e 2 = e i + e j + e (thirdIdx i j) := by
  fin_cases i <;> fin_cases j <;> simp [thirdIdx] at hij ⊢ <;> abel

private lemma freyCurve_one_neg_inj {F : Type*} [CommRing F] {l₁ l₂ : F}
    (h : freyCurve (1 : F) (-l₁) = freyCurve (1 : F) (-l₂)) : l₁ = l₂ := by
  have ha₂ := congrArg WeierstrassCurve.a₂ h
  simp only [freyCurve_a₂] at ha₂
  linear_combination -ha₂

private lemma card_subset_fiber_mul_autCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {S : Finset F} (hS : S ⊆ legSet4 F) (E : EllipticCurveF F) :
    Nat.card {l : ↥S //
        legClass h2 l.1 (Finset.mem_filter.mp (hS l.2)).2.1
          (Finset.mem_filter.mp (hS l.2)).2.2 =
          Quotient.mk (isoSetoid F) E} *
      IsoClass.autCard (Quotient.mk (isoSetoid F) E) =
    Nat.card {C : VariableChange F // ∃ l ∈ S, C • E.1 = freyCurve 1 (-l)} := by
  let _ := E.2
  let FS := {l : ↥S //
    legClass h2 l.1 (Finset.mem_filter.mp (hS l.2)).2.1
      (Finset.mem_filter.mp (hS l.2)).2.2 = Quotient.mk (isoSetoid F) E}
  have hexC (x : FS) : ∃ C : VariableChange F, C • E.1 = freyCurve 1 (-x.1.1) := by
    obtain ⟨C₀, hC₀⟩ := Quotient.exact x.2.symm
    exact ⟨C₀, hC₀⟩
  let ch (x : FS) : VariableChange F := (hexC x).choose
  have hch (x : FS) : ch x • E.1 = freyCurve 1 (-x.1.1) := (hexC x).choose_spec
  let IsoS := {C : VariableChange F // ∃ l ∈ S, C • E.1 = freyCurve 1 (-l)}
  let Ψ : (FS × E.1.autGroup) → IsoS := fun p ↦
    ⟨ch p.1 * p.2.1, ⟨p.1.1.1, p.1.1.2, by
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp p.2.2, hch p.1]⟩⟩
  have hbij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, A₁⟩ ⟨x₂, A₂⟩ h
      have hmul : ch x₁ * A₁.1 = ch x₂ * A₂.1 := congrArg Subtype.val h
      have hact : freyCurve 1 (-x₁.1.1) = freyCurve 1 (-x₂.1.1) := by
        calc freyCurve 1 (-x₁.1.1) = (ch x₁ * A₁.1) • E.1 := by
              rw [mul_smul, MulAction.mem_stabilizer_iff.mp A₁.2, hch x₁]
          _ = (ch x₂ * A₂.1) • E.1 := by rw [hmul]
          _ = freyCurve 1 (-x₂.1.1) := by
              rw [mul_smul, MulAction.mem_stabilizer_iff.mp A₂.2, hch x₂]
      have hx : x₁ = x₂ := Subtype.ext (Subtype.ext (freyCurve_one_neg_inj hact))
      subst hx
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
    · rintro ⟨C, l, hlS, hCE⟩
      let x₀ : FS := ⟨⟨l, hlS⟩, Quotient.sound ⟨C⁻¹, by dsimp; rw [← hCE, inv_smul_smul]⟩⟩
      let A₀ : E.1.autGroup := ⟨(ch x₀)⁻¹ * C, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hCE, ← hch x₀, inv_smul_smul]⟩
      exact ⟨(x₀, A₀), Subtype.ext (mul_inv_cancel_left (ch x₀) C)⟩
  rw [IsoClass.autCard_mk, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective Ψ hbij)

/-- If `¬ hasFullNTorsion 2 c`, then `legendreFiber4 h2 c = 0`. -/
theorem legendreFiber4_eq_zero_of_not_twoTorsion {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {c : IsoClass F} (hnt : ¬ hasFullNTorsion 2 c) :
    legendreFiber4 h2 c = 0 := by
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  have hmul := card_subset_fiber_mul_autCard h2 (Finset.Subset.refl (legSet4 F)) E
  have hempty : IsEmpty {C : VariableChange F // ∃ l ∈ legSet4 F, C • E.1 = freyCurve 1 (-l)} := by
    refine ⟨fun ⟨C, l, hl, hCE⟩ ↦ hnt ?_⟩
    obtain ⟨hl0, hl1⟩ := (Finset.mem_filter.mp hl).2
    let _ : (freyCurve 1 (-l)).IsElliptic := isElliptic_legCurve h2 hl0 hl1
    have hEq : Quotient.mk (isoSetoid F) E = legClass h2 l hl0 hl1 :=
      Quotient.sound ⟨C, hCE⟩
    rw [hEq, legClass, hasFullNTorsion_mk_iff]
    exact kleinFour_equiv_of_three_roots h2 (freyCurve_a₁ 1 (-l)) (freyCurve_a₃ 1 (-l))
      zero_ne_one hl0.symm (Ne.symm hl1)
      (by simp [cubicEval, freyCurve_a₆])
      (by simp [cubicEval, freyCurve_a₂, freyCurve_a₄, freyCurve_a₆])
      (by simp [cubicEval, freyCurve_a₂, freyCurve_a₄, freyCurve_a₆]; ring)
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (IsoClass.autCard_pos _).ne'

/-- If `¬ hasFullNTorsion 2 c`, then `legendreFiber8 h2 c = 0`. -/
theorem legendreFiber8_eq_zero_of_not_twoTorsion {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {c : IsoClass F} (hnt : ¬ hasFullNTorsion 2 c) :
    legendreFiber8 h2 c = 0 := by
  have hsub : legSet8 F ⊆ legSet4 F := fun l hl ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.1,
      (Finset.mem_filter.mp hl).2.2.1⟩
  have _ : Finite {l : ↥(legSet4 F) //
      legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2 = c} :=
    inferInstance
  let inj : {l : ↥(legSet8 F) //
      legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2.1 = c} →
    {l : ↥(legSet4 F) //
      legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2 = c} :=
    fun l ↦ ⟨⟨l.1.1, hsub l.1.2⟩, l.2⟩
  have hle : legendreFiber8 h2 c ≤ legendreFiber4 h2 c :=
    Nat.card_le_card_of_injective inj
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
  have h0 := legendreFiber4_eq_zero_of_not_twoTorsion h2 hnt
  omega

private lemma iso_legSet_equiv_rootPairs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {W : WeierstrassCurve F} [W.IsElliptic] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {e : Fin 3 → F} (he : Function.Injective e)
    (hfac : ∀ x : F, cubicEval W x = (x - e 0) * (x - e 1) * (x - e 2)) :
    Nonempty ({C : VariableChange F // ∃ l ∈ legSet4 F, C • W = freyCurve 1 (-l)} ≃
      Σ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1}) ∧
    Nonempty ({C : VariableChange F // ∃ l ∈ legSet8 F, C • W = freyCurve 1 (-l)} ≃
      Σ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2 ∧ IsSquare (e (thirdIdx p.1 p.2) - e p.1)},
        {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1}) := by
  have ha₂ : W.a₂ = -(e 0 + e 1 + e 2) := by
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
    dsimp [cubicEval] at h0 h1 hm1
    apply mul_left_cancel₀ h2
    linear_combination h1 + hm1 - 2 * h0
  have heq_root (i : Fin 3) : W.toAffine.Equation (e i) 0 := by
    rw [equation_iff_sq_eq_cubicEval ha₁ ha₃, hfac (e i)]
    fin_cases i <;> simp
  have hψ_root (x : F) : W.ψ₂.evalEval x 0 = 0 := by
    rw [ψ₂, Affine.evalEval_polynomialY, ha₁, ha₃]; ring
  have hroot_mem {x : F} (hx : W.toAffine.Equation x 0) : ∃ i : Fin 3, e i = x := by
    have hc : (x - e 0) * (x - e 1) * (x - e 2) = 0 := by
      rw [← hfac x]; exact ((equation_iff_sq_eq_cubicEval ha₁ ha₃ x 0).mp hx).symm.trans (by ring)
    rcases mul_eq_zero.mp hc with h01 | h2'
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · exact ⟨0, (sub_eq_zero.mp h0').symm⟩
      · exact ⟨1, (sub_eq_zero.mp h1').symm⟩
    · exact ⟨2, (sub_eq_zero.mp h2').symm⟩
  have hparam {i j : Fin 3} (hij : i ≠ j) (u : Fˣ) (hu : (u : F) ^ 2 = e j - e i) :
      W.toLegendre h2.isUnit u (e i) 0 • W =
        freyCurve 1 (-((e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2)) ∧
      (e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2 ∈ legSet4 F := by
    have hsmul := W.toLegendre_smul h2.isUnit u (heq_root i) (heq_root j)
      (hψ_root (e i)) (hψ_root (e j)) hu.symm
    have hi2 : 2 * (↑(h2.isUnit).unit⁻¹ : F) = 1 := h2.isUnit.mul_val_inv
    have hb₂ : W.b₂ = -4 * (e i + e j + e (thirdIdx i j)) := by
      rw [b₂, ha₁, ha₂, sum_three_eq_thirdIdx e hij]; ring
    have hB : (W.b₂ * ↑(h2.isUnit).unit⁻¹ ^ 2 + 2 * e i + e j) * (↑u⁻¹ : F) ^ 2 =
        -((e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2) := by
      rw [hb₂]
      linear_combination -(e i + e j + e (thirdIdx i j)) * (↑u⁻¹ : F) ^ 2 *
        (2 * ↑(h2.isUnit).unit⁻¹ + 1) * hi2
    rw [hB] at hsmul
    obtain ⟨hti, htj⟩ := thirdIdx_ne hij
    have hl0 : (e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2 ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (he.ne hti)) (pow_ne_zero 2 u⁻¹.ne_zero)
    have hl1 : (e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2 ≠ 1 := fun h1 ↦ by
      have hmul : (e (thirdIdx i j) - e i) * ((↑u⁻¹ : F) * (u : F)) ^ 2 = (u : F) ^ 2 := by
        linear_combination (u : F) ^ 2 * h1
      rw [Units.inv_mul, one_pow, mul_one, hu] at hmul
      exact htj (he (by linear_combination hmul))
    exact ⟨hsmul, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0, hl1⟩⟩
  have hsq_param {i j : Fin 3} (u : Fˣ) :
      IsSquare ((e (thirdIdx i j) - e i) * (↑u⁻¹ : F) ^ 2) ↔
        IsSquare (e (thirdIdx i j) - e i) := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s * (u : F), ?_⟩
      have h1 : (s * (u : F)) * (s * (u : F)) = (s * s) * (u : F) ^ 2 := by ring
      rw [h1, ← hs, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    · rintro ⟨r, hr⟩
      exact ⟨r * ↑u⁻¹, by rw [hr]; ring⟩
  have hdecomp {C : VariableChange F} {l : F} (hCW : C • W = freyCurve 1 (-l)) :
      ∃ (i j : Fin 3) (hij : i ≠ j),
        e i = C.r ∧ e j = (C.u : F) ^ 2 + C.r ∧ (C.u : F) ^ 2 = e j - e i ∧
        C = W.toLegendre h2.isUnit C.u (e i) 0 ∧
        l = (e (thirdIdx i j) - e i) * (↑C.u⁻¹ : F) ^ 2 := by
    obtain ⟨hs, ht⟩ := aut_s_t_eq_zero_of_normal h2 ha₁ ha₃
      (freyCurve_a₁ 1 (-l)) (freyCurve_a₃ 1 (-l)) hCW
    have hex : ∃ D : VariableChange F,
        D.u = C.u ∧ D.r = C.r ∧ D.t = 0 ∧ (D.u : F) ^ 2 + D.r = (C.u : F) ^ 2 + C.r ∧
          (D.u : F) ^ 2 * D.s + D.t = 0 ∧ ∃ B : F, D • W = freyCurve 1 B :=
      ⟨C, rfl, rfl, ht, rfl, by rw [hs, ht, mul_zero, add_zero], -l, hCW⟩
    obtain ⟨h1, h2', -, -, hu_eq⟩ := (W.exists_variableChange_legendre_iff C.u).mp hex
    obtain ⟨i, hi⟩ := hroot_mem h1
    obtain ⟨j, hj⟩ := hroot_mem h2'
    have hu' : (C.u : F) ^ 2 = e j - e i := by rw [hi, hj]; exact hu_eq.symm
    have hij : i ≠ j := fun h ↦ pow_ne_zero 2 C.u.ne_zero (by rw [hu', h, sub_self])
    have hC_eq : C = W.toLegendre h2.isUnit C.u (e i) 0 :=
      W.eq_toLegendre h2.isUnit C.u rfl hi.symm ht hCW
    have hl_eq : l = (e (thirdIdx i j) - e i) * (↑C.u⁻¹ : F) ^ 2 := by
      have hsm := (hparam hij C.u hu').1
      rw [← hC_eq, hCW] at hsm
      exact freyCurve_one_neg_inj hsm
    exact ⟨i, j, hij, hi, hj, hu', hC_eq, hl_eq⟩
  have hinj_core {i₁ j₁ i₂ j₂ : Fin 3} {u₁ u₂ : Fˣ}
      (hu₁ : (u₁ : F) ^ 2 = e j₁ - e i₁) (hu₂ : (u₂ : F) ^ 2 = e j₂ - e i₂)
      (hC : W.toLegendre h2.isUnit u₁ (e i₁) 0 = W.toLegendre h2.isUnit u₂ (e i₂) 0) :
      i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ := by
    have hu_eq : u₁ = u₂ := by
      have := congrArg VariableChange.u hC
      rwa [toLegendre_u, toLegendre_u] at this
    have hi_eq : i₁ = i₂ := he <| by
      have := congrArg VariableChange.r hC
      rwa [toLegendre_r, toLegendre_r] at this
    have hj_eq : j₁ = j₂ := he <| by
      have hsq : (u₁ : F) ^ 2 = (u₂ : F) ^ 2 := by rw [hu_eq]
      rw [hu₁, hu₂, hi_eq] at hsq
      linear_combination hsq
    exact ⟨hi_eq, hj_eq, hu_eq⟩
  let Φ₄ : (Σ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
      {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1}) →
      {C : VariableChange F // ∃ l ∈ legSet4 F, C • W = freyCurve 1 (-l)} :=
    fun ⟨⟨⟨i, j⟩, hij⟩, ⟨u, hu⟩⟩ ↦
      ⟨W.toLegendre h2.isUnit u (e i) 0, _, (hparam hij u hu).2, (hparam hij u hu).1⟩
  have hbij₄ : Function.Bijective Φ₄ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨i₁, j₁⟩, _⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨⟨i₂, j₂⟩, _⟩, ⟨u₂, hu₂⟩⟩ h
      obtain ⟨hi, hj, hu⟩ := hinj_core hu₁ hu₂ (congrArg Subtype.val h)
      exact sigma_subtype_ext (Subtype.ext (Prod.ext hi hj)) hu
    · rintro ⟨C, l, _, hCW⟩
      obtain ⟨i, j, hij, -, -, hu', hC_eq, -⟩ := hdecomp hCW
      exact ⟨⟨⟨(i, j), hij⟩, ⟨C.u, hu'⟩⟩, Subtype.ext hC_eq.symm⟩
  let Φ₈ : (Σ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2 ∧ IsSquare (e (thirdIdx p.1 p.2) - e p.1)},
      {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1}) →
      {C : VariableChange F // ∃ l ∈ legSet8 F, C • W = freyCurve 1 (-l)} :=
    fun ⟨⟨⟨i, j⟩, hij, hsq⟩, ⟨u, hu⟩⟩ ↦
      have hp := hparam hij u hu
      have hl4 := (Finset.mem_filter.mp hp.2).2
      ⟨W.toLegendre h2.isUnit u (e i) 0, _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl4.1, hl4.2, (hsq_param u).mpr hsq⟩, hp.1⟩
  have hbij₈ : Function.Bijective Φ₈ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨i₁, j₁⟩, _, _⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨⟨i₂, j₂⟩, _, _⟩, ⟨u₂, hu₂⟩⟩ h
      obtain ⟨hi, hj, hu⟩ := hinj_core hu₁ hu₂ (congrArg Subtype.val h)
      exact sigma_subtype_ext (Subtype.ext (Prod.ext hi hj)) hu
    · rintro ⟨C, l, hl8, hCW⟩
      obtain ⟨i, j, hij, -, -, hu', hC_eq, hl_eq⟩ := hdecomp hCW
      have hlsq := (Finset.mem_filter.mp hl8).2.2.2
      rw [hl_eq] at hlsq
      exact ⟨⟨⟨(i, j), hij, (hsq_param C.u).mp hlsq⟩, ⟨C.u, hu'⟩⟩, Subtype.ext hC_eq.symm⟩
  exact ⟨⟨(Equiv.ofBijective Φ₄ hbij₄).symm⟩, ⟨(Equiv.ofBijective Φ₈ hbij₈).symm⟩⟩

private lemma card_units_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    Fintype.card {u : Fˣ // (u : F) ^ 2 = a} = if IsSquare a then 2 else 0 := by
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := fun h0 ↦ ha (by simp [hr, h0])
    let u₀ : Fˣ := Units.mk0 r hr0
    have hne : u₀ ≠ -u₀ := fun h ↦ hr0 <| by
      have hv : (u₀ : F) = -(u₀ : F) := congrArg Units.val h
      dsimp [u₀] at hv
      exact (mul_eq_zero.mp (by linear_combination hv : (2 : F) * r = 0)).resolve_left h2
    have hset : (Finset.univ.filter fun u : Fˣ ↦ (u : F) ^ 2 = a) = {u₀, -u₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hr, ← sq, show (r : F) = (u₀ : F) from rfl, sq_eq_sq_iff_eq_or_eq_neg]
      exact ⟨fun h ↦ h.imp Units.ext (fun h' ↦ Units.ext (by simpa using h')),
        fun h ↦ h.imp (congrArg Units.val) (fun h' ↦ by rw [h', Units.val_neg])⟩
    rw [Fintype.card_subtype, hset, Finset.card_pair hne]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hsq ⟨u, by rw [← sq, hu]⟩⟩

private lemma vec3_injective {α : Type*} {e₁ e₂ e₃ : α} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) : Function.Injective ![e₁, e₂, e₃] := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> dsimp at h
  · rfl
  · exact absurd h h12
  · exact absurd h h13
  · exact absurd h.symm h12
  · rfl
  · exact absurd h h23
  · exact absurd h.symm h13
  · exact absurd h.symm h23
  · rfl

/-- Quadratic-twist sum identity for `legendreFiber4` on classes with full rational `2`-torsion. -/
theorem legendreFiber4_add_twistIso {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) (hnsq : ¬ IsSquare d)
    {c : IsoClass F} (htors : hasFullNTorsion 2 c) :
    (legendreFiber4 h2 c : ℚ) + (legendreFiber4 h2 (twistIso h2 hd c) : ℚ) =
      6 * ((2 : ℚ) / (c.autCard : ℚ)) := by
  obtain ⟨E, rfl, ha₁, ha₃⟩ := exists_normal_rep h2 c
  let _ := E.2
  let _ : (twistCurve d E.1).IsElliptic := isElliptic_twistCurve h2 hd E.1
  rw [hasFullNTorsion_mk_iff] at htors
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, -, hfac⟩ :=
    exists_three_roots_of_hasFullTwoTorsion h2 ha₁ ha₃ htors
  let e : Fin 3 → F := ![e₁, e₂, e₃]
  have he : Function.Injective e := vec3_injective h12 h13 h23
  have hfac_e : ∀ x : F, cubicEval E.1 x = (x - e 0) * (x - e 1) * (x - e 2) := hfac
  have h4d : (4 * d : F) ≠ 0 :=
    mul_ne_zero (by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hd
  let e' : Fin 3 → F := fun i ↦ 4 * d * e i
  have he' : Function.Injective e' := fun i j h ↦ he (mul_left_cancel₀ h4d h)
  have he'01 : e' 0 ≠ e' 1 := he'.ne (by decide)
  have he'02 : e' 0 ≠ e' 2 := he'.ne (by decide)
  have he'12 : e' 1 ≠ e' 2 := he'.ne (by decide)
  have ha₁' : (twistCurve d E.1).a₁ = 0 := by simp [twistCurve, ha₁]
  have ha₃' : (twistCurve d E.1).a₃ = 0 := by simp [twistCurve, ha₃]
  have hfac_e' : ∀ x : F,
      cubicEval (twistCurve d E.1) x = (x - e' 0) * (x - e' 1) * (x - e' 2) := by
    have hr (i : Fin 3) : cubicEval (twistCurve d E.1) (e' i) = 0 := by
      dsimp [e']; rw [cubicEval_twistCurve d ha₁ ha₃, hfac_e (e i)]
      fin_cases i <;> simp
    exact cubic_factor_of_three_roots he'01 he'02 he'12 (hr 0) (hr 1) (hr 2)
  obtain ⟨eqvW⟩ := (iso_legSet_equiv_rootPairs h2 ha₁ ha₃ he hfac_e).1
  obtain ⟨eqvT⟩ := (iso_legSet_equiv_rootPairs h2 ha₁' ha₃' he' hfac_e').1
  have hm1 := card_subset_fiber_mul_autCard h2 (Finset.Subset.refl (legSet4 F)) E
  have hm2 := card_subset_fiber_mul_autCard h2 (Finset.Subset.refl (legSet4 F))
    ⟨twistCurve d E.1, isElliptic_twistCurve h2 hd E.1⟩
  change legendreFiber4 h2 (Quotient.mk (isoSetoid F) E) * _ = _ at hm1
  rw [← twistIso_mk h2 hd E] at hm2
  change legendreFiber4 h2 (twistIso h2 hd (Quotient.mk (isoSetoid F) E)) * _ = _ at hm2
  rw [autCard_twistIso h2 hd] at hm2
  have h12_sum :
      Nat.card {C : VariableChange F // ∃ l ∈ legSet4 F, C • E.1 = freyCurve 1 (-l)} +
      Nat.card {C : VariableChange F //
          ∃ l ∈ legSet4 F, C • twistCurve d E.1 = freyCurve 1 (-l)} = 12 := by
    rw [Nat.card_congr eqvW, Nat.card_congr eqvT, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma, ← Finset.sum_add_distrib]
    have hpair : ∀ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
        Fintype.card {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1} +
        Fintype.card {u : Fˣ // (u : F) ^ 2 = e' p.1.2 - e' p.1.1} = 2 := fun p ↦ by
      have hdiff0 : e p.1.2 - e p.1.1 ≠ 0 := sub_ne_zero.mpr (he.ne p.2.symm)
      have hdiff' : e' p.1.2 - e' p.1.1 = 4 * d * (e p.1.2 - e p.1.1) := by dsimp [e']; ring
      have hdiff0' : e' p.1.2 - e' p.1.1 ≠ 0 := by rw [hdiff']; exact mul_ne_zero h4d hdiff0
      rw [card_units_sq_eq h2 hdiff0, card_units_sq_eq h2 hdiff0']
      have hiff : IsSquare (e' p.1.2 - e' p.1.1) ↔ ¬ IsSquare (e p.1.2 - e p.1.1) := by
        have hqd : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
        have hq4 : quadraticChar F 4 = 1 := by
          rw [show (4 : F) = 2 ^ 2 by ring]; exact quadraticChar_sq_one' h2
        rw [← quadraticChar_one_iff_isSquare hdiff0', ← quadraticChar_one_iff_isSquare hdiff0,
          hdiff', map_mul, map_mul, hq4, hqd]
        rcases quadraticChar_dichotomy hdiff0 with hq | hq <;> simp [hq]
      by_cases hs : IsSquare (e p.1.2 - e p.1.1) <;> simp [hiff, hs]
    simp_rw [hpair, Finset.sum_const, Finset.card_univ]
    have hcard6 : Fintype.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} = 6 := by decide
    rw [hcard6]
    rfl
  have hmul12 :
      (legendreFiber4 h2 (Quotient.mk (isoSetoid F) E) +
        legendreFiber4 h2 (twistIso h2 hd (Quotient.mk (isoSetoid F) E))) *
        IsoClass.autCard (Quotient.mk (isoSetoid F) E) = 12 := by
    rw [add_mul, hm1, hm2, h12_sum]
  have haut_ne : (IsoClass.autCard (Quotient.mk (isoSetoid F) E) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (IsoClass.autCard_pos _).ne'
  have hQ :
      ((legendreFiber4 h2 (Quotient.mk (isoSetoid F) E) : ℚ) +
        (legendreFiber4 h2 (twistIso h2 hd (Quotient.mk (isoSetoid F) E)) : ℚ)) *
        (IsoClass.autCard (Quotient.mk (isoSetoid F) E) : ℚ) = 12 := by
    exact_mod_cast hmul12
  field_simp [haut_ne]
  linarith

/-- Exact individual formula for `legendreFiber8` on classes with full rational `2`-torsion. -/
theorem legendreFiber8_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c : IsoClass F} (htors : hasFullNTorsion 2 c) :
    (legendreFiber8 h2 c : ℚ) =
      2 * (halvableCount c : ℚ) * ((2 : ℚ) / (c.autCard : ℚ)) := by
  obtain ⟨E, rfl, ha₁, ha₃⟩ := exists_normal_rep h2 c
  let _ := E.2
  rw [hasFullNTorsion_mk_iff] at htors
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, -, hfac⟩ :=
    exists_three_roots_of_hasFullTwoTorsion h2 ha₁ ha₃ htors
  let e : Fin 3 → F := ![e₁, e₂, e₃]
  have he : Function.Injective e := vec3_injective h12 h13 h23
  have hfac_e : ∀ x : F, cubicEval E.1 x = (x - e 0) * (x - e 1) * (x - e 2) := hfac
  obtain ⟨eqv8⟩ := (iso_legSet_equiv_rootPairs h2 ha₁ ha₃ he hfac_e).2
  have hsub : legSet8 F ⊆ legSet4 F := fun l hl ↦ by
    obtain ⟨hl0, hl1, -⟩ := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl0, hl1⟩
  have hm8 := card_subset_fiber_mul_autCard h2 hsub E
  change legendreFiber8 h2 (Quotient.mk (isoSetoid F) E) * _ = _ at hm8
  have hout_count :
      Nat.card {C : VariableChange F // ∃ l ∈ legSet8 F, C • E.1 = freyCurve 1 (-l)} =
        4 * (Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e j - e i))).card := by
    rw [Nat.card_congr eqv8, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hterm : ∀ p : {p : Fin 3 × Fin 3 //
          p.1 ≠ p.2 ∧ IsSquare (e (thirdIdx p.1 p.2) - e p.1)},
        Fintype.card {u : Fˣ // (u : F) ^ 2 = e p.1.2 - e p.1.1} =
          if ∀ k : Fin 3, k ≠ p.1.1 → IsSquare (e k - e p.1.1) then 2 else 0 := fun p ↦ by
      rw [card_units_sq_eq h2 (sub_ne_zero.mpr (he.ne p.2.1.symm))]
      have hall_iff :
          IsSquare (e p.1.2 - e p.1.1) ↔
            ∀ k : Fin 3, k ≠ p.1.1 → IsSquare (e k - e p.1.1) := by
        refine ⟨fun hsqj k hk ↦ ?_, fun hall ↦ hall p.1.2 p.2.1.symm⟩
        have hp1 := p.2.1; have hp2 := p.2.2
        rcases p with ⟨⟨i, j⟩, _⟩
        dsimp only at hp1 hp2 hsqj hk ⊢
        have hk_eq : k = j ∨ k = thirdIdx i j :=
          (show ∀ a b c : Fin 3, a ≠ b → c ≠ a → c = b ∨ c = thirdIdx a b by decide) i j k hp1 hk
        rcases hk_eq with rfl | rfl
        · exact hsqj
        · exact hp2
      simp only [hall_iff]
    simp_rw [hterm]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        p.1 ≠ p.2 ∧ IsSquare (e (thirdIdx p.1 p.2) - e p.1))
      (fun _ ↦ by simp)
      (fun p : Fin 3 × Fin 3 ↦ if ∀ k : Fin 3, k ≠ p.1 → IsSquare (e k - e p.1) then 2 else 0)]
    have hcongr :
        (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
            p.1 ≠ p.2 ∧ IsSquare (e (thirdIdx p.1 p.2) - e p.1)),
          if ∀ k : Fin 3, k ≠ p.1 → IsSquare (e k - e p.1) then 2 else 0) =
        ∑ p : Fin 3 × Fin 3,
          if p.1 ≠ p.2 then
            (if ∀ k : Fin 3, k ≠ p.1 → IsSquare (e k - e p.1) then 2 else 0)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      by_cases hij : i ≠ j
      · by_cases hall : ∀ k : Fin 3, k ≠ i → IsSquare (e k - e i)
        · have hth : IsSquare (e (thirdIdx i j) - e i) := hall _ (thirdIdx_ne hij).1
          simp [hij, hth]
        · simp [hij, hall]
      · simp [hij]
    rw [hcongr, Fintype.sum_prod_type]
    have hrow (i : Fin 3) :
        (∑ j : Fin 3,
          if i ≠ j then (if ∀ k : Fin 3, k ≠ i → IsSquare (e k - e i) then 2 else 0) else 0) =
        4 * if ∀ k : Fin 3, k ≠ i → IsSquare (e k - e i) then 1 else 0 := by
      rw [Fin.sum_univ_three]
      by_cases h : ∀ k : Fin 3, k ≠ i → IsSquare (e k - e i)
      · simp only [ite_eq_left h]; fin_cases i <;> decide
      · simp only [ite_eq_right h]; fin_cases i <;> decide
    simp_rw [hrow, ← Finset.mul_sum, Finset.card_filter]
  have hin_count :
      (Finset.univ.filter
          (fun i : Fin 3 ↦ ∀ j : Fin 3, j ≠ i → IsSquare (e i - e j))).card =
        halvableCount (Quotient.mk (isoSetoid F) E) := by
    classical
    have hns (i : Fin 3) : E.1.toAffine.Nonsingular (e i) 0 := by
      rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero E.1.Δ'.ne_zero,
        equation_iff_sq_eq_cubicEval ha₁ ha₃, hfac_e (e i)]
      fin_cases i <;> simp
    have he01 : e 0 ≠ e 1 := he.ne (by decide)
    have he02 : e 0 ≠ e 2 := he.ne (by decide)
    have he12 : e 1 ≠ e 2 := he.ne (by decide)
    have hhalv_i (i : Fin 3) :
        (∃ Q : E.1.toAffine.Point, Q + Q = Point.some (e i) 0 (hns i)) ↔
          ∀ j : Fin 3, j ≠ i → IsSquare (e i - e j) := by
      fin_cases i
      · dsimp only [Fin.zero_eta]
        rw [halvable_twoTorsion_iff h2 ha₁ ha₃ he01 he02 hfac_e (hns 0)]
        refine ⟨fun ⟨h1, h2'⟩ j hj ↦ ?_, fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩⟩
        fin_cases j
        · exact (hj rfl).elim
        · exact h1
        · exact h2'
      · dsimp only [Fin.mk_one]
        have hfac1 : ∀ x : F, cubicEval E.1 x = (x - e 1) * (x - e 0) * (x - e 2) := fun x ↦ by
          rw [hfac_e x]; ring
        rw [halvable_twoTorsion_iff h2 ha₁ ha₃ he01.symm he12 hfac1 (hns 1)]
        refine ⟨fun ⟨h0, h2'⟩ j hj ↦ ?_, fun h ↦ ⟨h 0 (by decide), h 2 (by decide)⟩⟩
        fin_cases j
        · exact h0
        · exact (hj rfl).elim
        · exact h2'
      · dsimp only [Fin.reduceFinMk]
        have hfac2 : ∀ x : F, cubicEval E.1 x = (x - e 2) * (x - e 0) * (x - e 1) := fun x ↦ by
          rw [hfac_e x]; ring
        rw [halvable_twoTorsion_iff h2 ha₁ ha₃ he02.symm he12.symm hfac2 (hns 2)]
        refine ⟨fun ⟨h0, h1⟩ j hj ↦ ?_, fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩⟩
        fin_cases j
        · exact h0
        · exact h1
        · exact (hj rfl).elim
    let rootIdx (x : F) : Fin 3 := if x = e 0 then 0 else if x = e 1 then 1 else 2
    have hrootIdx {x : F} (hcub : cubicEval E.1 x = 0) : e (rootIdx x) = x := by
      rw [hfac_e x] at hcub
      dsimp only [rootIdx]
      split_ifs with h0 h1
      · exact h0.symm
      · exact h1.symm
      · rcases mul_eq_zero.mp hcub with h01 | h2'
        · rcases mul_eq_zero.mp h01 with h0' | h1'
          · exact (h0 (sub_eq_zero.mp h0')).elim
          · exact (h1 (sub_eq_zero.mp h1')).elim
        · exact (sub_eq_zero.mp h2').symm
    let eqvH : {i : Fin 3 // ∃ Q : E.1.toAffine.Point, Q + Q = Point.some (e i) 0 (hns i)} ≃
        {P : E.1.toAffine.Point //
          P ≠ 0 ∧ P + P = 0 ∧ ∃ Q : E.1.toAffine.Point, Q + Q = P} :=
      { toFun := fun ⟨i, hQ⟩ ↦
          ⟨Point.some (e i) 0 (hns i), Point.some_ne_zero _,
            Point.add_self_of_Y_eq (by rw [Affine.negY, ha₁, ha₃]; ring), hQ⟩
        invFun := fun ⟨P, hne, h2P, hQ⟩ ↦ by
          rcases P with _ | @⟨x, y, hxy⟩
          · exact False.elim (hne rfl)
          · obtain ⟨rfl, hcub⟩ := y_eq_zero_of_add_self h2 ha₁ ha₃ h2P
            refine ⟨rootIdx x, ?_⟩
            have hPeq : Point.some (e (rootIdx x)) 0 (hns (rootIdx x)) = Point.some x 0 hxy := by
              rw [Point.some.injEq]; exact ⟨hrootIdx hcub, rfl⟩
            rwa [hPeq]
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext <|
          he (hrootIdx (by rw [hfac_e (e i)]; fin_cases i <;> simp))
        right_inv := fun ⟨P, hne, h2P, hQ⟩ ↦ by
          rcases P with _ | @⟨x, y, hxy⟩
          · exact False.elim (hne rfl)
          · obtain ⟨rfl, hcub⟩ := y_eq_zero_of_add_self h2 ha₁ ha₃ h2P
            apply Subtype.ext
            dsimp only
            rw [Point.some.injEq]
            exact ⟨hrootIdx hcub, rfl⟩ }
    rw [halvableCount_mk, ← Nat.card_congr eqvH, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext i; simp [hhalv_i i]
  rw [hout_count, card_outHalvable_eq_inHalvable he, hin_count] at hm8
  have haut_ne : (IsoClass.autCard (Quotient.mk (isoSetoid F) E) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (IsoClass.autCard_pos _).ne'
  have hQ :
      (legendreFiber8 h2 (Quotient.mk (isoSetoid F) E) : ℚ) *
        (IsoClass.autCard (Quotient.mk (isoSetoid F) E) : ℚ) =
      4 * (halvableCount (Quotient.mk (isoSetoid F) E) : ℚ) := by
    exact_mod_cast hm8
  field_simp [haut_ne]
  linarith

end LegendreFibers

end ModularForm
