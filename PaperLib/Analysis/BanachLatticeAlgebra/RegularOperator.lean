module

public import PaperLib.Algebra.VectorLattice.KantorovichLattice
public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.BanachLatticeAlgebra.Basic
public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

/-!
# Regular Operators, the Regular Norm, and Band Projections on Banach Lattices

This module develops regular operators, the Riesz–Kantorovich Banach lattice and unital Banach
algebra structures under the regular norm, and the Boolean algebra of band projections on real
normed Riesz spaces and Banach lattices:

1. **Regular operators (`ContinuousLinearMap.IsRegular`, `BanachLatticeAlgebra.RegularOperator`)**:
   decompositions `T = P - Q` into continuous positive linear maps (`IsPositiveLinearMap`),
   algebraic/cone-order structures on `RegularOperator X Y`, positive-majorant characterization via
   automatic continuity, and canonical order-linear isomorphism onto `OrderBoundedLinearMap ℝ X Y`.
2. **Riesz–Kantorovich Banach lattice and Banach algebra (`‖T‖ = ‖|T|‖`)**: Dedekind complete
   lattice operations with explicit formulas on `{x | 0 ≤ x}`, regular norm `‖T‖`, solidity,
   Riesz–Fischer completeness when `[CompleteSpace Y]`, `NormedRing` / `NormedAlgebra ℝ` /
   `NormOneClass`, and `BanachLatticeAlgebra.IsLatticeOrderedRing` on
   `BanachLatticeAlgebra.RegularOperator X X`.
3. **Band projections (`VectorLattice.bandProjCLM`, `ContinuousLinearMap.IsBandProjection`,
   `BanachLatticeAlgebra.BandProjection`)**: algebraic–order characterization
   `P * P = P ∧ 0 ≤ P ≤ 1` on any real normed Riesz space, automatic commutativity,
   `BooleanAlgebra (BanachLatticeAlgebra.BandProjection X)`, and lattice-operation compatibility of
   `BanachLatticeAlgebra.BandProjection.toRegularOperator` when `X` is Dedekind complete.
4. **Non-vacuity and separation witnesses** on `Fin 2 → ℝ`: proper complementary band projections,
   signed non-positive regular operators with explicit modulus, and non-commuting positive regular
   operators.

## Main declarations

- `ContinuousLinearMap.IsRegular`, `ContinuousLinearMap.isRegular_iff_exists_pos_majorant`
- `BanachLatticeAlgebra.RegularOperator`,
  `BanachLatticeAlgebra.RegularOperator.toOrderBoundedLinearEquiv`,
  `BanachLatticeAlgebra.RegularOperator.toOrderBoundedOrderIso`,
  `BanachLatticeAlgebra.RegularOperator.instLattice`,
  `BanachLatticeAlgebra.RegularOperator.instConditionallyCompleteLattice`,
  `BanachLatticeAlgebra.RegularOperator.sup_apply_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.inf_apply_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.abs_apply_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.posPart_apply_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.negPart_apply_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.abs_apply_le_abs_abs`,
  `BanachLatticeAlgebra.RegularOperator.csSup_apply_of_directed`
- `BanachLatticeAlgebra.RegularOperator.instNorm`,
  `BanachLatticeAlgebra.RegularOperator.norm_def`,
  `BanachLatticeAlgebra.RegularOperator.opNorm_toContinuousLinearMap_le_norm`,
  `BanachLatticeAlgebra.RegularOperator.norm_eq_opNorm_of_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.instNormedAddCommGroup`,
  `BanachLatticeAlgebra.RegularOperator.instNormedSpace`,
  `BanachLatticeAlgebra.RegularOperator.instHasSolidNorm`,
  `BanachLatticeAlgebra.RegularOperator.instCompleteSpace`,
  `BanachLatticeAlgebra.RegularOperator.mul_nonneg`,
  `BanachLatticeAlgebra.RegularOperator.abs_mul_le`,
  `BanachLatticeAlgebra.RegularOperator.norm_mul_le`,
  `BanachLatticeAlgebra.RegularOperator.instNormedRing`,
  `BanachLatticeAlgebra.RegularOperator.instNormedAlgebra`,
  `BanachLatticeAlgebra.RegularOperator.instNormOneClass`,
  `BanachLatticeAlgebra.RegularOperator.instIsLatticeOrderedRing`,
  `BanachLatticeAlgebra.RegularOperator.instIsNonnegElemOne`
- `VectorLattice.bandProjCLM`, `ContinuousLinearMap.IsBandProjection`,
  `ContinuousLinearMap.isBandProjection_iff_idem_and_le`,
  `ContinuousLinearMap.IsBandProjection.commute`, `BanachLatticeAlgebra.BandProjection`,
  `BanachLatticeAlgebra.BandProjection.instBooleanAlgebra`,
  `BanachLatticeAlgebra.RegularOperator.IsBandProjection`,
  `BanachLatticeAlgebra.RegularOperator.isBandProjection_iff_idem_and_le`,
  `BanachLatticeAlgebra.BandProjection.toRegularOperator`,
  `BanachLatticeAlgebra.BandProjection.toRegularOperator_inf`,
  `BanachLatticeAlgebra.BandProjection.toRegularOperator_sup`
-/

@[expose] public section

open Filter Metric Set Topology
open PaperLib (OrderBoundedLinearMap)

/-! ### Section 1: Regular Continuous Linear Operators -/

namespace ContinuousLinearMap

section RegularPreorder
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Preorder Z]

/-- A continuous `ℝ`-linear operator `T : X →L[ℝ] Y` between ordered real normed spaces is
*regular* if `T = P - Q` for some continuous positive linear operators `P, Q : X →L[ℝ] Y`. -/
def IsRegular (T : X →L[ℝ] Y) : Prop :=
  ∃ P Q : X →L[ℝ] Y, IsPositiveLinearMap P ∧ IsPositiveLinearMap Q ∧ T = P - Q

/-- Definitional unfolding of `ContinuousLinearMap.IsRegular`. -/
theorem isRegular_def (T : X →L[ℝ] Y) :
    T.IsRegular = (∃ P Q : X →L[ℝ] Y, IsPositiveLinearMap P ∧ IsPositiveLinearMap Q ∧ T = P - Q) :=
  rfl

@[simp, grind =] theorem isRegular_iff {T : X →L[ℝ] Y} :
    T.IsRegular ↔ ∃ P Q : X →L[ℝ] Y, IsPositiveLinearMap P ∧ IsPositiveLinearMap Q ∧ T = P - Q :=
  Iff.rfl

/-- Every continuous positive linear operator is regular (`T = T - 0`). -/
theorem IsRegular.of_isPositiveLinearMap {T : X →L[ℝ] Y} (hT : IsPositiveLinearMap T) :
    T.IsRegular :=
  ⟨T, 0, hT, (isPositiveLinearMap_iff _).mpr fun _ _ ↦ le_rfl, (sub_zero T).symm⟩

/-- The zero continuous linear operator is regular. -/
theorem isRegular_zero : (0 : X →L[ℝ] Y).IsRegular :=
  .of_isPositiveLinearMap ((isPositiveLinearMap_iff _).mpr fun _ _ ↦ le_rfl)

/-- The identity continuous linear operator is regular. -/
theorem isRegular_id : (ContinuousLinearMap.id ℝ X).IsRegular :=
  .of_isPositiveLinearMap ((isPositiveLinearMap_iff _).mpr fun _ hx ↦ hx)

/-- The multiplicative unit `1 : X →L[ℝ] X` is regular. -/
theorem isRegular_one : (1 : X →L[ℝ] X).IsRegular := isRegular_id

/-- Regular continuous linear operators are closed under negation. -/
theorem IsRegular.neg {T : X →L[ℝ] Y} (hT : T.IsRegular) : (-T).IsRegular := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hT; exact ⟨Q, P, hQ, hP, neg_sub P Q⟩

/-- Regular continuous linear operators are closed under addition. -/
theorem IsRegular.add [IsOrderedAddMonoid Y] {S T : X →L[ℝ] Y}
    (hS : S.IsRegular) (hT : T.IsRegular) : (S + T).IsRegular := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩ := hS; obtain ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩ := hT
  rw [isPositiveLinearMap_iff] at hP₁ hQ₁ hP₂ hQ₂
  exact ⟨P₁ + P₂, Q₁ + Q₂, (isPositiveLinearMap_iff _).mpr fun _ hx ↦ add_nonneg (hP₁ hx) (hP₂ hx),
    (isPositiveLinearMap_iff _).mpr fun _ hx ↦ add_nonneg (hQ₁ hx) (hQ₂ hx), by abel⟩

/-- Regular continuous linear operators are closed under subtraction. -/
theorem IsRegular.sub [IsOrderedAddMonoid Y] {S T : X →L[ℝ] Y}
    (hS : S.IsRegular) (hT : T.IsRegular) : (S - T).IsRegular := sub_eq_add_neg S T ▸ hS.add hT.neg

/-- Regular continuous linear operators are closed under `ℕ`-scalar multiplication. -/
theorem IsRegular.nsmul [IsOrderedAddMonoid Y] (n : ℕ) {T : X →L[ℝ] Y} (hT : T.IsRegular) :
    (n • T).IsRegular := by
  induction n with
  | zero => simpa only [zero_smul] using isRegular_zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hT

/-- Regular continuous linear operators are closed under `ℤ`-scalar multiplication. -/
theorem IsRegular.zsmul [IsOrderedAddMonoid Y] (z : ℤ) {T : X →L[ℝ] Y} (hT : T.IsRegular) :
    (z • T).IsRegular := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz; simpa only [natCast_zsmul] using hT.nsmul z
  · lift -z to ℕ using (Int.neg_pos_of_neg hz).le with m hm
    rw [show z = -(m : ℤ) by omega, neg_zsmul, natCast_zsmul]; exact (hT.nsmul m).neg

/-- Regular continuous linear operators are closed under real scalar multiplication. -/
theorem IsRegular.smul [PosSMulMono ℝ Y] (c : ℝ) {T : X →L[ℝ] Y}
    (hT : T.IsRegular) : (c • T).IsRegular := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hT; rw [isPositiveLinearMap_iff] at hP hQ
  rcases le_total 0 c with hc | hc
  · exact ⟨c • P, c • Q, (isPositiveLinearMap_iff _).mpr fun _ hx ↦ smul_nonneg hc (hP hx),
      (isPositiveLinearMap_iff _).mpr fun _ hx ↦ smul_nonneg hc (hQ hx), smul_sub c P Q⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    refine ⟨(-c) • Q, (-c) • P, (isPositiveLinearMap_iff _).mpr fun _ hx ↦ smul_nonneg hnc (hQ hx),
      (isPositiveLinearMap_iff _).mpr fun _ hx ↦ smul_nonneg hnc (hP hx), ?_⟩
    simp only [neg_smul, sub_neg_eq_add, smul_sub]; abel

/-- Regular continuous linear operators are closed under composition. -/
theorem IsRegular.comp [IsOrderedAddMonoid Z] {S : Y →L[ℝ] Z} {T : X →L[ℝ] Y}
    (hS : S.IsRegular) (hT : T.IsRegular) : (S.comp T).IsRegular := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩ := hS; obtain ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩ := hT
  refine ⟨P₁.comp P₂ + Q₁.comp Q₂, P₁.comp Q₂ + Q₁.comp P₂,
    (isPositiveLinearMap_iff _).mpr fun _ hx ↦
      add_nonneg (hP₁.comp (fun _ ↦ rfl) hP₂ hx) (hQ₁.comp (fun _ ↦ rfl) hQ₂ hx),
    (isPositiveLinearMap_iff _).mpr fun _ hx ↦
      add_nonneg (hP₁.comp (fun _ ↦ rfl) hQ₂ hx) (hQ₁.comp (fun _ ↦ rfl) hP₂ hx), ?_⟩
  ext x; simp only [comp_sub, sub_comp, add_apply, sub_apply]; abel

/-- Regular continuous linear endomorphisms are closed under multiplication. -/
theorem IsRegular.mul [IsOrderedAddMonoid X] {S T : X →L[ℝ] X}
    (hS : S.IsRegular) (hT : T.IsRegular) : (S * T).IsRegular := hS.comp hT

end RegularPreorder

section RegularPartialOrder
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  [IsOrderedAddMonoid X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
  [IsOrderedAddMonoid Y]

/-- Every regular continuous linear operator has a regular underlying `LinearMap`. -/
theorem IsRegular.toLinearMap_isRegular {T : X →L[ℝ] Y} (hT : T.IsRegular) :
    PaperLib.LinearMap.IsRegular T.toLinearMap := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hT; rw [isPositiveLinearMap_iff] at hP hQ
  exact PaperLib.LinearMap.isRegular_iff.mpr
    ⟨PositiveLinearMap.mk₀ P.toLinearMap fun _ hx ↦ hP hx,
     PositiveLinearMap.mk₀ Q.toLinearMap fun _ hx ↦ hQ hx, rfl⟩

/-- Every regular continuous linear operator between ordered additive groups is order-bounded. -/
theorem IsRegular.isOrderBounded {T : X →L[ℝ] Y} (hT : T.IsRegular) :
    PaperLib.LinearMap.IsOrderBounded T.toLinearMap := hT.toLinearMap_isRegular.isOrderBounded

end RegularPartialOrder

section RegularBanachLattice
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- By automatic continuity on Banach lattices, `T : X →L[ℝ] Y` is regular iff `T.toLinearMap`
is regular in `PaperLib.LinearMap.IsRegular`. -/
theorem isRegular_iff_toLinearMap_isRegular {T : X →L[ℝ] Y} :
    T.IsRegular ↔ PaperLib.LinearMap.IsRegular T.toLinearMap := by
  refine ⟨IsRegular.toLinearMap_isRegular, fun hT ↦ ?_⟩
  obtain ⟨P, Q, hPQ⟩ := PaperLib.LinearMap.isRegular_iff.mp hT
  exact ⟨P.toContinuousLinearMap, Q.toContinuousLinearMap,
    (isPositiveLinearMap_iff _).mpr fun _ hx ↦ P.map_nonneg hx,
    (isPositiveLinearMap_iff _).mpr fun _ hx ↦ Q.map_nonneg hx,
    ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hPQ x⟩

end RegularBanachLattice

section RegularMajorant
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ConditionallyCompleteLattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- When `X` is a real Banach lattice and `Y` is a Dedekind complete normed Riesz space, `T` is
regular iff there exists a continuous positive `S : X →L[ℝ] Y` with `|T x| ≤ S x` for `0 ≤ x`. -/
theorem isRegular_iff_exists_pos_majorant {T : X →L[ℝ] Y} :
    T.IsRegular ↔ ∃ S : X →L[ℝ] Y, IsPositiveLinearMap S ∧ ∀ ⦃x : X⦄, 0 ≤ x → |T x| ≤ S x := by
  refine ⟨fun hT ↦ ?_, fun ⟨S, hS, hdom⟩ ↦ ?_⟩
  · obtain ⟨P, Q, hP, hQ, rfl⟩ := hT; rw [isPositiveLinearMap_iff] at hP hQ
    refine ⟨P + Q, (isPositiveLinearMap_iff _).mpr fun _ hx ↦ add_nonneg (hP hx) (hQ hx),
      fun x hx ↦ sup_le
        ((sub_le_self (P x) (hQ hx)).trans (le_add_of_nonneg_right (hQ hx))) ?_⟩
    calc -((P - Q) x) = Q x - P x := by simp only [sub_apply, neg_sub]
      _ ≤ Q x + P x := (sub_le_self (Q x) (hP hx)).trans (le_add_of_nonneg_right (hP hx))
      _ = (P + Q) x := add_comm (Q x) (P x)
  · rw [isRegular_iff_toLinearMap_isRegular, ← PaperLib.LinearMap.isOrderBounded_iff_isRegular,
      PaperLib.LinearMap.isOrderBounded_iff_bddAbove_Icc_zero]
    exact fun x _ ↦ ⟨S x, by
      rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩
      exact (le_abs_self (T y)).trans ((hdom hy0).trans (hS.monotone hyx))⟩

end RegularMajorant
end ContinuousLinearMap

namespace BanachLatticeAlgebra

/-! ### Bundled Regular Operators `𝓛_r(X, Y)` -/

/-- Bundled regular continuous `ℝ`-linear operators `𝓛_r(X, Y)` between ordered real normed spaces
`X` and `Y`. -/
structure RegularOperator (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y] where
  /-- Underlying continuous `ℝ`-linear operator. -/
  toContinuousLinearMap : X →L[ℝ] Y
  /-- Proof that `toContinuousLinearMap` decomposes as a difference of continuous positive maps. -/
  isRegular' : toContinuousLinearMap.IsRegular

namespace RegularOperator

section Basic
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Preorder Z]

/-- Function-like coercion for bundled regular operators. -/
instance instFunLike : FunLike (RegularOperator X Y) X Y where
  coe T := T.toContinuousLinearMap
  coe_injective S T h := by cases S; cases T; congr; exact DFunLike.coe_injective h

/-- `RegularOperator X Y` is a `ContinuousLinearMapClass`. -/
instance instContinuousLinearMapClass : ContinuousLinearMapClass (RegularOperator X Y) ℝ X Y where
  map_add T := map_add T.toContinuousLinearMap
  map_smulₛₗ T := T.toContinuousLinearMap.map_smul'
  map_continuous T := T.toContinuousLinearMap.cont

/-- Pointwise extensionality for bundled regular operators. -/
@[ext] theorem ext {S T : RegularOperator X Y} (h : ∀ x, S x = T x) : S = T := DFunLike.ext S T h

@[simp, grind =] lemma coe_toContinuousLinearMap (T : RegularOperator X Y) :
    ⇑T.toContinuousLinearMap = T := rfl

@[simp, grind =] lemma coe_mk (T : X →L[ℝ] Y) (hT : T.IsRegular) : ⇑(mk T hT) = T := rfl

@[simp, grind =] lemma mk_apply (T : X →L[ℝ] Y) (hT : T.IsRegular) (x : X) : mk T hT x = T x := rfl

@[simp, grind =] lemma toContinuousLinearMap_inj {S T : RegularOperator X Y} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, congr_arg toContinuousLinearMap⟩

/-- Underlying continuous linear map of any `RegularOperator` satisfies `IsRegular`. -/
theorem isRegular (T : RegularOperator X Y) : T.toContinuousLinearMap.IsRegular := T.isRegular'

/-- Zero regular operator. -/
instance instZero : Zero (RegularOperator X Y) := ⟨⟨0, ContinuousLinearMap.isRegular_zero⟩⟩

/-- Pointwise zero evaluation on `RegularOperator X Y`. -/
instance instIsZeroApply : IsZeroApply (RegularOperator X Y) where

/-- `RegularOperator X Y` is inhabited by `0`. -/
instance instInhabited : Inhabited (RegularOperator X Y) := ⟨0⟩

/-- Pointwise negation of regular operators. -/
instance instNeg : Neg (RegularOperator X Y) := ⟨fun T ↦ ⟨-T.1, T.2.neg⟩⟩

/-- Pointwise negation evaluation on `RegularOperator X Y`. -/
instance instIsNegApply : IsNegApply (RegularOperator X Y) where

/-- Multiplicative identity `1 = id` on `RegularOperator X X`. -/
instance instOne : One (RegularOperator X X) := ⟨⟨1, ContinuousLinearMap.isRegular_one⟩⟩

/-- Pointwise evaluation `(1 : RegularOperator X X) x = x`. -/
instance instIsOneApply : IsOneApplyEqSelf (RegularOperator X X) where

@[simp, grind =] lemma toContinuousLinearMap_zero :
    (0 : RegularOperator X Y).toContinuousLinearMap = 0 := rfl

@[simp, grind =] lemma toContinuousLinearMap_neg (T : RegularOperator X Y) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_one :
    (1 : RegularOperator X X).toContinuousLinearMap = 1 := rfl

/-- Composition of regular operators. -/
def comp [IsOrderedAddMonoid Z] (S : RegularOperator Y Z) (T : RegularOperator X Y) :
    RegularOperator X Z := ⟨S.1.comp T.1, S.2.comp T.2⟩

/-- Definitional unfolding of `RegularOperator.comp`. -/
lemma comp_def [IsOrderedAddMonoid Z] (S : RegularOperator Y Z) (T : RegularOperator X Y) :
    S.comp T = ⟨S.1.comp T.1, S.2.comp T.2⟩ := rfl

@[simp, grind =] lemma comp_apply [IsOrderedAddMonoid Z] (S : RegularOperator Y Z)
    (T : RegularOperator X Y) (x : X) : S.comp T x = S (T x) := rfl

@[simp, grind =] lemma toContinuousLinearMap_comp [IsOrderedAddMonoid Z] (S : RegularOperator Y Z)
    (T : RegularOperator X Y) : (S.comp T).toContinuousLinearMap = S.1.comp T.1 := rfl

end Basic

section AddCommGroupAndModule
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y] [IsOrderedAddMonoid Y]

/-- Pointwise addition of regular operators. -/
instance instAdd : Add (RegularOperator X Y) := ⟨fun S T ↦ ⟨S.1 + T.1, S.2.add T.2⟩⟩

/-- Pointwise addition evaluation on `RegularOperator X Y`. -/
instance instIsAddApply : IsAddApply (RegularOperator X Y) where

/-- Pointwise subtraction of regular operators. -/
instance instSub : Sub (RegularOperator X Y) := ⟨fun S T ↦ ⟨S.1 - T.1, S.2.sub T.2⟩⟩

/-- Pointwise subtraction evaluation on `RegularOperator X Y`. -/
instance instIsSubApply : IsSubApply (RegularOperator X Y) where

/-- Natural-number scalar action on `RegularOperator X Y`. -/
instance instSMulNat : SMul ℕ (RegularOperator X Y) := ⟨fun n T ↦ ⟨n • T.1, T.2.nsmul n⟩⟩

/-- Pointwise `ℕ`-scalar evaluation on `RegularOperator X Y`. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (RegularOperator X Y) where

/-- Integer scalar action on `RegularOperator X Y`. -/
instance instSMulInt : SMul ℤ (RegularOperator X Y) := ⟨fun z T ↦ ⟨z • T.1, T.2.zsmul z⟩⟩

/-- Pointwise `ℤ`-scalar evaluation on `RegularOperator X Y`. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (RegularOperator X Y) where

/-- Additive commutative group structure on `RegularOperator X Y`. -/
instance instAddCommGroup : AddCommGroup (RegularOperator X Y) := FunLike.addCommGroup

@[simp, grind =] lemma toContinuousLinearMap_add (S T : RegularOperator X Y) :
    (S + T).toContinuousLinearMap = S.1 + T.1 := rfl

@[simp, grind =] lemma toContinuousLinearMap_sub (S T : RegularOperator X Y) :
    (S - T).toContinuousLinearMap = S.1 - T.1 := rfl

@[simp, grind =] lemma toContinuousLinearMap_sum {ι : Type*} (s : Finset ι)
    (f : ι → RegularOperator X Y) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap :=
  map_sum ({ toFun := toContinuousLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    RegularOperator X Y →+ (X →L[ℝ] Y)) f s

variable [PosSMulMono ℝ Y]

omit [IsOrderedAddMonoid Y] in
/-- Real scalar multiplication on `RegularOperator X Y`. -/
instance instSMulReal : SMul ℝ (RegularOperator X Y) := ⟨fun c T ↦ ⟨c • T.1, T.2.smul c⟩⟩

omit [IsOrderedAddMonoid Y] in
/-- Pointwise `ℝ`-scalar evaluation on `RegularOperator X Y`. -/
instance instIsSMulApplyReal : IsSMulApply ℝ (RegularOperator X Y) where

/-- Real vector space structure on `RegularOperator X Y`. -/
instance instModuleReal : Module ℝ (RegularOperator X Y) := FunLike.module

omit [IsOrderedAddMonoid Y] in
@[simp, grind =] lemma toContinuousLinearMap_smul (c : ℝ) (T : RegularOperator X Y) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := rfl

end AddCommGroupAndModule

section RingAndAlgebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X] [IsOrderedAddMonoid X]

/-- Multiplication by operator composition on `RegularOperator X X`. -/
instance instMul : Mul (RegularOperator X X) := ⟨fun T S ↦ T.comp S⟩

/-- Pointwise evaluation `(T * S) x = T (S x)` on `RegularOperator X X`. -/
instance instIsMulApply : IsMulApplyEqComp (RegularOperator X X) where

@[simp, grind =] lemma toContinuousLinearMap_mul (T S : RegularOperator X X) :
    (T * S).toContinuousLinearMap = T.toContinuousLinearMap * S.toContinuousLinearMap := rfl

/-- Associative unital ring structure on `RegularOperator X X`. -/
instance instRing : Ring (RegularOperator X X) where
  one_mul T := by ext x; simp
  mul_one T := by ext x; simp
  mul_assoc A B C := by ext x; simp
  zero_mul T := by ext x; simp
  mul_zero T := by ext x; simp
  left_distrib A B C := by ext x; simp
  right_distrib A B C := by ext x; simp

/-- Real unital algebra structure on `RegularOperator X X`. -/
instance instAlgebraReal [PosSMulMono ℝ X] : Algebra ℝ (RegularOperator X X) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)

end RingAndAlgebra

section PartialOrder
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]

/-- Positive-cone partial order `S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x` on `RegularOperator X Y`. -/
instance instPartialOrder : PartialOrder (RegularOperator X Y) where
  le S T := ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 _ hx := (h1 hx).trans (h2 hx)
  le_antisymm S T h1 h2 := ext fun x ↦ by
    rw [← posPart_sub_negPart x, map_sub, map_sub,
      le_antisymm (h1 (posPart_nonneg x)) (h2 (posPart_nonneg x)),
      le_antisymm (h1 (negPart_nonneg x)) (h2 (negPart_nonneg x))]

/-- Positive-cone order characterization on `RegularOperator X Y`. -/
@[grind =] theorem le_iff {S T : RegularOperator X Y} : S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x :=
  Iff.rfl

/-- Nonnegativity characterization `0 ≤ T` (`T ∈ 𝓛_+(X, Y)`) on `RegularOperator X Y`. -/
@[grind =] theorem nonneg_iff {T : RegularOperator X Y} : 0 ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := by
  simp only [le_iff, zero_apply]

/-- A regular operator is nonnegative iff its underlying continuous linear map is positive. -/
theorem nonneg_iff_isPositiveLinearMap {T : RegularOperator X Y} :
    0 ≤ T ↔ IsPositiveLinearMap T.toContinuousLinearMap := nonneg_iff

/-- Every nonnegative regular operator is monotone on `X`. -/
theorem monotone_of_nonneg [IsOrderedAddMonoid Y] {T : RegularOperator X Y} (hT : 0 ≤ T) :
    Monotone T := (nonneg_iff_isPositiveLinearMap.mp hT).monotone

/-- Ordered additive monoid structure on `RegularOperator X Y`. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid Y] :
    IsOrderedAddMonoid (RegularOperator X Y) where
  add_le_add_left _ _ h C _ hx := add_le_add_left (h hx) (C _)

/-- Nonnegative real scalar monotonicity on `RegularOperator X Y`. -/
instance instPosSMulMono [PosSMulMono ℝ Y] :
    PosSMulMono ℝ (RegularOperator X Y) where
  smul_le_smul_of_nonneg_left _ hc _ _ hST _ hx := smul_le_smul_of_nonneg_left (hST hx) hc

/-- Composition of nonnegative regular endomorphisms is nonnegative. -/
theorem mul_nonneg {T S : RegularOperator X X} (hT : 0 ≤ T) (hS : 0 ≤ S) : 0 ≤ T * S :=
  fun _ hx ↦ hT (hS hx)

/-- The identity regular operator `1 : RegularOperator X X` is nonnegative. -/
theorem one_nonneg : (0 : RegularOperator X X) ≤ 1 := fun _ hx ↦ hx

end PartialOrder

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]

/-- Positivity `(0 : RegularOperator X X) ≤ 1` packaged as `BanachLatticeAlgebra.IsNonnegElem`. -/
instance instIsNonnegElemOne : BanachLatticeAlgebra.IsNonnegElem (1 : RegularOperator X X) :=
  ⟨one_nonneg⟩

end

/-! ### Section 2: Riesz–Kantorovich Banach Lattice and Banach Algebra Structure -/

section KantorovichBanach
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ConditionallyCompleteLattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Canonical `ℝ`-linear isomorphism from `RegularOperator X Y` onto `OrderBoundedLinearMap ℝ X Y`
when `X` is a Banach lattice and `Y` is a Dedekind complete normed Riesz space. -/
noncomputable def toOrderBoundedLinearEquiv :
    RegularOperator X Y ≃ₗ[ℝ] OrderBoundedLinearMap ℝ X Y where
  toFun T := ⟨T.1.toLinearMap, T.2.isOrderBounded⟩
  invFun L :=
    let P := (L⁺.toPositiveLinearMap (posPart_nonneg L)).toContinuousLinearMap
    let Q := (L⁻.toPositiveLinearMap (negPart_nonneg L)).toContinuousLinearMap
    ⟨P - Q, P, Q, (isPositiveLinearMap_iff _).mpr fun _ hx ↦ (posPart_nonneg L) hx,
      (isPositiveLinearMap_iff _).mpr fun _ hx ↦ (negPart_nonneg L) hx, rfl⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv T := by
    ext x; let L : OrderBoundedLinearMap ℝ X Y := ⟨T.1.toLinearMap, T.2.isOrderBounded⟩
    change L⁺ x - L⁻ x = L x; rw [← sub_apply, OrderBoundedLinearMap.posPart_sub_negPart_eq]
  right_inv L := by
    ext x; change L⁺ x - L⁻ x = L x; rw [← sub_apply, OrderBoundedLinearMap.posPart_sub_negPart_eq]

@[simp, grind =] theorem toOrderBoundedLinearEquiv_apply (T : RegularOperator X Y) (x : X) :
    toOrderBoundedLinearEquiv T x = T x := rfl

@[simp, grind =] theorem toOrderBoundedLinearEquiv_symm_apply (L : OrderBoundedLinearMap ℝ X Y)
    (x : X) : toOrderBoundedLinearEquiv.symm L x = L x :=
  DFunLike.congr_fun (toOrderBoundedLinearEquiv.apply_symm_apply L) x

/-- Canonical order isomorphism from `RegularOperator X Y` onto `OrderBoundedLinearMap ℝ X Y`. -/
noncomputable def toOrderBoundedOrderIso :
    RegularOperator X Y ≃o OrderBoundedLinearMap ℝ X Y where
  toEquiv := toOrderBoundedLinearEquiv.toEquiv
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem coe_toOrderBoundedOrderIso :
    ⇑(toOrderBoundedOrderIso (X := X) (Y := Y)) = toOrderBoundedLinearEquiv := rfl

@[simp, grind =] theorem toOrderBoundedOrderIso_apply (T : RegularOperator X Y) (x : X) :
    toOrderBoundedOrderIso T x = T x := rfl

@[simp, grind =] theorem toOrderBoundedOrderIso_symm_apply (L : OrderBoundedLinearMap ℝ X Y)
    (x : X) : toOrderBoundedOrderIso.symm L x = L x := toOrderBoundedLinearEquiv_symm_apply L x

/-- Riesz–Kantorovich `Lattice` structure on `RegularOperator X Y`. -/
noncomputable instance instLattice : Lattice (RegularOperator X Y) where
  sup S T := toOrderBoundedOrderIso.symm (toOrderBoundedOrderIso S ⊔ toOrderBoundedOrderIso T)
  le_sup_left S T := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact le_sup_left
  le_sup_right S T := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact le_sup_right
  sup_le S T U h1 h2 := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact sup_le (toOrderBoundedOrderIso.le_iff_le.mpr h1) (toOrderBoundedOrderIso.le_iff_le.mpr h2)
  inf S T := toOrderBoundedOrderIso.symm (toOrderBoundedOrderIso S ⊓ toOrderBoundedOrderIso T)
  inf_le_left S T := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact inf_le_left
  inf_le_right S T := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact inf_le_right
  le_inf S T U h1 h2 := by
    rw [← toOrderBoundedOrderIso.le_iff_le, toOrderBoundedOrderIso.apply_symm_apply]
    exact le_inf (toOrderBoundedOrderIso.le_iff_le.mpr h1) (toOrderBoundedOrderIso.le_iff_le.mpr h2)

/-- Riesz–Kantorovich `SupSet` structure on `RegularOperator X Y`. -/
noncomputable instance instSupSet : SupSet (RegularOperator X Y) where
  sSup 𝒜 := toOrderBoundedOrderIso.symm (sSup (toOrderBoundedOrderIso '' 𝒜))

/-- Riesz–Kantorovich `InfSet` structure on `RegularOperator X Y`. -/
noncomputable instance instInfSet : InfSet (RegularOperator X Y) where
  sInf 𝒜 := toOrderBoundedOrderIso.symm (sInf (toOrderBoundedOrderIso '' 𝒜))

/-- Dedekind complete lattice structure (`ConditionallyCompleteLattice`) on `RegularOperator X Y`.
-/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (RegularOperator X Y) where
  isLUB_csSup _ hne hbdd := toOrderBoundedOrderIso.isLUB_image.mp <|
    isLUB_csSup (hne.image _) (toOrderBoundedOrderIso.monotone.map_bddAbove hbdd)
  isGLB_csInf _ hne hbdd := toOrderBoundedOrderIso.isGLB_image.mp <|
    isGLB_csInf (hne.image _) (toOrderBoundedOrderIso.monotone.map_bddBelow hbdd)

private lemma toOrderBounded_posPart (T : RegularOperator X Y) :
    toOrderBoundedOrderIso T⁺ = (toOrderBoundedOrderIso T)⁺ := by
  change toOrderBoundedOrderIso (T ⊔ 0) = toOrderBoundedOrderIso T ⊔ 0; rw [OrderIso.map_sup]; rfl

private lemma toOrderBounded_negPart (T : RegularOperator X Y) :
    toOrderBoundedOrderIso T⁻ = (toOrderBoundedOrderIso T)⁻ := by
  change toOrderBoundedOrderIso ((-T) ⊔ 0) = (-toOrderBoundedOrderIso T) ⊔ 0
  rw [OrderIso.map_sup]; rfl

private lemma toOrderBounded_abs (T : RegularOperator X Y) :
    toOrderBoundedOrderIso |T| = |toOrderBoundedOrderIso T| := by
  change toOrderBoundedOrderIso (T ⊔ -T) = toOrderBoundedOrderIso T ⊔ -toOrderBoundedOrderIso T
  rw [OrderIso.map_sup]; rfl

/-- Least-upper-bound characterization of `T⁺ x` over `T '' Set.Icc 0 x` for `0 ≤ x`. -/
theorem isLUB_posPart_apply (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    IsLUB (T '' Set.Icc 0 x) (T⁺ x) := by
  rw [← toOrderBoundedOrderIso_apply T⁺ x, toOrderBounded_posPart]
  exact OrderBoundedLinearMap.isLUB_posPart_apply (toOrderBoundedOrderIso T) hx

/-- **Riesz–Kantorovich positive-part formula**: `T⁺ x = sSup (T '' Set.Icc 0 x)` for `0 ≤ x`. -/
theorem posPart_apply_of_nonneg (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    T⁺ x = sSup (T '' Set.Icc 0 x) := by
  rw [← toOrderBoundedOrderIso_apply T⁺ x, toOrderBounded_posPart]
  exact OrderBoundedLinearMap.posPart_apply_of_nonneg (toOrderBoundedOrderIso T) hx

/-- Least-upper-bound characterization of `T⁻ x` over `(fun y ↦ -T y) '' Set.Icc 0 x` for
`0 ≤ x`. -/
theorem isLUB_negPart_apply (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ -T y) '' Set.Icc 0 x) (T⁻ x) := by
  rw [← toOrderBoundedOrderIso_apply T⁻ x, toOrderBounded_negPart]
  exact OrderBoundedLinearMap.isLUB_negPart_apply (toOrderBoundedOrderIso T) hx

/-- **Riesz–Kantorovich negative-part formula**: `T⁻ x = sSup ((fun y ↦ -T y) '' Set.Icc 0 x)` for
`0 ≤ x`. -/
theorem negPart_apply_of_nonneg (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    T⁻ x = sSup ((fun y ↦ -T y) '' Set.Icc 0 x) := by
  rw [← toOrderBoundedOrderIso_apply T⁻ x, toOrderBounded_negPart]
  exact OrderBoundedLinearMap.negPart_apply_of_nonneg (toOrderBoundedOrderIso T) hx

/-- Least-upper-bound characterization of `|T| x` over `{|T y| | |y| ≤ x}` for `0 ≤ x`. -/
theorem isLUB_abs_apply (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ |T y|) '' {y : X | |y| ≤ x}) (|T| x) := by
  rw [← toOrderBoundedOrderIso_apply |T| x, toOrderBounded_abs]
  exact OrderBoundedLinearMap.isLUB_abs_apply (toOrderBoundedOrderIso T) hx

/-- **Riesz–Kantorovich modulus formula**: `|T| x = sSup ((fun y ↦ |T y|) '' {y : X | |y| ≤ x})`
for `0 ≤ x`. -/
theorem abs_apply_of_nonneg (T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    |T| x = sSup ((fun y ↦ |T y|) '' {y : X | |y| ≤ x}) := by
  rw [← toOrderBoundedOrderIso_apply |T| x, toOrderBounded_abs]
  exact OrderBoundedLinearMap.abs_apply_of_nonneg (toOrderBoundedOrderIso T) hx

/-- Least-upper-bound characterization of `(S ⊔ T) x` over decompositions `y + z = x` (`0 ≤ y, z`)
for `0 ≤ x`. -/
theorem isLUB_sup_apply (S T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    IsLUB {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊔ T) x) := by
  rw [← toOrderBoundedOrderIso_apply (S ⊔ T) x, OrderIso.map_sup]
  exact OrderBoundedLinearMap.isLUB_sup_apply (toOrderBoundedOrderIso S) (toOrderBoundedOrderIso T)
    hx

/-- **Riesz–Kantorovich join formula**: for `0 ≤ x`,
`(S ⊔ T) x = sSup {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w}`. -/
theorem sup_apply_of_nonneg (S T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    (S ⊔ T) x = sSup {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} := by
  rw [← toOrderBoundedOrderIso_apply (S ⊔ T) x, OrderIso.map_sup]
  exact OrderBoundedLinearMap.sup_apply_of_nonneg (toOrderBoundedOrderIso S)
    (toOrderBoundedOrderIso T) hx

/-- Greatest-lower-bound characterization of `(S ⊓ T) x` over decompositions `y + z = x`
(`0 ≤ y, z`) for `0 ≤ x`. -/
theorem isGLB_inf_apply (S T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    IsGLB {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊓ T) x) := by
  rw [← toOrderBoundedOrderIso_apply (S ⊓ T) x, OrderIso.map_inf]
  exact OrderBoundedLinearMap.isGLB_inf_apply (toOrderBoundedOrderIso S) (toOrderBoundedOrderIso T)
    hx

/-- **Riesz–Kantorovich meet formula**: for `0 ≤ x`,
`(S ⊓ T) x = sInf {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w}`. -/
theorem inf_apply_of_nonneg (S T : RegularOperator X Y) {x : X} (hx : 0 ≤ x) :
    (S ⊓ T) x = sInf {w : Y | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} := by
  rw [← toOrderBoundedOrderIso_apply (S ⊓ T) x, OrderIso.map_inf]
  exact OrderBoundedLinearMap.inf_apply_of_nonneg (toOrderBoundedOrderIso S)
    (toOrderBoundedOrderIso T) hx

/-- **Modulus domination**: `|T x| ≤ |T| |x|` for every `T : RegularOperator X Y` and `x : X`. -/
theorem abs_apply_le_abs_abs (T : RegularOperator X Y) (x : X) : |T x| ≤ |T| |x| := by
  rw [← toOrderBoundedOrderIso_apply |T| |x|, toOrderBounded_abs]
  exact OrderBoundedLinearMap.abs_apply_le_abs_abs (toOrderBoundedOrderIso T) x

/-- **Upward-directed supremum evaluation (`IsLUB` form)** on `RegularOperator X Y`. -/
theorem isLUB_csSup_apply_directed {𝒜 : Set (RegularOperator X Y)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : X} (hx : 0 ≤ x) :
    IsLUB ((fun T : RegularOperator X Y ↦ T x) '' 𝒜) ((sSup 𝒜) x) := by
  have hdir' : DirectedOn (· ≤ ·) (toOrderBoundedOrderIso '' 𝒜) := by
    rintro _ ⟨T₁, h1, rfl⟩ _ ⟨T₂, h2, rfl⟩; obtain ⟨T₃, h3, h13, h23⟩ := hdir T₁ h1 T₂ h2
    exact ⟨toOrderBoundedOrderIso T₃, ⟨T₃, h3, rfl⟩,
      toOrderBoundedOrderIso.monotone h13, toOrderBoundedOrderIso.monotone h23⟩
  have himg : (fun L : OrderBoundedLinearMap ℝ X Y ↦ L x) '' (toOrderBoundedOrderIso '' 𝒜) =
      (fun T : RegularOperator X Y ↦ T x) '' 𝒜 := by
    ext w; simp only [mem_image, exists_exists_and_eq_and, toOrderBoundedOrderIso_apply]
  rw [show (sSup 𝒜) x = (sSup (toOrderBoundedOrderIso '' 𝒜)) x from
    toOrderBoundedOrderIso_symm_apply _ x, ← himg]
  exact OrderBoundedLinearMap.isLUB_csSup_apply_directed
    (hne.image _) (toOrderBoundedOrderIso.monotone.map_bddAbove hbdd) hdir' hx

/-- **Upward-directed supremum evaluation (`sSup` form)** on `RegularOperator X Y`. -/
theorem csSup_apply_of_directed {𝒜 : Set (RegularOperator X Y)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : X} (hx : 0 ≤ x) :
    (sSup 𝒜) x = sSup ((fun T : RegularOperator X Y ↦ T x) '' 𝒜) :=
  ((isLUB_csSup_apply_directed hne hbdd hdir hx).csSup_eq (hne.image _)).symm

/-! #### The Regular Norm and Solid Banach Lattice Structure -/

/-- The *regular norm* `‖T‖ = ‖(|T| : RegularOperator X Y).toContinuousLinearMap‖`. -/
noncomputable instance instNorm : Norm (RegularOperator X Y) where
  norm T := ‖(|T| : RegularOperator X Y).toContinuousLinearMap‖

/-- Definitional formula for the regular norm: `‖T‖ = ‖|T|.toContinuousLinearMap‖`. -/
theorem norm_def (T : RegularOperator X Y) :
    ‖T‖ = ‖(|T| : RegularOperator X Y).toContinuousLinearMap‖ := rfl

/-- The operator norm of `T.toContinuousLinearMap` is bounded above by the regular norm `‖T‖`. -/
theorem opNorm_toContinuousLinearMap_le_norm (T : RegularOperator X Y) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ := by
  refine T.1.opNorm_le_bound (norm_nonneg (|T| : RegularOperator X Y).1) fun x ↦ ?_
  have hsolid : ‖T x‖ ≤ ‖(|T| : RegularOperator X Y).1 |x|‖ := HasSolidNorm.solid <|
    (abs_apply_le_abs_abs T x).trans_eq (abs_of_nonneg (abs_nonneg T (abs_nonneg x))).symm
  exact hsolid.trans (((|T| : RegularOperator X Y).1.le_opNorm |x|).trans_eq
    (by rw [norm_abs_eq_norm, norm_def]))

/-- For `0 ≤ T`, the regular norm coincides with `‖T.toContinuousLinearMap‖`. -/
theorem norm_eq_opNorm_of_nonneg {T : RegularOperator X Y} (hT : 0 ≤ T) :
    ‖T‖ = ‖T.toContinuousLinearMap‖ := by rw [norm_def, abs_of_nonneg hT]

omit [CompleteSpace X] [PosSMulMono ℝ Y] in
private lemma opNorm_le_opNorm_of_nonneg_of_le {A B : RegularOperator X Y}
    (hA : 0 ≤ A) (hAB : A ≤ B) : ‖A.toContinuousLinearMap‖ ≤ ‖B.toContinuousLinearMap‖ := by
  rw [ContinuousLinearMap.opNorm_eq_sSup_nonneg_closedBall A.1 hA]
  refine csSup_le (ContinuousLinearMap.nonempty_norm_image_nonneg_closedBall _) ?_
  rintro _ ⟨x, hx0, hx1, rfl⟩
  exact (norm_le_norm_of_nonneg_of_le (hA hx0) (hAB hx0)).trans
    ((B.1.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx1))

/-- `NormedAddCommGroup` structure on `RegularOperator X Y` under the regular norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RegularOperator X Y) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by simp [norm_def]
      add_le' := fun S T ↦ by
        exact (opNorm_le_opNorm_of_nonneg_of_le (abs_nonneg _) (abs_add_le S T)).trans
          (norm_add_le _ _)
      neg' := fun T ↦ by simp [norm_def]
      eq_zero_of_map_eq_zero' := fun T h0 ↦ ext fun x ↦ norm_eq_zero.mp <|
        le_antisymm ((T.1.le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right (opNorm_toContinuousLinearMap_le_norm T)
            (norm_nonneg x)).trans_eq (by rw [h0, zero_mul]))) (norm_nonneg (T x)) }

private lemma abs_smul_eq (c : ℝ) (T : RegularOperator X Y) : |c • T| = |c| • |T| := by
  have hnonneg : ∀ {a : ℝ}, 0 ≤ a → |a • T| = a • |T| := fun {a} ha ↦ by
    rcases ha.eq_or_lt with rfl | hapos
    · simp
    · simpa only [abs, OrderIso.smulRight_apply, smul_neg] using
        ((OrderIso.smulRight (β := RegularOperator X Y) hapos).map_sup T (-T)).symm
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hnonneg hc]
  · rw [abs_of_nonpos hc, show c • T = -((-c) • T) by simp, abs_neg, hnonneg (neg_nonneg.mpr hc)]

/-- `NormedSpace ℝ` structure on `RegularOperator X Y` under the regular norm. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (RegularOperator X Y) where
  norm_smul_le c T := by
    rw [norm_def, abs_smul_eq, toContinuousLinearMap_smul, norm_smul, Real.norm_eq_abs,
      abs_abs, ← Real.norm_eq_abs, ← norm_def]

/-- Solidity of the regular norm (`|S| ≤ |T| → ‖S‖ ≤ ‖T‖`) on `RegularOperator X Y`. -/
instance instHasSolidNorm : HasSolidNorm (RegularOperator X Y) where
  solid _ _ h := by exact opNorm_le_opNorm_of_nonneg_of_le (abs_nonneg _) h

private lemma completeSpace_of_summable_norm {G : Type*} [NormedAddCommGroup G]
    (hsum : ∀ v : ℕ → G, Summable (fun n ↦ ‖v n‖) → Summable v) : CompleteSpace G := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun _ ↦ by positivity) fun u hu ↦ ?_
  let v : ℕ → G := fun n ↦ match n with | 0 => u 0 | k + 1 => u (k + 1) - u k
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), v k = u n := fun n ↦ by
    induction n with
    | zero => simp [v]
    | succ k ih => rw [Finset.sum_range_succ, ih]; simp [v]
  have hv_shift : Summable (fun k ↦ ‖v (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ dist_eq_norm (u (k + 1)) (u k) ▸ (hu k (k + 1) k (Nat.le_succ k) le_rfl).le)
      summable_geometric_two
  have hv_sum : Summable v := hsum v ((summable_nat_add_iff 1).mp hv_shift)
  exact ⟨∑' k, v k,
    (hv_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ hpart n⟩

omit [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
  [ConditionallyCompleteLattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
private lemma tendsto_sum_eval_of_hasSum {F : ℕ → X →L[ℝ] Y} {L : X →L[ℝ] Y}
    (hF : HasSum F L) (x : X) :
    Tendsto (fun K ↦ ∑ k ∈ Finset.range K, F k x) atTop (𝓝 (L x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun K ↦ ‖(∑ k ∈ Finset.range K, F k) - L‖ * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hF.tendsto_sum_nat).mul_const ‖x‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hlim
  have heval : (∑ k ∈ Finset.range K, F k x) - L x = ((∑ k ∈ Finset.range K, F k) - L) x := by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [heval]; exact ((∑ k ∈ Finset.range K, F k) - L).le_opNorm x

/-- When both `X` and `Y` are Banach lattices with `Y` Dedekind complete, `RegularOperator X Y`
is complete under the regular norm (`CompleteSpace`). -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (RegularOperator X Y) := by
  refine completeSpace_of_summable_norm fun T hT_norm ↦ ?_
  have h_ord : OrderClosedTopology Y := orderClosedTopology_iff_isClosed_nonneg.mpr isClosed_nonneg
  have hcont_abs : Continuous (fun y : Y ↦ |y|) := continuous_id.sup continuous_neg
  have hs_clm : Summable (fun n ↦ (T n).toContinuousLinearMap) :=
    Summable.of_norm_bounded hT_norm fun n ↦ opNorm_toContinuousLinearMap_le_norm (T n)
  have hs_abs : Summable (fun n ↦ (|T n| : RegularOperator X Y).toContinuousLinearMap) :=
    Summable.of_norm_bounded hT_norm fun n ↦ (norm_def (T n)).le
  obtain ⟨T_lim, hT_lim⟩ : ∃ L, HasSum (fun n ↦ (T n).1) L := ⟨_, hs_clm.hasSum⟩
  have hex_R : ∀ N : ℕ, ∃ R, HasSum (fun k ↦ (T (k + N)).1) R :=
    fun N ↦ ⟨_, ((summable_nat_add_iff N).mpr hs_clm).hasSum⟩
  choose R_clm hR_sum using hex_R
  have hex_M : ∀ N : ℕ, ∃ M,
      HasSum (fun k ↦ (|T (k + N)| : RegularOperator X Y).1) M ∧ ‖M‖ ≤ ∑' k, ‖T (k + N)‖ :=
    fun N ↦ ⟨_, ((summable_nat_add_iff N).mpr hs_abs).hasSum,
      norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hT_norm)⟩
  choose M_clm hM_sum hM_norm using hex_M
  have hM_pos : ∀ N : ℕ, IsPositiveLinearMap (M_clm N) := fun N ↦
    (isPositiveLinearMap_iff _).mpr fun x hx ↦
      isClosed_nonneg.mem_of_tendsto (tendsto_sum_eval_of_hasSum (hM_sum N) x)
        (Eventually.of_forall fun K ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (T (k + N)) hx)
  have hRM_dom : ∀ (N : ℕ) (y : X), |R_clm N y| ≤ M_clm N |y| := fun N y ↦ by
    refine le_of_tendsto_of_tendsto
      ((hcont_abs.tendsto _).comp (tendsto_sum_eval_of_hasSum (hR_sum N) y))
      (tendsto_sum_eval_of_hasSum (hM_sum N) |y|) (Eventually.of_forall fun K ↦ ?_)
    induction K with
    | zero => simp
    | succ m ih =>
      dsimp only [Function.comp_apply] at ih ⊢; rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add ih (abs_apply_le_abs_abs (T (m + N)) y))
  have hR0 : R_clm 0 = T_lim := (hR_sum 0).unique (by simpa only [add_zero] using hT_lim)
  have hT_lim_reg : T_lim.IsRegular := ContinuousLinearMap.isRegular_iff_exists_pos_majorant.mpr
    ⟨M_clm 0, hM_pos 0, fun x hx ↦ by simpa only [hR0, abs_of_nonneg hx] using hRM_dom 0 x⟩
  obtain ⟨T_reg, hT_reg_clm⟩ : ∃ U : RegularOperator X Y, U.1 = T_lim := ⟨⟨T_lim, hT_lim_reg⟩, rfl⟩
  have htail_eq : ∀ N : ℕ, (T_reg - ∑ n ∈ Finset.range N, T n).1 = R_clm N := fun N ↦ by
    rw [toContinuousLinearMap_sub, hT_reg_clm, toContinuousLinearMap_sum]
    exact ((hasSum_nat_add_iff' N).mpr hT_lim).unique (hR_sum N)
  have htail_norm : ∀ N : ℕ, ‖(∑ n ∈ Finset.range N, T n) - T_reg‖ ≤ ∑' k, ‖T (k + N)‖ := fun N ↦ by
    rw [norm_sub_rev]
    obtain ⟨M_reg, hM_reg⟩ : ∃ V : RegularOperator X Y, V.1 = M_clm N :=
      ⟨⟨M_clm N, .of_isPositiveLinearMap (hM_pos N)⟩, rfl⟩
    have habs_le : |T_reg - ∑ n ∈ Finset.range N, T n| ≤ M_reg := fun x hx ↦ by
      refine (isLUB_abs_apply (T_reg - ∑ n ∈ Finset.range N, T n) hx).2 ?_
      rintro _ ⟨y, hyx, rfl⟩; dsimp only
      rw [show (T_reg - ∑ n ∈ Finset.range N, T n) y = R_clm N y from
        DFunLike.congr_fun (htail_eq N) y,
        show M_reg x = M_clm N x from DFunLike.congr_fun hM_reg x]
      exact (hRM_dom N y).trans ((hM_pos N).monotone hyx)
    have h1 := opNorm_le_opNorm_of_nonneg_of_le (abs_nonneg _) habs_le
    rw [hM_reg] at h1; exact h1.trans (hM_norm N)
  have htail_tendsto : Tendsto (fun N ↦ ∑' k, ‖T (k + N)‖) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := ∑' n, ‖T n‖)).sub hT_norm.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun N ↦ (eq_sub_of_add_eq' (hT_norm.sum_add_tsum_nat_add N)).symm
  exact ⟨T_reg, (hasSum_iff_tendsto_nat_of_summable_norm hT_norm).mpr <|
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) htail_norm htail_tendsto⟩

end KantorovichBanach

section KantorovichBanachAlgebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ConditionallyCompleteLattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

/-- **Modulus submultiplicativity** `|T * S| ≤ |T| * |S|` on `RegularOperator X X`. -/
theorem abs_mul_le (T S : RegularOperator X X) : |T * S| ≤ |T| * |S| := fun x hx ↦ by
  refine (isLUB_abs_apply (T * S) hx).2 ?_; rintro _ ⟨u, hux, rfl⟩
  calc |(T * S) u| = |T (S u)| := rfl
    _ ≤ |T| |S u| := abs_apply_le_abs_abs T (S u)
    _ ≤ |T| (|S| |u|) := monotone_of_nonneg (abs_nonneg T) (abs_apply_le_abs_abs S u)
    _ ≤ |T| (|S| x) := monotone_of_nonneg (abs_nonneg T) (monotone_of_nonneg (abs_nonneg S) hux)
    _ = (|T| * |S|) x := rfl

/-- **Regular-norm submultiplicativity** `‖T * S‖ ≤ ‖T‖ * ‖S‖` on `RegularOperator X X`. -/
theorem norm_mul_le (T S : RegularOperator X X) : ‖T * S‖ ≤ ‖T‖ * ‖S‖ := by
  have h1 : ‖T * S‖ ≤ ‖|T| * |S|‖ :=
    opNorm_le_opNorm_of_nonneg_of_le (abs_nonneg _)
      ((abs_mul_le T S).trans_eq (abs_of_nonneg (mul_nonneg (abs_nonneg T) (abs_nonneg S))).symm)
  rw [norm_eq_opNorm_of_nonneg (mul_nonneg (abs_nonneg T) (abs_nonneg S)),
    toContinuousLinearMap_mul] at h1
  exact h1.trans ((|T| : RegularOperator X X).1.opNorm_comp_le (|S| : RegularOperator X X).1)

/-- `NormedRing` structure on `RegularOperator X X` under the regular norm. -/
noncomputable instance instNormedRing : NormedRing (RegularOperator X X) where
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le := norm_mul_le

/-- `NormedAlgebra ℝ` structure on `RegularOperator X X` under the regular norm. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ (RegularOperator X X) where
  norm_smul_le := norm_smul_le

/-- When `X` is nontrivial, `1 : RegularOperator X X` has regular norm `1`. -/
instance instNormOneClass [Nontrivial X] : NormOneClass (RegularOperator X X) where
  norm_one := by rw [norm_eq_opNorm_of_nonneg one_nonneg, toContinuousLinearMap_one, norm_one]

/-- On a Dedekind complete real Banach lattice `X`, `RegularOperator X X` is a lattice-ordered ring
under operator composition (`0 ≤ T → 0 ≤ S → 0 ≤ T * S`). -/
instance instIsLatticeOrderedRing :
    BanachLatticeAlgebra.IsLatticeOrderedRing (RegularOperator X X) where
  mul_nonneg _ _ hT hS := RegularOperator.mul_nonneg hT hS

end KantorovichBanachAlgebra
end RegularOperator
end BanachLatticeAlgebra

/-! ### Section 3: Band Projections and Their Boolean Algebra -/

namespace VectorLattice

section BandProjCLM
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Canonical contractive continuous linear band projection `P_B : X →L[ℝ] X` onto a projection
band `B` of a real normed Riesz space `X`. -/
noncomputable def bandProjCLM (B : Submodule ℝ X) (hB : IsProjectionBand B) : X →L[ℝ] X :=
  (bandProj B hB).mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact HasSolidNorm.solid (isFragment_bandProj B hB x).abs_le

/-- Definitional unfolding of `VectorLattice.bandProjCLM`. -/
theorem bandProjCLM_def (B : Submodule ℝ X) (hB : IsProjectionBand B) :
    bandProjCLM B hB = (bandProj B hB).mkContinuous 1 (fun x ↦ by
      rw [one_mul]; exact HasSolidNorm.solid (isFragment_bandProj B hB x).abs_le) := rfl

@[simp, grind =] theorem bandProjCLM_apply (B : Submodule ℝ X) (hB : IsProjectionBand B) (x : X) :
    bandProjCLM B hB x = bandProj B hB x := rfl

@[simp, grind =] theorem toLinearMap_bandProjCLM (B : Submodule ℝ X) (hB : IsProjectionBand B) :
    (bandProjCLM B hB : X →ₗ[ℝ] X) = bandProj B hB := rfl

/-- Every band projection on a normed Riesz space has operator norm at most `1`. -/
theorem opNorm_bandProjCLM_le_one (B : Submodule ℝ X) (hB : IsProjectionBand B) :
    ‖bandProjCLM B hB‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

end BandProjCLM
end VectorLattice

namespace ContinuousLinearMap

section BandProjection
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]

/-- A continuous linear operator `P : X →L[ℝ] X` on a real normed Riesz space `X` is a
*band projection* if `P = VectorLattice.bandProjCLM B hB` for some projection band `B ≤ X`. -/
def IsBandProjection (P : X →L[ℝ] X) : Prop :=
  ∃ (B : Submodule ℝ X) (hB : VectorLattice.IsProjectionBand B), P = VectorLattice.bandProjCLM B hB

/-- Definitional unfolding of `ContinuousLinearMap.IsBandProjection`. -/
theorem isBandProjection_def (P : X →L[ℝ] X) :
    P.IsBandProjection = (∃ (B : Submodule ℝ X) (hB : VectorLattice.IsProjectionBand B),
      P = VectorLattice.bandProjCLM B hB) := rfl

@[simp, grind =] theorem isBandProjection_iff {P : X →L[ℝ] X} :
    P.IsBandProjection ↔ ∃ (B : Submodule ℝ X) (hB : VectorLattice.IsProjectionBand B),
      P = VectorLattice.bandProjCLM B hB := Iff.rfl

/-- `VectorLattice.bandProjCLM B hB` is a band projection. -/
theorem isBandProjection_bandProjCLM (B : Submodule ℝ X) (hB : VectorLattice.IsProjectionBand B) :
    (VectorLattice.bandProjCLM B hB).IsBandProjection := ⟨B, hB, rfl⟩

/-- **Algebraic–order characterization of band projections**: `P : X →L[ℝ] X` is a band projection
iff `P * P = P` and `0 ≤ P x ∧ P x ≤ x` for every `0 ≤ x` in `X`. -/
theorem isBandProjection_iff_idem_and_le {P : X →L[ℝ] X} :
    P.IsBandProjection ↔ P * P = P ∧ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ P x ∧ P x ≤ x := by
  refine ⟨?_, fun ⟨hP_idem, hP_le⟩ ↦ ?_⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨by ext x; exact VectorLattice.bandProj_idem B hB x,
      fun _ hx ↦ ⟨VectorLattice.bandProj_nonneg B hB hx, VectorLattice.bandProj_le B hB hx⟩⟩
  · let Q : X →L[ℝ] X := 1 - P
    let B : Submodule ℝ X := LinearMap.range P.toLinearMap
    have hP_pos : IsPositiveLinearMap P := (isPositiveLinearMap_iff _).mpr fun _ hx ↦ (hP_le hx).1
    have hQ_le : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ Q x ∧ Q x ≤ x := fun x hx ↦
      ⟨sub_nonneg.mpr (hP_le hx).2, sub_le_self x (hP_le hx).1⟩
    have hQ_pos : IsPositiveLinearMap Q := (isPositiveLinearMap_iff _).mpr fun _ hx ↦ (hQ_le hx).1
    have hPQ : ∀ w : X, P (Q w) = 0 := fun w ↦ by
      change P (w - P w) = 0; rw [map_sub, ← mul_apply_eq_comp, hP_idem, sub_self]
    have hQP : ∀ w : X, Q (P w) = 0 := fun w ↦ by
      change P w - P (P w) = 0; rw [← mul_apply_eq_comp, hP_idem, sub_self]
    have habs_P : ∀ z : X, |P z| ≤ P |z| := fun z ↦
      sup_le (hP_pos.monotone (le_abs_self z)) (map_neg P z ▸ hP_pos.monotone (neg_le_abs z))
    have habs_Q : ∀ z : X, |Q z| ≤ Q |z| := fun z ↦
      sup_le (hQ_pos.monotone (le_abs_self z)) (map_neg Q z ▸ hQ_pos.monotone (neg_le_abs z))
    have hdisj : ∀ x : X, Q x ∈ VectorLattice.disjointComplement (B : Set X) := by
      rintro x _ ⟨z, rfl⟩; let w : X := Q |x| ⊓ P |z|
      have hw0 : 0 ≤ w := le_inf (hQ_le (abs_nonneg x)).1 (hP_le (abs_nonneg z)).1
      have hPw0 : P w = 0 :=
        le_antisymm ((hP_pos.monotone inf_le_left).trans_eq (hPQ |x|)) (hP_le hw0).1
      have hQw0 : Q w = 0 :=
        le_antisymm ((hQ_pos.monotone inf_le_right).trans_eq (hQP |z|)) (hQ_le hw0).1
      have hw_eq : w = 0 := by
        calc w = P w + Q w := by change w = P w + (w - P w); abel
          _ = 0 := by rw [hPw0, hQw0, add_zero]
      rw [VectorLattice.disjoint_iff]
      exact le_antisymm ((inf_le_inf (habs_Q x) (habs_P z)).trans_eq hw_eq)
        (le_inf (abs_nonneg _) (abs_nonneg _))
    have hB : VectorLattice.IsProjectionBand B :=
      VectorLattice.isProjectionBand_of_decomp_nonneg fun x _ ↦
        ⟨P x, ⟨x, rfl⟩, Q x, hdisj x, by change x = P x + (x - P x); abel⟩
    exact ⟨B, hB, ContinuousLinearMap.ext fun x ↦ (VectorLattice.bandProj_eq_of_decomp hB
      ⟨x, rfl⟩ (hdisj x) (by change x = P x + (x - P x); abel)).symm⟩

/-- Every band projection is idempotent (`P * P = P`). -/
theorem IsBandProjection.mul_self_eq {P : X →L[ℝ] X} (hP : P.IsBandProjection) : P * P = P :=
  (isBandProjection_iff_idem_and_le.mp hP).1

/-- Every band projection is a positive linear operator. -/
theorem IsBandProjection.isPositiveLinearMap {P : X →L[ℝ] X} (hP : P.IsBandProjection) :
    IsPositiveLinearMap P :=
  (isPositiveLinearMap_iff _).mpr fun _ hx ↦ ((isBandProjection_iff_idem_and_le.mp hP).2 hx).1

/-- Every band projection is dominated by the identity on `{x : X | 0 ≤ x}`. -/
theorem IsBandProjection.apply_le {P : X →L[ℝ] X} (hP : P.IsBandProjection) {x : X} (hx : 0 ≤ x) :
    P x ≤ x := ((isBandProjection_iff_idem_and_le.mp hP).2 hx).2

/-- Every band projection is a regular continuous linear operator. -/
theorem IsBandProjection.isRegular {P : X →L[ℝ] X} (hP : P.IsBandProjection) : P.IsRegular :=
  .of_isPositiveLinearMap hP.isPositiveLinearMap

/-- `0 : X →L[ℝ] X` is a band projection. -/
theorem isBandProjection_zero : (0 : X →L[ℝ] X).IsBandProjection :=
  isBandProjection_iff_idem_and_le.mpr ⟨mul_zero 0, fun _ hx ↦ ⟨le_rfl, hx⟩⟩

/-- `1 : X →L[ℝ] X` is a band projection. -/
theorem isBandProjection_one : (1 : X →L[ℝ] X).IsBandProjection :=
  isBandProjection_iff_idem_and_le.mpr ⟨mul_one 1, fun _ hx ↦ ⟨hx, le_rfl⟩⟩

/-- If `P` is a band projection, then `1 - P` is a band projection. -/
theorem IsBandProjection.one_sub {P : X →L[ℝ] X} (hP : P.IsBandProjection) :
    (1 - P).IsBandProjection := by
  refine isBandProjection_iff_idem_and_le.mpr ⟨?_, fun x hx ↦
    ⟨sub_nonneg.mpr (hP.apply_le hx), sub_le_self x (hP.isPositiveLinearMap hx)⟩⟩
  rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, hP.mul_self_eq, sub_self, sub_zero]

/-- Any two band projections on a real normed Riesz space commute (`P₁ * P₂ = P₂ * P₁`). -/
theorem IsBandProjection.commute {P₁ P₂ : X →L[ℝ] X}
    (h₁ : P₁.IsBandProjection) (h₂ : P₂.IsBandProjection) : P₁ * P₂ = P₂ * P₁ := by
  have haux : ∀ {A B : X →L[ℝ] X}, A.IsBandProjection → B.IsBandProjection →
      A * B = B * A * B := fun {A B} hA hB ↦ by
    have hzero_pos : ∀ ⦃x : X⦄, 0 ≤ x → ((1 - B) * A * B) x = 0 := fun x hx ↦ by
      have hBx0 : 0 ≤ B x := hB.isPositiveLinearMap hx
      have h0 : 0 ≤ (1 - B) (A (B x)) :=
        hB.one_sub.isPositiveLinearMap (hA.isPositiveLinearMap hBx0)
      have hle : (1 - B) (A (B x)) ≤ 0 := by
        calc (1 - B) (A (B x)) ≤ (1 - B) (B x) :=
              hB.one_sub.isPositiveLinearMap.monotone (hA.apply_le hBx0)
          _ = B x - (B * B) x := by change B x - B (B x) = B x - (B * B) x; rfl
          _ = 0 := by rw [hB.mul_self_eq, sub_self]
      exact le_antisymm hle h0
    have hzero : (1 - B) * A * B = 0 := by
      ext x; rw [← posPart_sub_negPart x, map_sub, hzero_pos (posPart_nonneg x),
        hzero_pos (negPart_nonneg x), sub_self, zero_apply]
    rw [sub_mul, one_mul, sub_mul] at hzero; exact sub_eq_zero.mp hzero
  have h12 : P₁ * P₂ = P₂ * P₁ * P₂ := haux h₁ h₂
  have h12c : P₁ * (1 - P₂) = (1 - P₂) * P₁ * (1 - P₂) := haux h₁ h₂.one_sub
  have hP₂c : P₂ * (1 - P₂) = 0 := by rw [mul_sub, mul_one, h₂.mul_self_eq, sub_self]
  have h21 : P₂ * P₁ - P₂ * P₁ * P₂ = 0 := by
    calc P₂ * P₁ - P₂ * P₁ * P₂ = P₂ * (P₁ * (1 - P₂)) := by
          rw [mul_sub, mul_one, mul_sub, mul_assoc]
      _ = P₂ * ((1 - P₂) * P₁ * (1 - P₂)) := by rw [h12c]
      _ = (P₂ * (1 - P₂)) * (P₁ * (1 - P₂)) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂c, zero_mul]
  exact h12.trans (sub_eq_zero.mp h21).symm

/-- The product `P₁ * P₂` of two band projections is a band projection. -/
theorem IsBandProjection.mul {P₁ P₂ : X →L[ℝ] X}
    (h₁ : P₁.IsBandProjection) (h₂ : P₂.IsBandProjection) : (P₁ * P₂).IsBandProjection := by
  refine isBandProjection_iff_idem_and_le.mpr ⟨?_, fun x hx ↦
    ⟨h₁.isPositiveLinearMap (h₂.isPositiveLinearMap hx),
      (h₁.apply_le (h₂.isPositiveLinearMap hx)).trans (h₂.apply_le hx)⟩⟩
  calc (P₁ * P₂) * (P₁ * P₂) = P₁ * (P₂ * P₁) * P₂ := by simp only [mul_assoc]
    _ = (P₁ * P₁) * (P₂ * P₂) := by rw [h₂.commute h₁]; simp only [mul_assoc]
    _ = P₁ * P₂ := by rw [h₁.mul_self_eq, h₂.mul_self_eq]

/-- For band projections `P₁, P₂`, `P₁ + P₂ - P₁ * P₂` is a band projection. -/
theorem IsBandProjection.add_sub_mul {P₁ P₂ : X →L[ℝ] X}
    (h₁ : P₁.IsBandProjection) (h₂ : P₂.IsBandProjection) :
    (P₁ + P₂ - P₁ * P₂).IsBandProjection := by
  have heq : P₁ + P₂ - P₁ * P₂ = 1 - (1 - P₁) * (1 - P₂) := by
    ext x; simp only [sub_apply, add_apply, one_apply_eq_self, mul_apply_eq_comp, map_sub]; abel
  exact heq ▸ (h₁.one_sub.mul h₂.one_sub).one_sub

end BandProjection
end ContinuousLinearMap

namespace BanachLatticeAlgebra

/-! ### Bundled Boolean Algebra `BandProjection X` -/

/-- Bundled band projections on a real normed Riesz space `X`. -/
structure BandProjection (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] where
  /-- Underlying continuous `ℝ`-linear operator. -/
  toContinuousLinearMap : X →L[ℝ] X
  /-- Proof that `toContinuousLinearMap` is a band projection. -/
  isBandProjection' : toContinuousLinearMap.IsBandProjection

namespace BandProjection

section BooleanAlgebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Function-like coercion for bundled band projections. -/
instance instFunLike : FunLike (BandProjection X) X X where
  coe P := P.toContinuousLinearMap
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr; exact DFunLike.coe_injective h

/-- `BandProjection X` is a `ContinuousLinearMapClass`. -/
instance instContinuousLinearMapClass : ContinuousLinearMapClass (BandProjection X) ℝ X X where
  map_add P := map_add P.toContinuousLinearMap
  map_smulₛₗ P := P.toContinuousLinearMap.map_smul'
  map_continuous P := P.toContinuousLinearMap.cont

/-- Pointwise extensionality for bundled band projections. -/
@[ext] theorem ext {P₁ P₂ : BandProjection X} (h : ∀ x, P₁ x = P₂ x) : P₁ = P₂ :=
  DFunLike.ext P₁ P₂ h

@[simp, grind =] lemma coe_toContinuousLinearMap (P : BandProjection X) :
    ⇑P.toContinuousLinearMap = P := rfl

@[simp, grind =] lemma mk_apply (P : X →L[ℝ] X) (hP : P.IsBandProjection) (x : X) :
    mk P hP x = P x := rfl

@[simp, grind =] lemma toContinuousLinearMap_inj {P₁ P₂ : BandProjection X} :
    P₁.toContinuousLinearMap = P₂.toContinuousLinearMap ↔ P₁ = P₂ :=
  ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, congr_arg toContinuousLinearMap⟩

/-- Underlying continuous linear map of `P : BandProjection X` satisfies `IsBandProjection`. -/
theorem isBandProjection (P : BandProjection X) : P.toContinuousLinearMap.IsBandProjection :=
  P.isBandProjection'

/-- Positive-cone partial order `P₁ ≤ P₂ ↔ ∀ ⦃x : X⦄, 0 ≤ x → P₁ x ≤ P₂ x` on `BandProjection X`.
-/
instance instPartialOrder : PartialOrder (BandProjection X) where
  le P₁ P₂ := ∀ ⦃x : X⦄, 0 ≤ x → P₁ x ≤ P₂ x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 _ hx := (h1 hx).trans (h2 hx)
  le_antisymm P₁ P₂ h1 h2 := ext fun x ↦ by
    rw [← posPart_sub_negPart x, map_sub, map_sub,
      le_antisymm (h1 (posPart_nonneg x)) (h2 (posPart_nonneg x)),
      le_antisymm (h1 (negPart_nonneg x)) (h2 (negPart_nonneg x))]

/-- Positive-cone order characterization on `BandProjection X`. -/
@[grind =] theorem le_iff {P₁ P₂ : BandProjection X} : P₁ ≤ P₂ ↔ ∀ ⦃x : X⦄, 0 ≤ x → P₁ x ≤ P₂ x :=
  Iff.rfl

/-- Bottom band projection `⊥ = 0`. -/
instance instBot : Bot (BandProjection X) := ⟨⟨0, ContinuousLinearMap.isBandProjection_zero⟩⟩

/-- Top band projection `⊤ = 1`. -/
instance instTop : Top (BandProjection X) := ⟨⟨1, ContinuousLinearMap.isBandProjection_one⟩⟩

/-- Complement band projection `Pᶜ = 1 - P`. -/
instance instCompl : Compl (BandProjection X) := ⟨fun P ↦ ⟨1 - P.1, P.2.one_sub⟩⟩

/-- Binary join `P₁ ⊔ P₂ = P₁ + P₂ - P₁ * P₂` on `BandProjection X`. -/
instance instMax : Max (BandProjection X) := ⟨fun P₁ P₂ ↦ ⟨P₁.1 + P₂.1 - P₁.1 * P₂.1,
  P₁.2.add_sub_mul P₂.2⟩⟩

/-- Binary meet `P₁ ⊓ P₂ = P₁ * P₂` on `BandProjection X`. -/
instance instMin : Min (BandProjection X) := ⟨fun P₁ P₂ ↦ ⟨P₁.1 * P₂.1, P₁.2.mul P₂.2⟩⟩

/-- `BandProjection X` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (BandProjection X) := ⟨⊥⟩

@[simp, grind =] lemma toContinuousLinearMap_bot :
    (⊥ : BandProjection X).toContinuousLinearMap = 0 := rfl

@[simp, grind =] lemma toContinuousLinearMap_top :
    (⊤ : BandProjection X).toContinuousLinearMap = 1 := rfl

@[simp, grind =] lemma toContinuousLinearMap_compl (P : BandProjection X) :
    Pᶜ.toContinuousLinearMap = 1 - P.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_inf (P₁ P₂ : BandProjection X) :
    (P₁ ⊓ P₂).toContinuousLinearMap = P₁.toContinuousLinearMap * P₂.toContinuousLinearMap := rfl

@[simp, grind =] lemma toContinuousLinearMap_sup (P₁ P₂ : BandProjection X) :
    (P₁ ⊔ P₂).toContinuousLinearMap = P₁.1 + P₂.1 - P₁.1 * P₂.1 := rfl

@[simp, grind =] lemma bot_apply (x : X) : (⊥ : BandProjection X) x = 0 := rfl

@[simp, grind =] lemma top_apply (x : X) : (⊤ : BandProjection X) x = x := rfl

@[simp, grind =] lemma compl_apply (P : BandProjection X) (x : X) : Pᶜ x = x - P x := rfl

@[simp, grind =] lemma inf_apply (P₁ P₂ : BandProjection X) (x : X) : (P₁ ⊓ P₂) x = P₁ (P₂ x) := rfl

@[simp, grind =] lemma sup_apply (P₁ P₂ : BandProjection X) (x : X) :
    (P₁ ⊔ P₂) x = P₁ x + P₂ x - P₁ (P₂ x) := rfl

private lemma apply_idem (P : BandProjection X) (x : X) : P (P x) = P x :=
  DFunLike.congr_fun P.2.mul_self_eq x

private lemma apply_comm (P₁ P₂ : BandProjection X) (x : X) : P₁ (P₂ x) = P₂ (P₁ x) :=
  DFunLike.congr_fun (P₁.2.commute P₂.2) x

private lemma inf_le_left' (P₁ P₂ : BandProjection X) : P₁ ⊓ P₂ ≤ P₁ :=
  fun _ hx ↦ P₁.2.isPositiveLinearMap.monotone (P₂.2.apply_le hx)

private lemma inf_le_right' (P₁ P₂ : BandProjection X) : P₁ ⊓ P₂ ≤ P₂ :=
  fun _ hx ↦ P₁.2.apply_le (P₂.2.isPositiveLinearMap hx)

private lemma le_inf' {P₁ P₂ P₃ : BandProjection X} (h1 : P₁ ≤ P₂) (h2 : P₁ ≤ P₃) :
    P₁ ≤ P₂ ⊓ P₃ := fun x hx ↦ by
  calc P₁ x = P₁ (P₁ x) := (apply_idem P₁ x).symm
    _ ≤ P₃ (P₁ x) := h2 (P₁.2.isPositiveLinearMap hx)
    _ = P₁ (P₃ x) := apply_comm P₃ P₁ x
    _ ≤ P₂ (P₃ x) := h1 (P₃.2.isPositiveLinearMap hx)

private lemma compl_compl' (P : BandProjection X) : Pᶜᶜ = P := by
  ext x; simp only [compl_apply, sub_sub_cancel]

private lemma compl_le_compl_iff {P₁ P₂ : BandProjection X} : P₂ᶜ ≤ P₁ᶜ ↔ P₁ ≤ P₂ :=
  ⟨fun h _ hx ↦ (sub_le_sub_iff_left _).mp (h hx), fun h _ hx ↦ sub_le_sub_left (h hx) _⟩

private lemma sup_eq_compl_inf_compl (P₁ P₂ : BandProjection X) : P₁ ⊔ P₂ = (P₁ᶜ ⊓ P₂ᶜ)ᶜ := by
  ext x; simp only [sup_apply, compl_apply, inf_apply, map_sub]; abel

/-- **Boolean algebra structure on `BandProjection X`**: minimum `0`, maximum `1`, complement
`1 - P`, join `P₁ + P₂ - P₁ * P₂`, and meet `P₁ * P₂`. -/
instance instBooleanAlgebra : BooleanAlgebra (BandProjection X) where
  sup := (· ⊔ ·)
  le_sup_left P₁ P₂ := by
    rw [sup_eq_compl_inf_compl, ← compl_le_compl_iff, compl_compl']; exact inf_le_left' P₁ᶜ P₂ᶜ
  le_sup_right P₁ P₂ := by
    rw [sup_eq_compl_inf_compl, ← compl_le_compl_iff, compl_compl']; exact inf_le_right' P₁ᶜ P₂ᶜ
  sup_le P₁ P₂ P₃ h1 h2 := by
    rw [sup_eq_compl_inf_compl, ← compl_le_compl_iff, compl_compl']
    exact le_inf' (compl_le_compl_iff.mpr h1) (compl_le_compl_iff.mpr h2)
  inf := (· ⊓ ·)
  inf_le_left := by exact inf_le_left'
  inf_le_right := by exact inf_le_right'
  le_inf _ _ _ := by exact le_inf'
  le_sup_inf P₁ P₂ P₃ := by
    have heq : (P₁ ⊔ P₂) ⊓ (P₁ ⊔ P₃) = P₁ ⊔ (P₂ ⊓ P₃) := by
      ext x
      have hPz : ∀ w : X, P₁ (P₁ᶜ w) = 0 := fun w ↦ by
        simp only [compl_apply, map_sub, apply_idem, sub_self]
      have hsup_y : ∀ Q : BandProjection X, (P₁ ⊔ Q) (P₁ x) = P₁ x := fun Q ↦ by
        rw [sup_apply, apply_idem, ← apply_comm P₁ Q, apply_idem, add_sub_cancel_right]
      have hsup_z : ∀ Q : BandProjection X, ∀ w : X, P₁ w = 0 → (P₁ ⊔ Q) w = Q w :=
        fun Q w hw ↦ by rw [sup_apply, hw, apply_comm P₁ Q, hw, map_zero, zero_add, sub_zero]
      have hdecomp : x = P₁ x + P₁ᶜ x := by simp only [compl_apply]; abel
      conv_lhs => rw [hdecomp, map_add]
      conv_rhs => rw [hdecomp, map_add]
      rw [inf_apply, hsup_y P₃, hsup_y P₂, hsup_y (P₂ ⊓ P₃), inf_apply,
        hsup_z P₃ (P₁ᶜ x) (hPz x), hsup_z P₂ (P₃ (P₁ᶜ x)) (by rw [apply_comm, hPz, map_zero]),
        hsup_z (P₂ ⊓ P₃) (P₁ᶜ x) (hPz x), inf_apply]
    exact heq.le
  compl := Compl.compl
  top := ⊤
  bot := ⊥
  inf_compl_le_bot P _ _ := by
    simp only [inf_apply, compl_apply, map_sub, apply_idem, sub_self]; rfl
  top_le_sup_compl P x _ := by
    simp only [sup_apply, compl_apply, map_sub, apply_idem, sub_self, sub_zero, top_apply]
    exact (add_sub_cancel _ _).ge
  le_top P _ hx := P.2.apply_le hx
  bot_le P _ hx := P.2.isPositiveLinearMap hx
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Canonical embedding of `BandProjection X` into `RegularOperator X X`. -/
def toRegularOperator (P : BandProjection X) : RegularOperator X X := ⟨P.1, P.2.isRegular⟩

/-- Definitional unfolding of `BandProjection.toRegularOperator`. -/
theorem toRegularOperator_def (P : BandProjection X) :
    P.toRegularOperator = ⟨P.1, P.2.isRegular⟩ := rfl

@[simp, grind =] theorem toRegularOperator_apply (P : BandProjection X) (x : X) :
    P.toRegularOperator x = P x := rfl

@[simp, grind =] theorem toContinuousLinearMap_toRegularOperator (P : BandProjection X) :
    P.toRegularOperator.toContinuousLinearMap = P.toContinuousLinearMap := rfl

/-- `BandProjection.toRegularOperator` is injective. -/
theorem toRegularOperator_injective : Function.Injective (toRegularOperator (X := X)) :=
  fun _ _ h ↦ toContinuousLinearMap_inj.mp (congr_arg RegularOperator.toContinuousLinearMap h)

/-- `BandProjection.toRegularOperator` reflects and preserves the positive-cone order. -/
@[simp, grind =] theorem toRegularOperator_le_iff {P₁ P₂ : BandProjection X} :
    P₁.toRegularOperator ≤ P₂.toRegularOperator ↔ P₁ ≤ P₂ := Iff.rfl

@[simp, grind =] theorem toRegularOperator_bot : (⊥ : BandProjection X).toRegularOperator = 0 := rfl

@[simp, grind =] theorem toRegularOperator_top : (⊤ : BandProjection X).toRegularOperator = 1 := rfl

@[simp, grind =] theorem toRegularOperator_compl (P : BandProjection X) :
    Pᶜ.toRegularOperator = 1 - P.toRegularOperator := rfl

@[simp, grind =] theorem toRegularOperator_mul (P₁ P₂ : BandProjection X) :
    P₁.toRegularOperator * P₂.toRegularOperator = (P₁ ⊓ P₂).toRegularOperator := rfl

end BooleanAlgebra
end BandProjection

namespace RegularOperator

section BandProjection
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]

/-- A regular operator `P : RegularOperator X X` is a *band projection* if its underlying
continuous linear map satisfies `ContinuousLinearMap.IsBandProjection`. -/
def IsBandProjection (P : RegularOperator X X) : Prop := P.toContinuousLinearMap.IsBandProjection

/-- Definitional unfolding of `RegularOperator.IsBandProjection`. -/
theorem isBandProjection_def (P : RegularOperator X X) :
    P.IsBandProjection = P.toContinuousLinearMap.IsBandProjection := rfl

@[simp, grind =] theorem isBandProjection_iff {P : RegularOperator X X} :
    P.IsBandProjection ↔ P.toContinuousLinearMap.IsBandProjection := Iff.rfl

/-- **Algebraic–order characterization in `RegularOperator X X`**: `P` is a band projection iff
`P * P = P`, `0 ≤ P`, and `P ≤ 1`. -/
theorem isBandProjection_iff_idem_and_le {P : RegularOperator X X} :
    P.IsBandProjection ↔ P * P = P ∧ 0 ≤ P ∧ P ≤ 1 := by
  rw [isBandProjection_iff, ContinuousLinearMap.isBandProjection_iff_idem_and_le,
    ← toContinuousLinearMap_inj, toContinuousLinearMap_mul, nonneg_iff, le_iff]
  exact ⟨fun ⟨hidem, h⟩ ↦ ⟨hidem, fun _ hx ↦ (h hx).1, fun _ hx ↦ (h hx).2⟩,
    fun ⟨hidem, h0, h1⟩ ↦ ⟨hidem, fun _ hx ↦ ⟨h0 hx, h1 hx⟩⟩⟩

end BandProjection
end RegularOperator

namespace BandProjection

section KantorovichCompatibility
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ConditionallyCompleteLattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

/-- On a Dedekind complete Banach lattice `X`, the Boolean meet `P₁ ⊓ P₂ = P₁ * P₂` of band
projections coincides with their Riesz–Kantorovich meet in `RegularOperator X X`. -/
theorem toRegularOperator_inf (P₁ P₂ : BandProjection X) :
    (P₁ ⊓ P₂).toRegularOperator = P₁.toRegularOperator ⊓ P₂.toRegularOperator := by
  refine le_antisymm
    (le_inf (toRegularOperator_le_iff.mpr inf_le_left) (toRegularOperator_le_iff.mpr inf_le_right))
    fun x hx ↦ (RegularOperator.isGLB_inf_apply P₁.toRegularOperator P₂.toRegularOperator hx).1 ?_
  refine ⟨P₁ᶜ x, P₁ x, P₁ᶜ.2.isPositiveLinearMap hx, P₁.2.isPositiveLinearMap hx,
    by simp [compl_apply], ?_⟩
  simp only [toRegularOperator_apply, compl_apply, map_sub, apply_idem, sub_self, zero_add,
    apply_comm P₂ P₁, inf_apply]

/-- On a Dedekind complete Banach lattice `X`, the Boolean join `P₁ ⊔ P₂ = P₁ + P₂ - P₁ * P₂` of
band projections coincides with their Riesz–Kantorovich join in `RegularOperator X X`. -/
theorem toRegularOperator_sup (P₁ P₂ : BandProjection X) :
    (P₁ ⊔ P₂).toRegularOperator = P₁.toRegularOperator ⊔ P₂.toRegularOperator := by
  have hexp : (P₁ ⊔ P₂).toRegularOperator =
      P₁.toRegularOperator + P₂.toRegularOperator - (P₁ ⊓ P₂).toRegularOperator := by
    ext x; simp only [toRegularOperator_apply, sup_apply, sub_apply, add_apply, inf_apply]
  rw [hexp, toRegularOperator_inf]
  exact (eq_sub_of_add_eq (add_comm (P₁.toRegularOperator ⊓ P₂.toRegularOperator) _ ▸
    inf_add_sup P₁.toRegularOperator P₂.toRegularOperator)).symm

end KantorovichCompatibility

/-! ### Section 4: Concrete Non-Vacuity and Separation Witnesses on `Fin 2 → ℝ` -/

section NonVacuity

/-- Coordinate projection `f ↦ (fun j ↦ if j = i then f i else 0)` on `Fin 2 → ℝ`. -/
noncomputable def finTwoCoordBandProj (i : Fin 2) : BandProjection (Fin 2 → ℝ) where
  toContinuousLinearMap :=
    ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.proj i else 0
  isBandProjection' := by
    rw [ContinuousLinearMap.isBandProjection_iff_idem_and_le]
    refine ⟨by ext f j; by_cases hj : j = i <;> simp [hj], fun f hf ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · by_cases hj : j = i
      · simpa [hj] using hf i
      · simp [hj]
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using hf j

@[simp] lemma finTwoCoordBandProj_apply (i j : Fin 2) (f : Fin 2 → ℝ) :
    finTwoCoordBandProj i f j = if j = i then f i else 0 := by
  change (if j = i then ContinuousLinearMap.proj (R := ℝ) i else 0) f = _
  by_cases hj : j = i <;> simp [hj]

/-- Non-vacuity of proper nontrivial band projections on `Fin 2 → ℝ`. -/
theorem finTwoCoordBandProj_nontrivial :
    finTwoCoordBandProj 0 ≠ ⊥ ∧ finTwoCoordBandProj 0 ≠ ⊤ ∧
      (finTwoCoordBandProj 0)ᶜ = finTwoCoordBandProj 1 ∧
      finTwoCoordBandProj 0 ⊓ finTwoCoordBandProj 1 = ⊥ ∧
      finTwoCoordBandProj 0 ⊔ finTwoCoordBandProj 1 = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, ?_⟩
  · have h1 := congr_fun (congr_arg (fun P : BandProjection (Fin 2 → ℝ) ↦ P ![1, 0]) h) 0
    simp at h1
  · have h1 := congr_fun (congr_arg (fun P : BandProjection (Fin 2 → ℝ) ↦ P ![0, 1]) h) 1
    simp at h1
  · ext f j; fin_cases j <;> simp
  · ext f j; fin_cases j <;> simp
  · ext f j; fin_cases j <;> simp

end NonVacuity
end BandProjection

namespace RegularOperator
section NonVacuity

/-- Signed diagonal operator `f ↦ ![f 0, -f 1]` on `Fin 2 → ℝ` as a bundled `RegularOperator`. -/
noncomputable def finTwoSignedDiag : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  (BandProjection.finTwoCoordBandProj 0).toRegularOperator -
    (BandProjection.finTwoCoordBandProj 1).toRegularOperator

/-- Non-vacuity of non-positive regular operators, Riesz–Kantorovich modulus, and regular norm. -/
theorem finTwoSignedDiag_abs_and_norm :
    ¬ IsPositiveLinearMap finTwoSignedDiag.toContinuousLinearMap ∧
      ¬ finTwoSignedDiag.IsBandProjection ∧
      |finTwoSignedDiag| = 1 ∧ ‖finTwoSignedDiag‖ = 1 := by
  have hne_pos : ¬ IsPositiveLinearMap finTwoSignedDiag.toContinuousLinearMap := fun hpos ↦ by
    have hval := hpos (x := (![0, 1] : Fin 2 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num) 1
    change (0 : ℝ) ≤ finTwoSignedDiag ![0, 1] 1 at hval; simp [finTwoSignedDiag] at hval; linarith
  have habs : |finTwoSignedDiag| = 1 := by
    let P₀ := (BandProjection.finTwoCoordBandProj 0).toRegularOperator
    let P₁ := (BandProjection.finTwoCoordBandProj 1).toRegularOperator
    have hdisj : P₀ ⊓ P₁ = 0 := by
      rw [← BandProjection.toRegularOperator_inf,
        BandProjection.finTwoCoordBandProj_nontrivial.2.2.2.1, BandProjection.toRegularOperator_bot]
    have hsum : P₀ + P₁ = 1 := by
      have hsup := BandProjection.toRegularOperator_sup
        (BandProjection.finTwoCoordBandProj 0) (BandProjection.finTwoCoordBandProj 1)
      rw [BandProjection.finTwoCoordBandProj_nontrivial.2.2.2.2,
        BandProjection.toRegularOperator_top] at hsup
      have hadd := inf_add_sup P₀ P₁; rw [hdisj, zero_add, ← hsup] at hadd; exact hadd.symm
    have hpos_disj : ∀ {A B : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)},
        A ⊓ B = 0 → (A - B)⁺ = A := fun {A B} hAB ↦ by
      calc (A - B)⁺ = (A - B) ⊔ (B - B) := by rw [sub_self]; rfl
        _ = (A ⊔ B) - B := (sup_sub A B B).symm
        _ = (A + B) - B := by rw [← inf_add_sup A B, hAB, zero_add]
        _ = A := add_sub_cancel_right A B
    rw [show finTwoSignedDiag = P₀ - P₁ from rfl, ← posPart_add_negPart (P₀ - P₁),
      hpos_disj hdisj, ← posPart_neg, neg_sub, hpos_disj (inf_comm P₀ P₁ ▸ hdisj), hsum]
  exact ⟨hne_pos, fun hbp ↦ hne_pos hbp.isPositiveLinearMap, habs,
    by rw [norm_def, habs, toContinuousLinearMap_one, norm_one]⟩

/-- Non-commutativity of `RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)`: there exist `S, T ≥ 0` with
`S * T ≠ T * S`. -/
theorem exists_nonneg_mul_ne_comm_finTwo :
    ∃ S T : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ), 0 ≤ S ∧ 0 ≤ T ∧ S * T ≠ T * S := by
  let Sclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ if i = 0 then ContinuousLinearMap.proj 1 else 0
  let Tclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ if i = 1 then ContinuousLinearMap.proj 0 else 0
  have hSpos : IsPositiveLinearMap Sclm := (isPositiveLinearMap_iff _).mpr fun f hf i ↦ by
    by_cases hi : i = 0
    · simpa [Sclm, hi] using hf 1
    · simp [Sclm, hi]
  have hTpos : IsPositiveLinearMap Tclm := (isPositiveLinearMap_iff _).mpr fun f hf i ↦ by
    by_cases hi : i = 1
    · simpa [Tclm, hi] using hf 0
    · simp [Tclm, hi]
  refine ⟨⟨Sclm, .of_isPositiveLinearMap hSpos⟩, ⟨Tclm, .of_isPositiveLinearMap hTpos⟩,
    nonneg_iff_isPositiveLinearMap.mpr hSpos, nonneg_iff_isPositiveLinearMap.mpr hTpos,
    fun hcomm ↦ ?_⟩
  have heval := congr_fun (congr_arg (fun U : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) ↦ U ![1, 0])
    hcomm) 0
  change Sclm (Tclm ![1, 0]) 0 = Tclm (Sclm ![1, 0]) 0 at heval
  simp [Sclm, Tclm] at heval

end NonVacuity
end RegularOperator
end BanachLatticeAlgebra

end
