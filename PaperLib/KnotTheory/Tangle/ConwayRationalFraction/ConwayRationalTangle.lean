module

public import PaperLib.KnotTheory.Tangle.RationalTangle.ConwayMutation
public import PaperLib.KnotTheory.Tangle.RationalTangle.CrossingMove
public import PaperLib.KnotTheory.TwoBridge.FareyRecursion
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.KnotTheory.Alexander
public import TauCeti.KnotTheory.PDCode.Jones.Basic
public import TauCeti.KnotTheory.TemperleyLieb

import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Word
import TauCeti.KnotTheory.BraidWord.Jones
import TauCeti.KnotTheory.Markov.Basic
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Conway Rational Tangles, Continued Fractions, $\mathrm{PSL}_2(\mathbb{Z})$, and Skein Ratios

Conway's $2$-tangle algebra on four ports, continued-fraction words and Montesinos sums, projective
slopes $\mathbb{Q} \cup \{\infty\}$, the $\mathrm{PSL}_2(\mathbb{Z})$ pillowcase action,
`TangleSkein2 R a ≃ₗ[R] R × R`, specialization at $A_0 = e^{i\pi/4}$, and numerator-closure link
determinants for $2$-bridge and Montesinos links. All results use standard Lean axioms.

Main: `ConwayTangle`, `ConwayClosure`, `conwayFraction`, `rationalTangleOfCF`, `montesinosTangle`,
`conwayTangleConnectivity`, `conwayTangle_twistRecipAdd_contFraction`, `psl2ZSlopeAction`,
`psl2ZOfCF`, `psl2Z_pillowcaseAction_rationalTangle`, `TangleSkein2`, `kauffmanVec`,
`kauffmanEighthRoot`, `numeratorBracket`, `denominatorBracket`,
`numeratorClosure_twoBridge_detEqDenom`.
-/

public section
namespace KnotTheory.OcneanuConwayTorus
open PaperLib.KnotTheory
open scoped MatrixGroups

/-- Inductive syntax of Conway $2$-tangle diagrams on $\{\mathrm{NW}, \mathrm{NE}, \mathrm{SE},
\mathrm{SW}\}$. -/
inductive ConwayTangle : Type
  | zero | infty | posTwist (T : ConwayTangle) | negTwist (T : ConwayTangle)
  | rot90 (T : ConwayTangle) | mirror (T : ConwayTangle)
  | hsum (T₁ T₂ : ConwayTangle) | vsum (T₁ T₂ : ConwayTangle) deriving DecidableEq, Repr
namespace ConwayTangle
/-- Canonical trivial horizontal $2$-tangle `[0]`. -/
instance instInhabited : Inhabited ConwayTangle := ⟨.zero⟩
/-- `ConwayTangle` contains distinct diagrams `[0]` and `[∞]`. -/
instance instNontrivial : Nontrivial ConwayTangle := ⟨⟨.zero, .infty, by decide⟩⟩
end ConwayTangle

/-- Numerator closure $N(T)$ and denominator closure $D(T)$ of a Conway $2$-tangle. -/
inductive ConwayClosure : Type
  | numerator (T : ConwayTangle) | denominator (T : ConwayTangle) deriving DecidableEq, Repr
namespace ConwayClosure
/-- Default closure `numerator zero`. -/
instance instInhabited : Inhabited ConwayClosure := ⟨.numerator .zero⟩
/-- `ConwayClosure` distinguishes numerator and denominator closures. -/
instance instNontrivial : Nontrivial ConwayClosure :=
  ⟨⟨.numerator .zero, .denominator .zero, by decide⟩⟩
/-- Underlying $2$-tangle diagram of a `ConwayClosure`. -/
@[expose] def tangle : ConwayClosure → ConwayTangle | .numerator T | .denominator T => T
lemma tangle_def (C : ConwayClosure) :
    C.tangle = match C with | .numerator T => T | .denominator T => T := by cases C <;> rfl
@[simp, grind =] lemma tangle_numerator (T : ConwayTangle) : (numerator T).tangle = T := rfl
@[simp, grind =] lemma tangle_denominator (T : ConwayTangle) : (denominator T).tangle = T := rfl
end ConwayClosure

section ConwayTangleAlgebra
/-- Iterated horizontal crossing twist `T +_h [n]`. -/
@[expose] def applyIntTwists (n : ℤ) (T : ConwayTangle) : ConwayTangle :=
  if 0 ≤ n then ConwayTangle.posTwist^[n.toNat] T else ConwayTangle.negTwist^[(-n).toNat] T
lemma applyIntTwists_def (n : ℤ) (T : ConwayTangle) : applyIntTwists n T = if 0 ≤ n then
    ConwayTangle.posTwist^[n.toNat] T else ConwayTangle.negTwist^[(-n).toNat] T := rfl
@[simp, grind =] lemma applyIntTwists_zero (T : ConwayTangle) : applyIntTwists 0 T = T := rfl
@[simp, grind =] lemma applyIntTwists_one (T : ConwayTangle) :
    applyIntTwists 1 T = .posTwist T := rfl
@[simp, grind =] lemma applyIntTwists_neg_one (T : ConwayTangle) :
    applyIntTwists (-1) T = .negTwist T := rfl
/-- Integral horizontal twist tangle `[n] = [0] +_h [n]`. -/
@[expose] def intTangle (n : ℤ) : ConwayTangle := applyIntTwists n .zero
lemma intTangle_def (n : ℤ) : intTangle n = applyIntTwists n .zero := rfl
@[simp, grind =] lemma intTangle_zero : intTangle 0 = .zero := rfl
/-- Vertical twist tangle `[1/n]` obtained from `[n]` by `mirror ∘ rot90`. -/
@[expose] def vIntTangle (n : ℤ) : ConwayTangle := .mirror (.rot90 (intTangle n))
lemma vIntTangle_def (n : ℤ) : vIntTangle n = .mirror (.rot90 (intTangle n)) := rfl
@[simp, grind =] lemma vIntTangle_zero : vIntTangle 0 = .mirror (.rot90 .zero) := rfl
/-- Conway rational tangle diagram `[a₁, ..., aₖ]` with slope `a₁ + 1 / (a₂ + 1 / (...))`. -/
@[expose] def rationalTangleOfCF : List ℤ → ConwayTangle
  | [] => .infty | a :: L => applyIntTwists a (.mirror (.rot90 (rationalTangleOfCF L)))
lemma rationalTangleOfCF_def (L : List ℤ) : rationalTangleOfCF L = match L with
    | [] => .infty
    | a :: L' => applyIntTwists a (.mirror (.rot90 (rationalTangleOfCF L'))) := by cases L <;> rfl
@[simp, grind =] lemma rationalTangleOfCF_nil : rationalTangleOfCF [] = .infty := rfl
@[simp, grind =] lemma rationalTangleOfCF_cons (a : ℤ) (L : List ℤ) :
    rationalTangleOfCF (a :: L) = applyIntTwists a (.mirror (.rot90 (rationalTangleOfCF L))) := rfl
/-- Euclidean continued-fraction integer list for a nonnegative rational `p / q` (`q > 0`). -/
@[expose] def conwayPosCFList : ℕ → ℕ → List ℤ
  | _, 0 => []
  | p, q + 1 => let d : ℤ := ((p / (q + 1) : ℕ) : ℤ)
    if p % (q + 1) = 0 then [d] else d :: conwayPosCFList (q + 1) (p % (q + 1))
termination_by _ q => q decreasing_by exact Nat.mod_lt p (Nat.succ_pos q)
/-- Constructive rational tangle representative of any projective slope `α ∈ ℚ ∪ {∞}`. -/
@[expose] def rationalTangleOfSlope : WithTop ℚ → ConwayTangle
  | ⊤ => .infty
  | (r : ℚ) => if 0 ≤ r.num then rationalTangleOfCF (conwayPosCFList r.num.natAbs r.den)
    else .mirror (rationalTangleOfCF (conwayPosCFList r.num.natAbs r.den))
lemma rationalTangleOfSlope_def (α : WithTop ℚ) : rationalTangleOfSlope α = match α with
    | ⊤ => .infty
    | (r : ℚ) => if 0 ≤ r.num then rationalTangleOfCF (conwayPosCFList r.num.natAbs r.den)
      else .mirror (rationalTangleOfCF (conwayPosCFList r.num.natAbs r.den)) := by cases α <;> rfl
@[simp, grind =] lemma rationalTangleOfSlope_top : rationalTangleOfSlope ⊤ = .infty := rfl
/-- Montesinos tangle `M(e; α₁, ..., αₖ)` built from `rationalTangleOfSlope αᵢ` and `e` twists. -/
@[expose] def montesinosTangle (e : ℤ) : List (WithTop ℚ) → ConwayTangle
  | [] => intTangle e | α :: rs => .hsum (rationalTangleOfSlope α) (montesinosTangle e rs)
@[simp, grind =] lemma montesinosTangle_nil (e : ℤ) : montesinosTangle e [] = intTangle e := rfl
@[simp, grind =] lemma montesinosTangle_cons (e : ℤ) (α : WithTop ℚ) (rs : List (WithTop ℚ)) :
    montesinosTangle e (α :: rs) = .hsum (rationalTangleOfSlope α) (montesinosTangle e rs) := rfl
/-- Inductive rational-tangle fragment generated from `[0]` and `[∞]` by twists, `rot90`,
and `mirror`. -/
inductive ConwayTangle.IsRational : ConwayTangle → Prop
  | zero : ConwayTangle.IsRational .zero | infty : ConwayTangle.IsRational .infty
  | posTwist {T} : ConwayTangle.IsRational T → ConwayTangle.IsRational (.posTwist T)
  | negTwist {T} : ConwayTangle.IsRational T → ConwayTangle.IsRational (.negTwist T)
  | rot90 {T} : ConwayTangle.IsRational T → ConwayTangle.IsRational (.rot90 T)
  | mirror {T} : ConwayTangle.IsRational T → ConwayTangle.IsRational (.mirror T)
lemma ConwayTangle.IsRational.applyIntTwists {T : ConwayTangle} (hT : T.IsRational) (n : ℤ) :
    (applyIntTwists n T).IsRational := by
  have hi (f) (hf : ∀ X, X.IsRational → (f X).IsRational) (k : ℕ) : (f^[k] T).IsRational :=
    Nat.rec hT (fun _ ih ↦ Function.iterate_succ_apply' f _ T ▸ hf _ ih) k
  rw [applyIntTwists_def]
  split_ifs <;> [exact hi _ (fun _ ↦ .posTwist) _; exact hi _ (fun _ ↦ .negTwist) _]
@[simp] lemma ConwayTangle.isRational_intTangle (n : ℤ) : (intTangle n).IsRational :=
  ConwayTangle.IsRational.zero.applyIntTwists n
@[simp] lemma ConwayTangle.isRational_vIntTangle (n : ℤ) : (vIntTangle n).IsRational :=
  .mirror (.rot90 (isRational_intTangle n))
@[simp] lemma ConwayTangle.isRational_rationalTangleOfCF :
    ∀ L : List ℤ, (rationalTangleOfCF L).IsRational
  | [] => .infty
  | a :: L => (IsRational.mirror (.rot90 (isRational_rationalTangleOfCF L))).applyIntTwists a
@[simp] lemma ConwayTangle.isRational_rationalTangleOfSlope (α : WithTop ℚ) :
    (rationalTangleOfSlope α).IsRational := by
  cases α with
  | top => exact .infty
  | coe r => dsimp [rationalTangleOfSlope]; split_ifs <;>
      [exact isRational_rationalTangleOfCF _; exact .mirror (isRational_rationalTangleOfCF _)]
/-- Conway's rational fraction invariant $\mathrm{frac}(T) \in \mathbb{Q} \cup \{\infty\}$. -/
@[expose] def conwayFraction : ConwayTangle → WithTop ℚ
  | .zero => 0 | .infty => ⊤
  | .posTwist T => conwayFraction T + ((1 : ℚ) : WithTop ℚ)
  | .negTwist T => conwayFraction T + ((-1 : ℚ) : WithTop ℚ)
  | .rot90 T => slopeNeg (slopeInv (conwayFraction T)) | .mirror T => slopeNeg (conwayFraction T)
  | .hsum T₁ T₂ => conwayFraction T₁ + conwayFraction T₂
  | .vsum T₁ T₂ => slopeInv (slopeInv (conwayFraction T₁) + slopeInv (conwayFraction T₂))
lemma conwayFraction_def (T : ConwayTangle) : conwayFraction T = match T with
    | .zero => 0 | .infty => ⊤ | .posTwist T' => conwayFraction T' + ((1 : ℚ) : WithTop ℚ)
    | .negTwist T' => conwayFraction T' + ((-1 : ℚ) : WithTop ℚ)
    | .rot90 T' => slopeNeg (slopeInv (conwayFraction T'))
    | .mirror T' => slopeNeg (conwayFraction T')
    | .hsum T₁ T₂ => conwayFraction T₁ + conwayFraction T₂
    | .vsum T₁ T₂ => slopeInv (slopeInv (conwayFraction T₁) + slopeInv (conwayFraction T₂)) :=
  by cases T <;> rfl
@[simp, grind =] lemma conwayFraction_zero : conwayFraction .zero = 0 := rfl
@[simp, grind =] lemma conwayFraction_infty : conwayFraction .infty = ⊤ := rfl
@[simp, grind =] lemma conwayFraction_posTwist (T : ConwayTangle) :
    conwayFraction (.posTwist T) = conwayFraction T + ((1 : ℚ) : WithTop ℚ) := rfl
@[simp, grind =] lemma conwayFraction_negTwist (T : ConwayTangle) :
    conwayFraction (.negTwist T) = conwayFraction T + ((-1 : ℚ) : WithTop ℚ) := rfl
@[simp, grind =] lemma conwayFraction_rot90 (T : ConwayTangle) :
    conwayFraction (.rot90 T) = slopeNeg (slopeInv (conwayFraction T)) := rfl
@[simp, grind =] lemma conwayFraction_mirror (T : ConwayTangle) :
    conwayFraction (.mirror T) = slopeNeg (conwayFraction T) := rfl
@[simp, grind =] lemma conwayFraction_hsum (T₁ T₂ : ConwayTangle) :
    conwayFraction (.hsum T₁ T₂) = conwayFraction T₁ + conwayFraction T₂ := rfl
@[simp, grind =] lemma conwayFraction_vsum (T₁ T₂ : ConwayTangle) : conwayFraction (.vsum T₁ T₂) =
    slopeInv (slopeInv (conwayFraction T₁) + slopeInv (conwayFraction T₂)) := rfl
private lemma withTop_rat_add_assoc (α β γ : WithTop ℚ) : α + β + γ = α + (β + γ) := by
  cases α <;> cases β <;> cases γ <;> simp [← WithTop.coe_add, add_assoc]
private lemma withTop_rat_zero_add (α : WithTop ℚ) : ((0 : ℚ) : WithTop ℚ) + α = α := by
  cases α with | top => rfl | coe q => rw [← WithTop.coe_add, zero_add]
@[simp, grind =] theorem conwayFraction_applyIntTwists (n : ℤ) (T : ConwayTangle) :
    conwayFraction (applyIntTwists n T) = conwayFraction T + ((n : ℚ) : WithTop ℚ) := by
  have hstep (f) (c : ℚ) (hf : ∀ X, conwayFraction (f X) = conwayFraction X + (c : WithTop ℚ))
      (k : ℕ) : conwayFraction (f^[k] T) = conwayFraction T + (((k : ℚ) * c : ℚ) : WithTop ℚ) :=
    Nat.rec (by cases h : conwayFraction T <;> simp [h]) (fun m ih ↦ by
      rw [Function.iterate_succ_apply', hf, ih, withTop_rat_add_assoc, ← WithTop.coe_add]
      congr 2; push_cast; ring) k
  rw [applyIntTwists_def]; split_ifs
  · simpa [show ((n.toNat : ℚ) * 1) = n by exact_mod_cast (by omega : (n.toNat : ℤ) * 1 = n)]
      using hstep .posTwist 1 conwayFraction_posTwist n.toNat
  · simpa [show ((((-n).toNat : ℕ) : ℚ) * (-1)) = n by
      exact_mod_cast (by omega : ((-n).toNat : ℤ) * (-1) = n)] using
      hstep .negTwist (-1) conwayFraction_negTwist (-n).toNat
@[simp, grind =] theorem conwayFraction_intTangle (n : ℤ) :
    conwayFraction (intTangle n) = ((n : ℚ) : WithTop ℚ) :=
  (conwayFraction_applyIntTwists n .zero).trans (withTop_rat_zero_add _)
@[simp, grind =] theorem conwayFraction_vIntTangle (n : ℤ) :
    conwayFraction (vIntTangle n) = slopeInv ((n : ℚ) : WithTop ℚ) := by
  rw [vIntTangle_def, conwayFraction_mirror, conwayFraction_rot90, slopeNeg_slopeNeg,
    conwayFraction_intTangle]
theorem conwayFraction_hsum_intTangle (T : ConwayTangle) (n : ℤ) :
    conwayFraction (.hsum T (intTangle n)) = conwayFraction T + ((n : ℚ) : WithTop ℚ) :=
  conwayFraction_intTangle n ▸ rfl
theorem conwayFraction_vsum_vIntTangle (T : ConwayTangle) (n : ℤ) :
    conwayFraction (.vsum T (vIntTangle n)) =
      slopeInv (slopeInv (conwayFraction T) + ((n : ℚ) : WithTop ℚ)) := by
  rw [conwayFraction_vsum, conwayFraction_vIntTangle, slopeInv_slopeInv]
theorem conwayFraction_rationalTangleOfCF_cons (a : ℤ) (L : List ℤ) :
    conwayFraction (rationalTangleOfCF (a :: L)) =
      cfStep a (conwayFraction (rationalTangleOfCF L)) := by
  rw [rationalTangleOfCF_cons, conwayFraction_applyIntTwists, conwayFraction_mirror,
    conwayFraction_rot90, slopeNeg_slopeNeg, cfStep_def]
  cases slopeInv (conwayFraction (rationalTangleOfCF L)) with
  | top => rfl | coe q => simp only [← WithTop.coe_add, add_comm]
/-- Conway's rational fraction of `rationalTangleOfCF L` equals `rtlContinuedFraction L.reverse`. -/
theorem conwayFraction_rationalTangleOfCF_eq_rtlContinuedFraction (L : List ℤ) :
    conwayFraction (rationalTangleOfCF L) = rtlContinuedFraction L.reverse := by
  induction L with
  | nil => simp [rationalTangleOfCF_nil, rtlContinuedFraction_nil]
  | cons a L ih =>
    rw [conwayFraction_rationalTangleOfCF_cons, ih]
    (conv_rhs => rw [List.reverse_cons, rtlContinuedFraction_def, List.foldl_append]); rfl
private lemma slopeInv_homogeneousSlope {x y : ℤ} (hne : x ≠ 0 ∨ y ≠ 0) :
    slopeInv (homogeneousSlope x y) = homogeneousSlope y x := by
  by_cases hy : y = 0
  · simp [hy, homogeneousSlope_of_ne_zero (by omega : x ≠ 0)]
  · by_cases hx : x = 0
    · simp [hx, homogeneousSlope_of_ne_zero hy, slopeInv_zero]
    · simp [homogeneousSlope_of_ne_zero hy, homogeneousSlope_of_ne_zero hx,
        slopeInv_coe_of_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr hx) (Int.cast_ne_zero.mpr hy)),
        inv_div]
private lemma slopeNeg_slopeInv_eq_hom (α : WithTop ℚ) :
    slopeNeg (slopeInv α) = homogeneousSlope (-(slopeDen α : ℤ)) (slopeNum α) := by
  cases α with
  | top => simp [homogeneousSlope_one_right]
  | coe r =>
    by_cases hr : r = 0
    · subst hr; simp [homogeneousSlope_zero_right]
    · have hr0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
      rw [slopeNum_coe, slopeDen_coe, homogeneousSlope_of_ne_zero hr0, slopeInv_coe_of_ne_zero hr,
        slopeNeg_coe, WithTop.coe_inj, show (r⁻¹ : ℚ) = r.den / r.num by
          conv_lhs => rw [← r.num_div_den]; rw [inv_div]]
      push_cast; field_simp [Int.cast_ne_zero.mpr hr0, Nat.cast_ne_zero.mpr r.den_nz]
private lemma slopeInv_cfSlope_cons (a : ℤ) (L : List ℤ) :
    slopeInv (Farey.cfSlope (a :: L)) = cfStep a (slopeInv (Farey.cfSlope L)) := by
  simp only [Farey.cfSlope_def, Farey.cfRawNum_def, Farey.cfRawDen_def, Farey.cfRawVec_def,
    Farey.cfProd_cons, Farey.cfMat_def]; rw [← Matrix.mulVec_mulVec]
  set v := Matrix.mulVec (Farey.cfProd L) ![0, 1]; set M := Matrix.of ![![0, 1], ![1, a]]
  have hgcd : Int.gcd (v 0) (v 1) = 1 := Farey.gcd_cfRawNum_cfRawDen L
  have hv : M.mulVec v 0 = v 1 ∧ M.mulVec v 1 = v 0 + a * v 1 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := if hv0 : v 0 = 0 then Or.inr (by
    rw [hv0, Int.gcd_zero_left] at hgcd; omega) else Or.inl hv0
  have h1 : v 1 ≠ 0 ∨ v 0 + a * v 1 ≠ 0 := if hv1 : v 1 = 0 then Or.inr (by
    rw [hv1, mul_zero, add_zero]; omega) else Or.inl hv1
  rw [hv.1, hv.2, slopeInv_homogeneousSlope h1, slopeInv_homogeneousSlope h0,
    ← cfElemMatrix_smul, gl2_smul_homogeneousSlope (cfElemMatrix a) (Int.gcd_comm _ _ ▸ hgcd),
    cfElemMatrix_val]; congr 1 <;> simp; ring
/-- Conway's rational fraction of `rationalTangleOfCF L` equals `slopeInv (Farey.cfSlope L)`. -/
theorem conwayFraction_rationalTangleOfCF_eq_slopeInv_cfSlope (L : List ℤ) :
    conwayFraction (rationalTangleOfCF L) = slopeInv (Farey.cfSlope L) := by
  induction L with
  | nil => rw [rationalTangleOfCF_nil, conwayFraction_infty, Farey.cfSlope_nil, slopeInv_zero]
  | cons a L ih => rw [conwayFraction_rationalTangleOfCF_cons, slopeInv_cfSlope_cons, ih]
private lemma conwayFraction_rationalTangleOfCF_conwayPosCFList : ∀ (q p : ℕ), 0 < q →
    conwayFraction (rationalTangleOfCF (conwayPosCFList p q)) =
      (((p : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ)
  | 0, _, hq => absurd hq (lt_irrefl 0)
  | q + 1, p, _ => by
    unfold conwayPosCFList; split_ifs with hmod
    · rw [conwayFraction_rationalTangleOfCF_cons, rationalTangleOfCF_nil, conwayFraction_infty,
        cfStep_top, WithTop.coe_inj]
      exact Nat.cast_div (Nat.dvd_of_mod_eq_zero hmod) (by positivity)
    · have ih := conwayFraction_rationalTangleOfCF_conwayPosCFList
        (p % (q + 1)) (q + 1) (Nat.pos_of_ne_zero hmod)
      rw [conwayFraction_rationalTangleOfCF_cons, ih, cfStep_def, slopeInv_coe_of_ne_zero
          (div_ne_zero (by positivity) (by positivity)), inv_div, ← WithTop.coe_add,
        WithTop.coe_inj, Int.cast_natCast, show ((q + 1 : ℕ) : ℚ) = q + 1 by push_cast; ring]
      have heu : ((q : ℚ) + 1) * ((p / (q + 1) : ℕ) : ℚ) + ((p % (q + 1) : ℕ) : ℚ) = p := by
        exact_mod_cast Nat.div_add_mod p (q + 1)
      field_simp [(by positivity : (q : ℚ) + 1 ≠ 0)]; linarith
termination_by q _ _ => q decreasing_by exact Nat.mod_lt p (Nat.succ_pos q)
/-- Every projective slope `α ∈ ℚ ∪ {∞}` is realized by `rationalTangleOfSlope α`. -/
@[simp, grind =] theorem conwayFraction_rationalTangleOfSlope (α : WithTop ℚ) :
    conwayFraction (rationalTangleOfSlope α) = α := by
  cases α with
  | top => rfl
  | coe r =>
    dsimp [rationalTangleOfSlope]; split_ifs with hnum
    · rw [conwayFraction_rationalTangleOfCF_conwayPosCFList r.den r.num.natAbs r.den_pos,
        WithTop.coe_inj, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum, Rat.num_div_den]
    · rw [conwayFraction_mirror, conwayFraction_rationalTangleOfCF_conwayPosCFList r.den
          r.num.natAbs r.den_pos, slopeNeg_coe, WithTop.coe_inj, ← neg_div, ← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnum)]; push_cast; rw [neg_neg, Rat.num_div_den]
/-- Surjectivity of `conwayFraction` onto `ℚ ∪ {∞}` restricted to `ConwayTangle.IsRational`. -/
theorem exists_isRational_conwayFraction_eq (α : WithTop ℚ) :
    ∃ T : ConwayTangle, T.IsRational ∧ conwayFraction T = α :=
  ⟨rationalTangleOfSlope α, ConwayTangle.isRational_rationalTangleOfSlope α,
    conwayFraction_rationalTangleOfSlope α⟩
/-- Induced boundary connectivity state `(pairing, internalLoops)` of a `ConwayTangle`. -/
@[expose] def conwayTangleConnectivity : ConwayTangle → TangleConnectivity
  | .zero => ⟨.horiz, 0⟩ | .infty => ⟨.vert, 0⟩
  | .posTwist T | .negTwist T => (conwayTangleConnectivity T).hsum ⟨.cross, 0⟩
  | .rot90 T => (conwayTangleConnectivity T).rot90 | .mirror T => conwayTangleConnectivity T
  | .hsum T₁ T₂ => (conwayTangleConnectivity T₁).hsum (conwayTangleConnectivity T₂)
  | .vsum T₁ T₂ => (conwayTangleConnectivity T₁).vsum (conwayTangleConnectivity T₂)
@[simp, grind =] lemma conwayTangleConnectivity_zero :
    conwayTangleConnectivity .zero = ⟨.horiz, 0⟩ := rfl
@[simp, grind =] lemma conwayTangleConnectivity_infty :
    conwayTangleConnectivity .infty = ⟨.vert, 0⟩ := rfl
@[simp, grind =] lemma conwayTangleConnectivity_posTwist (T : ConwayTangle) :
    conwayTangleConnectivity (.posTwist T) = (conwayTangleConnectivity T).hsum ⟨.cross, 0⟩ := rfl
@[simp, grind =] lemma conwayTangleConnectivity_negTwist (T : ConwayTangle) :
    conwayTangleConnectivity (.negTwist T) = (conwayTangleConnectivity T).hsum ⟨.cross, 0⟩ := rfl
@[simp, grind =] lemma conwayTangleConnectivity_rot90 (T : ConwayTangle) :
    conwayTangleConnectivity (.rot90 T) = (conwayTangleConnectivity T).rot90 := rfl
@[simp, grind =] lemma conwayTangleConnectivity_mirror (T : ConwayTangle) :
    conwayTangleConnectivity (.mirror T) = conwayTangleConnectivity T := rfl
@[simp, grind =] lemma conwayTangleConnectivity_hsum (T₁ T₂ : ConwayTangle) :
    conwayTangleConnectivity (.hsum T₁ T₂) =
      (conwayTangleConnectivity T₁).hsum (conwayTangleConnectivity T₂) := rfl
@[simp, grind =] lemma conwayTangleConnectivity_vsum (T₁ T₂ : ConwayTangle) :
    conwayTangleConnectivity (.vsum T₁ T₂) =
      (conwayTangleConnectivity T₁).vsum (conwayTangleConnectivity T₂) := rfl
/-- Closed-link component count of a `ConwayClosure`. -/
@[expose] def conwayClosureComponents : ConwayClosure → ℕ
  | .numerator T => (conwayTangleConnectivity T).numeratorComponents
  | .denominator T => (conwayTangleConnectivity T).denominatorComponents
@[simp, grind =] lemma conwayClosureComponents_numerator (T : ConwayTangle) :
    conwayClosureComponents (.numerator T) = (conwayTangleConnectivity T).numeratorComponents := rfl
@[simp, grind =] lemma conwayClosureComponents_denominator (T : ConwayTangle) :
    conwayClosureComponents (.denominator T) =
      (conwayTangleConnectivity T).denominatorComponents := rfl
private lemma slopeNum_den_of_hom {p q : ℤ} {α : WithTop ℚ} (hcop : Int.gcd p q = 1)
    (hhom : homogeneousSlope p q = α) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ slopeNum α = s * p ∧ (slopeDen α : ℤ) = s * q := by
  rcases (homogeneousSlope_eq_iff (gcd_slopeNum_slopeDen α) hcop).mp
      (by rw [homogeneousSlope_slopeNum_slopeDen, hhom]) with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact ⟨1, Or.inl rfl, by simpa using hn, by simpa using hd⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hn, by simpa using hd⟩
private lemma slopeNum_add_intCast (α : WithTop ℚ) (n : ℤ) :
    slopeNum (α + ((n : ℚ) : WithTop ℚ)) = slopeNum α + n * (slopeDen α : ℤ) ∧
      slopeDen (α + ((n : ℚ) : WithTop ℚ)) = slopeDen α := by
  cases α with
  | top => simp
  | coe q =>
    have hcop : Int.gcd (q.num + n * q.den) q.den = 1 := by
      rw [Int.gcd_add_mul_right_left (q.den : ℤ) q.num n, Int.gcd_def, Int.natAbs_natCast]
      exact q.reduced
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hhom : homogeneousSlope (q.num + n * q.den) q.den = ((q + n : ℚ) : WithTop ℚ) := by
      rw [homogeneousSlope_of_ne_zero (Int.natCast_ne_zero.mpr q.den_nz), WithTop.coe_inj]
      push_cast; rw [show (q.num : ℚ) = q * q.den from (div_eq_iff hqd).mp q.num_div_den]
      field_simp [hqd]
    obtain ⟨s, hs, hn, hd⟩ := slopeNum_den_of_hom hcop hhom
    rw [← WithTop.coe_add, slopeNum_coe, slopeDen_coe, slopeNum_coe, slopeDen_coe]
    rw [slopeNum_coe] at hn; rw [slopeDen_coe] at hd
    rcases hs with rfl | rfl
    · exact ⟨by simpa using hn, by exact_mod_cast (by linarith : ((q + n).den : ℤ) = q.den)⟩
    · have h1 := (q + n).den_pos; have h2 := q.den_pos; omega
private lemma not_even_slopeNum_slopeDen (α : WithTop ℚ) :
    ¬ (slopeNum α % 2 = 0 ∧ slopeDen α % 2 = 0) := fun ⟨h1, h2⟩ ↦ by
  have h2d : 2 ∣ Int.gcd (slopeNum α) (slopeDen α) := Nat.dvd_gcd (by omega) (by omega)
  rw [gcd_slopeNum_slopeDen α] at h2d; omega
private lemma slopePairing_add_unit {k : ℤ} (hk : k = 1 ∨ k = -1) (α : WithTop ℚ) :
    (⟨slopePairing α, 0⟩ : TangleConnectivity).hsum ⟨.cross, 0⟩ =
      ⟨slopePairing (α + ((k : ℚ) : WithTop ℚ)), 0⟩ := by
  obtain ⟨hnum, hden⟩ := slopeNum_add_intCast α k; have hnot2 := not_even_slopeNum_slopeDen α
  refine TangleConnectivity.ext ?_ ?_
  · rw [TangleConnectivity.hsum_pairing, slopePairing_def, slopePairing_def, hnum, hden]
    dsimp only; rcases hk with rfl | rfl <;> split_ifs <;>
      simp only [beq_iff_eq] at * <;> first | rfl | omega
  · rw [TangleConnectivity.hsum_internalLoops]; dsimp only
    rw [show (TanglePairing.cross == TanglePairing.vert) = false from rfl, Bool.and_false]; simp
/-- Every rational tangle has zero internal closed loops and boundary pairing `slopePairing`. -/
theorem conwayTangleConnectivity_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    conwayTangleConnectivity T = ⟨slopePairing (conwayFraction T), 0⟩ := by
  induction hT with
  | zero | infty => rfl
  | posTwist _ ih =>
    rw [conwayTangleConnectivity_posTwist, ih, slopePairing_add_unit (Or.inl rfl)]; rfl
  | negTwist _ ih =>
    rw [conwayTangleConnectivity_negTwist, ih, slopePairing_add_unit (Or.inr rfl)]; rfl
  | rot90 _ ih =>
    rw [conwayTangleConnectivity_rot90, ih, conwayFraction_rot90, slopePairing_slopeNeg,
      slopePairing_slopeInv]; exact TangleConnectivity.ext (TangleConnectivity.rot90_pairing _)
      (TangleConnectivity.rot90_internalLoops _)
  | mirror _ ih =>
    rw [conwayTangleConnectivity_mirror, ih, conwayFraction_mirror, slopePairing_slopeNeg]
/-- Numerator-closure component count of a rational tangle (`2` if `N(α)` even, `1` if odd). -/
theorem conwayClosureComponents_numerator_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    conwayClosureComponents (.numerator T) =
      if slopeNum (conwayFraction T) % 2 == 0 then 2 else 1 := by
  rw [conwayClosureComponents_numerator, conwayTangleConnectivity_of_isRational hT,
    TangleConnectivity.numeratorComponents_apply, slopePairing_def]
  dsimp only; split_ifs <;> simp_all
/-- Denominator-closure component count of a rational tangle (`2` if `D(α)` even, `1` if odd). -/
theorem conwayClosureComponents_denominator_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    conwayClosureComponents (.denominator T) =
      if slopeDen (conwayFraction T) % 2 == 0 then 2 else 1 := by
  rw [conwayClosureComponents_denominator, conwayTangleConnectivity_of_isRational hT,
    TangleConnectivity.denominatorComponents_apply, slopePairing_def]
  dsimp only; have hnot2 := not_even_slopeNum_slopeDen (conwayFraction T); split_ifs <;> simp_all
/-- **Conway's $2$-tangle twist, reciprocal-addition, and continued-fraction laws**. -/
theorem conwayTangle_twistRecipAdd_contFraction :
    (∀ T : ConwayTangle, conwayFraction (.posTwist T) = conwayFraction T + ((1 : ℚ) : WithTop ℚ)) ∧
    (∀ T : ConwayTangle, conwayFraction (.negTwist T) = conwayFraction T + ((-1 : ℚ) : WithTop ℚ)) ∧
    (∀ T : ConwayTangle, conwayFraction (.rot90 T) = slopeNeg (slopeInv (conwayFraction T))) ∧
    (∀ T : ConwayTangle, conwayFraction (.mirror T) = slopeNeg (conwayFraction T)) ∧
    (∀ (T : ConwayTangle) (n : ℤ),
      conwayFraction (.hsum T (intTangle n)) = conwayFraction T + ((n : ℚ) : WithTop ℚ)) ∧
    (∀ (T : ConwayTangle) (n : ℤ), conwayFraction (.vsum T (vIntTangle n)) =
      slopeInv (slopeInv (conwayFraction T) + ((n : ℚ) : WithTop ℚ))) ∧
    (∀ L : List ℤ, conwayFraction (rationalTangleOfCF L) = rtlContinuedFraction L.reverse ∧
      conwayFraction (rationalTangleOfCF L) = slopeInv (Farey.cfSlope L)) ∧
    (∀ α : WithTop ℚ, ∃ T : ConwayTangle, T.IsRational ∧ conwayFraction T = α) :=
  ⟨conwayFraction_posTwist, conwayFraction_negTwist, conwayFraction_rot90, conwayFraction_mirror,
    conwayFraction_hsum_intTangle, conwayFraction_vsum_vIntTangle, fun L ↦
      ⟨conwayFraction_rationalTangleOfCF_eq_rtlContinuedFraction L,
        conwayFraction_rationalTangleOfCF_eq_slopeInv_cfSlope L⟩,
    exists_isRational_conwayFraction_eq⟩
end ConwayTangleAlgebra
section PSL2ZPillowcaseAction
private lemma toGL_val_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.toGL g).val i j = g i j := rfl
/-- Projective Möbius action of $\mathrm{SL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$. -/
@[expose] def sl2ZSlopeAction : SL(2, ℤ) →* Equiv.Perm (WithTop ℚ) :=
  gl2SlopeAction.comp Matrix.SpecialLinearGroup.toGL
lemma sl2ZSlopeAction_def :
    sl2ZSlopeAction = gl2SlopeAction.comp Matrix.SpecialLinearGroup.toGL := rfl
@[simp, grind =] lemma sl2ZSlopeAction_apply (g : SL(2, ℤ)) (α : WithTop ℚ) :
    sl2ZSlopeAction g α = gl2SlopeAction (Matrix.SpecialLinearGroup.toGL g) α := rfl
@[simp] theorem sl2ZSlopeAction_neg_one : sl2ZSlopeAction (-1 : SL(2, ℤ)) = 1 := by
  ext α; simp only [sl2ZSlopeAction_apply, gl2SlopeAction_def, Equiv.Perm.one_apply, toGL_val_apply,
    show (-1 : SL(2, ℤ)) 0 0 = -1 from rfl, show (-1 : SL(2, ℤ)) 0 1 = 0 from rfl,
    show (-1 : SL(2, ℤ)) 1 0 = 0 from rfl, show (-1 : SL(2, ℤ)) 1 1 = -1 from rfl,
    neg_one_mul, zero_mul, add_zero, zero_add, homogeneousSlope_neg_neg,
    homogeneousSlope_slopeNum_slopeDen]
theorem sl2ZSlopeAction_center_le_ker : Subgroup.center SL(2, ℤ) ≤ sl2ZSlopeAction.ker := by
  intro c hc
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl <;>
    simp [MonoidHom.mem_ker]
/-- Faithful projective Möbius action $\mathrm{PSL}_2(\mathbb{Z}) \to
\mathrm{Perm}(\mathbb{Q} \cup \{\infty\})$. -/
@[expose] def psl2ZSlopeAction : PSL(2, ℤ) →* Equiv.Perm (WithTop ℚ) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℤ)) sl2ZSlopeAction sl2ZSlopeAction_center_le_ker
lemma psl2ZSlopeAction_def : psl2ZSlopeAction = QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    sl2ZSlopeAction sl2ZSlopeAction_center_le_ker := rfl
@[simp, grind =] lemma psl2ZSlopeAction_mk (g : SL(2, ℤ)) (α : WithTop ℚ) :
    psl2ZSlopeAction (g : PSL(2, ℤ)) α = gl2SlopeAction (Matrix.SpecialLinearGroup.toGL g) α := rfl
/-- Scoped `MulAction` of $\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$. -/
scoped instance instMulActionPSL2ZWithTopRat : MulAction PSL(2, ℤ) (WithTop ℚ) where
  smul g α := psl2ZSlopeAction g α; one_smul α := by change psl2ZSlopeAction 1 α = α; simp
  mul_smul g h α := by
    change psl2ZSlopeAction (g * h) α = psl2ZSlopeAction g (psl2ZSlopeAction h α); simp
theorem psl2ZSlopeAction_T_zpow (n : ℤ) (α : WithTop ℚ) :
    psl2ZSlopeAction ((ModularGroup.T : PSL(2, ℤ)) ^ n) α = α + ((n : ℚ) : WithTop ℚ) := by
  have hcoe := ModularGroup.coe_T_zpow n; obtain ⟨hnum, hden⟩ := slopeNum_add_intCast α n
  rw [← QuotientGroup.mk_zpow, psl2ZSlopeAction_mk, gl2SlopeAction_def]
  simp only [toGL_val_apply, show (ModularGroup.T ^ n : SL(2, ℤ)) 0 0 = 1 by rw [hcoe]; rfl,
    show (ModularGroup.T ^ n : SL(2, ℤ)) 0 1 = n by rw [hcoe]; rfl,
    show (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 by rw [hcoe]; rfl,
    show (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 by rw [hcoe]; rfl, one_mul, zero_mul, zero_add]
  rw [← hnum, ← hden, homogeneousSlope_slopeNum_slopeDen]
theorem psl2ZSlopeAction_T (α : WithTop ℚ) :
    psl2ZSlopeAction (ModularGroup.T : PSL(2, ℤ)) α = α + ((1 : ℚ) : WithTop ℚ) := by
  simpa using psl2ZSlopeAction_T_zpow 1 α
theorem psl2ZSlopeAction_T_inv (α : WithTop ℚ) :
    psl2ZSlopeAction ((ModularGroup.T : PSL(2, ℤ))⁻¹) α = α + ((-1 : ℚ) : WithTop ℚ) := by
  simpa using psl2ZSlopeAction_T_zpow (-1) α
theorem psl2ZSlopeAction_S (α : WithTop ℚ) :
    psl2ZSlopeAction (ModularGroup.S : PSL(2, ℤ)) α = slopeNeg (slopeInv α) := by
  rw [psl2ZSlopeAction_mk, gl2SlopeAction_apply, slopeNeg_slopeInv_eq_hom]
  conv_lhs => rw [← homogeneousSlope_slopeNum_slopeDen α]
  rw [gl2_smul_homogeneousSlope _ (gcd_slopeNum_slopeDen α)]
  simp [toGL_val_apply, show (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 by rw [ModularGroup.coe_S]; rfl,
    show (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 by rw [ModularGroup.coe_S]; rfl,
    show (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 by rw [ModularGroup.coe_S]; rfl,
    show (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 by rw [ModularGroup.coe_S]; rfl]
private lemma sl2z_of_smul_top_eq_top (γ : SL(2, ℤ))
    (h : psl2ZSlopeAction (γ : PSL(2, ℤ)) ⊤ = ⊤) :
    ∃ n : ℤ, (γ : PSL(2, ℤ)) = (ModularGroup.T : PSL(2, ℤ)) ^ n := by
  rw [psl2ZSlopeAction_mk, gl2SlopeAction_apply, gl2_smul_top, toGL_val_apply,
    toGL_val_apply] at h
  have h10 : γ 1 0 = 0 := by by_contra hne; simp [homogeneousSlope_of_ne_zero hne] at h
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [h10, mul_zero, sub_zero] at hdet; set k : ℤ := γ 0 1
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · have hγ : γ = ModularGroup.T ^ k := by
      ext i j; rw [ModularGroup.coe_T_zpow]; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, k]
    exact ⟨k, by rw [hγ, QuotientGroup.mk_zpow]⟩
  · have hγ : -γ = ModularGroup.T ^ (-k) := by
      ext i j; rw [ModularGroup.coe_T_zpow]; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, k]
    exact ⟨-k, by rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg, hγ, QuotientGroup.mk_zpow]⟩
/-- Injectivity (faithfulness) of `psl2ZSlopeAction` on $\mathbb{Q} \cup \{\infty\}$. -/
theorem psl2ZSlopeAction_injective : Function.Injective psl2ZSlopeAction := by
  rw [injective_iff_map_eq_one]; intro x hx; obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, hn⟩ := sl2z_of_smul_top_eq_top γ (by simpa using Equiv.Perm.ext_iff.mp hx ⊤)
  have h0 := Equiv.Perm.ext_iff.mp hx 0
  rw [hn, psl2ZSlopeAction_T_zpow, Equiv.Perm.one_apply,
    show (0 : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) from rfl, ← WithTop.coe_add, zero_add,
    WithTop.coe_inj] at h0; rw [hn, (by exact_mod_cast h0 : n = 0), zpow_zero]
/-- Order-two relation $S^2 = 1$ in $\mathrm{PSL}_2(\mathbb{Z})$. -/
@[simp] theorem psl2Z_S_sq : (ModularGroup.S : PSL(2, ℤ)) ^ 2 = 1 :=
  (sq (ModularGroup.S : PSL(2, ℤ))).trans ModularGroup.S_mul_S_PSL2Z
/-- Order-three relation $(ST)^3 = 1$ in $\mathrm{PSL}_2(\mathbb{Z})$. -/
@[simp] theorem psl2Z_ST_cube :
    ((ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ))) ^ 3 = 1 := by
  have hst : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ^ 3 = -1 := by
    ext i j; rw [pow_succ, pow_two]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, ModularGroup.coe_T]
  change ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : PSL(2, ℤ)) ^ 3 = 1
  rw [← QuotientGroup.mk_pow, hst, Matrix.ProjectiveSpecialLinearGroup.mk_neg]; rfl
/-- Generation of $\mathrm{PSL}_2(\mathbb{Z})$ by `{S, T}`. -/
theorem psl2Z_closure_S_T :
    Subgroup.closure {(ModularGroup.S : PSL(2, ℤ)), (ModularGroup.T : PSL(2, ℤ))} = ⊤ := by
  have hSL : Subgroup.closure {ModularGroup.S, ModularGroup.T} = (⊤ : Subgroup SL(2, ℤ)) := by
    rw [eq_top_iff, ← TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
        (Subgroup.subset_closure (Set.mem_insert _ _))
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  simpa [q, Set.image_pair, Subgroup.map_top_of_surjective q QuotientGroup.mk_surjective,
    MonoidHom.map_closure] using congrArg (Subgroup.map q) hSL
/-- $\mathrm{PSL}_2(\mathbb{Z})$ preserves projective slope distance `slopeDist`. -/
@[simp, grind =] theorem psl2ZSlopeAction_slopeDist (g : PSL(2, ℤ)) (α β : WithTop ℚ) :
    slopeDist (psl2ZSlopeAction g α) (psl2ZSlopeAction g β) = slopeDist α β := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g; simp [psl2ZSlopeAction_mk, gl2SlopeAction_apply]
/-- Transitivity of $\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$. -/
theorem psl2ZSlopeAction_transitive (α β : WithTop ℚ) :
    ∃ g : PSL(2, ℤ), psl2ZSlopeAction g α = β := by
  suffices htop : ∀ γ : WithTop ℚ, ∃ g : PSL(2, ℤ), psl2ZSlopeAction g ⊤ = γ by
    obtain ⟨g₁, hg₁⟩ := htop α; obtain ⟨g₂, hg₂⟩ := htop β
    exact ⟨g₂ * g₁⁻¹, by rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hg₁,
      Equiv.symm_apply_apply, hg₂]⟩
  intro γ; set p : ℤ := slopeNum γ; set q : ℤ := (slopeDen γ : ℤ)
  have hbez : p * p.gcdA q + q * p.gcdB q = 1 := by rw [← Int.gcd_eq_gcd_ab,
    show p.gcd q = Int.gcd (slopeNum γ) (slopeDen γ) from rfl, gcd_slopeNum_slopeDen γ]; rfl
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![p, -(p.gcdB q); q, p.gcdA q]
  have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]; linear_combination hbez
  refine ⟨((Matrix.SpecialLinearGroup.mk M hdet : SL(2, ℤ)) : PSL(2, ℤ)), ?_⟩
  rw [psl2ZSlopeAction_mk, gl2SlopeAction_apply, gl2_smul_top, toGL_val_apply, toGL_val_apply]
  exact homogeneousSlope_slopeNum_slopeDen γ
/-- Stabilizer of $\infty$ in $\mathrm{PSL}_2(\mathbb{Z})$ is generated by $T$. -/
theorem psl2ZSlopeAction_stab_top_iff (g : PSL(2, ℤ)) :
    psl2ZSlopeAction g ⊤ = ⊤ ↔ g ∈ Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ)) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ by rw [← hn, psl2ZSlopeAction_T_zpow, WithTop.top_add]⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨n, hn⟩ := sl2z_of_smul_top_eq_top γ h; exact ⟨n, hn.symm⟩
theorem conwayFraction_posTwist_eq_psl2Z (T : ConwayTangle) : conwayFraction (.posTwist T) =
    psl2ZSlopeAction (ModularGroup.T : PSL(2, ℤ)) (conwayFraction T) :=
  (psl2ZSlopeAction_T _).symm
theorem conwayFraction_negTwist_eq_psl2Z (T : ConwayTangle) : conwayFraction (.negTwist T) =
    psl2ZSlopeAction ((ModularGroup.T : PSL(2, ℤ))⁻¹) (conwayFraction T) :=
  (psl2ZSlopeAction_T_inv _).symm
theorem conwayFraction_rot90_eq_psl2Z (T : ConwayTangle) : conwayFraction (.rot90 T) =
    psl2ZSlopeAction (ModularGroup.S : PSL(2, ℤ)) (conwayFraction T) :=
  (psl2ZSlopeAction_S _).symm
theorem conwayFraction_applyIntTwists_eq_psl2Z (n : ℤ) (T : ConwayTangle) :
    conwayFraction (applyIntTwists n T) =
      psl2ZSlopeAction ((ModularGroup.T : PSL(2, ℤ)) ^ n) (conwayFraction T) :=
  (conwayFraction_applyIntTwists n T).trans (psl2ZSlopeAction_T_zpow n _).symm
/-- Parity-indexed continued-fraction word in `{S, T} ⊂ PSL(2, ℤ)`. -/
@[expose] def psl2ZOfCFStep (s : Bool) : List ℤ → PSL(2, ℤ)
  | [] => 1
  | a :: L => (ModularGroup.T : PSL(2, ℤ)) ^ (if s then -a else a) *
      (ModularGroup.S : PSL(2, ℤ)) * psl2ZOfCFStep (!s) L
/-- Explicit word in `{S, T} ⊂ PSL(2, ℤ)` realizing `rationalTangleOfCF L` from `∞`. -/
@[expose] def psl2ZOfCF (L : List ℤ) : PSL(2, ℤ) := psl2ZOfCFStep false L
lemma psl2ZOfCF_def (L : List ℤ) : psl2ZOfCF L = psl2ZOfCFStep false L := rfl
@[simp, grind =] lemma psl2ZOfCF_nil : psl2ZOfCF [] = 1 := rfl
private lemma psl2ZOfCFStep_not_eq (s : Bool) (L : List ℤ) :
    psl2ZOfCFStep (!s) L = psl2ZOfCFStep s (L.map (- ·)) := by
  induction L generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, psl2ZOfCFStep, psl2ZOfCFStep]; cases s
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ih true)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_neg]
      exact congrArg _ (ih false)
@[simp, grind =] lemma psl2ZOfCF_cons (a : ℤ) (L : List ℤ) :
    psl2ZOfCF (a :: L) = (ModularGroup.T : PSL(2, ℤ)) ^ a * (ModularGroup.S : PSL(2, ℤ)) *
      psl2ZOfCF (L.map (- ·)) := by
  rw [psl2ZOfCF_def, psl2ZOfCFStep, psl2ZOfCFStep_not_eq false L]; rfl
private lemma psl2ZSlopeAction_psl2ZOfCFStep (L : List ℤ) (s : Bool) :
    psl2ZSlopeAction (psl2ZOfCFStep s L) ⊤ =
      if s then slopeNeg (conwayFraction (rationalTangleOfCF L))
      else conwayFraction (rationalTangleOfCF L) := by
  induction L generalizing s with
  | nil => cases s <;> simp [psl2ZOfCFStep]
  | cons a L ih =>
    rw [psl2ZOfCFStep, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      conwayFraction_rationalTangleOfCF_cons, cfStep_def]
    cases s
    · simp only [Bool.not_false, ↓reduceIte, ih true, psl2ZSlopeAction_S, psl2ZSlopeAction_T_zpow,
        slopeInv_slopeNeg, slopeNeg_slopeNeg, Bool.false_eq_true]
      cases slopeInv (conwayFraction (rationalTangleOfCF L)) <;>
        simp [← WithTop.coe_add, add_comm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih false, psl2ZSlopeAction_S,
        psl2ZSlopeAction_T_zpow]
      cases slopeInv (conwayFraction (rationalTangleOfCF L)) with
      | top => rfl
      | coe q => simp only [slopeNeg_coe, ← WithTop.coe_add, WithTop.coe_inj]; push_cast; ring
/-- The word `psl2ZOfCF L` maps `∞` to `conwayFraction (rationalTangleOfCF L)`. -/
theorem psl2ZSlopeAction_psl2ZOfCF_top (L : List ℤ) :
    psl2ZSlopeAction (psl2ZOfCF L) ⊤ = conwayFraction (rationalTangleOfCF L) := by
  simpa [psl2ZOfCF_def] using psl2ZSlopeAction_psl2ZOfCFStep L false
/-- **$\mathrm{PSL}_2(\mathbb{Z})$ pillowcase action on rational tangles**. -/
theorem psl2Z_pillowcaseAction_rationalTangle : ((ModularGroup.S : PSL(2, ℤ)) ^ 2 = 1 ∧
      ((ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ))) ^ 3 = 1) ∧
    Subgroup.closure {(ModularGroup.S : PSL(2, ℤ)), (ModularGroup.T : PSL(2, ℤ))} = ⊤ ∧
    Function.Injective psl2ZSlopeAction ∧ (∀ T : ConwayTangle, conwayFraction (.posTwist T) =
        psl2ZSlopeAction (ModularGroup.T : PSL(2, ℤ)) (conwayFraction T) ∧
      conwayFraction (.rot90 T) =
        psl2ZSlopeAction (ModularGroup.S : PSL(2, ℤ)) (conwayFraction T)) ∧
    (∀ (g : PSL(2, ℤ)) (α β : WithTop ℚ),
      slopeDist (psl2ZSlopeAction g α) (psl2ZSlopeAction g β) = slopeDist α β) ∧
    (∀ α β : WithTop ℚ, ∃ g : PSL(2, ℤ), psl2ZSlopeAction g α = β) ∧
    (∀ g : PSL(2, ℤ), psl2ZSlopeAction g ⊤ = ⊤ ↔
      g ∈ Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ))) ∧
    (∀ L : List ℤ, psl2ZSlopeAction (psl2ZOfCF L) ⊤ = conwayFraction (rationalTangleOfCF L)) :=
  ⟨⟨psl2Z_S_sq, psl2Z_ST_cube⟩, psl2Z_closure_S_T, psl2ZSlopeAction_injective,
    fun T ↦ ⟨conwayFraction_posTwist_eq_psl2Z T, conwayFraction_rot90_eq_psl2Z T⟩,
    psl2ZSlopeAction_slopeDist, psl2ZSlopeAction_transitive, psl2ZSlopeAction_stab_top_iff,
    psl2ZSlopeAction_psl2ZOfCF_top⟩
end PSL2ZPillowcaseAction
section KauffmanSkeinDeterminants
/-! ### Kauffman Bracket Skein Module, Complex Specialization, and Link Determinants -/
open TauCeti.TemperleyLieb (jonesDelta jonesDelta_def jonesDelta_inv mul_jonesDelta_add_inv)
universe u
section VecOps
variable {R : Type u} [CommRing R]
/-- Horizontal tangle sum operation on Kauffman skein coordinate vectors `p |∞⟩ + q |0⟩`. -/
@[expose] def hsumVec (a : Rˣ) (v₁ v₂ : R × R) : R × R :=
  (jonesDelta a * v₁.1 * v₂.1 + v₁.1 * v₂.2 + v₁.2 * v₂.1, v₁.2 * v₂.2)
lemma hsumVec_def (a : Rˣ) (v₁ v₂ : R × R) : hsumVec a v₁ v₂ =
    (jonesDelta a * v₁.1 * v₂.1 + v₁.1 * v₂.2 + v₁.2 * v₂.1, v₁.2 * v₂.2) := rfl
@[simp, grind =] lemma hsumVec_fst (a : Rˣ) (v₁ v₂ : R × R) :
    (hsumVec a v₁ v₂).1 = jonesDelta a * v₁.1 * v₂.1 + v₁.1 * v₂.2 + v₁.2 * v₂.1 := rfl
@[simp, grind =] lemma hsumVec_snd (a : Rˣ) (v₁ v₂ : R × R) :
    (hsumVec a v₁ v₂).2 = v₁.2 * v₂.2 := rfl
/-- Vertical tangle sum operation on Kauffman skein coordinate vectors `p |∞⟩ + q |0⟩`. -/
@[expose] def vsumVec (a : Rˣ) (v₁ v₂ : R × R) : R × R :=
  (v₁.1 * v₂.1, jonesDelta a * v₁.2 * v₂.2 + v₁.1 * v₂.2 + v₁.2 * v₂.1)
lemma vsumVec_def (a : Rˣ) (v₁ v₂ : R × R) : vsumVec a v₁ v₂ =
    (v₁.1 * v₂.1, jonesDelta a * v₁.2 * v₂.2 + v₁.1 * v₂.2 + v₁.2 * v₂.1) := rfl
@[simp, grind =] lemma vsumVec_fst (a : Rˣ) (v₁ v₂ : R × R) :
    (vsumVec a v₁ v₂).1 = v₁.1 * v₂.1 := rfl
@[simp, grind =] lemma vsumVec_snd (a : Rˣ) (v₁ v₂ : R × R) :
    (vsumVec a v₁ v₂).2 = jonesDelta a * v₁.2 * v₂.2 + v₁.1 * v₂.2 + v₁.2 * v₂.1 := rfl
lemma hsumVec_comm (a : Rˣ) (v₁ v₂ : R × R) : hsumVec a v₁ v₂ = hsumVec a v₂ v₁ := by
  ext <;> simp <;> ring
lemma hsumVec_assoc (a : Rˣ) (v₁ v₂ v₃ : R × R) :
    hsumVec a (hsumVec a v₁ v₂) v₃ = hsumVec a v₁ (hsumVec a v₂ v₃) := by ext <;> simp <;> ring
lemma vsumVec_comm (a : Rˣ) (v₁ v₂ : R × R) : vsumVec a v₁ v₂ = vsumVec a v₂ v₁ := by
  ext <;> simp <;> ring
@[simp] lemma hsumVec_inv (a : Rˣ) (v₁ v₂ : R × R) : hsumVec a⁻¹ v₁ v₂ = hsumVec a v₁ v₂ := by
  ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_inv]
@[simp] lemma vsumVec_inv (a : Rˣ) (v₁ v₂ : R × R) : vsumVec a⁻¹ v₁ v₂ = vsumVec a v₁ v₂ := by
  ext <;> simp only [vsumVec_fst, vsumVec_snd, jonesDelta_inv]
private lemma hsumVec_pos (a : Rˣ) (v : R × R) : hsumVec a v ((a : R), ((a⁻¹ : Rˣ) : R)) =
    (-(a : R) ^ 3 * v.1 + (a : R) * v.2, ((a⁻¹ : Rˣ) : R) * v.2) := by
  ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_def] <;>
    [linear_combination -(((a⁻¹ : Rˣ) : R) * v.1) * a.mul_inv; ring]
private lemma hsumVec_neg (a : Rˣ) (v : R × R) : hsumVec a v (((a⁻¹ : Rˣ) : R), (a : R)) =
    (-((a⁻¹ : Rˣ) : R) ^ 3 * v.1 + ((a⁻¹ : Rˣ) : R) * v.2, (a : R) * v.2) := by
  ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_def] <;>
    [linear_combination -((a : R) * v.1) * a.mul_inv; ring]
private lemma hsumVec_twist_cancel (u ui : R) (h : u * ui = 1) (v : R × R) :
    (-ui ^ 3 * (-u ^ 3 * v.1 + u * v.2) + ui * (ui * v.2), u * (ui * v.2)) = v := by
  have h3 : u ^ 3 * ui ^ 3 = 1 := by rw [← mul_pow, h, one_pow]
  ext <;> [linear_combination v.1 * h3 - (v.2 * ui ^ 2) * h; linear_combination v.2 * h]
private lemma hsumVec_pos_neg (a : Rˣ) (v : R × R) :
    hsumVec a (hsumVec a v ((a : R), ((a⁻¹ : Rˣ) : R))) (((a⁻¹ : Rˣ) : R), (a : R)) = v := by
  rw [hsumVec_pos, hsumVec_neg]; exact hsumVec_twist_cancel _ _ a.mul_inv v
private lemma hsumVec_neg_pos (a : Rˣ) (v : R × R) :
    hsumVec a (hsumVec a v (((a⁻¹ : Rˣ) : R), (a : R))) ((a : R), ((a⁻¹ : Rˣ) : R)) = v := by
  rw [hsumVec_neg, hsumVec_pos]; exact hsumVec_twist_cancel _ _ a.inv_mul v
/-- Kauffman bracket skein coordinate vector `(p, q)` representing `p |∞⟩ + q |0⟩`. -/
@[expose] def kauffmanVec (a : Rˣ) : ConwayTangle → R × R
  | .zero => (0, 1) | .infty => (1, 0)
  | .posTwist T => hsumVec a (kauffmanVec a T) ((a : R), ((a⁻¹ : Rˣ) : R))
  | .negTwist T => hsumVec a (kauffmanVec a T) (((a⁻¹ : Rˣ) : R), (a : R))
  | .rot90 T => (kauffmanVec a T).swap | .mirror T => kauffmanVec a⁻¹ T
  | .hsum T₁ T₂ => hsumVec a (kauffmanVec a T₁) (kauffmanVec a T₂)
  | .vsum T₁ T₂ => vsumVec a (kauffmanVec a T₁) (kauffmanVec a T₂)
@[simp, grind =] lemma kauffmanVec_zero (a : Rˣ) : kauffmanVec a .zero = (0, 1) := rfl
@[simp, grind =] lemma kauffmanVec_infty (a : Rˣ) : kauffmanVec a .infty = (1, 0) := rfl
@[simp, grind =] lemma kauffmanVec_posTwist (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.posTwist T) = hsumVec a (kauffmanVec a T) ((a : R), ((a⁻¹ : Rˣ) : R)) := rfl
@[simp, grind =] lemma kauffmanVec_negTwist (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.negTwist T) = hsumVec a (kauffmanVec a T) (((a⁻¹ : Rˣ) : R), (a : R)) := rfl
@[simp, grind =] lemma kauffmanVec_rot90 (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.rot90 T) = (kauffmanVec a T).swap := rfl
@[simp, grind =] lemma kauffmanVec_mirror (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.mirror T) = kauffmanVec a⁻¹ T := rfl
@[simp, grind =] lemma kauffmanVec_hsum (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    kauffmanVec a (.hsum T₁ T₂) = hsumVec a (kauffmanVec a T₁) (kauffmanVec a T₂) := rfl
@[simp, grind =] lemma kauffmanVec_vsum (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    kauffmanVec a (.vsum T₁ T₂) = vsumVec a (kauffmanVec a T₁) (kauffmanVec a T₂) := rfl
lemma kauffmanVec_map {S : Type*} [CommRing S] (f : R →+* S) (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec (Units.map f.toMonoidHom a) T = (f (kauffmanVec a T).1, f (kauffmanVec a T).2) := by
  have hj (b : Rˣ) : jonesDelta (Units.map f.toMonoidHom b) = f (jonesDelta b) := by
    simp only [jonesDelta_def, map_neg, map_add, map_pow]; rfl
  induction T generalizing a with
  | zero | infty => simp
  | posTwist _ ih | negTwist _ ih =>
    simp only [kauffmanVec_posTwist, kauffmanVec_negTwist, ih a, hsumVec, hj a]; ext <;> simp
  | rot90 _ ih => simp only [kauffmanVec_rot90, ih a, Prod.swap]
  | mirror _ ih => simpa only [kauffmanVec_mirror, map_inv] using ih a⁻¹
  | hsum _ _ ih₁ ih₂ | vsum _ _ ih₁ ih₂ =>
    simp only [kauffmanVec_hsum, kauffmanVec_vsum, ih₁ a, ih₂ a, hsumVec, vsumVec, hj a]
    ext <;> simp
theorem kauffmanVec_posTwist_negTwist (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.posTwist (.negTwist T)) = kauffmanVec a T := hsumVec_neg_pos a (kauffmanVec a T)
theorem kauffmanVec_negTwist_posTwist (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.negTwist (.posTwist T)) = kauffmanVec a T := hsumVec_pos_neg a (kauffmanVec a T)
theorem kauffmanVec_rot90_rot90 (a : Rˣ) (T : ConwayTangle) :
    kauffmanVec a (.rot90 (.rot90 T)) = kauffmanVec a T := Prod.swap_swap _
theorem kauffmanVec_hsum_comm (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    kauffmanVec a (.hsum T₁ T₂) = kauffmanVec a (.hsum T₂ T₁) := hsumVec_comm a _ _
theorem kauffmanVec_flype_hsum (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    kauffmanVec a (.hsum (.posTwist T₁) T₂) = kauffmanVec a (.hsum T₁ (.posTwist T₂)) := by
  simp only [kauffmanVec_hsum, kauffmanVec_posTwist]
  rw [hsumVec_assoc, hsumVec_comm a ((a : R), ((a⁻¹ : Rˣ) : R)) _, ← hsumVec_assoc]
end VecOps

/-- Basis element `|T⟩` in the free `R`-module `ConwayTangle →₀ R`. -/
@[expose] noncomputable def tangleSkein2Basis (R : Type u) [CommRing R] (T : ConwayTangle) :
    ConwayTangle →₀ R := Finsupp.single T (1 : R)
/-- Inductive Kauffman bracket skein relation on `ConwayTangle →₀ R`. -/
inductive TangleSkein2Mem {R : Type u} [CommRing R] (a : Rˣ) : (ConwayTangle →₀ R) → Prop
  | zero : TangleSkein2Mem a 0
  | add {x y} : TangleSkein2Mem a x → TangleSkein2Mem a y → TangleSkein2Mem a (x + y)
  | smul (c : R) {x} : TangleSkein2Mem a x → TangleSkein2Mem a (c • x)
  | posTwist (T : ConwayTangle) : TangleSkein2Mem a (tangleSkein2Basis R (.posTwist T) -
      (((a⁻¹ : Rˣ) : R) • tangleSkein2Basis R (.hsum T .zero) +
        (a : R) • tangleSkein2Basis R (.hsum T .infty)))
  | negTwist (T : ConwayTangle) : TangleSkein2Mem a (tangleSkein2Basis R (.negTwist T) -
      ((a : R) • tangleSkein2Basis R (.hsum T .zero) +
        ((a⁻¹ : Rˣ) : R) • tangleSkein2Basis R (.hsum T .infty)))
  | rot90_zero : TangleSkein2Mem a (tangleSkein2Basis R (.rot90 .zero) - tangleSkein2Basis R .infty)
  | rot90_infty : TangleSkein2Mem a (tangleSkein2Basis R (.rot90 .infty) -
    tangleSkein2Basis R .zero)
  | hsum_zero_zero :
      TangleSkein2Mem a (tangleSkein2Basis R (.hsum .zero .zero) - tangleSkein2Basis R .zero)
  | hsum_zero_infty :
      TangleSkein2Mem a (tangleSkein2Basis R (.hsum .zero .infty) - tangleSkein2Basis R .infty)
  | hsum_infty_zero :
      TangleSkein2Mem a (tangleSkein2Basis R (.hsum .infty .zero) - tangleSkein2Basis R .infty)
  | hsum_infty_infty : TangleSkein2Mem a
      (tangleSkein2Basis R (.hsum .infty .infty) - jonesDelta a • tangleSkein2Basis R .infty)
  | vsum_zero_zero : TangleSkein2Mem a
      (tangleSkein2Basis R (.vsum .zero .zero) - jonesDelta a • tangleSkein2Basis R .zero)
  | vsum_zero_infty :
      TangleSkein2Mem a (tangleSkein2Basis R (.vsum .zero .infty) - tangleSkein2Basis R .zero)
  | vsum_infty_zero :
      TangleSkein2Mem a (tangleSkein2Basis R (.vsum .infty .zero) - tangleSkein2Basis R .zero)
  | vsum_infty_infty :
      TangleSkein2Mem a (tangleSkein2Basis R (.vsum .infty .infty) - tangleSkein2Basis R .infty)
  | mirror_zero :
      TangleSkein2Mem a (tangleSkein2Basis R (.mirror .zero) - tangleSkein2Basis R .zero)
  | mirror_infty :
      TangleSkein2Mem a (tangleSkein2Basis R (.mirror .infty) - tangleSkein2Basis R .infty)
  | mirror_posTwist (T : ConwayTangle) : TangleSkein2Mem a
      (tangleSkein2Basis R (.mirror (.posTwist T)) - tangleSkein2Basis R (.negTwist (.mirror T)))
  | mirror_negTwist (T : ConwayTangle) : TangleSkein2Mem a
      (tangleSkein2Basis R (.mirror (.negTwist T)) - tangleSkein2Basis R (.posTwist (.mirror T)))
  | mirror_rot90 (T : ConwayTangle) : TangleSkein2Mem a
      (tangleSkein2Basis R (.mirror (.rot90 T)) - tangleSkein2Basis R (.rot90 (.mirror T)))
  | mirror_mirror (T : ConwayTangle) :
      TangleSkein2Mem a (tangleSkein2Basis R (.mirror (.mirror T)) - tangleSkein2Basis R T)
  | mirror_hsum (T₁ T₂ : ConwayTangle) : TangleSkein2Mem a
      (tangleSkein2Basis R (.mirror (.hsum T₁ T₂)) -
        tangleSkein2Basis R (.hsum (.mirror T₁) (.mirror T₂)))
  | mirror_vsum (T₁ T₂ : ConwayTangle) : TangleSkein2Mem a
      (tangleSkein2Basis R (.mirror (.vsum T₁ T₂)) -
        tangleSkein2Basis R (.vsum (.mirror T₁) (.mirror T₂)))
  | rot90Free {x} :
      TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R ConwayTangle.rot90 x)
  | hsumFreeLeft (T₂ : ConwayTangle) {x} :
      TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R (fun T₁ ↦ .hsum T₁ T₂) x)
  | hsumFreeRight (T₁ : ConwayTangle) {x} :
      TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R (fun T₂ ↦ .hsum T₁ T₂) x)
  | vsumFreeLeft (T₂ : ConwayTangle) {x} :
      TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R (fun T₁ ↦ .vsum T₁ T₂) x)
  | vsumFreeRight (T₁ : ConwayTangle) {x} :
      TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R (fun T₂ ↦ .vsum T₁ T₂) x)
/-- Kauffman bracket skein submodule of `ConwayTangle →₀ R` at parameter `a : Rˣ`. -/
def tangleSkein2Submodule (R : Type u) [CommRing R] (a : Rˣ) :
    Submodule R (ConwayTangle →₀ R) where
  carrier := {x | TangleSkein2Mem a x}; zero_mem' := TangleSkein2Mem.zero
  add_mem' := TangleSkein2Mem.add; smul_mem' := TangleSkein2Mem.smul
/-- Conway $2$-tangle Kauffman skein module `(ConwayTangle →₀ R) ⧸ tangleSkein2Submodule`. -/
abbrev TangleSkein2 (R : Type u) [CommRing R] (a : Rˣ) : Type u :=
  (ConwayTangle →₀ R) ⧸ tangleSkein2Submodule R a
/-- Skein class `[T]` of a Conway tangle diagram `T` in `TangleSkein2 R a`. -/
noncomputable def TangleSkein2.mk {R : Type u} [CommRing R] (a : Rˣ) (T : ConwayTangle) :
    TangleSkein2 R a := Submodule.Quotient.mk (tangleSkein2Basis R T)
section SkeinIsoHelpers
variable {R : Type u} [CommRing R]
private noncomputable def kauffmanEval (a : Rˣ) : (ConwayTangle →₀ R) →ₗ[R] R × R :=
  Finsupp.linearCombination R (kauffmanVec a)
private lemma kauffmanEval_lmap_zero (a : Rˣ) (f : ConwayTangle → ConwayTangle)
    (L : R × R →ₗ[R] R × R) (hL : ∀ T, kauffmanVec a (f T) = L (kauffmanVec a T))
    {x : ConwayTangle →₀ R} (hx : kauffmanEval a x = 0) :
    kauffmanEval a (Finsupp.lmapDomain R R f x) = 0 := by
  have hmap (y : ConwayTangle →₀ R) :
      kauffmanEval a (Finsupp.lmapDomain R R f y) = L (kauffmanEval a y) := by
    rw [kauffmanEval, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    induction y using Finsupp.induction with
    | zero => simp
    | single_add _ _ _ _ _ ih =>
      simp only [map_add, map_smul, Finsupp.linearCombination_single, Function.comp_apply, hL, ih]
  rw [hmap, hx, map_zero]
private lemma kauffmanEval_eq_zero_of_mem (a : Rˣ) {x : ConwayTangle →₀ R}
    (hx : TangleSkein2Mem a x) : kauffmanEval a x = 0 := by
  let hL (T₂ : ConwayTangle) : R × R →ₗ[R] R × R := ⟨⟨(hsumVec a · (kauffmanVec a T₂)),
    fun _ _ ↦ by ext <;> simp <;> ring⟩, fun _ _ ↦ by ext <;> simp <;> ring⟩
  let vL (T₂ : ConwayTangle) : R × R →ₗ[R] R × R := ⟨⟨(vsumVec a · (kauffmanVec a T₂)),
    fun _ _ ↦ by ext <;> simp <;> ring⟩, fun _ _ ↦ by ext <;> simp <;> ring⟩
  induction hx with
  | zero => exact map_zero _
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul _ _ ih => rw [map_smul, ih, smul_zero]
  | posTwist _ | negTwist _ =>
    simp only [kauffmanEval, tangleSkein2Basis, map_sub, map_add, map_smul,
      Finsupp.linearCombination_single, one_smul, kauffmanVec_posTwist, kauffmanVec_negTwist,
      kauffmanVec_hsum, kauffmanVec_zero, kauffmanVec_infty]; ext <;> simp <;> ring
  | rot90_zero | rot90_infty | hsum_zero_zero | hsum_zero_infty | hsum_infty_zero
  | hsum_infty_infty | vsum_zero_zero | vsum_zero_infty | vsum_infty_zero | vsum_infty_infty
  | mirror_zero | mirror_infty | mirror_posTwist | mirror_negTwist | mirror_rot90
  | mirror_mirror | mirror_hsum | mirror_vsum =>
    ext <;> simp only [kauffmanEval, tangleSkein2Basis, map_sub, map_smul,
      Finsupp.linearCombination_single, one_smul, kauffmanVec_rot90, kauffmanVec_hsum,
      kauffmanVec_vsum, kauffmanVec_mirror, kauffmanVec_posTwist, kauffmanVec_negTwist,
      kauffmanVec_zero, kauffmanVec_infty, hsumVec, vsumVec, jonesDelta_inv, inv_inv,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero] <;> ring
  | rot90Free _ ih =>
    exact kauffmanEval_lmap_zero a _ ⟨⟨Prod.swap, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (fun _ ↦ rfl) ih
  | hsumFreeLeft T₂ _ ih => exact kauffmanEval_lmap_zero a (.hsum · T₂) (hL T₂) (fun _ ↦ rfl) ih
  | hsumFreeRight T₁ _ ih =>
    exact kauffmanEval_lmap_zero a (.hsum T₁) (hL T₁) (fun _ ↦ hsumVec_comm a _ _) ih
  | vsumFreeLeft T₂ _ ih => exact kauffmanEval_lmap_zero a (.vsum · T₂) (vL T₂) (fun _ ↦ rfl) ih
  | vsumFreeRight T₁ _ ih =>
    exact kauffmanEval_lmap_zero a (.vsum T₁) (vL T₁) (fun _ ↦ vsumVec_comm a _ _) ih
private noncomputable def tangleSkein2OfVec (a : Rˣ) : R × R →ₗ[R] TangleSkein2 R a where
  toFun p := p.1 • TangleSkein2.mk a .infty + p.2 • TangleSkein2.mk a .zero
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module
private lemma tangleSkein2_qeq (a : Rˣ) {x y : ConwayTangle →₀ R} (h : TangleSkein2Mem a (x - y)) :
    (Submodule.Quotient.mk x : TangleSkein2 R a) = Submodule.Quotient.mk y :=
  sub_eq_zero.mp (by rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]; exact h)
private lemma tangleSkein2_mkeq (a : Rˣ) {T₁ T₂ : ConwayTangle}
    (h : TangleSkein2Mem a (tangleSkein2Basis R T₁ - tangleSkein2Basis R T₂)) :
    TangleSkein2.mk a T₁ = TangleSkein2.mk a T₂ := tangleSkein2_qeq a h
private lemma tangleSkein2_lmap_mk (a : Rˣ) (f : ConwayTangle → ConwayTangle)
    (hf : ∀ {x}, TangleSkein2Mem a x → TangleSkein2Mem a (Finsupp.lmapDomain R R f x))
    {T : ConwayTangle} {c₁ c₂ : R} (h : TangleSkein2.mk a T =
      c₁ • TangleSkein2.mk a .infty + c₂ • TangleSkein2.mk a .zero) : TangleSkein2.mk a (f T) =
      c₁ • TangleSkein2.mk a (f .infty) + c₂ • TangleSkein2.mk a (f .zero) := by
  let φ := Submodule.mapQ (tangleSkein2Submodule R a) (tangleSkein2Submodule R a)
    (Finsupp.lmapDomain R R f) (fun _ hx ↦ hf hx)
  have hφ (X) : φ (TangleSkein2.mk a X) = TangleSkein2.mk a (f X) := by
    change Submodule.Quotient.mk (Finsupp.lmapDomain R R f (Finsupp.single X 1)) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl
  rw [← hφ T, h, map_add, map_smul, map_smul, hφ, hφ]
private lemma tangleSkein2OfVec_rot90 (a : Rˣ) {T : ConwayTangle} {v : R × R}
    (hT : TangleSkein2.mk a T = tangleSkein2OfVec a v) :
    TangleSkein2.mk a (.rot90 T) = tangleSkein2OfVec a v.swap := by
  rw [tangleSkein2_lmap_mk a _ TangleSkein2Mem.rot90Free hT,
    tangleSkein2_mkeq a .rot90_zero, tangleSkein2_mkeq a .rot90_infty]
  dsimp [tangleSkein2OfVec]; module
private lemma tangleSkein2OfVec_hsum (a : Rˣ) {T₁ T₂ : ConwayTangle} {v₁ v₂ : R × R}
    (h₁ : TangleSkein2.mk a T₁ = tangleSkein2OfVec a v₁)
    (h₂ : TangleSkein2.mk a T₂ = tangleSkein2OfVec a v₂) :
    TangleSkein2.mk a (.hsum T₁ T₂) = tangleSkein2OfVec a (hsumVec a v₁ v₂) := by
  have hii : TangleSkein2.mk a (.hsum .infty .infty) = jonesDelta a • TangleSkein2.mk a .infty :=
    by simpa [TangleSkein2.mk] using tangleSkein2_qeq a .hsum_infty_infty
  rw [tangleSkein2_lmap_mk a (.hsum · T₂) (.hsumFreeLeft T₂) h₁,
    tangleSkein2_lmap_mk a (.hsum .infty) (.hsumFreeRight .infty) h₂,
    tangleSkein2_lmap_mk a (.hsum .zero) (.hsumFreeRight .zero) h₂,
    tangleSkein2_mkeq a .hsum_zero_zero, tangleSkein2_mkeq a .hsum_zero_infty,
    tangleSkein2_mkeq a .hsum_infty_zero, hii]; dsimp [tangleSkein2OfVec]; module
private lemma tangleSkein2OfVec_vsum (a : Rˣ) {T₁ T₂ : ConwayTangle} {v₁ v₂ : R × R}
    (h₁ : TangleSkein2.mk a T₁ = tangleSkein2OfVec a v₁)
    (h₂ : TangleSkein2.mk a T₂ = tangleSkein2OfVec a v₂) :
    TangleSkein2.mk a (.vsum T₁ T₂) = tangleSkein2OfVec a (vsumVec a v₁ v₂) := by
  have hzz : TangleSkein2.mk a (.vsum .zero .zero) = jonesDelta a • TangleSkein2.mk a .zero :=
    by simpa [TangleSkein2.mk] using tangleSkein2_qeq a .vsum_zero_zero
  rw [tangleSkein2_lmap_mk a (.vsum · T₂) (.vsumFreeLeft T₂) h₁,
    tangleSkein2_lmap_mk a (.vsum .infty) (.vsumFreeRight .infty) h₂,
    tangleSkein2_lmap_mk a (.vsum .zero) (.vsumFreeRight .zero) h₂, hzz,
    tangleSkein2_mkeq a .vsum_zero_infty, tangleSkein2_mkeq a .vsum_infty_zero,
    tangleSkein2_mkeq a .vsum_infty_infty]; dsimp [tangleSkein2OfVec]; module
private lemma tangleSkein2OfVec_twist (a : Rˣ) {T' T : ConwayTangle} {c₀ c₁ : R} {v : R × R}
    (hs : TangleSkein2.mk a T' =
      c₀ • TangleSkein2.mk a (.hsum T .zero) + c₁ • TangleSkein2.mk a (.hsum T .infty))
    (hT : TangleSkein2.mk a T = tangleSkein2OfVec a v) :
    TangleSkein2.mk a T' = tangleSkein2OfVec a (hsumVec a v (c₁, c₀)) := by
  rw [hs, tangleSkein2OfVec_hsum (v₂ := (0, 1)) a hT (by simp [tangleSkein2OfVec]),
    tangleSkein2OfVec_hsum (v₂ := (1, 0)) a hT (by simp [tangleSkein2OfVec])]
  dsimp [tangleSkein2OfVec]; simp only [mul_one, mul_zero, add_zero, zero_add, zero_smul]; module
private lemma tangleSkein2_mk_eq_vec_aux (a : Rˣ) (T : ConwayTangle) :
    TangleSkein2.mk a T = tangleSkein2OfVec a (kauffmanVec a T) ∧
      TangleSkein2.mk a (.mirror T) = tangleSkein2OfVec a (kauffmanVec a (.mirror T)) := by
  have hp (X) : TangleSkein2.mk a (.posTwist X) = ((a⁻¹ : Rˣ) : R) •
      TangleSkein2.mk a (.hsum X .zero) + (a : R) • TangleSkein2.mk a (.hsum X .infty) := by
    simpa [TangleSkein2.mk] using tangleSkein2_qeq a (.posTwist X)
  have hn (X) : TangleSkein2.mk a (.negTwist X) = (a : R) • TangleSkein2.mk a (.hsum X .zero) +
      ((a⁻¹ : Rˣ) : R) • TangleSkein2.mk a (.hsum X .infty) := by
    simpa [TangleSkein2.mk] using tangleSkein2_qeq a (.negTwist X)
  induction T with
  | zero => exact ⟨by simp [tangleSkein2OfVec],
      (tangleSkein2_mkeq a .mirror_zero).trans (by simp [tangleSkein2OfVec])⟩
  | infty => exact ⟨by simp [tangleSkein2OfVec],
      (tangleSkein2_mkeq a .mirror_infty).trans (by simp [tangleSkein2OfVec])⟩
  | posTwist T ih => exact ⟨tangleSkein2OfVec_twist a (hp T) ih.1,
      (tangleSkein2_mkeq a (.mirror_posTwist T)).trans
        (by simpa [kauffmanVec] using tangleSkein2OfVec_twist a (hn (.mirror T)) ih.2)⟩
  | negTwist T ih => exact ⟨tangleSkein2OfVec_twist a (hn T) ih.1,
      (tangleSkein2_mkeq a (.mirror_negTwist T)).trans
        (by simpa [kauffmanVec] using tangleSkein2OfVec_twist a (hp (.mirror T)) ih.2)⟩
  | rot90 T ih => exact ⟨tangleSkein2OfVec_rot90 a ih.1,
      (tangleSkein2_mkeq a (.mirror_rot90 T)).trans (tangleSkein2OfVec_rot90 a ih.2)⟩
  | mirror T ih => exact ⟨ih.2,
      (tangleSkein2_mkeq a (.mirror_mirror T)).trans (by simpa [kauffmanVec] using ih.1)⟩
  | hsum T₁ T₂ ih₁ ih₂ => exact ⟨tangleSkein2OfVec_hsum a ih₁.1 ih₂.1,
      (tangleSkein2_mkeq a (.mirror_hsum T₁ T₂)).trans
        (by simpa [kauffmanVec] using tangleSkein2OfVec_hsum a ih₁.2 ih₂.2)⟩
  | vsum T₁ T₂ ih₁ ih₂ => exact ⟨tangleSkein2OfVec_vsum a ih₁.1 ih₂.1,
      (tangleSkein2_mkeq a (.mirror_vsum T₁ T₂)).trans
        (by simpa [kauffmanVec] using tangleSkein2OfVec_vsum a ih₁.2 ih₂.2)⟩
end SkeinIsoHelpers
/-- Isomorphism `TangleSkein2 R a ≃ₗ[R] R × R` showing `TangleSkein2 R a` is free of rank $2$
with basis `{|∞⟩, |0⟩}`. -/
noncomputable def TangleSkein2.equivProd (R : Type u) [CommRing R] (a : Rˣ) :
    TangleSkein2 R a ≃ₗ[R] R × R :=
  let toProd : TangleSkein2 R a →ₗ[R] R × R := Submodule.liftQ (tangleSkein2Submodule R a)
    (kauffmanEval a) (fun _ hx ↦ LinearMap.mem_ker.mpr (kauffmanEval_eq_zero_of_mem a hx))
  LinearEquiv.ofLinearMap toProd (tangleSkein2OfVec a)
    (by ext <;> simp [toProd, tangleSkein2OfVec, TangleSkein2.mk, kauffmanEval, tangleSkein2Basis])
    ((LinearMap.cancel_right (tangleSkein2Submodule R a).mkQ_surjective).mp <|
      Finsupp.lhom_ext fun T c ↦ by
        have h : (Finsupp.single T c : ConwayTangle →₀ R) = c • tangleSkein2Basis R T := by
          rw [tangleSkein2Basis, Finsupp.smul_single, smul_eq_mul, mul_one]
        have hm : (tangleSkein2Submodule R a).mkQ (tangleSkein2Basis R T) =
            TangleSkein2.mk a T := rfl
        have hto : toProd (TangleSkein2.mk a T) = kauffmanVec a T := by
          simp [toProd, TangleSkein2.mk, kauffmanEval, tangleSkein2Basis]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, h, map_smul, hm, hto,
          ← (tangleSkein2_mk_eq_vec_aux a T).1])
@[simp] lemma TangleSkein2.equivProd_mk {R : Type u} [CommRing R] (a : Rˣ) (T : ConwayTangle) :
    TangleSkein2.equivProd R a (TangleSkein2.mk a T) = kauffmanVec a T := by
  simp [TangleSkein2.equivProd, TangleSkein2.mk, kauffmanEval, tangleSkein2Basis]
theorem TangleSkein2.mk_eq_iff {R : Type u} [CommRing R] (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    TangleSkein2.mk a T₁ = TangleSkein2.mk a T₂ ↔ kauffmanVec a T₁ = kauffmanVec a T₂ := by
  rw [← (TangleSkein2.equivProd R a).injective.eq_iff, TangleSkein2.equivProd_mk,
    TangleSkein2.equivProd_mk]
theorem TangleSkein2.mk_infty_ne_zero {R : Type u} [CommRing R] [Nontrivial R] (a : Rˣ) :
    TangleSkein2.mk a .infty ≠ TangleSkein2.mk a .zero := fun h ↦ by
  have h1 := congrArg Prod.fst ((TangleSkein2.mk_eq_iff a .infty .zero).mp h); simp at h1
instance TangleSkein2.instNontrivial {R : Type u} [CommRing R] [Nontrivial R] (a : Rˣ) :
    Nontrivial (TangleSkein2 R a) :=
  ⟨⟨TangleSkein2.mk a .infty, TangleSkein2.mk a .zero, TangleSkein2.mk_infty_ne_zero a⟩⟩
theorem TangleSkein2.mk_posTwist_negTwist {R : Type u} [CommRing R] (a : Rˣ) (T : ConwayTangle) :
    TangleSkein2.mk a (.posTwist (.negTwist T)) = TangleSkein2.mk a T :=
  (TangleSkein2.mk_eq_iff a _ _).mpr (kauffmanVec_posTwist_negTwist a T)
theorem TangleSkein2.mk_flype_hsum {R : Type u} [CommRing R] (a : Rˣ) (T₁ T₂ : ConwayTangle) :
    TangleSkein2.mk a (.hsum (.posTwist T₁) T₂) = TangleSkein2.mk a (.hsum T₁ (.posTwist T₂)) :=
  (TangleSkein2.mk_eq_iff a _ _).mpr (kauffmanVec_flype_hsum a T₁ T₂)
/-- Complex eighth root of unity $A_0 = e^{i\pi/4} \in \mathbb{C}^\times$. -/
noncomputable def kauffmanEighthRoot : ℂˣ where
  val := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)
  inv := Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)
  val_inv := by rw [← Complex.exp_add]; simp
  inv_val := by rw [← Complex.exp_add]; simp
@[simp] lemma kauffmanEighthRoot_sq : (kauffmanEighthRoot : ℂ) ^ 2 = Complex.I := by
  change Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 2 = Complex.I
  rw [← Complex.exp_nat_mul]; convert Complex.exp_pi_div_two_mul_I using 2; push_cast; ring
@[simp] lemma kauffmanEighthRoot_pow_four : (kauffmanEighthRoot : ℂ) ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, kauffmanEighthRoot_sq, Complex.I_sq]
lemma kauffmanEighthRoot_inv_sq : ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) ^ 2 = -Complex.I := by
  have h : Complex.I * ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← kauffmanEighthRoot_sq, ← mul_pow]; simp
  linear_combination (-Complex.I) * h + ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) ^ 2 * Complex.I_sq
lemma jonesDelta_kauffmanEighthRoot : jonesDelta kauffmanEighthRoot = 0 := by
  rw [jonesDelta_def, kauffmanEighthRoot_sq, kauffmanEighthRoot_inv_sq, add_neg_cancel, neg_zero]
@[simp] lemma star_kauffmanEighthRoot :
    star (kauffmanEighthRoot : ℂ) = ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) := by
  change star (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) =
    Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_mul]
@[simp] lemma norm_kauffmanEighthRoot : ‖(kauffmanEighthRoot : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
lemma norm_kauffmanEighthRoot_inv : ‖((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [← star_kauffmanEighthRoot, norm_star, norm_kauffmanEighthRoot]
private lemma kauffmanVec_eighthRoot_rot90 (u : ℂ) (α : WithTop ℚ) (hu : ‖u‖ = 1) :
    ∃ u' : ℂ, ‖u'‖ = 1 ∧ (u * (slopeDen α : ℂ), u * Complex.I * (slopeNum α : ℂ)) =
      (u' * Complex.I * (slopeNum (slopeNeg (slopeInv α)) : ℂ),
        u' * (slopeDen (slopeNeg (slopeInv α)) : ℂ)) := by
  have hgcd : Int.gcd (-(slopeDen α : ℤ)) (slopeNum α) = 1 := by
    rw [Int.gcd_def, Int.natAbs_neg, ← Int.gcd_def, Int.gcd_comm]; exact gcd_slopeNum_slopeDen α
  obtain ⟨s, hs, hn, hd⟩ := slopeNum_den_of_hom hgcd (slopeNeg_slopeInv_eq_hom α).symm
  refine ⟨(s : ℂ) * u * Complex.I, by rcases hs with rfl | rfl <;> simp [hu], ?_⟩
  have h1 : (slopeNum (slopeNeg (slopeInv α)) : ℂ) = (s : ℂ) * -(slopeDen α : ℂ) := by
    exact_mod_cast hn
  have h2 : ((slopeDen (slopeNeg (slopeInv α)) : ℕ) : ℂ) = (s : ℂ) * (slopeNum α : ℂ) := by
    exact_mod_cast hd
  rw [h1, h2]; rcases hs with rfl | rfl <;> ext <;> simp [mul_assoc, Complex.I_mul_I]
private lemma kauffmanVec_eighthRoot_mirror (u : ℂ) (α : WithTop ℚ) (hu : ‖u‖ = 1) :
    ∃ u' : ℂ, ‖u'‖ = 1 ∧ ((starRingEnd ℂ) (u * Complex.I * (slopeNum α : ℂ)),
        (starRingEnd ℂ) (u * (slopeDen α : ℂ))) =
        (u' * Complex.I * (slopeNum (slopeNeg α) : ℂ), u' * (slopeDen (slopeNeg α) : ℂ)) := by
  have hhom : homogeneousSlope (-slopeNum α) (slopeDen α) = slopeNeg α := by
    cases α with
    | top => simp [homogeneousSlope_zero_right]
    | coe r => rw [slopeNum_coe, slopeDen_coe, homogeneousSlope_of_ne_zero (by positivity),
        slopeNeg_coe, WithTop.coe_inj]; push_cast; rw [neg_div, r.num_div_den]
  have hgcd : Int.gcd (-slopeNum α) (slopeDen α) = 1 := by
    rw [Int.gcd_def, Int.natAbs_neg, ← Int.gcd_def]; exact gcd_slopeNum_slopeDen α
  obtain ⟨s, hs, hn, hd⟩ := slopeNum_den_of_hom hgcd hhom
  simp only [map_mul, Complex.conj_I, map_intCast, map_natCast]
  refine ⟨(s : ℂ) * star u, by rcases hs with rfl | rfl <;> simp [hu], ?_⟩
  have h1 : (slopeNum (slopeNeg α) : ℂ) = (s : ℂ) * -(slopeNum α : ℂ) := by exact_mod_cast hn
  have h2 : ((slopeDen (slopeNeg α) : ℕ) : ℂ) = (s : ℂ) * (slopeDen α : ℂ) := by exact_mod_cast hd
  rw [h1, h2, Complex.star_def]; rcases hs with rfl | rfl <;> ext <;> simp
/-- **Kauffman–Lambropoulou skein ratio theorem**: for rational `T`,
`kauffmanVec A₀ T = u • (i N(α), D(α))` with `‖u‖ = 1` at `A₀ = e^{iπ/4}`. -/
theorem kauffmanVec_eighthRoot_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ kauffmanVec kauffmanEighthRoot T =
      (u * Complex.I * (slopeNum (conwayFraction T) : ℂ),
        u * (slopeDen (conwayFraction T) : ℂ)) := by
  have hA0 : (kauffmanEighthRoot : ℂ) = ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) * Complex.I := by
    rw [← kauffmanEighthRoot_sq, sq, ← mul_assoc, Units.inv_mul, one_mul]
  have hA0i : ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) = -(kauffmanEighthRoot : ℂ) * Complex.I := by
    linear_combination Complex.I * hA0 + ((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) * Complex.I_sq
  induction hT with
  | zero => exact ⟨1, norm_one, by simp⟩
  | infty => exact ⟨-Complex.I, by simp, by simp⟩
  | @posTwist X _ ih =>
    obtain ⟨u, hu, hvec⟩ := ih; refine ⟨((kauffmanEighthRoot⁻¹ : ℂˣ) : ℂ) * u, by simp [hu], ?_⟩
    obtain ⟨hn, hd⟩ := slopeNum_add_intCast (conwayFraction X) 1
    simp only [Int.cast_one] at hn hd
    rw [conwayFraction_posTwist, hn, hd, kauffmanVec_posTwist, hvec]
    ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_kauffmanEighthRoot, zero_mul,
      zero_add] <;> [rw [one_mul, hA0]; skip] <;> push_cast <;> ring
  | @negTwist X _ ih =>
    obtain ⟨u, hu, hvec⟩ := ih; refine ⟨(kauffmanEighthRoot : ℂ) * u, by simp [hu], ?_⟩
    obtain ⟨hn, hd⟩ := slopeNum_add_intCast (conwayFraction X) (-1)
    simp only [Int.cast_neg, Int.cast_one] at hn hd
    rw [conwayFraction_negTwist, hn, hd, kauffmanVec_negTwist, hvec]
    ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_kauffmanEighthRoot, zero_mul,
      zero_add] <;> [rw [neg_one_mul, hA0i]; skip] <;> push_cast <;> ring
  | rot90 _ ih =>
    obtain ⟨u, hu, hvec⟩ := ih; rw [kauffmanVec_rot90, hvec, Prod.swap, conwayFraction_rot90]
    exact kauffmanVec_eighthRoot_rot90 u _ hu
  | mirror _ ih =>
    obtain ⟨u, hu, hvec⟩ := ih
    rw [kauffmanVec_mirror, ← show Units.map (starRingEnd ℂ).toMonoidHom kauffmanEighthRoot =
      kauffmanEighthRoot⁻¹ from Units.ext star_kauffmanEighthRoot, kauffmanVec_map, hvec,
      conwayFraction_mirror]; exact kauffmanVec_eighthRoot_mirror u _ hu
lemma kauffmanVec_eighthRoot_ratio_of_isRational {T : ConwayTangle} (hT : T.IsRational)
    {q : ℚ} (hq : conwayFraction T = (q : WithTop ℚ)) : (kauffmanVec kauffmanEighthRoot T).2 ≠ 0 ∧
      (kauffmanVec kauffmanEighthRoot T).1 / (kauffmanVec kauffmanEighthRoot T).2 =
        Complex.I * (q : ℂ) := by
  obtain ⟨u, hu, hvec⟩ := kauffmanVec_eighthRoot_of_isRational hT
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have hqd : ((q.den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [hvec, hq, slopeNum_coe, slopeDen_coe]; refine ⟨mul_ne_zero hu0 hqd, ?_⟩
  rw [show (q.num : ℂ) = (q : ℂ) * (q.den : ℂ) by
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp q.num_div_den]
  field_simp [hu0, hqd]
section Brackets
variable {R : Type u} [CommRing R]
/-- Numerator-closure Kauffman bracket `N(T) = p + δ q` of a Conway $2$-tangle. -/
@[expose] def numeratorBracket (a : Rˣ) (T : ConwayTangle) : R :=
  (kauffmanVec a T).1 + jonesDelta a * (kauffmanVec a T).2
/-- Denominator-closure Kauffman bracket `D(T) = δ p + q` of a Conway $2$-tangle. -/
@[expose] def denominatorBracket (a : Rˣ) (T : ConwayTangle) : R :=
  jonesDelta a * (kauffmanVec a T).1 + (kauffmanVec a T).2
lemma numeratorBracket_def (a : Rˣ) (T : ConwayTangle) :
    numeratorBracket a T = (kauffmanVec a T).1 + jonesDelta a * (kauffmanVec a T).2 := rfl
lemma denominatorBracket_def (a : Rˣ) (T : ConwayTangle) :
    denominatorBracket a T = jonesDelta a * (kauffmanVec a T).1 + (kauffmanVec a T).2 := rfl
@[simp, grind =] lemma numeratorBracket_rot90 (a : Rˣ) (T : ConwayTangle) :
    numeratorBracket a (.rot90 T) = denominatorBracket a T := by
  simp [numeratorBracket, denominatorBracket]; ring
@[simp, grind =] lemma denominatorBracket_rot90 (a : Rˣ) (T : ConwayTangle) :
    denominatorBracket a (.rot90 T) = numeratorBracket a T := by
  simp [numeratorBracket, denominatorBracket]; ring
@[simp] lemma numeratorBracket_eighthRoot (T : ConwayTangle) :
    numeratorBracket kauffmanEighthRoot T = (kauffmanVec kauffmanEighthRoot T).1 := by
  simp [numeratorBracket]
@[simp] lemma denominatorBracket_eighthRoot (T : ConwayTangle) :
    denominatorBracket kauffmanEighthRoot T = (kauffmanVec kauffmanEighthRoot T).2 := by
  simp [denominatorBracket]
end Brackets
/-- Norm of `numeratorBracket` at $A_0 = e^{i\pi/4}$ for rational `T` equals `|N(α)| = D(1/α)`. -/
theorem norm_numeratorBracket_eighthRoot_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    ‖numeratorBracket kauffmanEighthRoot T‖ = ((slopeNum (conwayFraction T)).natAbs : ℝ) ∧
      ((slopeNum (conwayFraction T)).natAbs : ℝ) =
        (slopeDen (slopeInv (conwayFraction T)) : ℝ) := by
  obtain ⟨u, hu, hvec⟩ := kauffmanVec_eighthRoot_of_isRational hT; refine ⟨?_, ?_⟩
  · rw [numeratorBracket_eighthRoot, hvec, norm_mul, norm_mul, hu, Complex.norm_I, one_mul,
      one_mul, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  · have hne : slopeNum (conwayFraction T) ≠ 0 ∨ (slopeDen (conwayFraction T) : ℤ) ≠ 0 :=
      if h0 : slopeNum (conwayFraction T) = 0 then Or.inr (by
        have hg := gcd_slopeNum_slopeDen (conwayFraction T)
        rw [h0, Int.gcd_zero_left] at hg; omega) else Or.inl h0
    obtain ⟨s, hs, _, hd⟩ := slopeNum_den_of_hom
      (by rw [Int.gcd_comm]; exact gcd_slopeNum_slopeDen (conwayFraction T))
      (by rw [← slopeInv_homogeneousSlope hne, homogeneousSlope_slopeNum_slopeDen])
    congr 1; rcases hs with rfl | rfl <;> simpa using (congrArg Int.natAbs hd).symm
/-- Norm of `denominatorBracket` at $A_0 = e^{i\pi/4}$ for rational `T` equals `D(α)`. -/
theorem norm_denominatorBracket_eighthRoot_of_isRational {T : ConwayTangle} (hT : T.IsRational) :
    ‖denominatorBracket kauffmanEighthRoot T‖ = (slopeDen (conwayFraction T) : ℝ) := by
  obtain ⟨u, hu, hvec⟩ := kauffmanVec_eighthRoot_of_isRational hT
  rw [denominatorBracket_eighthRoot, hvec, norm_mul, hu, one_mul, Complex.norm_natCast]
/-- Determinant formula for Montesinos tangle `M(e; q₁, ..., qₖ)`: `|N(M)| = |(∏ dᵢ)(e + ∑ qᵢ)|`. -/
theorem norm_numeratorBracket_eighthRoot_montesinos (e : ℤ) (rs : List ℚ) :
    ‖numeratorBracket kauffmanEighthRoot (montesinosTangle e (rs.map (↑)))‖ =
      |(((rs.map (fun q : ℚ ↦ (q.den : ℚ))).prod * ((e : ℚ) + rs.sum) : ℚ) : ℝ)| := by
  suffices hvec : ∃ u : ℂ, ‖u‖ = 1 ∧ kauffmanVec kauffmanEighthRoot
      (montesinosTangle e (rs.map (↑))) = (u * Complex.I *
        (((rs.map (fun q : ℚ ↦ (q.den : ℚ))).prod * ((e : ℚ) + rs.sum) : ℚ) : ℂ),
        u * (((rs.map (fun q : ℚ ↦ (q.den : ℚ))).prod : ℚ) : ℂ)) by
    obtain ⟨u, hu, hv⟩ := hvec; rw [numeratorBracket_eighthRoot, hv, norm_mul, norm_mul, hu,
      Complex.norm_I, one_mul, one_mul, Complex.norm_ratCast]
  induction rs with
  | nil =>
    obtain ⟨u, hu, hv⟩ :=
      kauffmanVec_eighthRoot_of_isRational (ConwayTangle.isRational_intTangle e)
    exact ⟨u, hu, by simpa [conwayFraction_intTangle] using hv⟩
  | cons r rs' ih =>
    obtain ⟨u₂, hu₂, hv₂⟩ := ih
    obtain ⟨u₁, hu₁, hv₁⟩ := kauffmanVec_eighthRoot_of_isRational
      (ConwayTangle.isRational_rationalTangleOfSlope (r : WithTop ℚ))
    rw [conwayFraction_rationalTangleOfSlope, slopeNum_coe, slopeDen_coe] at hv₁
    refine ⟨u₁ * u₂, by simp [hu₁, hu₂], ?_⟩
    rw [List.map_cons, montesinosTangle_cons, kauffmanVec_hsum, hv₁, hv₂]
    have hrn : (r.num : ℂ) = (r : ℂ) * (r.den : ℂ) := by
      exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp r.num_div_den
    ext <;> simp only [hsumVec_fst, hsumVec_snd, jonesDelta_kauffmanEighthRoot, zero_mul,
      zero_add, List.map_cons, List.prod_cons, List.sum_cons] <;> push_cast <;>
      [rw [hrn]; skip] <;> ring
private lemma kauffmanVec_applyIntTwists_succ {R : Type u} [CommRing R] (a : Rˣ) (k : ℤ)
    (T : ConwayTangle) : kauffmanVec a (applyIntTwists (k + 1) T) =
      hsumVec a (kauffmanVec a (applyIntTwists k T)) ((a : R), ((a⁻¹ : Rˣ) : R)) := by
  by_cases hk : 0 ≤ k
  · simp only [applyIntTwists_def, hk, show 0 ≤ k + 1 by omega, ↓reduceIte, kauffmanVec_posTwist,
      show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
  · by_cases hk1 : k = -1
    · subst hk1; simp only [show (-1 : ℤ) + 1 = 0 by ring, applyIntTwists_zero,
        applyIntTwists_neg_one, ← kauffmanVec_posTwist, kauffmanVec_posTwist_negTwist]
    · have hstep : applyIntTwists k T = .negTwist (applyIntTwists (k + 1) T) := by
        simp only [applyIntTwists_def, hk, show ¬ 0 ≤ k + 1 by omega, ↓reduceIte,
          show (-k).toNat = (-(k + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
      rw [hstep, ← kauffmanVec_posTwist, kauffmanVec_posTwist_negTwist]
/-- Exact Kauffman skein match between `TauCeti`'s two-strand braid `⟨1, σ₀^m⟩` Markov trace
and the numerator closure bracket of `intTangle (-m)`. -/
theorem jonesTrace_twoStrand_eq_numeratorBracket {R : Type u} [CommRing R] (a : Rˣ) (m : ℤ) :
    TauCeti.MarkovBraid.jonesTrace ⟨1, TauCeti.BraidGroup.sigma 0 ^ m⟩ a = jonesDelta a *
      (((((-a ^ 3 : Rˣ) ^ (-m) : Rˣ) : R) * numeratorBracket a (intTangle (-m)))) := by
  let J : ℤ → R := fun k ↦ TauCeti.MarkovBraid.jonesTrace ⟨1, TauCeti.BraidGroup.sigma 0 ^ k⟩ a
  let K : ℤ → R := fun k ↦
    jonesDelta a * (((((-a ^ 3 : Rˣ) ^ (-k) : Rˣ) : R) * numeratorBracket a (intTangle (-k))))
  have hJ0 : J 0 = K 0 := by
    rw [show J 0 = TauCeti.MarkovBraid.jonesTrace ⟨1, TauCeti.BraidGroup.strandIncl 1⟩ a by
        simp [J],
      TauCeti.MarkovBraid.jonesTrace_strandIncl, TauCeti.MarkovBraid.jonesTrace_one_strand]
    simp [K, numeratorBracket]
  have hJ1 : J 1 = K 1 := by
    rw [show J 1 = TauCeti.MarkovBraid.jonesTrace
        ⟨1, TauCeti.BraidGroup.strandIncl 1 * TauCeti.BraidGroup.sigma (Fin.last 0)⟩ a by
        simp [J],
      TauCeti.MarkovBraid.jonesTrace_stabilize, TauCeti.MarkovBraid.jonesTrace_one_strand]
    have hk : numeratorBracket a (intTangle (-1)) = ((-a ^ 3 : Rˣ) : R) := by
      simp only [intTangle_def, applyIntTwists_neg_one, numeratorBracket_def, kauffmanVec_negTwist,
        kauffmanVec_zero, hsumVec_fst, hsumVec_snd, zero_mul, mul_zero, add_zero, zero_add,
        one_mul]; rw [add_comm, mul_comm _ (a : R), mul_jonesDelta_add_inv]
    dsimp only [K]; rw [hk, zpow_neg_one, Units.inv_mul, mul_one]
  have hJskein (k : ℤ) : (a : R) ^ 4 * J (k + 1) - ((a⁻¹ : Rˣ) : R) ^ 4 * J (k - 1) =
      (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * J k := by
    simpa [J, zpow_add_one, zpow_sub_one] using
      TauCeti.MarkovBraid.jonesTrace_skein (n := 1) a (TauCeti.BraidGroup.sigma 0 ^ k) 1 0
  have hKskein (k : ℤ) : (a : R) ^ 4 * K (k + 1) - ((a⁻¹ : Rˣ) : R) ^ 4 * K (k - 1) =
      (((a⁻¹ : Rˣ) : R) ^ 2 - (a : R) ^ 2) * K k := by
    set u : R := (a : R) with hu; set ui : R := ((a⁻¹ : Rˣ) : R) with hui
    set w := kauffmanVec a (intTangle (-k - 1)) with hw
    set c : R := (((-a ^ 3 : Rˣ) ^ (-k - 1) : Rˣ) : R) with hc
    have hk0 : kauffmanVec a (intTangle (-k)) = hsumVec a w ((a : R), ((a⁻¹ : Rˣ) : R)) := by
      rw [show (-k : ℤ) = (-k - 1) + 1 by ring, intTangle_def, kauffmanVec_applyIntTwists_succ,
        ← intTangle_def, ← hw]
    have hkm1 : kauffmanVec a (intTangle (-(k - 1))) =
        hsumVec a (hsumVec a w ((a : R), ((a⁻¹ : Rˣ) : R))) ((a : R), ((a⁻¹ : Rˣ) : R)) := by
      rw [show -(k - 1) = -k + 1 by ring, intTangle_def, kauffmanVec_applyIntTwists_succ,
        ← intTangle_def, hk0]
    have hc0 : (((-a ^ 3 : Rˣ) ^ (-k) : Rˣ) : R) = c * (-u ^ 3) := by
      rw [show (-k : ℤ) = (-k - 1) + 1 by ring, zpow_add_one, Units.val_mul, ← hc]; simp [← hu]
    have hcm1 : (((-a ^ 3 : Rˣ) ^ (-(k - 1)) : Rˣ) : R) = c * u ^ 6 := by
      rw [show -(k - 1) = -k + 1 by ring, zpow_add_one, Units.val_mul, hc0]
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, ← hu]; ring
    dsimp only [K]; simp only [numeratorBracket_def]
    rw [show -(k + 1) = -k - 1 by ring, ← hw, ← hc, hk0, hkm1, hc0, hcm1]
    simp only [hsumVec_pos]; simp only [jonesDelta_def, ← hu, ← hui]
    have hp (j : ℕ) : u ^ j * ui ^ j = 1 := by rw [← mul_pow, a.mul_inv, one_pow]
    linear_combination (-(u ^ 2 + ui ^ 2) * c * (u ^ 7 * ui ^ 5 + u ^ 6) * w.2) * (hp 1) +
      (-(u ^ 2 + ui ^ 2) * c * (-u ^ 4 * w.1)) * (hp 2) +
      (-(u ^ 2 + ui ^ 2) * c * (u ^ 3 * ui ^ 5) * w.2) * (hp 3) +
      (-(u ^ 2 + ui ^ 2) * c * (u ^ 6 * w.2 - u ^ 8 * w.1)) * (hp 4)
  have cancel_unit (w : Rˣ) {x y : R} (h : (w : R) * x = (w : R) * y) : x = y := by
    simpa [← mul_assoc, w.inv_mul] using congrArg (((w⁻¹ : Rˣ) : R) * ·) h
  suffices hpair : ∀ k : ℤ, J k = K k ∧ J (k + 1) = K (k + 1) from (hpair m).1
  intro k; induction k using Int.induction_on with
  | zero => exact ⟨hJ0, hJ1⟩
  | succ i ih =>
    have hj := hJskein (i + 1); have hk := hKskein (i + 1)
    simp only [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) + 1 + 1 = i + 2 by ring] at hj hk
    rw [ih.1, ih.2] at hj; rw [show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by ring]
    exact ⟨ih.2, cancel_unit (a ^ 4)
      (by rw [Units.val_pow_eq_pow_val]; linear_combination hj - hk)⟩
  | pred i ih =>
    have hj := hJskein (-i); have hk := hKskein (-i); rw [ih.1, ih.2] at hj
    exact ⟨cancel_unit (a⁻¹ ^ 4) (by rw [Units.val_pow_eq_pow_val]; linear_combination -hj + hk),
      by simpa [sub_add_cancel] using ih.1⟩
private lemma conwayFraction_cf_singleton (a : ℤ) :
    conwayFraction (rationalTangleOfCF [a]) = ((a : ℚ) : WithTop ℚ) := by
  rw [conwayFraction_rationalTangleOfCF_cons, rationalTangleOfCF_nil, conwayFraction_infty,
    cfStep_top]
private lemma conwayFraction_cf_cons_rat (a : ℤ) (L : List ℤ) {q : ℚ} (hq : q ≠ 0)
    (hL : conwayFraction (rationalTangleOfCF L) = (q : WithTop ℚ)) :
    conwayFraction (rationalTangleOfCF (a :: L)) = (((a : ℚ) + q⁻¹ : ℚ) : WithTop ℚ) := by
  rw [conwayFraction_rationalTangleOfCF_cons, hL, cfStep_def, slopeInv_coe_of_ne_zero hq,
    ← WithTop.coe_add]
/-- Determinant match for the trefoil knot ($3_1$) across Conway's tangle `[-3]`,
`TauCeti`'s right-handed trefoil PD-code bracket, and `TauCeti`'s trefoil Alexander polynomial. -/
theorem norm_trefoil_det_bridge : ‖numeratorBracket kauffmanEighthRoot (intTangle (-3))‖ = 3 ∧
    ‖TauCeti.rightHandedTrefoilPDCode.normalizedKauffmanBracket kauffmanEighthRoot‖ = 3 ∧
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)
      (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix)‖ = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (norm_numeratorBracket_eighthRoot_of_isRational
      (ConwayTangle.isRational_intTangle (-3))).1
    rw [conwayFraction_intTangle, slopeNum_coe] at h; norm_num at h; simpa using h
  · rw [← TauCeti.OrientedPDCode.eval₂_jonesPolynomial,
      TauCeti.jonesPolynomial_rightHandedTrefoilPDCode]
    simp only [map_add, map_sub, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, kauffmanEighthRoot_inv_sq]
    rw [show (6 : ℤ) = 2 * 3 by rfl, show (8 : ℤ) = 2 * 4 by rfl, zpow_mul, zpow_mul,
      show (-Complex.I) ^ (2 : ℤ) = -1 by norm_num [Complex.I_sq]]; norm_num
  · rw [TauCeti.KnotTheory.alexander_trefoilSeifertMatrix]
    simp only [map_add, map_sub, map_one, LaurentPolynomial.eval₂_T]; norm_num
/-- Determinant match for the figure-eight knot ($4_1$) between `[2, 2] = 5/2` and
`TauCeti`'s figure-eight Seifert matrix Alexander polynomial at $t = -1$. -/
theorem norm_figureEight_det_bridge :
    ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 2])‖ = 5 ∧
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix)‖ = 5 := by
  have hcf : conwayFraction (rationalTangleOfCF [2, 2]) = ((5 / 2 : ℚ) : WithTop ℚ) := by
    rw [conwayFraction_cf_cons_rat 2 [2] (by norm_num) (conwayFraction_cf_singleton 2)]; norm_num
  have h := (norm_numeratorBracket_eighthRoot_of_isRational
    (ConwayTangle.isRational_rationalTangleOfCF [2, 2])).1
  rw [hcf, slopeNum_coe] at h; norm_num at h
  exact ⟨by simpa using h, by rw [TauCeti.KnotTheory.alexander_figureEightSeifertMatrix]; simp only
    [map_sub, map_add, map_neg, map_ofNat, LaurentPolynomial.eval₂_T]; norm_num⟩
/-- **Numerator-closure two-bridge determinant equals denominator theorem**. -/
theorem numeratorClosure_twoBridge_detEqDenom : (∀ T : ConwayTangle, T.IsRational →
      ‖numeratorBracket kauffmanEighthRoot T‖ = ((slopeNum (conwayFraction T)).natAbs : ℝ) ∧
      ((slopeNum (conwayFraction T)).natAbs : ℝ) = (slopeDen (slopeInv (conwayFraction T)) : ℝ) ∧
      ‖denominatorBracket kauffmanEighthRoot T‖ = (slopeDen (conwayFraction T) : ℝ)) ∧
    (∀ L : List ℤ, ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF L)‖ =
        ((slopeNum (rtlContinuedFraction L.reverse)).natAbs : ℝ) ∧
      ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF L)‖ =
        (slopeDen (Farey.cfSlope L) : ℝ)) ∧
    (∀ (e : ℤ) (rs : List ℚ),
      ‖numeratorBracket kauffmanEighthRoot (montesinosTangle e (rs.map (↑)))‖ =
        |(((rs.map (fun q : ℚ ↦ (q.den : ℚ))).prod * ((e : ℚ) + rs.sum) : ℚ) : ℝ)|) ∧
    (∀ {R : Type u} [CommRing R] (a : Rˣ) (m : ℤ),
      TauCeti.MarkovBraid.jonesTrace ⟨1, TauCeti.BraidGroup.sigma 0 ^ m⟩ a = jonesDelta a *
        (((((-a ^ 3 : Rˣ) ^ (-m) : Rˣ) : R) * numeratorBracket a (intTangle (-m))))) ∧
    (‖numeratorBracket kauffmanEighthRoot (intTangle (-3))‖ = 3 ∧
      ‖TauCeti.rightHandedTrefoilPDCode.normalizedKauffmanBracket kauffmanEighthRoot‖ = 3 ∧
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix)‖ = 3) ∧
    (‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 2])‖ = 5 ∧
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix)‖ = 5) :=
  ⟨fun _ hT ↦ let h := norm_numeratorBracket_eighthRoot_of_isRational hT; ⟨h.1, h.2,
      norm_denominatorBracket_eighthRoot_of_isRational hT⟩,
    fun L ↦ by
      have h := norm_numeratorBracket_eighthRoot_of_isRational
        (ConwayTangle.isRational_rationalTangleOfCF L)
      exact ⟨by simpa [conwayFraction_rationalTangleOfCF_eq_rtlContinuedFraction] using h.1,
        by rw [h.1, h.2, conwayFraction_rationalTangleOfCF_eq_slopeInv_cfSlope,
          slopeInv_slopeInv]⟩,
    norm_numeratorBracket_eighthRoot_montesinos, jonesTrace_twoStrand_eq_numeratorBracket,
    norm_trefoil_det_bridge, norm_figureEight_det_bridge⟩
private lemma det_witness_cf3 (a b c : ℤ) (q₁ q₂ : ℚ) (num den : ℝ) (hc : (c : ℚ) ≠ 0)
    (hq₁ : q₁ ≠ 0) (h1 : (b : ℚ) + (c : ℚ)⁻¹ = q₁) (h2 : (a : ℚ) + q₁⁻¹ = q₂)
    (hnum : (q₂.num.natAbs : ℝ) = num) (hden : (q₂.den : ℝ) = den) :
    conwayFraction (rationalTangleOfCF [a, b, c]) = (q₂ : WithTop ℚ) ∧
      ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF [a, b, c])‖ = num ∧
      ‖denominatorBracket kauffmanEighthRoot (rationalTangleOfCF [a, b, c])‖ = den := by
  have hbc := conwayFraction_cf_cons_rat b [c] hc (conwayFraction_cf_singleton c)
  have hcf := conwayFraction_cf_cons_rat a [b, c] hq₁ (h1 ▸ hbc)
  rw [h2] at hcf
  have h := (norm_numeratorBracket_eighthRoot_of_isRational
    (ConwayTangle.isRational_rationalTangleOfCF [a, b, c])).1
  have hd := norm_denominatorBracket_eighthRoot_of_isRational
    (ConwayTangle.isRational_rationalTangleOfCF [a, b, c])
  rw [hcf, slopeNum_coe] at h; rw [hcf, slopeDen_coe] at hd
  exact ⟨hcf, h.trans hnum, hd.trans hden⟩
/-- Positive witness `[2, 1, 2] = 8/3` with numerator determinant `8` and denominator `3`. -/
theorem example_cf_two_one_two :
    conwayFraction (rationalTangleOfCF [2, 1, 2]) = ((8 / 3 : ℚ) : WithTop ℚ) ∧
      ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 1, 2])‖ = 8 ∧
      ‖denominatorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 1, 2])‖ = 3 :=
  det_witness_cf3 2 1 2 (3 / 2) (8 / 3) 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
/-- Positive witness `[2, 2, 2] = 12/5` with numerator determinant `12` and denominator `5`. -/
theorem example_cf_two_two_two :
    conwayFraction (rationalTangleOfCF [2, 2, 2]) = ((12 / 5 : ℚ) : WithTop ℚ) ∧
      ‖numeratorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 2, 2])‖ = 12 ∧
      ‖denominatorBracket kauffmanEighthRoot (rationalTangleOfCF [2, 2, 2])‖ = 5 :=
  det_witness_cf3 2 2 2 (5 / 2) (12 / 5) 12 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
/-- Non-degenerate negative witness: `M(0; 1/2, 1/2)` has Conway fraction `1` yet determinant
`4 ≠ 1`, distinguishing it from every rational tangle of slope `1`. -/
theorem example_montesinos_half_half_nonrational :
    let M := montesinosTangle 0 [((1 / 2 : ℚ) : WithTop ℚ), ((1 / 2 : ℚ) : WithTop ℚ)]
    conwayFraction M = ((1 : ℚ) : WithTop ℚ) ∧ ‖numeratorBracket kauffmanEighthRoot M‖ = 4 ∧
      (∀ T : ConwayTangle, T.IsRational → conwayFraction T = conwayFraction M →
        ‖numeratorBracket kauffmanEighthRoot T‖ = 1) := by
  intro M
  have hcf : conwayFraction M = ((1 : ℚ) : WithTop ℚ) := by
    simp only [M, montesinosTangle_cons, montesinosTangle_nil, conwayFraction_hsum,
      conwayFraction_rationalTangleOfSlope, conwayFraction_intTangle, ← WithTop.coe_add,
      WithTop.coe_inj]; norm_num
  have hm : ‖numeratorBracket kauffmanEighthRoot M‖ = 4 := by
    rw [show M = montesinosTangle 0 ([(1 / 2 : ℚ), (1 / 2 : ℚ)].map (↑)) from rfl,
      norm_numeratorBracket_eighthRoot_montesinos]; norm_num
  refine ⟨hcf, hm, fun T hT hTeq ↦ ?_⟩
  have h := (norm_numeratorBracket_eighthRoot_of_isRational hT).1
  rw [hTeq, hcf, slopeNum_coe] at h; simpa using h
end KauffmanSkeinDeterminants
end KnotTheory.OcneanuConwayTorus
