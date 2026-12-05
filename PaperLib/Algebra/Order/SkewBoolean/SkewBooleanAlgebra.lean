module

public import PaperLib.Algebra.Order.SkewBoolean.RightNormalBand
public import PaperLib.Order.BooleanAlgebra.GeneralizedBoolean.Basic

/-!
# Right-Hand Skew Boolean Algebras, Leech's Structure Theorem, and Categories

Formalizes right-hand skew Boolean algebras `(B, *, +, 0, \)` via `(SB1)`–`(SB5)`, principal-cone
Boolean algebras, Leech's structure theorem (`PaperLib.RightNormalBand`, `AddMonoid`, two-sided
distributivity, Green's $\mathcal{R}$-relation as minimum semilattice congruence, quotient
`GeneralizedBooleanAlgebra`), natural partial order with join decomposition `x + y = x ∨ (y \ x)`,
morphisms, proper morphisms, equivalences, $\wedge$-algebras, categories, and canonical models.

## Main definitions

- `PaperLib.RightSkewBooleanAlgebra`, `PaperLib.RightSkewBooleanAlgebra.PrincipalCone`,
  `PaperLib.RightSkewBooleanAlgebra.PrincipalCone.instBooleanAlgebra`,
  `PaperLib.RightSkewBooleanAlgebra.ofPrincipalConeBooleanAlgebra`: axioms `(SB1)`–`(SB5)` and
  principal-cone Boolean algebra characterization.
- `PaperLib.RightSkewBooleanAlgebra.IsAddSemilatticeCongr`,
  `PaperLib.RightSkewBooleanAlgebra.Quotient.instGeneralizedBooleanAlgebra`: additive semilattice
  congruences and the quotient generalized Boolean algebra $B / \gamma$.
- `PaperLib.RightSkewBooleanAlgHom`, `PaperLib.ProperRightSkewBooleanAlgHom`,
  `PaperLib.RightSkewBooleanAlgEquiv`, `PaperLib.RightSkewBooleanMeetAlgebra`,
  `PaperLib.RightSkewBooleanMeetAlgHom`, `PaperLib.ProperRightSkewBooleanMeetAlgHom`,
  `PaperLib.RightSkewBooleanMeetAlgEquiv`: morphisms, proper morphisms, equivalences, and
  $\wedge$-algebras.
- `PaperLib.RightSkewBoolAlgCat`, `PaperLib.ProperRightSkewBoolAlgCat`,
  `PaperLib.RightSkewBoolMeetAlgCat`, `PaperLib.ProperRightSkewBoolMeetAlgCat`: bundled categories.
- `PaperLib.GeneralizedBooleanAlgebra.toRightSkewBooleanMeetAlgebra`, `PaperLib.FlatSkewBool`:
  canonical models from generalized Boolean algebras and flat algebras.

## Main results

- `PaperLib.RightSkewBooleanAlgebra.instRightNormalBand`,
  `PaperLib.RightSkewBooleanAlgebra.instAddMonoid`,
  `PaperLib.RightSkewBooleanAlgebra.PrincipalCone.compl_mul_eq_sdiff`,
  `PaperLib.RightSkewBooleanAlgebra.mul_add`, `PaperLib.RightSkewBooleanAlgebra.add_mul`:
  right normality, additive monoid laws, principal-cone complements, and two-sided distributivity.
- `PaperLib.RightSkewBooleanAlgebra.greensR_iff_add`,
  `PaperLib.RightSkewBooleanAlgebra.isAddSemilatticeCongr_greensRSetoid`,
  `PaperLib.RightSkewBooleanAlgebra.greensR_iff_forall_isAddSemilatticeCongr`,
  `PaperLib.RightSkewBooleanAlgebra.GreensR.add`,
  `PaperLib.RightSkewBooleanAlgebra.GreensR.sdiff`:
  minimum semilattice congruence and compatibility.
- `PaperLib.RightSkewBooleanAlgebra.natLE_iff_add_eq`,
  `PaperLib.RightSkewBooleanAlgebra.isNatLUB_add_sdiff`,
  `PaperLib.RightSkewBooleanAlgebra.isLUB_add_sdiff`: natural partial order and join decomposition.
- `PaperLib.RightSkewBooleanAlgHom.map_sdiff`,
  `PaperLib.RightSkewBooleanAlgHom.isProper_iff_exists_mul_eq`,
  `PaperLib.FlatSkewBool.exists_noncomm_mul_and_add`,
  `PaperLib.FlatSkewBool.exists_isProper`, `PaperLib.FlatSkewBool.exists_not_isProper`:
  morphism preservation, properness characterizations, and nontrivial separation witnesses.

## References

- Jonathan Leech, *Skew Boolean algebras*, Algebra Universalis **27** (1990), no. 4, 497–506,
  doi:10.1007/bf01188995.
- Robert J. Bignall and Jonathan Leech, *Skew Boolean algebras and discriminator varieties*,
  Algebra Universalis **33** (1995), no. 3, 387–398, doi:10.1007/bf01190707.
- Ganna Kudryavtseva, *A refinement of Stone duality to skew Boolean algebras*, Algebra Universalis
  **67** (2012), no. 4, 397–416, doi:10.1007/s00012-012-0192-1.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

universe u

open RightNormalBand (NatLE GreensR Compatible Quotient proj greensRSetoid toPartialOrder)

/-! ### Right-hand skew Boolean algebras `(SB1)`–`(SB5)` and principal cones -/

/-- A right-hand skew Boolean algebra `(B, *, +, 0, \)` consists of bands `(B, *)` (skew-meet) and
`(B, +)` (skew-join) with zero `0` and relative complement `\` satisfying `(SB1)`–`(SB5)`. -/
class RightSkewBooleanAlgebra (B : Type*) where
  /-- Underlying multiplicative semigroup `(B, *)`. -/
  toSemigroup : Semigroup B := by infer_instance
  /-- Underlying additive semigroup `(B, +)`. -/
  toAddSemigroup : AddSemigroup B := by infer_instance
  /-- Underlying zero element `0`. -/
  toZero : Zero B := by infer_instance
  /-- Underlying relative complement `\`. -/
  toSDiff : SDiff B := by infer_instance
  /-- Skew-meet `*` is idempotent. -/
  mul_idem : ∀ x : B, @HMul.hMul B B B (@instHMul B toSemigroup.toMul) x x = x
  /-- Skew-join `+` is idempotent. -/
  add_idem : ∀ x : B, @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x x = x
  /-- Absorption `(SB1)`: `x * (x + y) = x`. -/
  mul_add_self : ∀ x y : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul) x
      (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x y) = x
  /-- Absorption `(SB1)`: `(y + x) * x = x`. -/
  add_mul_self : ∀ x y : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) y x) x = x
  /-- Absorption `(SB1)`: `x + (x * y) = x`. -/
  add_mul_self_left : ∀ x y : B,
    @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) x y) = x
  /-- Absorption `(SB1)`: `(y * x) + x = x`. -/
  mul_add_self_right : ∀ x y : B,
    @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) y x) x = x
  /-- Middle absorption `(SB2)` for `*`: `x * y * x = y * x`. -/
  mul_mid_absorb : ∀ x y : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) x y) x =
      @HMul.hMul B B B (@instHMul B toSemigroup.toMul) y x
  /-- Middle absorption `(SB2)` for `+`: `x + y + x = x + y`. -/
  add_mid_absorb : ∀ x y : B,
    @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
      (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x y) x =
      @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x y
  /-- Symmetry of commutativity `(SB3)`: `x + y = y + x ↔ x * y = y * x`. -/
  add_comm_iff_mul_comm : ∀ x y : B,
    (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) x y =
      @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd) y x) ↔
    (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) x y =
      @HMul.hMul B B B (@instHMul B toSemigroup.toMul) y x)
  /-- Left zero absorption `(SB4)`: `0 * x = 0`. -/
  zero_mul : ∀ x : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@OfNat.ofNat B 0 (@Zero.toOfNat0 B toZero)) x =
      @OfNat.ofNat B 0 (@Zero.toOfNat0 B toZero)
  /-- Right zero absorption `(SB4)`: `x * 0 = 0`. -/
  mul_zero : ∀ x : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul) x
      (@OfNat.ofNat B 0 (@Zero.toOfNat0 B toZero)) =
      @OfNat.ofNat B 0 (@Zero.toOfNat0 B toZero)
  /-- Principal-cone closure under `+` `(SB5)`. -/
  cone_add_mem : ∀ x a b : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x)) x =
      @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x)
  /-- Principal-cone commutativity of `*` `(SB5)`. -/
  cone_mul_comm : ∀ x a b : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x) =
      @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
  /-- Principal-cone distributivity of `*` over `+` `(SB5)`. -/
  cone_mul_add : ∀ x a b c : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
      (@HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) c x)) =
      @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul)
          (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
          (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) b x))
        (@HMul.hMul B B B (@instHMul B toSemigroup.toMul)
          (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) a x)
          (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) c x))
  /-- Relative complement `(SB5)`: `x \ y` lies in $x^\downarrow$. -/
  sdiff_mem_cone : ∀ x y : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@SDiff.sdiff B toSDiff x y) x = @SDiff.sdiff B toSDiff x y
  /-- Relative complement `(SB5)`: `(y * x) * (x \ y) = 0`. -/
  mul_sdiff_self : ∀ x y : B,
    @HMul.hMul B B B (@instHMul B toSemigroup.toMul)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) y x)
      (@SDiff.sdiff B toSDiff x y) = @OfNat.ofNat B 0 (@Zero.toOfNat0 B toZero)
  /-- Relative complement `(SB5)`: `(y * x) + (x \ y) = x`. -/
  mul_add_sdiff_self : ∀ x y : B,
    @HAdd.hAdd B B B (@instHAdd B toAddSemigroup.toAdd)
      (@HMul.hMul B B B (@instHMul B toSemigroup.toMul) y x)
      (@SDiff.sdiff B toSDiff x y) = x

/-- Underlying `Semigroup` of a `RightSkewBooleanAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightSkewBooleanAlgebra.instSemigroup
    {B : Type*} [h : RightSkewBooleanAlgebra B] : Semigroup B :=
  h.toSemigroup

scoped[PaperLib] attribute [instance 100] RightSkewBooleanAlgebra.instSemigroup

/-- Underlying `AddSemigroup` of a `RightSkewBooleanAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightSkewBooleanAlgebra.instAddSemigroup
    {B : Type*} [h : RightSkewBooleanAlgebra B] : AddSemigroup B :=
  h.toAddSemigroup

scoped[PaperLib] attribute [instance 100] RightSkewBooleanAlgebra.instAddSemigroup

/-- Underlying `Zero` of a `RightSkewBooleanAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightSkewBooleanAlgebra.instZero
    {B : Type*} [h : RightSkewBooleanAlgebra B] : Zero B :=
  h.toZero

scoped[PaperLib] attribute [instance 100] RightSkewBooleanAlgebra.instZero

/-- Underlying `SDiff` of a `RightSkewBooleanAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightSkewBooleanAlgebra.instSDiff
    {B : Type*} [h : RightSkewBooleanAlgebra B] : SDiff B :=
  h.toSDiff

scoped[PaperLib] attribute [instance 100] RightSkewBooleanAlgebra.instSDiff

namespace RightSkewBooleanAlgebra

/-- The principal cone $x^\downarrow = \{x * s * x \mid s \in B\}$ of an element `x`. -/
abbrev PrincipalCone {B : Type*} [Mul B] (x : B) : Type _ := {u : B // ∃ s : B, x * s * x = u}

/-- Construct a `RightSkewBooleanAlgebra B` from bands `(B, *)`, `(B, +)` with zero `0` satisfying
`(SB1)`–`(SB4)` and a `BooleanAlgebra` on each `PrincipalCone x` matching `*`, `+`, `x`, `0`. -/
@[expose, instance_reducible]
def ofPrincipalConeBooleanAlgebra {B : Type*} [Semigroup B] [AddSemigroup B] [Zero B]
    (mul_idem : ∀ x : B, x * x = x) (add_idem : ∀ x : B, x + x = x)
    (mul_add_self : ∀ x y : B, x * (x + y) = x) (add_mul_self : ∀ x y : B, (y + x) * x = x)
    (add_mul_self_left : ∀ x y : B, x + (x * y) = x)
    (mul_add_self_right : ∀ x y : B, (y * x) + x = x)
    (mul_mid_absorb : ∀ x y : B, x * y * x = y * x)
    (add_mid_absorb : ∀ x y : B, x + y + x = x + y)
    (add_comm_iff_mul_comm : ∀ x y : B, x + y = y + x ↔ x * y = y * x)
    (zero_mul : ∀ x : B, 0 * x = 0) (mul_zero : ∀ x : B, x * 0 = 0)
    (coneBA : ∀ x : B, BooleanAlgebra (PrincipalCone x))
    (cone_inf : ∀ (x : B) (u v : PrincipalCone x),
      (@min (PrincipalCone x) (coneBA x).toMin u v).1 = u.1 * v.1)
    (cone_sup : ∀ (x : B) (u v : PrincipalCone x),
      (@max (PrincipalCone x) (coneBA x).toMax u v).1 = u.1 + v.1)
    (cone_top : ∀ x : B, (@Top.top (PrincipalCone x) (coneBA x).toTop).1 = x)
    (cone_bot : ∀ x : B, (@Bot.bot (PrincipalCone x) (coneBA x).toBot).1 = 0) :
    RightSkewBooleanAlgebra B where
  toSemigroup := inferInstance
  toAddSemigroup := inferInstance
  toZero := inferInstance
  toSDiff :=
    ⟨fun x y ↦ (@Compl.compl (PrincipalCone x) (coneBA x).toCompl
      ⟨y * x, y, mul_mid_absorb x y⟩).1⟩
  mul_idem; add_idem; mul_add_self; add_mul_self; add_mul_self_left; mul_add_self_right
  mul_mid_absorb; add_mid_absorb; add_comm_iff_mul_comm; zero_mul; mul_zero
  cone_add_mem x a b := by
    let _ := coneBA x; let mk (t : B) : PrincipalCone x := ⟨t * x, t, mul_mid_absorb x t⟩
    obtain ⟨s, hs⟩ := (mk a ⊔ mk b).2; rw [← cone_sup x (mk a) (mk b), ← hs, mul_assoc, mul_idem]
  cone_mul_comm x a b := by
    let _ := coneBA x; let mk (t : B) : PrincipalCone x := ⟨t * x, t, mul_mid_absorb x t⟩
    rw [← cone_inf x (mk a) (mk b), inf_comm, cone_inf x (mk b) (mk a)]
  cone_mul_add x a b c := by
    let _ := coneBA x; let mk (t : B) : PrincipalCone x := ⟨t * x, t, mul_mid_absorb x t⟩
    rw [← cone_sup x (mk b) (mk c), ← cone_inf x (mk a) (mk b ⊔ mk c), inf_sup_left,
      cone_sup, cone_inf, cone_inf]
  sdiff_mem_cone x y := by
    let _ := coneBA x; let u : PrincipalCone x := ⟨y * x, y, mul_mid_absorb x y⟩
    obtain ⟨s, hs⟩ := uᶜ.2
    change uᶜ.1 * x = uᶜ.1; rw [← hs, mul_assoc, mul_idem]
  mul_sdiff_self x y := by
    let _ := coneBA x; let u : PrincipalCone x := ⟨y * x, y, mul_mid_absorb x y⟩
    change u.1 * uᶜ.1 = 0; rw [← cone_inf x u uᶜ, inf_compl_eq_bot, cone_bot]
  mul_add_sdiff_self x y := by
    let _ := coneBA x; let u : PrincipalCone x := ⟨y * x, y, mul_mid_absorb x y⟩
    change u.1 + uᶜ.1 = x; rw [← cone_sup x u uᶜ, sup_compl_eq_top, cone_top]

/-! ### Leech's structural consequences -/

section Structure
variable {B : Type*} [RightSkewBooleanAlgebra B]

/-- Leech's consequence 1: `(B, *)` is a `RightNormalBand` (from `(SB2)` + `(SB5)`). -/
instance instRightNormalBand : RightNormalBand B where
  toSemigroup := RightSkewBooleanAlgebra.toSemigroup
  mul_idem := RightSkewBooleanAlgebra.mul_idem
  mul_right_comm_band x y z := by
    have h := cone_mul_comm z x y
    rw [mul_assoc, ← mul_assoc z y z, RightSkewBooleanAlgebra.mul_mid_absorb,
      mul_assoc, ← mul_assoc z x z, RightSkewBooleanAlgebra.mul_mid_absorb] at h
    simpa [mul_assoc] using h

@[simp, grind =] theorem add_self (x : B) : x + x = x := add_idem x

@[grind =] theorem zero_add_eq (x : B) : 0 + x = x := by rw [← zero_mul x, mul_add_self_right]

@[grind =] theorem add_zero_eq (x : B) : x + 0 = x := by rw [← mul_zero x, add_mul_self_left]

/-- Leech's consequence 2: `(B, +, 0)` is an additive monoid (scoped to `PaperLib`). -/
@[expose, instance_reducible] def instAddMonoid : AddMonoid B where
  toAddSemigroup := RightSkewBooleanAlgebra.toAddSemigroup
  toZero := RightSkewBooleanAlgebra.toZero
  zero_add := zero_add_eq; add_zero := add_zero_eq; nsmul := nsmulRec

scoped[PaperLib] attribute [instance] RightSkewBooleanAlgebra.instAddMonoid

/-- Principal-cone membership: `u` lies in $x^\downarrow$ iff `u * x = u`. -/
theorem mem_principalCone_iff {x u : B} : (∃ s : B, x * s * x = u) ↔ u * x = u :=
  ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, mul_assoc, RightNormalBand.mul_self],
    fun h ↦ ⟨u, by rw [RightNormalBand.mul_mid_absorb, h]⟩⟩

@[simp, grind =] theorem PrincipalCone.val_mul_self {x : B} (u : PrincipalCone x) :
    u.1 * x = u.1 := mem_principalCone_iff.mp u.2

@[simp, grind =] theorem PrincipalCone.self_mul_val {x : B} (u : PrincipalCone x) :
    x * u.1 = u.1 := by rw [← u.val_mul_self, ← mul_assoc, RightNormalBand.mul_mid_absorb]

/-- Construct an element of `PrincipalCone x` from any right multiple `y * x`. -/
@[expose] def PrincipalCone.ofMul (x y : B) : PrincipalCone x :=
  ⟨y * x, y, RightSkewBooleanAlgebra.mul_mid_absorb x y⟩

@[simp, grind =] theorem PrincipalCone.ofMul_val (x y : B) : (PrincipalCone.ofMul x y).1 = y * x :=
  rfl

/-- Principal cones are closed under skew-join `+`. -/
theorem PrincipalCone.add_mem {x : B} (u v : PrincipalCone x) :
    ∃ s : B, x * s * x = u.1 + v.1 := mem_principalCone_iff.mpr <| by
  rw [← u.val_mul_self, ← v.val_mul_self]; exact cone_add_mem x u.1 v.1

private theorem cone_mul_comm_val {x : B} (u v : PrincipalCone x) : u.1 * v.1 = v.1 * u.1 := by
  rw [← u.val_mul_self, ← v.val_mul_self]; exact cone_mul_comm x u.1 v.1

private theorem cone_mul_add_val {x : B} (u v w : PrincipalCone x) :
    u.1 * (v.1 + w.1) = u.1 * v.1 + u.1 * w.1 := by
  rw [← u.val_mul_self, ← v.val_mul_self, ← w.val_mul_self]; exact cone_mul_add x u.1 v.1 w.1

/-- Every principal cone `PrincipalCone x` carries a unital `BooleanAlgebra` structure with
`⊓ = *`, `⊔ = +`, `⊤ = x`, `⊥ = 0`, and `uᶜ = x \ u`. -/
instance PrincipalCone.instBooleanAlgebra (x : B) : BooleanAlgebra (PrincipalCone x) where
  le u v := u.1 = u.1 * v.1
  le_refl u := (RightNormalBand.mul_self u.1).symm; le_trans _ _ _ := NatLE.trans
  le_antisymm _ _ hab hba := Subtype.ext (NatLE.antisymm hab hba)
  inf u v := ⟨u.1 * v.1, mem_principalCone_iff.mpr (by rw [mul_assoc, v.val_mul_self])⟩
  inf_le_left u v := by
    change u.1 * v.1 = u.1 * v.1 * u.1; rw [RightNormalBand.mul_mid_absorb, cone_mul_comm_val u v]
  inf_le_right u v := by change u.1 * v.1 = u.1 * v.1 * v.1; rw [RightNormalBand.mul_self_right]
  le_inf _ _ _ hab hac := by change _ = _ * (_ * _); rw [← mul_assoc, ← hab, ← hac]
  sup u v := ⟨u.1 + v.1, PrincipalCone.add_mem u v⟩; le_sup_left u v := (mul_add_self u.1 v.1).symm
  le_sup_right u v := by
    change v.1 = v.1 * (u.1 + v.1)
    rw [(add_comm_iff_mul_comm u.1 v.1).mpr (cone_mul_comm_val u v), mul_add_self]
  sup_le u v w hu hw := by
    let huv : PrincipalCone x := ⟨u.1 + v.1, PrincipalCone.add_mem u v⟩
    change huv.1 = huv.1 * w.1
    rw [cone_mul_comm_val huv w, cone_mul_add_val w u v, cone_mul_comm_val w u,
      cone_mul_comm_val w v, ← hu, ← hw]
  le_sup_inf u v w := by
    let huv : PrincipalCone x := ⟨u.1 + v.1, PrincipalCone.add_mem u v⟩
    have h1 : huv.1 * (u.1 + w.1) = u.1 + v.1 * w.1 := by
      rw [cone_mul_add_val huv u w, cone_mul_comm_val huv u, mul_add_self,
        cone_mul_comm_val huv w, cone_mul_add_val w u v, cone_mul_comm_val w u,
        cone_mul_comm_val w v, ← add_assoc, add_mul_self_left]
    change huv.1 * (u.1 + w.1) = huv.1 * (u.1 + w.1) * (u.1 + v.1 * w.1)
    rw [h1, RightNormalBand.mul_self]
  top := ⟨x, x, by rw [RightNormalBand.mul_mid_absorb, RightNormalBand.mul_self]⟩
  le_top u := u.val_mul_self.symm
  bot := ⟨0, 0, by rw [RightNormalBand.mul_mid_absorb, zero_mul]⟩; bot_le u := (zero_mul u.1).symm
  compl u := ⟨x \ u.1, mem_principalCone_iff.mpr (sdiff_mem_cone x u.1)⟩
  inf_compl_le_bot u := by
    change u.1 * (x \ u.1) = u.1 * (x \ u.1) * 0
    rw [mul_zero]; exact (congrArg (· * (x \ u.1)) u.val_mul_self.symm).trans (mul_sdiff_self x u.1)
  top_le_sup_compl u := by
    change x = x * (u.1 + x \ u.1)
    rw [(congrArg (· + x \ u.1) u.val_mul_self.symm).trans (mul_add_sdiff_self x u.1),
      RightNormalBand.mul_self]
  sdiff_eq _ _ := rfl; himp_eq _ _ := rfl

@[simp, grind =] theorem PrincipalCone.coe_inf {x : B} (u v : PrincipalCone x) :
    (u ⊓ v).1 = u.1 * v.1 := rfl

@[simp, grind =] theorem PrincipalCone.coe_sup {x : B} (u v : PrincipalCone x) :
    (u ⊔ v).1 = u.1 + v.1 := rfl

@[simp] theorem PrincipalCone.coe_top (x : B) : (⊤ : PrincipalCone x).1 = x := rfl

@[simp] theorem PrincipalCone.coe_bot (x : B) : (⊥ : PrincipalCone x).1 = 0 := rfl

@[simp, grind =] theorem PrincipalCone.coe_compl {x : B} (u : PrincipalCone x) :
    uᶜ.1 = x \ u.1 := rfl

@[simp, grind =] theorem PrincipalCone.le_iff {x : B} {u v : PrincipalCone x} :
    u ≤ v ↔ NatLE u.1 v.1 := Iff.rfl

/-- In `PrincipalCone x`, the complement of `y * x` equals `x \ y`. -/
theorem PrincipalCone.compl_mul_eq_sdiff (x y : B) :
    (PrincipalCone.ofMul x y)ᶜ = ⟨x \ y, mem_principalCone_iff.mpr (sdiff_mem_cone x y)⟩ :=
  (IsCompl.of_eq (Subtype.ext (mul_sdiff_self x y)) (Subtype.ext (mul_add_sdiff_self x y))).compl_eq

@[simp, grind =] theorem sdiff_mul_self (x y : B) : x \ (y * x) = x \ y :=
  congrArg Subtype.val (PrincipalCone.compl_mul_eq_sdiff x y)

/-- Characterization of the natural partial order via skew-join: `NatLE x y ↔ y = x + y`. -/
theorem natLE_iff_add_eq {x y : B} : NatLE x y ↔ y = x + y :=
  ⟨fun h ↦ by rw [RightNormalBand.natLE_iff] at h; rw [h, mul_add_self_right],
    fun h ↦ by rw [RightNormalBand.natLE_iff, h, mul_add_self]⟩

/-- Relative complement `x \ y` lies below `x` in the natural partial order. -/
theorem sdiff_le (x y : B) : NatLE (x \ y) x := (sdiff_mem_cone x y).symm

private theorem mul_eq_zero_comm {a b : B} (h : a * b = 0) : b * a = 0 := by
  rw [← RightNormalBand.mul_self (b * a), mul_assoc, ← mul_assoc a b a, h, zero_mul, mul_zero]

/-- Left disjointness of `x` and `y \ x`: `x * (y \ x) = 0`. -/
@[simp, grind =] theorem mul_sdiff_eq_zero (x y : B) : x * (y \ x) = 0 := by
  rw [← (sdiff_le y x).mul_left_eq, ← mul_assoc, mul_sdiff_self]

/-- Right disjointness of `y \ x` and `x`: `(y \ x) * x = 0`. -/
@[simp, grind =] theorem sdiff_mul_eq_zero (x y : B) : (y \ x) * x = 0 :=
  mul_eq_zero_comm (mul_sdiff_eq_zero x y)

/-- Every element `x` is compatible with `y \ x`. -/
theorem compatible_self_sdiff (x y : B) : Compatible x (y \ x) := by
  rw [RightNormalBand.compatible_iff, mul_sdiff_eq_zero, sdiff_mul_eq_zero]

/-- Skew-join absorbs the `y * x` part: `x + (y \ x) = x + y`. -/
@[simp, grind =] theorem add_sdiff_eq_add (x y : B) : x + (y \ x) = x + y := by
  conv_lhs => arg 1; rw [← add_mul_self_left x y]
  rw [add_assoc, mul_add_sdiff_self]

/-- The relative complement `y \ x` lies below `x + y` in the natural partial order. -/
theorem sdiff_le_add (x y : B) : NatLE (y \ x) (x + y) := by
  rw [natLE_iff_add_eq, ← add_assoc,
    (add_comm_iff_mul_comm (y \ x) x).mpr (compatible_self_sdiff x y).symm, add_assoc,
    (natLE_iff_add_eq.mp (sdiff_le y x)).symm]

/-- Leech's consequence 4a: `GreensR x y ↔ x + y = x ∧ y + x = y`. -/
theorem greensR_iff_add {x y : B} : GreensR x y ↔ x + y = x ∧ y + x = y := by
  rw [RightNormalBand.greensR_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, add_mul_self_left], by rw [← h2, add_mul_self_left]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, add_mul_self], by rw [← h2, add_mul_self]⟩⟩

/-- Flatness of $\gamma$-classes under `+`: `GreensR x y → x + y = x`. -/
theorem GreensR.add_eq_left {x y : B} (h : GreensR x y) : x + y = x := (greensR_iff_add.mp h).1

/-- Flatness of $\gamma$-classes under `+`: `GreensR x y → y + x = y`. -/
theorem GreensR.add_eq_right {x y : B} (h : GreensR x y) : y + x = y := (greensR_iff_add.mp h).2

/-- Green's $\mathcal{R}$-relation is compatible with skew-join `+`. -/
theorem GreensR.add {x₁ x₂ y₁ y₂ : B} (hx : GreensR x₁ x₂) (hy : GreensR y₁ y₂) :
    GreensR (x₁ + y₁) (x₂ + y₂) := by
  have step : ∀ a₁ a₂ b₁ b₂ : B, GreensR a₁ a₂ → GreensR b₁ b₂ →
      (a₁ + b₁) + (a₂ + b₂) = a₁ + b₁ := fun a₁ a₂ b₁ b₂ ha hb ↦ by
    have h1 : a₁ + b₁ + a₂ = a₁ + b₁ := by
      conv_lhs => rw [← GreensR.add_eq_left ha]
      rw [add_assoc, add_assoc, ← add_assoc a₂ b₁ a₂, add_mid_absorb, ← add_assoc,
        GreensR.add_eq_left ha]
    rw [← add_assoc, h1, add_assoc, GreensR.add_eq_left hb]
  exact greensR_iff_add.mpr ⟨step x₁ x₂ y₁ y₂ hx hy, step x₂ x₁ y₂ y₁ hx.symm hy.symm⟩

/-- For all `x, y : B`, `x + y` and `y + x` are $\mathcal{R}$-equivalent. -/
theorem GreensR.add_comm (x y : B) : GreensR (x + y) (y + x) :=
  greensR_iff_add.mpr ⟨by rw [← add_assoc, add_assoc x y y, add_self, add_mid_absorb],
    by rw [← add_assoc, add_assoc y x x, add_self, add_mid_absorb]⟩

/-- An additive semilattice congruence on `(S, +)`: a congruence whose quotient is a commutative
idempotent semigroup. -/
@[expose] def IsAddSemilatticeCongr {S : Type*} [Add S] (c : Setoid S) : Prop :=
  (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, c x₁ x₂ → c y₁ y₂ → c (x₁ + y₁) (x₂ + y₂)) ∧
    (∀ x y : S, c (x + y) (y + x)) ∧
    (∀ x : S, c (x + x) x) ∧
    (∀ x y z : S, c ((x + y) + z) (x + (y + z)))

/-- Characterization of `IsAddSemilatticeCongr`. -/
theorem isAddSemilatticeCongr_iff {S : Type*} [Add S] {c : Setoid S} :
    IsAddSemilatticeCongr c ↔
      (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, c x₁ x₂ → c y₁ y₂ → c (x₁ + y₁) (x₂ + y₂)) ∧
        (∀ x y : S, c (x + y) (y + x)) ∧
        (∀ x : S, c (x + x) x) ∧
        (∀ x y z : S, c ((x + y) + z) (x + (y + z))) := Iff.rfl

/-- Green's $\mathcal{R}$-setoid is an additive semilattice congruence. -/
theorem isAddSemilatticeCongr_greensRSetoid : IsAddSemilatticeCongr (greensRSetoid B) :=
  ⟨fun _ _ _ _ hx hy ↦ GreensR.add hx hy, GreensR.add_comm,
    fun _ ↦ by rw [add_self], fun _ _ _ ↦ by rw [add_assoc]⟩

/-- Green's $\mathcal{R}$-setoid lies below every additive semilattice congruence. -/
theorem greensR_le_of_isAddSemilatticeCongr {c : Setoid B} (hc : IsAddSemilatticeCongr c) :
    greensRSetoid B ≤ c := fun x y hxy ↦ by
  have hcomm := hc.2.1 x y; rwa [GreensR.add_eq_left hxy, GreensR.add_eq_right hxy] at hcomm

/-- Two elements are $\mathcal{R}$-equivalent iff identified by every additive semilattice
congruence. -/
theorem greensR_iff_forall_isAddSemilatticeCongr {x y : B} :
    GreensR x y ↔ ∀ c : Setoid B, IsAddSemilatticeCongr c → c x y :=
  ⟨fun hxy _ hc ↦ greensR_le_of_isAddSemilatticeCongr hc hxy,
    fun h ↦ h (greensRSetoid B) isAddSemilatticeCongr_greensRSetoid⟩

/-- Leech's consequence 3a (left distributivity): `x * (y + z) = x * y + x * z`. -/
theorem mul_add (x y z : B) : x * (y + z) = x * y + x * z := by
  have hy : NatLE y (y + z) := (mul_add_self y z).symm
  have hs : NatLE (z \ y) (y + z) := sdiff_le_add y z
  have hleft : x * (y + z) = x * y + x * (z \ y) := by
    have h := cone_mul_add_val (PrincipalCone.ofMul (y + z) x)
      ⟨y, mem_principalCone_iff.mpr hy.symm⟩ ⟨z \ y, mem_principalCone_iff.mpr hs.symm⟩
    simp only [PrincipalCone.ofMul_val, add_sdiff_eq_add, RightNormalBand.mul_self_right,
      mul_assoc, hy.mul_left_eq, hs.mul_left_eq] at h; exact h
  have hsplit : x * z = (x * y) * z + x * (z \ y) := by
    have h := cone_mul_add_val (PrincipalCone.ofMul z x) (PrincipalCone.ofMul z y)
      ⟨z \ y, mem_principalCone_iff.mpr (sdiff_mem_cone z y)⟩
    simp only [PrincipalCone.ofMul_val, mul_add_sdiff_self, RightNormalBand.mul_self_right,
      mul_assoc, (sdiff_le z y).mul_left_eq] at h
    rw [h, ← mul_assoc z y z, RightNormalBand.mul_mid_absorb, ← mul_assoc]
  rw [hleft, hsplit, ← add_assoc, add_mul_self_left]

private theorem add_mul_eq_zero_of_mul_eq_zero {y z c : B} (hy : y * c = 0) (hz : z * c = 0) :
    (y + z) * c = 0 := by
  have hcy := mul_eq_zero_comm hy; have hcz := mul_eq_zero_comm hz
  have h3 : c * (y + z) = (y + z) * c := (add_comm_iff_mul_comm c (y + z)).mp <| by
    rw [← add_assoc, (add_comm_iff_mul_comm c y).mpr (hcy.trans hy.symm), add_assoc,
      (add_comm_iff_mul_comm c z).mpr (hcz.trans hz.symm), ← add_assoc]
  rw [← h3, mul_add, hcy, hcz, add_self]

/-- Leech's consequence 3b (right distributivity): `(y + z) * x = y * x + z * x`. -/
theorem add_mul (y z x : B) : (y + z) * x = y * x + z * x := by
  let ly := PrincipalCone.ofMul x y; let lz := PrincipalCone.ofMul x z
  let w : PrincipalCone x := ly ⊔ lz; let t := PrincipalCone.ofMul x (y + z)
  have hly : ly ≤ t := by
    change y * x = (y * x) * ((y + z) * x)
    rw [mul_assoc, ← mul_assoc x (y + z) x, RightNormalBand.mul_mid_absorb, ← mul_assoc,
      mul_add_self]
  have hlz : lz ≤ t := by
    change z * x = (z * x) * ((y + z) * x)
    rw [mul_assoc, ← mul_assoc x (y + z) x, RightNormalBand.mul_mid_absorb, ← mul_assoc,
      RightNormalBand.right_normal, add_mul_self]
  have hwc : ∀ (a : B) (la : PrincipalCone x), la.1 = a * x → la ≤ w → a * wᶜ.1 = 0 :=
    fun a la hla hle ↦ by
      have h0 : la ⊓ wᶜ = ⊥ := le_bot_iff.mp ((inf_le_inf_right wᶜ hle).trans inf_compl_eq_bot.le)
      rw [← wᶜ.self_mul_val, ← mul_assoc, ← hla]; exact congrArg Subtype.val h0
  have htc : t ⊓ wᶜ = ⊥ := Subtype.ext <| by
    rw [PrincipalCone.coe_inf, PrincipalCone.coe_bot, PrincipalCone.ofMul_val, mul_assoc,
      wᶜ.self_mul_val]
    exact add_mul_eq_zero_of_mul_eq_zero (hwc y ly rfl le_sup_left) (hwc z lz rfl le_sup_right)
  have ht_le_w : t ≤ w := by
    have h1 : t = t ⊓ (w ⊔ wᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    rw [inf_sup_left, htc, sup_bot_eq] at h1; exact h1.le.trans inf_le_right
  exact congrArg Subtype.val (le_antisymm ht_le_w (sup_le hly hlz))

/-! ### Quotient generalized Boolean algebra $B / \gamma$ -/

/-- Binary join on `Quotient B` descended from skew-join `+`. -/
@[expose] def Quotient.sup (q₁ q₂ : Quotient B) : Quotient B :=
  _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ proj (x + y))
    (fun _ _ _ _ hx hy ↦ RightNormalBand.proj_eq_iff.mpr (GreensR.add hx hy))

/-- Distributive lattice on `Quotient B` extending `RightNormalBand.Quotient.instSemilatticeInf`. -/
@[expose, instance_reducible]
def Quotient.toDistribLattice : DistribLattice (Quotient B) where
  toSemilatticeInf := RightNormalBand.Quotient.instSemilatticeInf; sup := Quotient.sup
  le_sup_left q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => change proj (x * (x + y)) = proj x; rw [mul_add_self]
  le_sup_right q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y =>
      change proj (y * (x + y)) = proj y; rw [RightNormalBand.proj_eq_iff]
      have hc := RightNormalBand.greensR_mul_comm y (x + y); rwa [add_mul_self] at hc
  sup_le q₁ q₂ q₃ h₁ h₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with | h x y =>
    induction q₃ using RightNormalBand.Quotient.ind with | h z =>
    rw [RightNormalBand.proj_le_iff_mul_eq] at h₁ h₂
    change proj (x + y) ≤ proj z; rw [RightNormalBand.proj_le_iff_mul_eq, mul_add, h₁, h₂]
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with | h x y =>
    induction q₃ using RightNormalBand.Quotient.ind with | h z =>
    change proj ((x + y) * (x + z)) ≤ proj (x + y * z)
    have h1 : proj ((x + y) * x) = proj x := by
      rw [RightNormalBand.proj_mul, inf_comm, ← RightNormalBand.proj_mul, mul_add_self]
    refine (show proj ((x + y) * (x + z)) = proj (x + y * z) by
      rw [mul_add, add_mul x y z, RightNormalBand.proj_eq_iff.mpr (GreensR.add
        (RightNormalBand.proj_eq_iff.mp h1) (RightNormalBand.greensR_refl _)),
        ← add_assoc, add_mul_self_left]).le

/-- Green's $\mathcal{R}$-relation is compatible with relative complement `\`. -/
theorem GreensR.sdiff {x₁ x₂ y₁ y₂ : B} (hx : GreensR x₁ x₂) (hy : GreensR y₁ y₂) :
    GreensR (x₁ \ y₁) (x₂ \ y₂) := by
  let _ : DistribLattice (Quotient B) := Quotient.toDistribLattice
  rw [← RightNormalBand.proj_eq_iff]
  have ha := RightNormalBand.proj_eq_iff.mpr hx; have hb := RightNormalBand.proj_eq_iff.mpr hy
  have hbot : ∀ q : Quotient B, proj (0 : B) ≤ q := fun q ↦ by
    induction q using RightNormalBand.Quotient.ind with
    | h u => exact RightNormalBand.proj_le_iff_mul_eq.mpr (mul_zero u)
  have hle : ∀ (a b u v : Quotient B),
      (a ⊓ b) ⊔ u = a → (a ⊓ b) ⊔ v = a → u ⊓ b = proj (0 : B) → u ≤ v := fun a b u v hu hv hub ↦ by
    have h1 : u ≤ (a ⊓ b) ⊔ v := (le_sup_right.trans hu.le).trans hv.symm.le
    have h2 : u ⊓ (a ⊓ b) = proj (0 : B) := by rw [inf_left_comm, hub, inf_eq_right.mpr (hbot a)]
    calc u = (u ⊓ (a ⊓ b)) ⊔ (u ⊓ v) := (inf_eq_left.mpr h1).symm.trans (inf_sup_left u _ v)
      _ ≤ v := by rw [h2, sup_eq_right.mpr (hbot (u ⊓ v))]; exact inf_le_right
  have hsup : ∀ u v : B, (proj u ⊓ proj v) ⊔ proj (u \ v) = proj u := fun u v ↦ by
    rw [inf_comm]; exact congrArg proj (mul_add_sdiff_self u v)
  have hinf : ∀ u v : B, proj (u \ v) ⊓ proj v = proj (0 : B) := fun u v ↦ by
    rw [← RightNormalBand.proj_mul, sdiff_mul_eq_zero]
  exact le_antisymm
    (hle _ _ _ _ (hsup x₁ y₁) (by rw [ha, hb]; exact hsup x₂ y₂) (hinf x₁ y₁))
    (hle _ _ _ _ (by rw [ha, hb]; exact hsup x₂ y₂) (hsup x₁ y₁) (by rw [hb]; exact hinf x₂ y₂))

/-- Relative complement on `Quotient B` descended from `\`. -/
@[expose] def Quotient.sdiff (q₁ q₂ : Quotient B) : Quotient B :=
  _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ proj (x \ y))
    (fun _ _ _ _ hx hy ↦ RightNormalBand.proj_eq_iff.mpr (GreensR.sdiff hx hy))

/-- Leech's consequence 4b: `Quotient B` is a `GeneralizedBooleanAlgebra` extending
`RightNormalBand.Quotient.instSemilatticeInf`. -/
instance Quotient.instGeneralizedBooleanAlgebra : GeneralizedBooleanAlgebra (Quotient B) where
  toDistribLattice := Quotient.toDistribLattice; bot := proj (0 : B); sdiff := Quotient.sdiff
  sup_inf_sdiff q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => rw [inf_comm]; exact congrArg proj (mul_add_sdiff_self x y)
  inf_inf_sdiff q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => rw [inf_comm (proj x)]; exact congrArg proj (mul_sdiff_self x y)

@[simp, grind =] theorem proj_zero : proj (0 : B) = ⊥ := rfl

@[simp, grind =] theorem proj_add (x y : B) : proj (x + y) = proj x ⊔ proj y := rfl

@[simp, grind =] theorem proj_sdiff (x y : B) : proj (x \ y) = proj x \ proj y := rfl

/-! ### Natural partial order and the join decomposition `x + y = x ∨ (y \ x)` -/

/-- Join decomposition: `x + y` is the least upper bound of `x` and `y \ x` in `NatLE`. -/
theorem isNatLUB_add_sdiff (x y : B) :
    NatLE x (x + y) ∧ NatLE (y \ x) (x + y) ∧
      ∀ z : B, NatLE x z → NatLE (y \ x) z → NatLE (x + y) z :=
  ⟨(mul_add_self x y).symm, sdiff_le_add x y, fun z hxz hsz ↦ by
    rw [RightNormalBand.natLE_iff, ← add_sdiff_eq_add, add_mul, ← hxz, ← hsz]⟩

/-- Order-theoretic join decomposition: `IsLUB {x, y \ x} (x + y)` for `toPartialOrder`. -/
theorem isLUB_add_sdiff (x y : B) :
    let _ := toPartialOrder B
    IsLUB {x, y \ x} (x + y) := by
  let _ := toPartialOrder B
  obtain ⟨hx, hs, hlub⟩ := isNatLUB_add_sdiff x y
  refine ⟨?_, fun z hz ↦ hlub z (hz (Set.mem_insert x _))
    (hz (Set.mem_insert_of_mem x (Set.mem_singleton _)))⟩
  rintro u (rfl | rfl); exacts [hx, hs]
end Structure
end RightSkewBooleanAlgebra

/-! ### Morphisms, proper morphisms, and equivalences -/

/-- A homomorphism of right-hand skew Boolean algebras preserving `*`, `+`, and `0`.
Preservation of `\` follows automatically (`RightSkewBooleanAlgHom.map_sdiff`). -/
@[ext]
structure RightSkewBooleanAlgHom (A B : Type*)
    [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B] where
  /-- The underlying function. -/
  toFun : A → B
  /-- Skew-meet `*` is preserved. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Skew-join `+` is preserved. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Zero `0` is preserved. -/
  map_zero' : toFun 0 = 0

namespace RightSkewBooleanAlgHom
/-- The identity morphism on `A`. -/
@[expose] def id (A : Type*) [RightSkewBooleanAlgebra A] : RightSkewBooleanAlgHom A A :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Constant-`0` homomorphism between right-hand skew Boolean algebras. -/
@[expose] def zero (A B : Type*) [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B] :
    RightSkewBooleanAlgHom A B :=
  ⟨fun _ ↦ 0, fun _ _ ↦ (RightSkewBooleanAlgebra.zero_mul (0 : B)).symm,
    fun _ _ ↦ (RightSkewBooleanAlgebra.add_self (0 : B)).symm, rfl⟩

section Basic
open RightSkewBooleanAlgebra
variable {A B C D : Type*} [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B]
  [RightSkewBooleanAlgebra C] [RightSkewBooleanAlgebra D]

/-- `FunLike` instance for `RightSkewBooleanAlgHom`. -/
instance instFunLike : FunLike (RightSkewBooleanAlgHom A B) A B where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- `MulHomClass` instance for `RightSkewBooleanAlgHom`. -/
instance instMulHomClass : MulHomClass (RightSkewBooleanAlgHom A B) A B := ⟨fun f ↦ f.map_mul'⟩

/-- `AddHomClass` instance for `RightSkewBooleanAlgHom`. -/
instance instAddHomClass : AddHomClass (RightSkewBooleanAlgHom A B) A B := ⟨fun f ↦ f.map_add'⟩

/-- `ZeroHomClass` instance for `RightSkewBooleanAlgHom`. -/
instance instZeroHomClass : ZeroHomClass (RightSkewBooleanAlgHom A B) A B := ⟨fun f ↦ f.map_zero'⟩

/-- Two homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext_fun {f g : RightSkewBooleanAlgHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem id_apply (x : A) : id A x = x := rfl

@[simp, grind =] theorem zero_apply (x : A) : zero A B x = 0 := rfl

/-- Composition of homomorphisms. -/
@[expose] def comp (g : RightSkewBooleanAlgHom B C) (f : RightSkewBooleanAlgHom A B) :
    RightSkewBooleanAlgHom A C :=
  ⟨fun x ↦ g (f x), fun _ _ ↦ by rw [map_mul, map_mul], fun _ _ ↦ by rw [map_add, map_add],
    by rw [map_zero, map_zero]⟩

@[simp, grind =] theorem comp_apply (g : RightSkewBooleanAlgHom B C)
    (f : RightSkewBooleanAlgHom A B) (x : A) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : RightSkewBooleanAlgHom A B) : f.comp (id A) = f := ext_fun fun _ ↦ rfl

@[simp] theorem id_comp (f : RightSkewBooleanAlgHom A B) : (id B).comp f = f := ext_fun fun _ ↦ rfl

theorem comp_assoc (h : RightSkewBooleanAlgHom C D) (g : RightSkewBooleanAlgHom B C)
    (f : RightSkewBooleanAlgHom A B) : (h.comp g).comp f = h.comp (g.comp f) := ext_fun fun _ ↦ rfl

/-- Every homomorphism of right-hand skew Boolean algebras automatically preserves `\`. -/
@[simp, grind =] theorem map_sdiff (f : RightSkewBooleanAlgHom A B) (x y : A) :
    f (x \ y) = f x \ f y := by
  let u := PrincipalCone.ofMul (f x) (f y)
  let v : PrincipalCone (f x) :=
    ⟨f (x \ y), mem_principalCone_iff.mpr (by rw [← map_mul, sdiff_mem_cone])⟩
  have hinf : u ⊓ v = ⊥ := Subtype.ext <| by
    rw [PrincipalCone.coe_inf, PrincipalCone.coe_bot, PrincipalCone.ofMul_val,
      ← map_mul, ← map_mul, mul_sdiff_self, map_zero]
  have hsup : u ⊔ v = ⊤ := Subtype.ext <| by
    rw [PrincipalCone.coe_sup, PrincipalCone.coe_top, PrincipalCone.ofMul_val,
      ← map_mul, ← map_add, mul_add_sdiff_self]
  exact (congrArg Subtype.val (IsCompl.of_eq hinf hsup).compl_eq.symm).trans
    (congrArg Subtype.val (PrincipalCone.compl_mul_eq_sdiff (f x) (f y)))

/-- Canonical `GeneralizedBooleanAlgHom` $A / \gamma \to B / \gamma$ induced by `f`. -/
@[expose] def quotientAlgHom (f : RightSkewBooleanAlgHom A B) :
    GeneralizedBooleanAlgHom (Quotient A) (Quotient B) where
  toFun := RightNormalBand.Quotient.lift (fun x ↦ proj (f x))
    (fun _ _ h ↦ RightNormalBand.proj_eq_iff.mpr ⟨by rw [← map_mul, h.1], by rw [← map_mul, h.2]⟩)
  map_sup' q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => exact congrArg proj (map_add f x y)
  map_inf' q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => exact congrArg proj (map_mul f x y)
  map_bot' := congrArg proj (map_zero f)

@[simp, grind =] theorem quotientAlgHom_proj (f : RightSkewBooleanAlgHom A B) (x : A) :
    f.quotientAlgHom (proj x) = proj (f x) := rfl

@[simp, grind =] theorem quotientAlgHom_comp (g : RightSkewBooleanAlgHom B C)
    (f : RightSkewBooleanAlgHom A B) :
    (g.comp f).quotientAlgHom = g.quotientAlgHom.comp f.quotientAlgHom := by
  ext q; induction q using RightNormalBand.Quotient.ind with | h x => rfl

/-- A homomorphism `f` is proper if `f.quotientAlgHom` is proper. -/
@[expose] def IsProper (f : RightSkewBooleanAlgHom A B) : Prop := f.quotientAlgHom.IsProper

/-- Pointwise characterization of properness via the $\gamma$-quotient order. -/
theorem isProper_iff (f : RightSkewBooleanAlgHom A B) :
    f.IsProper ↔ ∀ y : B, ∃ x : A, proj y ≤ proj (f x) := by
  rw [IsProper, GeneralizedBooleanAlgHom.isProper_iff]
  refine ⟨fun h y ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (proj y)
    obtain ⟨x, rfl⟩ := RightNormalBand.proj_surjective A q; exact ⟨x, hq⟩
  · obtain ⟨y, rfl⟩ := RightNormalBand.proj_surjective B q
    obtain ⟨x, hx⟩ := h y; exact ⟨proj x, hx⟩

/-- Algebraic characterization of properness: every `y : B` satisfies `f x * y = y` for some `x`. -/
theorem isProper_iff_exists_mul_eq (f : RightSkewBooleanAlgHom A B) :
    f.IsProper ↔ ∀ y : B, ∃ x : A, f x * y = y := by
  rw [isProper_iff]; simp only [RightNormalBand.proj_le_iff_mul_eq]

/-- Every surjective homomorphism is proper. -/
theorem IsProper.of_surjective {f : RightSkewBooleanAlgHom A B} (hf : Function.Surjective f) :
    f.IsProper := (isProper_iff f).mpr fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, hx ▸ le_rfl⟩

/-- Proper homomorphisms are closed under composition. -/
theorem IsProper.comp {g : RightSkewBooleanAlgHom B C} {f : RightSkewBooleanAlgHom A B}
    (hg : g.IsProper) (hf : f.IsProper) : (g.comp f).IsProper := by
  rw [IsProper, quotientAlgHom_comp]; exact GeneralizedBooleanAlgHom.IsProper.comp hg hf
end Basic

@[simp, grind =] theorem quotientAlgHom_id (A : Type*) [RightSkewBooleanAlgebra A] :
    (id A).quotientAlgHom = GeneralizedBooleanAlgHom.id (Quotient A) := by
  ext q; induction q using RightNormalBand.Quotient.ind with | h x => rfl

/-- The identity homomorphism is proper. -/
theorem IsProper.id (A : Type*) [RightSkewBooleanAlgebra A] : (id A).IsProper :=
  IsProper.of_surjective fun x ↦ ⟨x, rfl⟩
end RightSkewBooleanAlgHom

/-- A bundled proper homomorphism of right-hand skew Boolean algebras. -/
@[ext] structure ProperRightSkewBooleanAlgHom (A B : Type*)
    [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B]
    extends RightSkewBooleanAlgHom A B where
  /-- Proof that the underlying homomorphism is proper. -/
  isProper' : toRightSkewBooleanAlgHom.IsProper
/-- Forget properness, retaining the underlying `RightSkewBooleanAlgHom`. -/
add_decl_doc ProperRightSkewBooleanAlgHom.toRightSkewBooleanAlgHom

namespace ProperRightSkewBooleanAlgHom
/-- The identity proper homomorphism on `A`. -/
@[expose] def id (A : Type*) [RightSkewBooleanAlgebra A] : ProperRightSkewBooleanAlgHom A A :=
  ⟨RightSkewBooleanAlgHom.id A, RightSkewBooleanAlgHom.IsProper.id A⟩
section Basic
variable {A B C : Type*}
  [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B] [RightSkewBooleanAlgebra C]
/-- `FunLike` instance for `ProperRightSkewBooleanAlgHom`. -/
instance instFunLike : FunLike (ProperRightSkewBooleanAlgHom A B) A B where
  coe f := f.toRightSkewBooleanAlgHom
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases DFunLike.coe_injective h; rfl

/-- Composition of proper homomorphisms. -/
@[expose] def comp (g : ProperRightSkewBooleanAlgHom B C) (f : ProperRightSkewBooleanAlgHom A B) :
    ProperRightSkewBooleanAlgHom A C :=
  ⟨g.toRightSkewBooleanAlgHom.comp f.toRightSkewBooleanAlgHom, g.isProper'.comp f.isProper'⟩
end Basic
end ProperRightSkewBooleanAlgHom

/-- Bundled isomorphism of right-hand skew Boolean algebras. -/
@[ext] structure RightSkewBooleanAlgEquiv (A B : Type*)
    [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B] extends A ≃ B where
  /-- Skew-meet `*` is preserved. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Skew-join `+` is preserved. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Zero `0` is preserved. -/
  map_zero' : toFun 0 = 0
/-- Forget the algebraic laws, retaining the underlying bijection `A ≃ B`. -/
add_decl_doc RightSkewBooleanAlgEquiv.toEquiv

namespace RightSkewBooleanAlgEquiv
/-- The identity equivalence on `A`. -/
@[expose] def refl (A : Type*) [RightSkewBooleanAlgebra A] : RightSkewBooleanAlgEquiv A A :=
  ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
section Ops
variable {A B C : Type*}
  [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B] [RightSkewBooleanAlgebra C]
/-- `EquivLike` instance for `RightSkewBooleanAlgEquiv`. -/
instance instEquivLike : EquivLike (RightSkewBooleanAlgEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `MulEquivClass` instance for `RightSkewBooleanAlgEquiv`. -/
instance instMulEquivClass : MulEquivClass (RightSkewBooleanAlgEquiv A B) A B where
  map_mul e := e.map_mul'

/-- `AddEquivClass` instance for `RightSkewBooleanAlgEquiv`. -/
instance instAddEquivClass : AddEquivClass (RightSkewBooleanAlgEquiv A B) A B where
  map_add e := e.map_add'

/-- `ZeroHomClass` instance for `RightSkewBooleanAlgEquiv`. -/
instance instZeroHomClass : ZeroHomClass (RightSkewBooleanAlgEquiv A B) A B := ⟨fun e ↦ e.map_zero'⟩

/-- Underlying `RightSkewBooleanAlgHom`. -/
@[expose] def toHom (e : RightSkewBooleanAlgEquiv A B) : RightSkewBooleanAlgHom A B :=
  ⟨e, map_mul e, map_add e, map_zero e⟩

/-- Underlying `ProperRightSkewBooleanAlgHom`. -/
@[expose] def toProperHom (e : RightSkewBooleanAlgEquiv A B) : ProperRightSkewBooleanAlgHom A B :=
  ⟨e.toHom, RightSkewBooleanAlgHom.IsProper.of_surjective (EquivLike.surjective e)⟩

/-- Inverse of a right-hand skew Boolean algebra equivalence. -/
@[expose] def symm (e : RightSkewBooleanAlgEquiv A B) : RightSkewBooleanAlgEquiv B A where
  toEquiv := e.toEquiv.symm
  map_mul' x y := EquivLike.injective e <| by
    change e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y)
    rw [e.map_mul', e.right_inv, e.right_inv, e.right_inv]
  map_add' x y := EquivLike.injective e <| by
    change e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y)
    rw [e.map_add', e.right_inv, e.right_inv, e.right_inv]
  map_zero' := EquivLike.injective e <| by
    change e.toFun (e.invFun 0) = e.toFun 0; rw [e.right_inv, e.map_zero']

@[simp, grind =] theorem symm_apply_apply (e : RightSkewBooleanAlgEquiv A B) (x : A) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : RightSkewBooleanAlgEquiv A B) (y : B) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of right-hand skew Boolean algebra equivalences. -/
@[expose] def trans (e₁ : RightSkewBooleanAlgEquiv A B) (e₂ : RightSkewBooleanAlgEquiv B C) :
    RightSkewBooleanAlgEquiv A C :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
    fun x y ↦ by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [map_mul, map_mul],
    fun x y ↦ by change e₂ (e₁ (x + y)) = e₂ (e₁ x) + e₂ (e₁ y); rw [map_add, map_add],
    by change e₂ (e₁ 0) = 0; rw [map_zero, map_zero]⟩
end Ops
end RightSkewBooleanAlgEquiv

/-! ### Right-hand skew Boolean $\wedge$-algebras and their morphisms -/

/-- A right-hand skew Boolean $\wedge$-algebra has binary greatest lower bounds `a ⊓ b` in the
natural partial order `NatLE`. -/
class RightSkewBooleanMeetAlgebra (B : Type*) extends RightSkewBooleanAlgebra B where
  /-- Underlying meet operation `⊓`. -/
  toMin : Min B := by infer_instance
  /-- `a ⊓ b` lies below `a` in `NatLE`. -/
  inf_natLE_left : ∀ a b : B,
    @RightNormalBand.NatLE B toSemigroup.toMul (@Min.min B toMin a b) a
  /-- `a ⊓ b` lies below `b` in `NatLE`. -/
  inf_natLE_right : ∀ a b : B,
    @RightNormalBand.NatLE B toSemigroup.toMul (@Min.min B toMin a b) b
  /-- `a ⊓ b` is the greatest lower bound of `a` and `b` in `NatLE`. -/
  natLE_inf : ∀ {a b c : B},
    @RightNormalBand.NatLE B toSemigroup.toMul c a →
    @RightNormalBand.NatLE B toSemigroup.toMul c b →
    @RightNormalBand.NatLE B toSemigroup.toMul c (@Min.min B toMin a b)
/-- Forget the natural-order meet `⊓`, retaining the `RightSkewBooleanAlgebra` structure. -/
add_decl_doc RightSkewBooleanMeetAlgebra.toRightSkewBooleanAlgebra

/-- Underlying `Min` of a `RightSkewBooleanMeetAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightSkewBooleanMeetAlgebra.instMin
    {B : Type*} [h : RightSkewBooleanMeetAlgebra B] : Min B :=
  h.toMin

scoped[PaperLib] attribute [instance 100] RightSkewBooleanMeetAlgebra.instMin

namespace RightSkewBooleanMeetAlgebra
variable {B : Type*} [RightSkewBooleanMeetAlgebra B]
/-- Commutativity of the natural-order meet `⊓`. -/
theorem inf_comm_meet (a b : B) : a ⊓ b = b ⊓ a :=
  NatLE.antisymm (natLE_inf (inf_natLE_right a b) (inf_natLE_left a b))
    (natLE_inf (inf_natLE_right b a) (inf_natLE_left b a))

@[simp, grind =] theorem inf_idem_meet (a : B) : a ⊓ a = a :=
  NatLE.antisymm (inf_natLE_left a a) (natLE_inf (NatLE.refl a) (NatLE.refl a))

/-- For compatible elements, `a ⊓ b` coincides with skew-meet `a * b`. -/
theorem inf_eq_mul_of_compatible {a b : B} (h : Compatible a b) : a ⊓ b = a * b :=
  NatLE.antisymm
    ((RightNormalBand.natLE_mul_iff_of_compatible h).mpr ⟨inf_natLE_left a b, inf_natLE_right a b⟩)
    (natLE_inf (RightNormalBand.natLE_mul_left_iff_compatible.mpr h)
      (RightNormalBand.natLE_mul_right a b))

/-- `a ⊓ b` is `IsGLB {a, b} (a ⊓ b)` for `toPartialOrder`. -/
theorem isGLB_inf (a b : B) :
    let _ := toPartialOrder B
    IsGLB {a, b} (a ⊓ b) := by
  let _ := toPartialOrder B
  refine ⟨?_, fun c hc ↦ natLE_inf (hc (Set.mem_insert a _))
    (hc (Set.mem_insert_of_mem a (Set.mem_singleton b)))⟩
  rintro u (rfl | rfl); exacts [inf_natLE_left _ _, inf_natLE_right _ _]
end RightSkewBooleanMeetAlgebra

/-- A $\wedge$-morphism of right-hand skew Boolean $\wedge$-algebras preserving `⊓`. -/
@[ext] structure RightSkewBooleanMeetAlgHom (A B : Type*)
    [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B]
    extends RightSkewBooleanAlgHom A B where
  /-- Natural-order meet `⊓` is preserved. -/
  map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
/-- Forget meet-preservation, retaining the underlying `RightSkewBooleanAlgHom`. -/
add_decl_doc RightSkewBooleanMeetAlgHom.toRightSkewBooleanAlgHom

namespace RightSkewBooleanMeetAlgHom
/-- The identity $\wedge$-morphism on `A`. -/
@[expose] def id (A : Type*) [RightSkewBooleanMeetAlgebra A] : RightSkewBooleanMeetAlgHom A A :=
  ⟨RightSkewBooleanAlgHom.id A, fun _ _ ↦ rfl⟩
section Basic
variable {A B C : Type*}
  [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B] [RightSkewBooleanMeetAlgebra C]
/-- `FunLike` instance for `RightSkewBooleanMeetAlgHom`. -/
instance instFunLike : FunLike (RightSkewBooleanMeetAlgHom A B) A B where
  coe f := f.toRightSkewBooleanAlgHom
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases DFunLike.coe_injective h; rfl

@[simp, grind =] theorem map_inf (f : RightSkewBooleanMeetAlgHom A B) (a b : A) :
    f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b

/-- Composition of $\wedge$-morphisms. -/
@[expose] def comp (g : RightSkewBooleanMeetAlgHom B C) (f : RightSkewBooleanMeetAlgHom A B) :
    RightSkewBooleanMeetAlgHom A C :=
  ⟨g.toRightSkewBooleanAlgHom.comp f.toRightSkewBooleanAlgHom,
    fun a b ↦ by change g (f (a ⊓ b)) = g (f a) ⊓ g (f b); rw [map_inf, map_inf]⟩

/-- Properness of a $\wedge$-morphism. -/
@[expose] def IsProper (f : RightSkewBooleanMeetAlgHom A B) : Prop :=
  f.toRightSkewBooleanAlgHom.IsProper
end Basic
end RightSkewBooleanMeetAlgHom

/-- A bundled proper $\wedge$-morphism of right-hand skew Boolean $\wedge$-algebras. -/
@[ext] structure ProperRightSkewBooleanMeetAlgHom (A B : Type*)
    [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B]
    extends RightSkewBooleanMeetAlgHom A B where
  /-- Proof that the underlying $\wedge$-morphism is proper. -/
  isProper' : toRightSkewBooleanMeetAlgHom.IsProper
/-- Forget properness, retaining the underlying `RightSkewBooleanMeetAlgHom`. -/
add_decl_doc ProperRightSkewBooleanMeetAlgHom.toRightSkewBooleanMeetAlgHom

namespace ProperRightSkewBooleanMeetAlgHom
/-- The identity proper $\wedge$-morphism on `A`. -/
@[expose] def id (A : Type*) [RightSkewBooleanMeetAlgebra A] :
    ProperRightSkewBooleanMeetAlgHom A A :=
  ⟨RightSkewBooleanMeetAlgHom.id A, RightSkewBooleanAlgHom.IsProper.id A⟩
section Basic
variable {A B C : Type*}
  [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B] [RightSkewBooleanMeetAlgebra C]
/-- `FunLike` instance for `ProperRightSkewBooleanMeetAlgHom`. -/
instance instFunLike : FunLike (ProperRightSkewBooleanMeetAlgHom A B) A B where
  coe f := f.toRightSkewBooleanMeetAlgHom
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases DFunLike.coe_injective h; rfl

/-- Composition of proper $\wedge$-morphisms. -/
@[expose] def comp (g : ProperRightSkewBooleanMeetAlgHom B C)
    (f : ProperRightSkewBooleanMeetAlgHom A B) :
    ProperRightSkewBooleanMeetAlgHom A C :=
  ⟨g.toRightSkewBooleanMeetAlgHom.comp f.toRightSkewBooleanMeetAlgHom, g.isProper'.comp f.isProper'⟩
end Basic
end ProperRightSkewBooleanMeetAlgHom

/-- Bundled isomorphism of right-hand skew Boolean $\wedge$-algebras. -/
@[ext] structure RightSkewBooleanMeetAlgEquiv (A B : Type*)
    [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B]
    extends RightSkewBooleanAlgEquiv A B where
  /-- Natural-order meet `⊓` is preserved. -/
  map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
/-- Forget meet-preservation, retaining the underlying `RightSkewBooleanAlgEquiv`. -/
add_decl_doc RightSkewBooleanMeetAlgEquiv.toRightSkewBooleanAlgEquiv

namespace RightSkewBooleanMeetAlgEquiv
/-- The identity equivalence on `A`. -/
@[expose] def refl (A : Type*) [RightSkewBooleanMeetAlgebra A] :
    RightSkewBooleanMeetAlgEquiv A A :=
  ⟨RightSkewBooleanAlgEquiv.refl A, fun _ _ ↦ rfl⟩
section Ops
variable {A B C : Type*}
  [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B] [RightSkewBooleanMeetAlgebra C]
/-- `EquivLike` instance for `RightSkewBooleanMeetAlgEquiv`. -/
instance instEquivLike : EquivLike (RightSkewBooleanMeetAlgEquiv A B) A B where
  coe e := e.toRightSkewBooleanAlgEquiv; inv e := e.toRightSkewBooleanAlgEquiv.symm
  left_inv e := e.toRightSkewBooleanAlgEquiv.left_inv
  right_inv e := e.toRightSkewBooleanAlgEquiv.right_inv
  coe_injective' := by rintro ⟨_, _⟩ ⟨_, _⟩ h _; cases DFunLike.coe_injective h; rfl

@[simp, grind =] theorem map_inf (e : RightSkewBooleanMeetAlgEquiv A B) (a b : A) :
    e (a ⊓ b) = e a ⊓ e b := e.map_inf' a b

/-- Underlying `RightSkewBooleanMeetAlgHom`. -/
@[expose] def toHom (e : RightSkewBooleanMeetAlgEquiv A B) : RightSkewBooleanMeetAlgHom A B :=
  ⟨e.toRightSkewBooleanAlgEquiv.toHom, e.map_inf'⟩

/-- Underlying `ProperRightSkewBooleanMeetAlgHom`. -/
@[expose] def toProperHom (e : RightSkewBooleanMeetAlgEquiv A B) :
    ProperRightSkewBooleanMeetAlgHom A B :=
  ⟨e.toHom, RightSkewBooleanAlgHom.IsProper.of_surjective (EquivLike.surjective e)⟩

/-- Inverse of a right-hand skew Boolean $\wedge$-algebra equivalence. -/
@[expose] def symm (e : RightSkewBooleanMeetAlgEquiv A B) : RightSkewBooleanMeetAlgEquiv B A where
  toRightSkewBooleanAlgEquiv := e.toRightSkewBooleanAlgEquiv.symm
  map_inf' x y := EquivLike.injective e.toRightSkewBooleanAlgEquiv <| by
    let e0 := e.toRightSkewBooleanAlgEquiv
    change e0 (e0.symm (x ⊓ y)) = e (e0.symm x ⊓ e0.symm y)
    rw [e.map_inf]; exact (e0.apply_symm_apply _).trans (by
      change x ⊓ y = e0 (e0.symm x) ⊓ e0 (e0.symm y)
      rw [e0.apply_symm_apply, e0.apply_symm_apply])

/-- Composition of right-hand skew Boolean $\wedge$-algebra equivalences. -/
@[expose] def trans (e₁ : RightSkewBooleanMeetAlgEquiv A B)
    (e₂ : RightSkewBooleanMeetAlgEquiv B C) :
    RightSkewBooleanMeetAlgEquiv A C :=
  ⟨e₁.toRightSkewBooleanAlgEquiv.trans e₂.toRightSkewBooleanAlgEquiv,
    fun a b ↦ by change e₂ (e₁ (a ⊓ b)) = e₂ (e₁ a) ⊓ e₂ (e₁ b); rw [map_inf, map_inf]⟩
end Ops
end RightSkewBooleanMeetAlgEquiv

/-! ### Bundled categories of right-hand skew Boolean algebras -/

/-- The category of right-hand skew Boolean algebras and all homomorphisms. -/
structure RightSkewBoolAlgCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The right-hand skew Boolean algebra structure on `carrier`. -/
  [str : RightSkewBooleanAlgebra carrier]
attribute [instance] RightSkewBoolAlgCat.str
namespace RightSkewBoolAlgCat
open CategoryTheory
/-- Coercion to carrier type. -/
instance instCoeSort : CoeSort RightSkewBoolAlgCat.{u} (Type u) := ⟨RightSkewBoolAlgCat.carrier⟩
attribute [coe] RightSkewBoolAlgCat.carrier
/-- Bundle a right-hand skew Boolean algebra as an object. -/
abbrev of (B : Type u) [RightSkewBooleanAlgebra B] : RightSkewBoolAlgCat.{u} := ⟨B⟩

/-- Category structure on `RightSkewBoolAlgCat`. -/
instance instLargeCategory : LargeCategory.{u} RightSkewBoolAlgCat.{u} where
  Hom A B := RightSkewBooleanAlgHom A B; id A := RightSkewBooleanAlgHom.id A
  comp f g := g.comp f; id_comp _ := DFunLike.ext _ _ fun _ ↦ rfl
  comp_id _ := DFunLike.ext _ _ fun _ ↦ rfl; assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Build an isomorphism in `RightSkewBoolAlgCat` from a `RightSkewBooleanAlgEquiv`. -/
@[expose] def isoOfEquiv {A B : Type u} [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B]
    (e : RightSkewBooleanAlgEquiv A B) : of A ≅ of B :=
  ⟨e.toHom, e.symm.toHom, RightSkewBooleanAlgHom.ext (funext e.symm_apply_apply),
    RightSkewBooleanAlgHom.ext (funext e.apply_symm_apply)⟩
end RightSkewBoolAlgCat

/-- The category of right-hand skew Boolean algebras and proper homomorphisms. -/
structure ProperRightSkewBoolAlgCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The right-hand skew Boolean algebra structure on `carrier`. -/
  [str : RightSkewBooleanAlgebra carrier]
attribute [instance] ProperRightSkewBoolAlgCat.str
namespace ProperRightSkewBoolAlgCat
open CategoryTheory
/-- Coercion to carrier type. -/
instance instCoeSort : CoeSort ProperRightSkewBoolAlgCat.{u} (Type u) :=
  ⟨ProperRightSkewBoolAlgCat.carrier⟩
attribute [coe] ProperRightSkewBoolAlgCat.carrier
/-- Bundle a right-hand skew Boolean algebra as an object. -/
abbrev of (B : Type u) [RightSkewBooleanAlgebra B] : ProperRightSkewBoolAlgCat.{u} := ⟨B⟩

/-- Category structure on `ProperRightSkewBoolAlgCat`. -/
instance instLargeCategory : LargeCategory.{u} ProperRightSkewBoolAlgCat.{u} where
  Hom A B := ProperRightSkewBooleanAlgHom A B; id A := ProperRightSkewBooleanAlgHom.id A
  comp f g := g.comp f; id_comp _ := DFunLike.ext _ _ fun _ ↦ rfl
  comp_id _ := DFunLike.ext _ _ fun _ ↦ rfl; assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Build an isomorphism in `ProperRightSkewBoolAlgCat` from a `RightSkewBooleanAlgEquiv`. -/
@[expose] def isoOfEquiv {A B : Type u} [RightSkewBooleanAlgebra A] [RightSkewBooleanAlgebra B]
    (e : RightSkewBooleanAlgEquiv A B) : of A ≅ of B :=
  ⟨e.toProperHom, e.symm.toProperHom, ProperRightSkewBooleanAlgHom.ext (funext e.symm_apply_apply),
    ProperRightSkewBooleanAlgHom.ext (funext e.apply_symm_apply)⟩
end ProperRightSkewBoolAlgCat

/-- The category of right-hand skew Boolean $\wedge$-algebras and $\wedge$-morphisms. -/
structure RightSkewBoolMeetAlgCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The right-hand skew Boolean $\wedge$-algebra structure on `carrier`. -/
  [str : RightSkewBooleanMeetAlgebra carrier]
attribute [instance] RightSkewBoolMeetAlgCat.str
namespace RightSkewBoolMeetAlgCat
open CategoryTheory
/-- Coercion to carrier type. -/
instance instCoeSort : CoeSort RightSkewBoolMeetAlgCat.{u} (Type u) :=
  ⟨RightSkewBoolMeetAlgCat.carrier⟩
attribute [coe] RightSkewBoolMeetAlgCat.carrier
/-- Bundle a right-hand skew Boolean $\wedge$-algebra as an object. -/
abbrev of (B : Type u) [RightSkewBooleanMeetAlgebra B] : RightSkewBoolMeetAlgCat.{u} := ⟨B⟩

/-- Category structure on `RightSkewBoolMeetAlgCat`. -/
instance instLargeCategory : LargeCategory.{u} RightSkewBoolMeetAlgCat.{u} where
  Hom A B := RightSkewBooleanMeetAlgHom A B; id A := RightSkewBooleanMeetAlgHom.id A
  comp f g := g.comp f; id_comp _ := DFunLike.ext _ _ fun _ ↦ rfl
  comp_id _ := DFunLike.ext _ _ fun _ ↦ rfl; assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Build an isomorphism in `RightSkewBoolMeetAlgCat` from a `RightSkewBooleanMeetAlgEquiv`. -/
@[expose] def isoOfEquiv {A B : Type u}
    [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B]
    (e : RightSkewBooleanMeetAlgEquiv A B) : of A ≅ of B :=
  ⟨e.toHom, (RightSkewBooleanMeetAlgEquiv.symm e).toHom,
    RightSkewBooleanMeetAlgHom.ext (funext e.toRightSkewBooleanAlgEquiv.symm_apply_apply),
    RightSkewBooleanMeetAlgHom.ext (funext e.toRightSkewBooleanAlgEquiv.apply_symm_apply)⟩
end RightSkewBoolMeetAlgCat

/-- The category of right-hand skew Boolean $\wedge$-algebras and proper $\wedge$-morphisms. -/
structure ProperRightSkewBoolMeetAlgCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The right-hand skew Boolean $\wedge$-algebra structure on `carrier`. -/
  [str : RightSkewBooleanMeetAlgebra carrier]
attribute [instance] ProperRightSkewBoolMeetAlgCat.str
namespace ProperRightSkewBoolMeetAlgCat
open CategoryTheory
/-- Coercion to carrier type. -/
instance instCoeSort : CoeSort ProperRightSkewBoolMeetAlgCat.{u} (Type u) :=
  ⟨ProperRightSkewBoolMeetAlgCat.carrier⟩
attribute [coe] ProperRightSkewBoolMeetAlgCat.carrier
/-- Bundle a right-hand skew Boolean $\wedge$-algebra as an object. -/
abbrev of (B : Type u) [RightSkewBooleanMeetAlgebra B] : ProperRightSkewBoolMeetAlgCat.{u} := ⟨B⟩

/-- Category structure on `ProperRightSkewBoolMeetAlgCat`. -/
instance instLargeCategory : LargeCategory.{u} ProperRightSkewBoolMeetAlgCat.{u} where
  Hom A B := ProperRightSkewBooleanMeetAlgHom A B; id A := ProperRightSkewBooleanMeetAlgHom.id A
  comp f g := g.comp f; id_comp _ := DFunLike.ext _ _ fun _ ↦ rfl
  comp_id _ := DFunLike.ext _ _ fun _ ↦ rfl; assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Build an isomorphism in `ProperRightSkewBoolMeetAlgCat` from a
`RightSkewBooleanMeetAlgEquiv`. -/
@[expose] def isoOfEquiv {A B : Type u}
    [RightSkewBooleanMeetAlgebra A] [RightSkewBooleanMeetAlgebra B]
    (e : RightSkewBooleanMeetAlgEquiv A B) : of A ≅ of B :=
  ⟨e.toProperHom, (RightSkewBooleanMeetAlgEquiv.symm e).toProperHom,
    ProperRightSkewBooleanMeetAlgHom.ext (funext e.toRightSkewBooleanAlgEquiv.symm_apply_apply),
    ProperRightSkewBooleanMeetAlgHom.ext (funext e.toRightSkewBooleanAlgEquiv.apply_symm_apply)⟩
end ProperRightSkewBoolMeetAlgCat

/-! ### Canonical constructions and nontrivial witnesses -/

/-- Every generalized Boolean algebra is a (commutative) right-hand skew Boolean $\wedge$-algebra
with `* := (· ⊓ ·)`, `+ := (· ⊔ ·)`, `0 := ⊥`, `\ := (\)`, and `⊓ := (· ⊓ ·)`.
Declared as `@[instance_reducible] def` to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def GeneralizedBooleanAlgebra.toRightSkewBooleanMeetAlgebra (E : Type*)
    [GeneralizedBooleanAlgebra E] : RightSkewBooleanMeetAlgebra E where
  toSemigroup := { mul := (· ⊓ ·), mul_assoc := inf_assoc }
  toAddSemigroup := { add := (· ⊔ ·), add_assoc := sup_assoc }
  toZero := ⟨⊥⟩
  toSDiff := ⟨(· \ ·)⟩
  toMin := ⟨(· ⊓ ·)⟩
  mul_idem := inf_idem; add_idem := sup_idem
  zero_mul := bot_inf_eq; mul_zero := inf_bot_eq
  mul_add_self _ _ := inf_sup_self; add_mul_self_left _ _ := sup_inf_self
  add_mul_self _ _ := by change (_ ⊔ _) ⊓ _ = _; rw [sup_comm, inf_comm, inf_sup_self]
  mul_add_self_right _ _ := by change (_ ⊓ _) ⊔ _ = _; rw [inf_comm, sup_comm, sup_inf_self]
  mul_mid_absorb x y := by change x ⊓ y ⊓ x = y ⊓ x; rw [inf_comm x y, inf_assoc, inf_idem]
  add_mid_absorb x y := by change x ⊔ y ⊔ x = x ⊔ y; rw [sup_right_comm, sup_idem]
  add_comm_iff_mul_comm x y := ⟨fun _ ↦ inf_comm x y, fun _ ↦ sup_comm x y⟩
  cone_add_mem x a b := by
    change (a ⊓ x ⊔ b ⊓ x) ⊓ x = a ⊓ x ⊔ b ⊓ x
    rw [inf_sup_right, inf_assoc, inf_idem, inf_assoc, inf_idem]
  cone_mul_comm x a b := inf_comm (a ⊓ x) (b ⊓ x)
  cone_mul_add x a b c := inf_sup_left (a ⊓ x) (b ⊓ x) (c ⊓ x)
  sdiff_mem_cone _ _ := inf_eq_left.mpr sdiff_le
  mul_sdiff_self x y := by change (y ⊓ x) ⊓ (x \ y) = ⊥; rw [inf_comm y x, inf_inf_sdiff]
  mul_add_sdiff_self x y := by change (y ⊓ x) ⊔ (x \ y) = x; rw [inf_comm y x, sup_inf_sdiff]
  inf_natLE_left a b := by change a ⊓ b = a ⊓ b ⊓ a; rw [inf_comm a b, inf_assoc, inf_idem]
  inf_natLE_right a b := by change a ⊓ b = a ⊓ b ⊓ b; rw [inf_assoc, inf_idem]
  natLE_inf {a b c} hca hcb := by
    change c = c ⊓ a at hca; change c = c ⊓ b at hcb; change c = c ⊓ (a ⊓ b)
    rw [← inf_assoc, ← hca, ← hcb]

/-- The flat right-hand skew Boolean algebra on `α`: adjoins a zero `none` to a right-zero
multiplicative / left-zero additive band on `some '' α`. -/
@[ext] structure FlatSkewBool (α : Type*) where
  /-- Underlying optional element (`none` represents `0`). -/
  val : Option α

namespace FlatSkewBool
/-- Embed an element `a : α` as a nonzero element of `FlatSkewBool α`. -/
@[expose] def of {α : Type*} (a : α) : FlatSkewBool α := ⟨some a⟩

/-- Right-hand skew Boolean algebra structure on `FlatSkewBool α`. -/
instance instRightSkewBooleanAlgebra (α : Type*) : RightSkewBooleanAlgebra (FlatSkewBool α) where
  toSemigroup :=
    { mul := fun x y ↦ match x.val, y.val with | some _, some b => ⟨some b⟩ | _, _ => ⟨none⟩
      mul_assoc := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl }
  toAddSemigroup :=
    { add := fun x y ↦ match x.val with | some a => ⟨some a⟩ | none => y
      add_assoc := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl }
  toZero := ⟨⟨none⟩⟩
  toSDiff :=
    ⟨fun x y ↦ match x.val, y.val with | some a, none => ⟨some a⟩ | _, _ => ⟨none⟩⟩
  mul_idem := (by rintro ⟨_ | _⟩ <;> rfl); add_idem := (by rintro ⟨_ | _⟩ <;> rfl)
  zero_mul := (by rintro ⟨_ | _⟩ <;> rfl); mul_zero := (by rintro ⟨_ | _⟩ <;> rfl)
  mul_add_self := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  add_mul_self := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  add_mul_self_left := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  mul_add_self_right := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  mul_mid_absorb := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  add_mid_absorb := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  add_comm_iff_mul_comm := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ <;> first
      | exact iff_of_true rfl rfl | exact ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩
  cone_add_mem := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  cone_mul_comm := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  cone_mul_add := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  sdiff_mem_cone := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  mul_sdiff_self := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)
  mul_add_sdiff_self := (by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl)

/-- Natural-order meet operation on `FlatSkewBool α`. -/
@[expose] noncomputable def flatMeet {α : Type*} (x y : FlatSkewBool α) : FlatSkewBool α := by
  classical
  exact match x.val, y.val with
    | some a, some b => if a = b then ⟨some a⟩ else ⟨none⟩
    | _, _ => ⟨none⟩

/-- Right-hand skew Boolean $\wedge$-algebra structure on `FlatSkewBool α`. -/
noncomputable instance instRightSkewBooleanMeetAlgebra (α : Type*) :
    RightSkewBooleanMeetAlgebra (FlatSkewBool α) where
  toMin := ⟨flatMeet⟩
  inf_natLE_left := by
    classical rintro ⟨_ | x⟩ ⟨_ | y⟩ <;> try rfl
    by_cases h : x = y <;> simp [RightNormalBand.natLE_iff, flatMeet, h]; rfl
  inf_natLE_right := by
    classical rintro ⟨_ | x⟩ ⟨_ | y⟩ <;> try rfl
    by_cases h : x = y <;> simp [RightNormalBand.natLE_iff, flatMeet, h]; rfl
  natLE_inf := by
    classical rintro ⟨_ | x⟩ ⟨_ | y⟩ ⟨_ | z⟩ hca hcb
    all_goals try first | rfl | cases (congrArg FlatSkewBool.val hca : some _ = none) |
      cases (congrArg FlatSkewBool.val hcb : some _ = none)
    cases Option.some.inj (congrArg FlatSkewBool.val hca)
    cases Option.some.inj (congrArg FlatSkewBool.val hcb)
    simp [RightNormalBand.natLE_iff, flatMeet]

@[simp, grind =] theorem zero_val {α : Type*} : (0 : FlatSkewBool α).val = none := rfl

@[simp, grind =] theorem of_val {α : Type*} (a : α) : (of a).val = some a := rfl

@[simp, grind =] theorem of_mul_of {α : Type*} (a b : α) : of a * of b = of b := rfl

@[simp, grind =] theorem of_add_of {α : Type*} (a b : α) : of a + of b = of a := rfl

@[simp, grind =] theorem of_sdiff_of {α : Type*} (a b : α) : of a \ of b = 0 := rfl

/-- `FlatSkewBool α` is nontrivial whenever `α` is nonempty. -/
instance instNontrivial {α : Type*} [Nonempty α] : Nontrivial (FlatSkewBool α) :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨⟨of a, 0, fun h ↦ by cases congrArg FlatSkewBool.val h⟩⟩

/-- Non-commutativity witness on `FlatSkewBool Bool`: both `*` and `+` are non-commutative. -/
theorem exists_noncomm_mul_and_add :
    ∃ x y : FlatSkewBool Bool, x * y ≠ y * x ∧ x + y ≠ y + x :=
  ⟨of false, of true, (fun h ↦ by cases congrArg FlatSkewBool.val h),
    (fun h ↦ by cases congrArg FlatSkewBool.val h)⟩

/-- Non-vacuity witness for proper homomorphisms on `FlatSkewBool Bool`. -/
theorem exists_isProper :
    ∃ f : RightSkewBooleanAlgHom (FlatSkewBool Bool) (FlatSkewBool Bool), f.IsProper :=
  ⟨RightSkewBooleanAlgHom.id _, RightSkewBooleanAlgHom.IsProper.id _⟩

/-- Non-tautology witness: the constant-`0` homomorphism on `FlatSkewBool Bool` is not proper. -/
theorem exists_not_isProper :
    ∃ f : RightSkewBooleanAlgHom (FlatSkewBool Bool) (FlatSkewBool Bool), ¬ f.IsProper := by
  refine ⟨RightSkewBooleanAlgHom.zero _ _, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := (RightSkewBooleanAlgHom.isProper_iff_exists_mul_eq _).mp h (of true)
  rw [RightSkewBooleanAlgHom.zero_apply, RightSkewBooleanAlgebra.zero_mul] at hx
  cases congrArg FlatSkewBool.val hx
end FlatSkewBool

end PaperLib
