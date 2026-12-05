module

public import PaperLib.Logic.NonClassical.BasicHoop.Filters
public import PaperLib.Logic.NonClassical.BasicHoop.Subvarieties

/-!
# MV-Closure of Wajsberg Hoops and Boolean Closure of Generalized Boolean Algebras

This module formalizes the Abad–Castaño–Varela MV-closure construction
`PaperLib.BasicHoop.MVClosure A` for any basic hoop `A` (`A × {0, 1}`, represented by a carrier
value `val : A` together with a polarity flag `isPos : Bool`), together with the Giustarini–Ugolini
Boolean-closure theorem showing that when `A` is a generalized Boolean algebra,
`PaperLib.BasicHoop.MVClosure A` is a Boolean algebra in which `A` embeds as a maximal filter.

For any basic hoop `A`, we define the MV-closure operations `PaperLib.BasicHoop.MVClosure.mvZero`,
`PaperLib.BasicHoop.MVClosure.mvOne`, `PaperLib.BasicHoop.MVClosure.mvNeg`,
`PaperLib.BasicHoop.MVClosure.mvAdd`, `PaperLib.BasicHoop.MVClosure.mvMul`, and
`PaperLib.BasicHoop.MVClosure.mvResid` directly on `PaperLib.BasicHoop.MVClosure A` and verify
the De Morgan and implication identities `mvMul x y = mvNeg (mvAdd (mvNeg x) (mvNeg y))` and
`mvResid x y = mvAdd (mvNeg x) y`. When `A` is a Wajsberg hoop
(`PaperLib.BasicHoop.IsWajsbergHoop A`), these operations satisfy Chang's six MV-algebra axioms
(`PaperLib.BasicHoop.MVClosure.toMVAlgebra`), yielding an involutive BL-algebra
(`PaperLib.BasicHoop.MVClosure.toBLAlgebra`) whose positive slice
`PaperLib.BasicHoop.MVClosure.posSlice A = {x | x.isPos = true}` is a maximal filter
hoop-isomorphic to `A` (`PaperLib.BasicHoop.MVClosure.equivPosSlice`). When `A` is a generalized
Boolean algebra (`PaperLib.BasicHoop.IsGenBooleanAlgebra A`), multiplication in
`PaperLib.BasicHoop.MVClosure.toBLAlgebra` is idempotent
(`PaperLib.BasicHoop.MVClosure.isGodelAlgebra_of_isGenBooleanAlgebra`), inducing a `BooleanAlgebra`
structure (`PaperLib.BasicHoop.MVClosure.toBooleanAlgebra`) whose induced `BLAlgebra` agrees with
`PaperLib.BasicHoop.MVClosure.toBLAlgebra`
(`PaperLib.BasicHoop.MVClosure.toBLAlgebra_booleanAlgebra_eq`) and in which `posSlice A` is again a
maximal filter hoop-isomorphic to `A`.

## Main declarations

- `PaperLib.BasicHoop.MVClosure`, `PaperLib.BasicHoop.MVClosure.ofPos`,
  `PaperLib.BasicHoop.MVClosure.ofNeg`: carrier `A × {0, 1}` of the MV-closure and its
  positive/negative slice constructors.
- `PaperLib.BasicHoop.MVClosure.mvZero`, `PaperLib.BasicHoop.MVClosure.mvOne`,
  `PaperLib.BasicHoop.MVClosure.mvNeg`, `PaperLib.BasicHoop.MVClosure.mvAdd`,
  `PaperLib.BasicHoop.MVClosure.mvMul`, `PaperLib.BasicHoop.MVClosure.mvResid`,
  `PaperLib.BasicHoop.MVClosure.mvMul_eq_mvNeg_mvAdd`,
  `PaperLib.BasicHoop.MVClosure.mvResid_eq_mvAdd_mvNeg`: explicit MV-closure operations and their
  De Morgan / Wajsberg-implication identities.
- `PaperLib.BasicHoop.MVClosure.toMVAlgebra`, `PaperLib.BasicHoop.MVClosure.toBLAlgebra`,
  `PaperLib.BasicHoop.MVClosure.isMVAlgebra_toBLAlgebra`: Chang `MVAlgebra` and involutive
  `BLAlgebra` structures on `MVClosure A` for every Wajsberg hoop `A`.
- `PaperLib.BasicHoop.MVClosure.isGodelAlgebra_of_isGenBooleanAlgebra`,
  `PaperLib.BasicHoop.MVClosure.toBooleanAlgebra`,
  `PaperLib.BasicHoop.MVClosure.toBLAlgebra_booleanAlgebra_eq`: Boolean closure of generalized
  Boolean algebras.
- `PaperLib.BasicHoop.MVClosure.posSlice`, `PaperLib.BasicHoop.MVClosure.isMaximalFilter_posSlice`,
  `PaperLib.BasicHoop.MVClosure.equivPosSlice`,
  `PaperLib.BasicHoop.MVClosure.isMaximalFilter_posSlice_booleanAlgebra`,
  `PaperLib.BasicHoop.MVClosure.equivPosSliceBooleanAlgebra`: maximal-filter embedding of `A` into
  `MVClosure A` (both as an MV-algebra and, for generalized Boolean algebras, as a Boolean algebra).
- `PaperLib.BasicHoop.MVClosure.not_isGodelAlgebra_nonposIntRL`,
  `PaperLib.BasicHoop.MVClosure.equivBoolProdBool`: non-vacuity and separation witnesses on the
  unbounded cancellative hoop `ResiduatedLattice.NonposIntRL` (a non-Boolean Chang-type MV-algebra)
  and on `PaperLib.BLAlgebra.fullZeroFreeSubreduct Bool` (the 4-element Boolean algebra
  `Bool × Bool`).

## References

* M. Abad, D. Castaño, and J. P. Díaz Varela, *MV-closures of Wajsberg hoops and applications*,
  Algebra Universalis (2010), doi:10.1007/s00012-010-0101-4.
* C. C. Chang, *Algebraic Analysis of Many Valued Logics*, Transactions of the American
  Mathematical Society (1958), doi:10.1090/s0002-9947-1958-0094302-9.
* W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis **43**
  (2000), 233–257, doi:10.1007/s000120050156.
* P. Aglianò and G. Panti, *Geometrical methods in Wajsberg hoops*, Journal of Algebra (2002),
  doi:10.1016/s0021-8693(02)00085-6.
* M. H. Stone, *Postulates for Boolean Algebras and Generalized Boolean Algebras*, American
  Journal of Mathematics **57** (1935), 703–732, doi:10.2307/2371008.
-/

public section

namespace PaperLib

namespace BasicHoop

/-- Carrier `A × {0, 1}` of the Abad–Castaño–Varela MV-closure of a basic hoop `A`.
An element `⟨a, true⟩` represents `(a, 1)` in the positive copy of `A`, and `⟨a, false⟩`
represents `(a, 0)` in the negated copy. -/
@[ext]
structure MVClosure (A : Type*) where
  /-- Underlying hoop element `a ∈ A`. -/
  val : A
  /-- Polarity flag: `true` for `(a, 1)` in the positive slice, `false` for `(a, 0)` in the
  negative slice. -/
  isPos : Bool
  deriving DecidableEq

namespace MVClosure

section CarrierAPI

variable {A : Type*}

@[simp] lemma val_mk (a : A) (b : Bool) : (MVClosure.mk a b).val = a := rfl

@[simp] lemma isPos_mk (a : A) (b : Bool) : (MVClosure.mk a b).isPos = b := rfl

@[simp] lemma eta (x : MVClosure A) : MVClosure.mk x.val x.isPos = x := rfl

/-- Embed an element `a : A` into the positive slice `(a, 1)` of `MVClosure A`. -/
@[expose] def ofPos (a : A) : MVClosure A := ⟨a, true⟩

lemma ofPos_def (a : A) : ofPos a = ⟨a, true⟩ := rfl

@[simp, grind =] lemma val_ofPos (a : A) : (ofPos a).val = a := rfl

@[simp, grind =] lemma isPos_ofPos (a : A) : (ofPos a).isPos = true := rfl

/-- Embed an element `a : A` into the negative slice `(a, 0)` of `MVClosure A`. -/
@[expose] def ofNeg (a : A) : MVClosure A := ⟨a, false⟩

lemma ofNeg_def (a : A) : ofNeg a = ⟨a, false⟩ := rfl

@[simp, grind =] lemma val_ofNeg (a : A) : (ofNeg a).val = a := rfl

@[simp, grind =] lemma isPos_ofNeg (a : A) : (ofNeg a).isPos = false := rfl

/-- `ofPos` is injective. -/
theorem ofPos_injective : Function.Injective (ofPos : A → MVClosure A) :=
  fun _ _ h ↦ congrArg val h

/-- `ofNeg` is injective. -/
theorem ofNeg_injective : Function.Injective (ofNeg : A → MVClosure A) :=
  fun _ _ h ↦ congrArg val h

@[simp, grind =] lemma ofPos_eq_ofPos_iff {a b : A} : ofPos a = ofPos b ↔ a = b :=
  ofPos_injective.eq_iff

@[simp, grind =] lemma ofNeg_eq_ofNeg_iff {a b : A} : ofNeg a = ofNeg b ↔ a = b :=
  ofNeg_injective.eq_iff

@[simp] lemma ofPos_ne_ofNeg (a b : A) : ofPos a ≠ ofNeg b :=
  fun h ↦ Bool.false_ne_true (congrArg isPos h).symm

@[simp] lemma ofNeg_ne_ofPos (a b : A) : ofNeg a ≠ ofPos b :=
  fun h ↦ Bool.false_ne_true (congrArg isPos h)

/-- Involutive negation `(a, i) ↦ (a, ¬i)` on `MVClosure A`. -/
@[expose] def mvNeg (x : MVClosure A) : MVClosure A := ⟨x.val, !x.isPos⟩

lemma mvNeg_def (x : MVClosure A) : mvNeg x = ⟨x.val, !x.isPos⟩ := rfl

@[simp, grind =] lemma val_mvNeg (x : MVClosure A) : (mvNeg x).val = x.val := rfl

@[simp, grind =] lemma isPos_mvNeg (x : MVClosure A) : (mvNeg x).isPos = !x.isPos := rfl

@[simp, grind =] lemma mvNeg_ofPos (a : A) : mvNeg (ofPos a) = ofNeg a := rfl

@[simp, grind =] lemma mvNeg_ofNeg (a : A) : mvNeg (ofNeg a) = ofPos a := rfl

@[simp, grind =] lemma mvNeg_mvNeg (x : MVClosure A) : mvNeg (mvNeg x) = x := by
  cases x with | mk a b => cases b <;> rfl

/-- `MVClosure A` is nontrivial whenever `A` is nonempty (`ofNeg a ≠ ofPos a`). -/
instance instNontrivial [Nonempty A] : Nontrivial (MVClosure A) :=
  let ⟨a⟩ := ‹Nonempty A›
  ⟨ofNeg a, ofPos a, ofNeg_ne_ofPos a a⟩

/-- `MVClosure A` is inhabited whenever `A` is inhabited. -/
instance instInhabited [Inhabited A] : Inhabited (MVClosure A) := ⟨ofPos default⟩

end CarrierAPI

section Operations

variable {A : Type*} [BasicHoop A]

/-- Bottom/zero element `(1, 0)` of `MVClosure A`. -/
@[expose] def mvZero : MVClosure A := ⟨1, false⟩

lemma mvZero_def : (mvZero : MVClosure A) = ⟨1, false⟩ := rfl

@[simp, grind =] lemma val_mvZero : (mvZero : MVClosure A).val = 1 := rfl

@[simp, grind =] lemma isPos_mvZero : (mvZero : MVClosure A).isPos = false := rfl

/-- Top/one element `(1, 1)` of `MVClosure A`. -/
@[expose] def mvOne : MVClosure A := ⟨1, true⟩

lemma mvOne_def : (mvOne : MVClosure A) = ⟨1, true⟩ := rfl

@[simp, grind =] lemma val_mvOne : (mvOne : MVClosure A).val = 1 := rfl

@[simp, grind =] lemma isPos_mvOne : (mvOne : MVClosure A).isPos = true := rfl

@[simp, grind =] lemma mvNeg_mvZero : mvNeg (mvZero : MVClosure A) = mvOne := rfl

@[simp, grind =] lemma mvNeg_mvOne : mvNeg (mvOne : MVClosure A) = mvZero := rfl

/-- Truncated Łukasiewicz addition `⊕` on `MVClosure A`. -/
@[expose] def mvAdd (x y : MVClosure A) : MVClosure A :=
  match x.isPos, y.isPos with
  | true, true => ⟨wajsbergAdd x.val y.val, true⟩
  | true, false => ⟨y.val ↠ x.val, true⟩
  | false, true => ⟨x.val ↠ y.val, true⟩
  | false, false => ⟨x.val * y.val, false⟩

lemma mvAdd_def (x y : MVClosure A) :
    mvAdd x y =
      match x.isPos, y.isPos with
      | true, true => ⟨wajsbergAdd x.val y.val, true⟩
      | true, false => ⟨y.val ↠ x.val, true⟩
      | false, true => ⟨x.val ↠ y.val, true⟩
      | false, false => ⟨x.val * y.val, false⟩ := rfl

@[simp, grind =] lemma mvAdd_ofPos_ofPos (a b : A) :
    mvAdd (ofPos a) (ofPos b) = ofPos (wajsbergAdd a b) := rfl

@[simp, grind =] lemma mvAdd_ofPos_ofNeg (a b : A) :
    mvAdd (ofPos a) (ofNeg b) = ofPos (b ↠ a) := rfl

@[simp, grind =] lemma mvAdd_ofNeg_ofPos (a b : A) :
    mvAdd (ofNeg a) (ofPos b) = ofPos (a ↠ b) := rfl

@[simp, grind =] lemma mvAdd_ofNeg_ofNeg (a b : A) :
    mvAdd (ofNeg a) (ofNeg b) = ofNeg (a * b) := rfl

/-- Strong conjunction `·_mv` on `MVClosure A`. -/
@[expose] def mvMul (x y : MVClosure A) : MVClosure A :=
  match x.isPos, y.isPos with
  | true, true => ⟨x.val * y.val, true⟩
  | true, false => ⟨x.val ↠ y.val, false⟩
  | false, true => ⟨y.val ↠ x.val, false⟩
  | false, false => ⟨wajsbergAdd x.val y.val, false⟩

lemma mvMul_def (x y : MVClosure A) :
    mvMul x y =
      match x.isPos, y.isPos with
      | true, true => ⟨x.val * y.val, true⟩
      | true, false => ⟨x.val ↠ y.val, false⟩
      | false, true => ⟨y.val ↠ x.val, false⟩
      | false, false => ⟨wajsbergAdd x.val y.val, false⟩ := rfl

@[simp, grind =] lemma mvMul_ofPos_ofPos (a b : A) :
    mvMul (ofPos a) (ofPos b) = ofPos (a * b) := rfl

@[simp, grind =] lemma mvMul_ofPos_ofNeg (a b : A) :
    mvMul (ofPos a) (ofNeg b) = ofNeg (a ↠ b) := rfl

@[simp, grind =] lemma mvMul_ofNeg_ofPos (a b : A) :
    mvMul (ofNeg a) (ofPos b) = ofNeg (b ↠ a) := rfl

@[simp, grind =] lemma mvMul_ofNeg_ofNeg (a b : A) :
    mvMul (ofNeg a) (ofNeg b) = ofNeg (wajsbergAdd a b) := rfl

/-- Residuation / implication `→_mv` on `MVClosure A`. -/
@[expose] def mvResid (x y : MVClosure A) : MVClosure A :=
  match x.isPos, y.isPos with
  | true, true => ⟨x.val ↠ y.val, true⟩
  | true, false => ⟨x.val * y.val, false⟩
  | false, true => ⟨wajsbergAdd x.val y.val, true⟩
  | false, false => ⟨y.val ↠ x.val, true⟩

lemma mvResid_def (x y : MVClosure A) :
    mvResid x y =
      match x.isPos, y.isPos with
      | true, true => ⟨x.val ↠ y.val, true⟩
      | true, false => ⟨x.val * y.val, false⟩
      | false, true => ⟨wajsbergAdd x.val y.val, true⟩
      | false, false => ⟨y.val ↠ x.val, true⟩ := rfl

@[simp, grind =] lemma mvResid_ofPos_ofPos (a b : A) :
    mvResid (ofPos a) (ofPos b) = ofPos (a ↠ b) := rfl

@[simp, grind =] lemma mvResid_ofPos_ofNeg (a b : A) :
    mvResid (ofPos a) (ofNeg b) = ofNeg (a * b) := rfl

@[simp, grind =] lemma mvResid_ofNeg_ofPos (a b : A) :
    mvResid (ofNeg a) (ofPos b) = ofPos (wajsbergAdd a b) := rfl

@[simp, grind =] lemma mvResid_ofNeg_ofNeg (a b : A) :
    mvResid (ofNeg a) (ofNeg b) = ofPos (b ↠ a) := rfl

/-- De Morgan identity expressing `MVClosure.mvMul` in terms of `mvNeg` and `mvAdd`. -/
@[simp, grind =]
theorem mvMul_eq_mvNeg_mvAdd (x y : MVClosure A) :
    mvMul x y = mvNeg (mvAdd (mvNeg x) (mvNeg y)) := by
  cases x with | mk a px =>
  cases y with | mk b py =>
  cases px <;> cases py <;> rfl

/-- Wajsberg-implication identity expressing `MVClosure.mvResid` in terms of `mvAdd` and `mvNeg`. -/
@[simp, grind =]
theorem mvResid_eq_mvAdd_mvNeg (x y : MVClosure A) :
    mvResid x y = mvAdd (mvNeg x) y := by
  cases x with | mk a px =>
  cases y with | mk b py =>
  cases px <;> cases py <;> rfl

end Operations

section MVAlgebraAndBLAlgebra

variable {A : Type*} [BasicHoop A]

private lemma wajsbergAdd_resid_right_eq (hW : IsWajsbergHoop A) (a b : A) :
    (wajsbergAdd b a ↠ a) = (b ↠ (a * b)) := by
  rw [wajsbergAdd_def, isWajsbergHoop_iff_resid_resid_eq_sup.mp hW, mul_comm b a]
  exact sup_eq_left.mpr (le_resid_mul a b)

/-- For every Wajsberg hoop `A`, `MVClosure A` forms a Chang `MVAlgebra` with operations
`mvAdd`, `mvNeg`, and `mvZero`. -/
@[expose, instance_reducible]
def toMVAlgebra (hW : IsWajsbergHoop A) : _root_.MVAlgebra (MVClosure A) where
  mvAdd := mvAdd
  mvNeg := mvNeg
  mvZero := mvZero
  mvAdd_assoc x y z := by
    cases x with | mk a px =>
    cases y with | mk b py =>
    cases z with | mk c pz =>
    cases px <;> cases py <;> cases pz
    · exact MVClosure.ext (mul_assoc a b c) rfl
    · exact MVClosure.ext (resid_resid_eq_mul_resid a b c).symm rfl
    · exact MVClosure.ext (resid_comm c a b) rfl
    · exact MVClosure.ext (by
        change wajsbergAdd (a ↠ b) c = (a ↠ wajsbergAdd b c)
        rw [hW.wajsbergAdd_comm (a ↠ b) c, ← hW.resid_wajsbergAdd_right c b a,
          hW.wajsbergAdd_comm c b]) rfl
    · exact MVClosure.ext (by
        change (c ↠ (b ↠ a)) = ((b * c) ↠ a)
        rw [resid_comm c b a, resid_resid_eq_mul_resid]) rfl
    · exact MVClosure.ext (by
        change wajsbergAdd (b ↠ a) c = wajsbergAdd a (b ↠ c)
        rw [hW.wajsbergAdd_comm (b ↠ a) c, ← hW.resid_wajsbergAdd_right c a b,
          hW.wajsbergAdd_comm c a, hW.resid_wajsbergAdd_right a c b]) rfl
    · exact MVClosure.ext (hW.resid_wajsbergAdd_right a b c) rfl
    · exact MVClosure.ext (hW.wajsbergAdd_assoc a b c) rfl
  mvAdd_comm x y := by
    cases x with | mk a px =>
    cases y with | mk b py =>
    cases px <;> cases py
    · exact MVClosure.ext (mul_comm a b) rfl
    · rfl
    · rfl
    · exact MVClosure.ext (hW.wajsbergAdd_comm a b) rfl
  mvAdd_zero x := by
    cases x with | mk a px =>
    cases px
    · exact MVClosure.ext (mul_one a) rfl
    · exact MVClosure.ext (one_resid a) rfl
  mvNeg_neg := mvNeg_mvNeg
  mvAdd_neg_zero x := by
    cases x with | mk a px =>
    cases px
    · exact MVClosure.ext (resid_one a) rfl
    · exact MVClosure.ext (wajsbergAdd_one a) rfl
  lukasiewicz x y := by
    cases x with | mk a px =>
    cases y with | mk b py =>
    cases px <;> cases py
    · exact MVClosure.ext (by
        change (b ↠ a) * b = (a ↠ b) * a
        rw [mul_comm (b ↠ a) b, mul_comm (a ↠ b) a, mul_resid_comm b a]) rfl
    · exact MVClosure.ext (wajsbergAdd_resid_right_eq hW b a) rfl
    · exact MVClosure.ext (wajsbergAdd_resid_right_eq hW a b).symm rfl
    · exact MVClosure.ext (hW a b) rfl

@[simp, grind =] lemma mvZero_toMVAlgebra (hW : IsWajsbergHoop A) :
    @_root_.MVAlgebra.mvZero (MVClosure A) (toMVAlgebra hW) = mvZero := rfl

@[simp, grind =] lemma mvOne_toMVAlgebra (hW : IsWajsbergHoop A) :
    @_root_.MVAlgebra.mvOne (MVClosure A) (toMVAlgebra hW) = mvOne := rfl

@[simp, grind =] lemma mvNeg_toMVAlgebra (hW : IsWajsbergHoop A) (x : MVClosure A) :
    @_root_.MVAlgebra.mvNeg (MVClosure A) (toMVAlgebra hW) x = mvNeg x := rfl

@[simp, grind =] lemma mvAdd_toMVAlgebra (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @_root_.MVAlgebra.mvAdd (MVClosure A) (toMVAlgebra hW) x y = mvAdd x y := rfl

@[simp, grind =] lemma mvMul_toMVAlgebra (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @_root_.MVAlgebra.mvMul (MVClosure A) (toMVAlgebra hW) x y = mvMul x y :=
  (mvMul_eq_mvNeg_mvAdd x y).symm

@[simp, grind =] lemma mvImp_toMVAlgebra (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @_root_.MVAlgebra.mvImp (MVClosure A) (toMVAlgebra hW) x y = mvResid x y :=
  (mvResid_eq_mvAdd_mvNeg x y).symm

/-- Canonical involutive `BLAlgebra` structure on `MVClosure A` for any Wajsberg hoop `A`, induced
by `MVAlgebra.toBLAlgebra` on `MVClosure.toMVAlgebra hW`. -/
@[expose, instance_reducible]
def toBLAlgebra (hW : IsWajsbergHoop A) : BLAlgebra (MVClosure A) :=
  @MVAlgebra.toBLAlgebra (MVClosure A) (toMVAlgebra hW)

lemma toBLAlgebra_def (hW : IsWajsbergHoop A) :
    toBLAlgebra hW = @MVAlgebra.toBLAlgebra (MVClosure A) (toMVAlgebra hW) := rfl

@[simp, grind =] lemma zero_toBLAlgebra (hW : IsWajsbergHoop A) :
    @Zero.zero (MVClosure A) (toBLAlgebra hW).toZero = mvZero := rfl

@[simp, grind =] lemma bot_toBLAlgebra (hW : IsWajsbergHoop A) :
    @Bot.bot (MVClosure A) (toBLAlgebra hW).toBot = mvZero := rfl

@[simp, grind =] lemma one_toBLAlgebra (hW : IsWajsbergHoop A) :
    @One.one (MVClosure A) (toBLAlgebra hW).toOne = mvOne := rfl

@[simp, grind =] lemma top_toBLAlgebra (hW : IsWajsbergHoop A) :
    @Top.top (MVClosure A) (toBLAlgebra hW).toTop = mvOne := rfl

@[simp, grind =] lemma mul_toBLAlgebra (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @Mul.mul (MVClosure A) (toBLAlgebra hW).toMul x y = mvMul x y :=
  mvMul_toMVAlgebra hW x y

@[simp, grind =] lemma resid_toBLAlgebra (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @BLAlgebra.resid (MVClosure A) (toBLAlgebra hW) x y = mvResid x y :=
  mvImp_toMVAlgebra hW x y

@[simp, grind =] lemma neg_toBLAlgebra (hW : IsWajsbergHoop A) (x : MVClosure A) :
    @BLAlgebra.neg (MVClosure A) (toBLAlgebra hW) x = mvNeg x :=
  @BLAlgebra.neg_toBLAlgebra (MVClosure A) (toMVAlgebra hW) x

/-- Explicit characterization of the BL-algebra order `≤` on `MVClosure A`:
`x ≤ y ↔ mvResid x y = mvOne`. -/
theorem le_toBLAlgebra_iff (hW : IsWajsbergHoop A) (x y : MVClosure A) :
    @LE.le (MVClosure A) (toBLAlgebra hW).toLE x y ↔ mvResid x y = mvOne := by
  let _ : _root_.MVAlgebra (MVClosure A) := toMVAlgebra hW
  change _root_.MVAlgebra.mvLe x y ↔ mvResid x y = mvOne
  rw [_root_.MVAlgebra.mvLe_iff_mvImp_eq_one, mvImp_toMVAlgebra hW, mvOne_toMVAlgebra hW]

@[simp, grind =] lemma ofPos_le_ofPos_toBLAlgebra_iff (hW : IsWajsbergHoop A) {a b : A} :
    @LE.le (MVClosure A) (toBLAlgebra hW).toLE (ofPos a) (ofPos b) ↔ a ≤ b := by
  rw [le_toBLAlgebra_iff hW, mvResid_ofPos_ofPos, mvOne_def, ofPos_def, MVClosure.ext_iff]
  simp [le_iff_resid_eq_one]

@[simp, grind =] lemma ofNeg_le_ofNeg_toBLAlgebra_iff (hW : IsWajsbergHoop A) {a b : A} :
    @LE.le (MVClosure A) (toBLAlgebra hW).toLE (ofNeg a) (ofNeg b) ↔ b ≤ a := by
  rw [le_toBLAlgebra_iff hW, mvResid_ofNeg_ofNeg, mvOne_def, ofPos_def, MVClosure.ext_iff]
  simp [le_iff_resid_eq_one]

@[simp] lemma not_ofPos_le_ofNeg_toBLAlgebra (hW : IsWajsbergHoop A) (a b : A) :
    ¬ @LE.le (MVClosure A) (toBLAlgebra hW).toLE (ofPos a) (ofNeg b) := by
  rw [le_toBLAlgebra_iff hW, mvResid_ofPos_ofNeg]
  exact ofNeg_ne_ofPos (a * b) 1

/-- For every Wajsberg hoop `A`, `MVClosure.toBLAlgebra hW` is an MV-algebra in the BL-algebra
presentation (`BLAlgebra.IsMVAlgebra`). -/
theorem isMVAlgebra_toBLAlgebra (hW : IsWajsbergHoop A) :
    @BLAlgebra.IsMVAlgebra (MVClosure A) (toBLAlgebra hW) :=
  @BLAlgebra.isMVAlgebra_toBLAlgebra (MVClosure A) (toMVAlgebra hW)

end MVAlgebraAndBLAlgebra

section BooleanClosure

variable {A : Type*} [BasicHoop A]

/-- If `A` is a generalized Boolean algebra (an idempotent Wajsberg hoop), then multiplication in
`MVClosure.toBLAlgebra hG.1` is idempotent, so `MVClosure A` is a Gödel BL-algebra. -/
theorem isGodelAlgebra_of_isGenBooleanAlgebra (hG : IsGenBooleanAlgebra A) :
    @BLAlgebra.IsGodelAlgebra (MVClosure A) (toBLAlgebra hG.1) := fun x ↦ by
  change @Mul.mul (MVClosure A) (toBLAlgebra hG.1).toMul x x = x
  rw [mul_toBLAlgebra hG.1]
  cases x with | mk a px =>
  cases px
  · exact MVClosure.ext (hG.wajsbergAdd_self a) rfl
  · exact MVClosure.ext (hG.2 a) rfl

/-- Every generalized Boolean algebra `A` has a Boolean-algebra MV-closure
`MVClosure.toBooleanAlgebra hG`, built from its involutive and idempotent `BLAlgebra` structure. -/
@[expose, instance_reducible]
def toBooleanAlgebra (hG : IsGenBooleanAlgebra A) : _root_.BooleanAlgebra (MVClosure A) :=
  @BLAlgebra.IsMVAlgebra.toBooleanAlgebra (MVClosure A) (toBLAlgebra hG.1)
    (isMVAlgebra_toBLAlgebra hG.1) (isGodelAlgebra_of_isGenBooleanAlgebra hG)

lemma toBooleanAlgebra_def (hG : IsGenBooleanAlgebra A) :
    toBooleanAlgebra hG =
      @BLAlgebra.IsMVAlgebra.toBooleanAlgebra (MVClosure A) (toBLAlgebra hG.1)
        (isMVAlgebra_toBLAlgebra hG.1) (isGodelAlgebra_of_isGenBooleanAlgebra hG) := rfl

@[simp, grind =] lemma bot_toBooleanAlgebra (hG : IsGenBooleanAlgebra A) :
    @Bot.bot (MVClosure A) (toBooleanAlgebra hG).toBot = mvZero := rfl

@[simp, grind =] lemma top_toBooleanAlgebra (hG : IsGenBooleanAlgebra A) :
    @Top.top (MVClosure A) (toBooleanAlgebra hG).toTop = mvOne := rfl

lemma compl_toBooleanAlgebra (hG : IsGenBooleanAlgebra A) (x : MVClosure A) :
    @Compl.compl (MVClosure A) (toBooleanAlgebra hG).toCompl x = mvNeg x :=
  neg_toBLAlgebra hG.1 x

lemma himp_toBooleanAlgebra (hG : IsGenBooleanAlgebra A) (x y : MVClosure A) :
    @HImp.himp (MVClosure A) (toBooleanAlgebra hG).toHImp x y = mvResid x y :=
  resid_toBLAlgebra hG.1 x y

/-- The canonical BL-algebra induced by `MVClosure.toBooleanAlgebra hG` coincides with
`MVClosure.toBLAlgebra hG.1`. -/
theorem toBLAlgebra_booleanAlgebra_eq (hG : IsGenBooleanAlgebra A) :
    @BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG) = toBLAlgebra hG.1 := by
  let instBL : BLAlgebra (MVClosure A) := toBLAlgebra hG.1
  have hGodel : @BLAlgebra.IsGodelAlgebra (MVClosure A) instBL :=
    isGodelAlgebra_of_isGenBooleanAlgebra hG
  refine BLAlgebra.ext (fun _ _ ↦ Iff.rfl) (fun x y ↦ ?_)
  exact ((@BLAlgebra.isGodelAlgebra_iff_mul_eq_inf (MVClosure A) instBL).mp hGodel x y).symm

end BooleanClosure

section MaximalFilterEmbedding

variable {A : Type*}

variable (A) in
/-- The positive slice `{(a, 1) | a ∈ A} = {x : MVClosure A | x.isPos = true}` of `MVClosure A`. -/
@[expose] def posSlice : Set (MVClosure A) := {x : MVClosure A | x.isPos = true}

variable (A) in
lemma posSlice_def : posSlice A = {x : MVClosure A | x.isPos = true} := rfl

@[simp, grind =] lemma mem_posSlice_iff {x : MVClosure A} :
    x ∈ posSlice A ↔ x.isPos = true := Iff.rfl

lemma ofPos_mem_posSlice (a : A) : ofPos a ∈ posSlice A := rfl

lemma ofNeg_notMem_posSlice (a : A) : ofNeg a ∉ posSlice A := Bool.false_ne_true

variable [BasicHoop A]

/-- For every Wajsberg hoop `A`, the positive slice `posSlice A` is a maximal filter of the
MV-closure BL-algebra `MVClosure.toBLAlgebra hW`. -/
theorem isMaximalFilter_posSlice (hW : IsWajsbergHoop A) :
    @BLAlgebra.IsMaximalFilter (MVClosure A) (toBLAlgebra hW) (posSlice A) := by
  let _ : BLAlgebra (MVClosure A) := toBLAlgebra hW
  have hF : BLAlgebra.IsFilter (posSlice A) := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a, pa⟩ ⟨b, pb⟩ ha hb
      rw [mem_posSlice_iff, isPos_mk] at ha hb
      subst ha; subst hb
      change (@Mul.mul (MVClosure A) (toBLAlgebra hW).toMul (ofPos a) (ofPos b)).isPos = true
      rw [mul_toBLAlgebra hW, mvMul_ofPos_ofPos]; rfl
    · rintro ⟨a, pa⟩ ⟨b, pb⟩ ha hab
      rw [mem_posSlice_iff, isPos_mk] at ha
      subst ha
      cases pb with
      | false => exact False.elim (not_ofPos_le_ofNeg_toBLAlgebra hW a b hab)
      | true => rfl
  refine ⟨⟨hF, Bool.false_ne_true⟩, fun G hG hsub ↦ Set.Subset.antisymm (fun x hxG ↦ ?_) hsub⟩
  cases x with | mk a px =>
  cases px with
  | true => rfl
  | false =>
    exfalso
    have hprod : ofPos a * ofNeg a ∈ G := hG.isFilter.mul_mem (hsub rfl) hxG
    have hzero : ofPos a * ofNeg a = (0 : MVClosure A) := by
      change @Mul.mul (MVClosure A) (toBLAlgebra hW).toMul (ofPos a) (ofNeg a) = mvZero
      rw [mul_toBLAlgebra hW, mvMul_ofPos_ofNeg, resid_self]; rfl
    exact hG.zero_notMem (hzero ▸ hprod)

/-- Canonical hoop isomorphism between any Wajsberg hoop `A` and the `0`-free subreduct determined
by the maximal filter `posSlice A` of `MVClosure.toBLAlgebra hW`. -/
@[expose] def equivPosSlice (hW : IsWajsbergHoop A) :
    @BasicHoop.Equiv A
      (@BLAlgebra.IsFilter.toZeroFreeSubreduct (MVClosure A) (toBLAlgebra hW) (posSlice A)
        (@BLAlgebra.IsMaximalFilter.isFilter (MVClosure A) (toBLAlgebra hW) (posSlice A)
          (isMaximalFilter_posSlice hW)))
      inferInstance
      (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A) (toBLAlgebra hW) _) :=
  @BasicHoop.Equiv.mk A _ inferInstance
    (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A) (toBLAlgebra hW) _)
    { toFun := fun a ↦ ⟨ofPos a, rfl⟩
      invFun := fun x ↦ x.1.val
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (MVClosure.ext rfl x.2.symm) }
    (Subtype.ext rfl)
    (fun a b ↦ Subtype.ext (by
      change ofPos (a * b) = @Mul.mul (MVClosure A) (toBLAlgebra hW).toMul (ofPos a) (ofPos b)
      rw [mul_toBLAlgebra hW, mvMul_ofPos_ofPos]))
    (fun a b ↦ Subtype.ext (by
      change ofPos (a ↠ b) =
        @BLAlgebra.resid (MVClosure A) (toBLAlgebra hW) (ofPos a) (ofPos b)
      rw [resid_toBLAlgebra hW, mvResid_ofPos_ofPos]))

@[simp, grind =] lemma equivPosSlice_apply (hW : IsWajsbergHoop A) (a : A) :
    equivPosSlice hW a = ⟨ofPos a, rfl⟩ := rfl

@[simp, grind =] lemma equivPosSlice_symm_apply (hW : IsWajsbergHoop A)
    (x : @BLAlgebra.IsFilter.toZeroFreeSubreduct (MVClosure A) (toBLAlgebra hW) (posSlice A)
      (@BLAlgebra.IsMaximalFilter.isFilter (MVClosure A) (toBLAlgebra hW) (posSlice A)
        (isMaximalFilter_posSlice hW))) :
    (@BasicHoop.Equiv.symm A _ inferInstance
      (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A) (toBLAlgebra hW) _)
      (equivPosSlice hW)) x = x.1.val := rfl

/-- For every generalized Boolean algebra `A`, the positive slice `posSlice A` is a maximal filter
(ultrafilter) of the Boolean closure `MVClosure.toBooleanAlgebra hG`. -/
theorem isMaximalFilter_posSlice_booleanAlgebra (hG : IsGenBooleanAlgebra A) :
    @BLAlgebra.IsMaximalFilter (MVClosure A)
      (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) (posSlice A) := by
  rw [toBLAlgebra_booleanAlgebra_eq hG]
  exact isMaximalFilter_posSlice hG.1

/-- Canonical hoop isomorphism between any generalized Boolean algebra `A` and the maximal-filter
`0`-free subreduct `posSlice A` of the Boolean closure `MVClosure.toBooleanAlgebra hG`. -/
@[expose] def equivPosSliceBooleanAlgebra (hG : IsGenBooleanAlgebra A) :
    @BasicHoop.Equiv A
      (@BLAlgebra.IsFilter.toZeroFreeSubreduct (MVClosure A)
        (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG))
        (posSlice A)
        (@BLAlgebra.IsMaximalFilter.isFilter (MVClosure A)
          (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) (posSlice A)
          (isMaximalFilter_posSlice_booleanAlgebra hG)))
      inferInstance
      (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A)
        (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) _) :=
  @BasicHoop.Equiv.mk A _ inferInstance
    (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A)
      (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) _)
    { toFun := fun a ↦ ⟨ofPos a, rfl⟩
      invFun := fun x ↦ x.1.val
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (MVClosure.ext rfl x.2.symm) }
    (Subtype.ext rfl)
    (fun a b ↦ Subtype.ext (by
      change ofPos (a * b) =
        @Mul.mul (MVClosure A)
          (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)).toMul
          (ofPos a) (ofPos b)
      rw [toBLAlgebra_booleanAlgebra_eq hG, mul_toBLAlgebra hG.1, mvMul_ofPos_ofPos]))
    (fun a b ↦ Subtype.ext (by
      change ofPos (a ↠ b) =
        @BLAlgebra.resid (MVClosure A)
          (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG))
          (ofPos a) (ofPos b)
      rw [toBLAlgebra_booleanAlgebra_eq hG, resid_toBLAlgebra hG.1, mvResid_ofPos_ofPos]))

@[simp, grind =] lemma equivPosSliceBooleanAlgebra_apply (hG : IsGenBooleanAlgebra A) (a : A) :
    equivPosSliceBooleanAlgebra hG a = ⟨ofPos a, rfl⟩ := rfl

@[simp, grind =] lemma equivPosSliceBooleanAlgebra_symm_apply (hG : IsGenBooleanAlgebra A)
    (x : @BLAlgebra.IsFilter.toZeroFreeSubreduct (MVClosure A)
      (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG))
      (posSlice A)
      (@BLAlgebra.IsMaximalFilter.isFilter (MVClosure A)
        (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) (posSlice A)
        (isMaximalFilter_posSlice_booleanAlgebra hG))) :
    (@BasicHoop.Equiv.symm A _ inferInstance
      (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A)
        (@BooleanAlgebra.toBLAlgebra (MVClosure A) (toBooleanAlgebra hG)) _)
      (equivPosSliceBooleanAlgebra hG)) x = x.1.val := rfl

end MaximalFilterEmbedding

section Witnesses

/-- Non-vacuity and separation witness: the MV-closure of the unbounded cancellative Wajsberg hoop
`ResiduatedLattice.NonposIntRL` is a Chang-type MV-algebra that is not a Gödel (hence not a
Boolean) algebra. -/
theorem not_isGodelAlgebra_nonposIntRL :
    ¬ @BLAlgebra.IsGodelAlgebra (MVClosure _root_.ResiduatedLattice.NonposIntRL)
      (toBLAlgebra ResiduatedLattice.NonposIntRL.isCancellativeHoop.isWajsbergHoop) := by
  intro hG
  let a : _root_.ResiduatedLattice.NonposIntRL := ⟨-1, by decide⟩
  have h := hG (ofPos a)
  change @Mul.mul (MVClosure _root_.ResiduatedLattice.NonposIntRL)
    (toBLAlgebra ResiduatedLattice.NonposIntRL.isCancellativeHoop.isWajsbergHoop).toMul
    (ofPos a) (ofPos a) = ofPos a at h
  rw [mul_toBLAlgebra ResiduatedLattice.NonposIntRL.isCancellativeHoop.isWajsbergHoop,
    mvMul_ofPos_ofPos] at h
  have hval := congrArg (fun x : MVClosure _root_.ResiduatedLattice.NonposIntRL ↦ x.val.1) h
  exact absurd hval (by decide)

/-- The full `0`-free subreduct of `Bool` is a generalized Boolean algebra. -/
theorem isGenBooleanAlgebra_fullZeroFreeSubreduct_bool :
    IsGenBooleanAlgebra (BLAlgebra.fullZeroFreeSubreduct Bool) :=
  BLAlgebra.ZeroFreeSubreduct.isGenBooleanAlgebra_of_booleanSkeleton fun a _ ↦
    BLAlgebra.isComplemented_iff_sup_neg_eq_one.mpr (by cases a <;> rfl)

/-- Non-vacuity witness: the Boolean closure of the 2-element generalized Boolean algebra
`BLAlgebra.fullZeroFreeSubreduct Bool` is BL-algebra isomorphic to the 4-element Boolean algebra
`Bool × Bool`. -/
@[expose] def equivBoolProdBool :
    @BLEquiv (MVClosure (BLAlgebra.fullZeroFreeSubreduct Bool)) (Bool × Bool)
      (@BooleanAlgebra.toBLAlgebra _
        (toBooleanAlgebra isGenBooleanAlgebra_fullZeroFreeSubreduct_bool))
      inferInstance :=
  let hG := isGenBooleanAlgebra_fullZeroFreeSubreduct_bool
  @BLEquiv.mk (MVClosure (BLAlgebra.fullZeroFreeSubreduct Bool)) (Bool × Bool)
    (@BooleanAlgebra.toBLAlgebra _ (toBooleanAlgebra hG)) inferInstance
    { toFun := fun x ↦ if x.isPos then (true, x.val.1) else (false, !x.val.1)
      invFun := fun p ↦ if p.1 then ofPos ⟨p.2, trivial⟩ else ofNeg ⟨!p.2, trivial⟩
      left_inv := by rintro ⟨⟨a, _⟩, px⟩; cases px <;> cases a <;> rfl
      right_inv := by rintro ⟨p1, p2⟩; cases p1 <;> cases p2 <;> rfl }
    rfl
    (by
      rintro ⟨⟨a, _⟩, px⟩ ⟨⟨b, _⟩, py⟩
      change (if (@Mul.mul _ (@BooleanAlgebra.toBLAlgebra _ (toBooleanAlgebra hG)).toMul
          ⟨⟨a, trivial⟩, px⟩ ⟨⟨b, trivial⟩, py⟩).isPos then _ else _) = _
      rw [toBLAlgebra_booleanAlgebra_eq hG, mul_toBLAlgebra hG.1]
      cases px <;> cases py <;> cases a <;> cases b <;> rfl)
    (by
      rintro ⟨⟨a, _⟩, px⟩ ⟨⟨b, _⟩, py⟩
      change (if (@BLAlgebra.resid _
          (@BooleanAlgebra.toBLAlgebra _ (toBooleanAlgebra hG))
          ⟨⟨a, trivial⟩, px⟩ ⟨⟨b, trivial⟩, py⟩).isPos then _ else _) = _
      rw [toBLAlgebra_booleanAlgebra_eq hG, resid_toBLAlgebra hG.1]
      cases px <;> cases py <;> cases a <;> cases b <;> rfl)

@[simp, grind =] lemma equivBoolProdBool_apply
    (x : MVClosure (BLAlgebra.fullZeroFreeSubreduct Bool)) :
    equivBoolProdBool x = if x.isPos then (true, x.val.1) else (false, !x.val.1) := rfl

@[simp, grind =] lemma equivBoolProdBool_symm_apply (p : Bool × Bool) :
    (@BLEquiv.symm _ _
      (@BooleanAlgebra.toBLAlgebra _
        (toBooleanAlgebra isGenBooleanAlgebra_fullZeroFreeSubreduct_bool))
      inferInstance equivBoolProdBool) p =
      if p.1 then ofPos ⟨p.2, trivial⟩ else ofNeg ⟨!p.2, trivial⟩ := rfl

end Witnesses

end MVClosure

end BasicHoop

end PaperLib
