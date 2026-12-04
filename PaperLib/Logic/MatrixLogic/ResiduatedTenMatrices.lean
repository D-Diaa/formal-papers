module

public import PaperLib.Logic.MatrixLogic.TotalComponentMatrices
public import PaperLib.Logic.MatrixLogic.ParadefiniteLanguages
public import PaperLib.Order.Lattice.InvolutiveStoneRepresentation

/-!
# Ten-Valued PNMatrices for Residuated Paradefinite Logics

This module formalizes the ten-valued partial nondeterministic matrices (PNmatrices) over
`MatrixLogic.ppImpLang` (`V_10 = {ef, f-, n-, b-, t-, f+, n+, b+, t+, et}`) for the
order-preserving and prime-filter residuated perfect paradefinite logics, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Carrier `PaperLib.Logic.MatrixLogic.ParadefiniteTen`**: the ten-element carrier with
   designated truth values `D = {f+, n+, b+, t+, et}`, canonical projection `toSix`, and symmetry
   equivalence `swapBN`.
2. **Incompatibility predicates and PNmatrices**: canonical incompatibility predicates `IncUp` and
   `IncLeq`, the parametric carrier wrapper `ParadefiniteTenCarrier` carrying a unique
   `MatrixLogic.MultiStructure ppImpLang` instance per incompatibility predicate, and the
   ten-valued PNmatrices `ppTenUpPNMatrix` and `ppTenLeqPNMatrix`.
3. **Maximal total components and consequence characterizations**: classification of the five
   maximal total components of `ppTenUpPNMatrix` and the four maximal total components of
   `ppTenLeqPNMatrix`, strong equivalences with principal-filter matrices over
   `Order.ParadefiniteSix`, collapse of `↑n` and `↑b`, and the resulting 4-matrix and 3-matrix
   consequence characterizations (`ppTenUpPNMatrix_setSetRel_iff`,
   `ppTenLeqPNMatrix_setSetRel_iff`).
4. **Non-monadicity**: proof via `ParadefiniteTen.swapBN` that `ppTenUpPNMatrix` and
   `ppTenLeqPNMatrix` are not monadic (`ppTenUpPNMatrix_not_isMonadic`,
   `ppTenLeqPNMatrix_not_isMonadic`).
5. **Minimality of the incompatibility set**: omitting `{f+, t-}` from `IncUp` and `IncLeq`
   (`IncUpWithoutFPosTNeg`, `IncLeqWithoutFPosTNeg`) creates the maximal total component
   `compFPosTNeg = {ef, f+, t-, et}` and invalidates disjunction introduction `p ▷ p ∨ q` when
   `p ≠ q` (`ppTenWithoutFPosTNegPNMatrix_not_or_intro`), demonstrating the necessity of `{f+, t-}`.
-/

public section

open FirstOrder FirstOrder.Language Order MatrixLogic

namespace PaperLib.Logic.MatrixLogic

/-! ### 1. Carrier `ParadefiniteTen`, Designated Set, Projection, and Symmetry -/

section Carrier

/-- The ten-valued truth-value carrier
$\mathcal{V}_{10} = \{\hat{\mathbf{f}}, \mathbf{f}^-, \mathbf{n}^-, \mathbf{b}^-, \mathbf{t}^-,
\mathbf{f}^+, \mathbf{n}^+, \mathbf{b}^+, \mathbf{t}^+, \hat{\mathbf{t}}\}$. -/
inductive ParadefiniteTen : Type
  | ef | fNeg | nNeg | bNeg | tNeg | fPos | nPos | bPos | tPos | et
  deriving DecidableEq, Repr

namespace ParadefiniteTen

/-- `Fintype` instance for `ParadefiniteTen`. -/
instance instFintype : Fintype ParadefiniteTen where
  elems := {.ef, .fNeg, .nNeg, .bNeg, .tNeg, .fPos, .nPos, .bPos, .tPos, .et}
  complete x := by cases x <;> simp

/-- `Nonempty` instance for `ParadefiniteTen`. -/
instance instNonempty : Nonempty ParadefiniteTen := ⟨.ef⟩

/-- `Nontrivial` instance for `ParadefiniteTen`. -/
instance instNontrivial : Nontrivial ParadefiniteTen := ⟨⟨.ef, .et, by decide⟩⟩

/-- Boolean predicate for membership in `D = {f+, n+, b+, t+, et}`. -/
@[expose] def isDesignatedBool : ParadefiniteTen → Bool
  | .fPos | .nPos | .bPos | .tPos | .et => true
  | _ => false

/-- Set of designated truth values $D = \{\mathbf{f}^+, \mathbf{n}^+, \mathbf{b}^+,
\mathbf{t}^+, \hat{\mathbf{t}}\} \subseteq \mathcal{V}_{10}$. -/
@[expose] def designated : Set ParadefiniteTen :=
  {x | x.isDesignatedBool = true}

/-- Definitional expansion of `ParadefiniteTen.designated`. -/
theorem designated_def : designated = {x | x.isDesignatedBool = true} := rfl

/-- Membership characterization for `ParadefiniteTen.designated`. -/
theorem mem_designated_iff (x : ParadefiniteTen) :
    x ∈ designated ↔ x = .fPos ∨ x = .nPos ∨ x = .bPos ∨ x = .tPos ∨ x = .et := by
  cases x <;> simp [designated, isDesignatedBool]

/-- Canonical projection $g : \mathcal{V}_{10} \to \mathcal{V}_6$ collapsing signed copies. -/
@[expose] def toSix : ParadefiniteTen → Order.ParadefiniteSix
  | .ef => .ef
  | .fNeg | .fPos => .f
  | .nNeg | .nPos => .n
  | .bNeg | .bPos => .b
  | .tNeg | .tPos => .t
  | .et => .et

/-- Definitional expansion of `ParadefiniteTen.toSix`. -/
theorem toSix_def : toSix = fun
    | .ef => .ef
    | .fNeg | .fPos => .f
    | .nNeg | .nPos => .n
    | .bNeg | .bPos => .b
    | .tNeg | .tPos => .t
    | .et => .et := rfl

@[simp] theorem toSix_ef : toSix .ef = .ef := rfl
@[simp] theorem toSix_fNeg : toSix .fNeg = .f := rfl
@[simp] theorem toSix_nNeg : toSix .nNeg = .n := rfl
@[simp] theorem toSix_bNeg : toSix .bNeg = .b := rfl
@[simp] theorem toSix_tNeg : toSix .tNeg = .t := rfl
@[simp] theorem toSix_fPos : toSix .fPos = .f := rfl
@[simp] theorem toSix_nPos : toSix .nPos = .n := rfl
@[simp] theorem toSix_bPos : toSix .bPos = .b := rfl
@[simp] theorem toSix_tPos : toSix .tPos = .t := rfl
@[simp] theorem toSix_et : toSix .et = .et := rfl

/-- Underlying involution swapping `n- ↔ b-` and `n+ ↔ b+` on `ParadefiniteTen`. -/
@[expose] def swapBNFun : ParadefiniteTen → ParadefiniteTen
  | .ef => .ef | .fNeg => .fNeg | .nNeg => .bNeg | .bNeg => .nNeg | .tNeg => .tNeg
  | .fPos => .fPos | .nPos => .bPos | .bPos => .nPos | .tPos => .tPos | .et => .et

/-- `swapBNFun` is an involution on `ParadefiniteTen`. -/
theorem swapBNFun_invol : Function.Involutive swapBNFun := by
  intro x; cases x <;> rfl

/-- Symmetry equivalence on `ParadefiniteTen` swapping `n- ↔ b-` and `n+ ↔ b+`. -/
@[expose] def swapBN : ParadefiniteTen ≃ ParadefiniteTen :=
  swapBNFun_invol.toPerm swapBNFun

/-- Definitional expansion of `ParadefiniteTen.swapBN`. -/
theorem swapBN_def : swapBN = swapBNFun_invol.toPerm swapBNFun := rfl

theorem swapBN_apply (x : ParadefiniteTen) : swapBN x = swapBNFun x := rfl
theorem swapBN_symm_apply (x : ParadefiniteTen) : swapBN.symm x = swapBNFun x := rfl
@[simp] theorem swapBN_swapBN (x : ParadefiniteTen) : swapBN (swapBN x) = x :=
  swapBNFun_invol x

/-- `ParadefiniteTen.toSix` intertwines `ParadefiniteTen.swapBN` with
`Order.ParadefiniteSix.swapBN`. -/
@[simp] theorem toSix_swapBN (x : ParadefiniteTen) :
    toSix (swapBN x) = Order.ParadefiniteSix.swapBN (toSix x) := by
  cases x <;> simp [swapBN_apply, swapBNFun]

/-- `ParadefiniteTen.swapBN` preserves designated values. -/
theorem swapBN_mem_designated_iff (x : ParadefiniteTen) :
    swapBN x ∈ designated ↔ x ∈ designated := by
  cases x <;> simp [designated, isDesignatedBool, swapBN_apply, swapBNFun]

end ParadefiniteTen

end Carrier

/-! ### 2. Incompatibility Predicates, Carrier Wrapper, and Canonical PNMatrices -/

section CanonicalPNMatrices

private def memPairBool (S : List ParadefiniteTen) (a b : ParadefiniteTen) : Bool :=
  S.contains a && S.contains b

private def memTripleBool (S : List ParadefiniteTen) (a b c : ParadefiniteTen) : Bool :=
  S.contains a && S.contains b && S.contains c

private def incUpNoFTListBool (S : List ParadefiniteTen) : Bool :=
  memPairBool S .fNeg .fPos || memPairBool S .nNeg .nPos || memPairBool S .bNeg .bPos ||
  memPairBool S .tNeg .tPos || memPairBool S .bNeg .fPos || memPairBool S .nNeg .fPos ||
  memPairBool S .bPos .tNeg || memPairBool S .nPos .tNeg || memTripleBool S .nPos .bPos .fNeg

private def incUpListBool (S : List ParadefiniteTen) : Bool :=
  incUpNoFTListBool S || memPairBool S .fPos .tNeg

private def incLeqNoFTListBool (S : List ParadefiniteTen) : Bool :=
  incUpNoFTListBool S || memTripleBool S .nNeg .bNeg .tPos

private def incLeqListBool (S : List ParadefiniteTen) : Bool :=
  incUpListBool S || memTripleBool S .nNeg .bNeg .tPos

/-- Canonical incompatibility predicate $\mathsf{inc}_{\mathsf{up}}$ on `Set ParadefiniteTen`. -/
@[expose] def IncUp (X : Set ParadefiniteTen) : Prop :=
  ({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
  ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
  ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.fPos, .tNeg} ⊆ X) ∨
  ({.nPos, .bPos, .fNeg} ⊆ X)

/-- Definitional expansion of `IncUp`. -/
theorem incUp_def (X : Set ParadefiniteTen) :
    IncUp X =
      (({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
       ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
       ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.fPos, .tNeg} ⊆ X) ∨
       ({.nPos, .bPos, .fNeg} ⊆ X)) := rfl

/-- Characterization of `IncUp`. -/
theorem incUp_iff (X : Set ParadefiniteTen) :
    IncUp X ↔
      ({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
      ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
      ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.fPos, .tNeg} ⊆ X) ∨
      ({.nPos, .bPos, .fNeg} ⊆ X) := Iff.rfl

/-- Canonical incompatibility predicate $\mathsf{inc}_{\leq}$ on `Set ParadefiniteTen`. -/
@[expose] def IncLeq (X : Set ParadefiniteTen) : Prop :=
  IncUp X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X)

/-- Definitional expansion of `IncLeq`. -/
theorem incLeq_def (X : Set ParadefiniteTen) :
    IncLeq X = (IncUp X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X)) := rfl

/-- Characterization of `IncLeq`. -/
theorem incLeq_iff (X : Set ParadefiniteTen) :
    IncLeq X ↔ IncUp X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X) := Iff.rfl

private theorem pair_subset_iff {α : Type*} (a b : α) (X : Set α) :
    ({a, b} : Set α) ⊆ X ↔ a ∈ X ∧ b ∈ X := by
  simp [Set.insert_subset_iff]

private theorem triple_subset_iff {α : Type*} (a b c : α) (X : Set α) :
    ({a, b, c} : Set α) ⊆ X ↔ a ∈ X ∧ b ∈ X ∧ c ∈ X := by
  simp [Set.insert_subset_iff]

private theorem incUpListBool_iff_incUp (S : List ParadefiniteTen) :
    incUpListBool S = true ↔ IncUp {x | x ∈ S} := by
  simp only [incUpListBool, incUpNoFTListBool, memPairBool, memTripleBool, List.contains_eq_mem,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, incUp_iff,
    pair_subset_iff, triple_subset_iff, Set.mem_ofPred_eq]
  tauto

private theorem incLeqListBool_iff_incLeq (S : List ParadefiniteTen) :
    incLeqListBool S = true ↔ IncLeq {x | x ∈ S} := by
  simp only [incLeqListBool, incUpListBool_iff_incUp, memTripleBool,
    List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    incLeq_iff, triple_subset_iff, Set.mem_ofPred_eq]
  tauto

/-- Multivalued operation table induced by an incompatibility predicate `Inc` on
`Set ParadefiniteTen` and the projection `ParadefiniteTen.toSix`. -/
@[expose] def ppTenMultiFunMap (Inc : Set ParadefiniteTen → Prop) :
    ∀ {n : ℕ}, ppImpLang.Functions n → (Fin n → ParadefiniteTen) → Set ParadefiniteTen
  | 0, f, _ =>
    {y | @Structure.funMap ppImpLang Order.ParadefiniteSix _ 0 f ![] = y.toSix ∧ ¬ Inc {y}}
  | 1, f, a =>
    {y | @Structure.funMap ppImpLang Order.ParadefiniteSix _ 1 f ![a 0 |>.toSix] = y.toSix ∧
      ¬ Inc {a 0, y}}
  | 2, f, a =>
    {y | @Structure.funMap ppImpLang Order.ParadefiniteSix _ 2 f
        ![(a 0).toSix, (a 1).toSix] = y.toSix ∧
      ¬ Inc {a 0, a 1, y}}
  | _ + 3, f, _ => PEmpty.elim f

/-- Distinct carrier wrapper equipping `ParadefiniteTen` with the multialgebra operations
determined by an incompatibility predicate `Inc : Set ParadefiniteTen → Prop`. -/
structure ParadefiniteTenCarrier (Inc : Set ParadefiniteTen → Prop) : Type where
  /-- Underlying truth value in `ParadefiniteTen`. -/
  val : ParadefiniteTen
  deriving Repr

namespace ParadefiniteTenCarrier

/-- Extensionality for `ParadefiniteTenCarrier`. -/
@[ext]
theorem ext {Inc : Set ParadefiniteTen → Prop} {a b : ParadefiniteTenCarrier Inc}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Canonical bijection between `ParadefiniteTenCarrier Inc` and `ParadefiniteTen`. -/
@[expose] def equivTen (Inc : Set ParadefiniteTen → Prop) :
    ParadefiniteTenCarrier Inc ≃ ParadefiniteTen where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `DecidableEq` instance for `ParadefiniteTenCarrier`. -/
instance instDecidableEq (Inc : Set ParadefiniteTen → Prop) :
    DecidableEq (ParadefiniteTenCarrier Inc) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨ext, congrArg val⟩

/-- `Fintype` instance for `ParadefiniteTenCarrier`. -/
instance instFintype (Inc : Set ParadefiniteTen → Prop) :
    Fintype (ParadefiniteTenCarrier Inc) :=
  Fintype.ofEquiv ParadefiniteTen (equivTen Inc).symm

/-- `Nonempty` instance for `ParadefiniteTenCarrier`. -/
instance instNonempty (Inc : Set ParadefiniteTen → Prop) :
    Nonempty (ParadefiniteTenCarrier Inc) := ⟨⟨.ef⟩⟩

/-- `Nontrivial` instance for `ParadefiniteTenCarrier`. -/
instance instNontrivial (Inc : Set ParadefiniteTen → Prop) :
    Nontrivial (ParadefiniteTenCarrier Inc) :=
  ⟨⟨⟨.ef⟩, ⟨.et⟩, by intro h; cases h⟩⟩

/-- Canonical `MultiStructure ppImpLang` instance on `ParadefiniteTenCarrier Inc` induced by
`ppTenMultiFunMap Inc`. -/
@[instance_reducible]
instance instMultiStructure (Inc : Set ParadefiniteTen → Prop) :
    MultiStructure ppImpLang (ParadefiniteTenCarrier Inc) where
  multiFunMap f a := {y | y.val ∈ ppTenMultiFunMap Inc f (fun i ↦ (a i).val)}

/-- Membership characterization for multivalued operations on `ParadefiniteTenCarrier Inc`. -/
theorem mem_multiFunMap_iff {Inc : Set ParadefiniteTen → Prop}
    {n : ℕ} (f : ppImpLang.Functions n) (a : Fin n → ParadefiniteTenCarrier Inc)
    (y : ParadefiniteTenCarrier Inc) :
    y ∈ MultiStructure.multiFunMap f a ↔
      y.val ∈ ppTenMultiFunMap Inc f (fun i ↦ (a i).val) :=
  Iff.rfl

end ParadefiniteTenCarrier

/-- General ten-valued PNmatrix over `ppImpLang` induced by an incompatibility predicate `Inc`. -/
@[expose] def ppTenPNMatrix (Inc : Set ParadefiniteTen → Prop) :
    PNMatrix ppImpLang (ParadefiniteTenCarrier Inc) where
  designated := {x | x.val ∈ ParadefiniteTen.designated}

/-- Definitional expansion of `ppTenPNMatrix`. -/
theorem ppTenPNMatrix_def (Inc : Set ParadefiniteTen → Prop) :
    ppTenPNMatrix Inc = ⟨{x | x.val ∈ ParadefiniteTen.designated}⟩ := rfl

/-- Designated truth values of `ppTenPNMatrix Inc`. -/
@[simp] theorem ppTenPNMatrix_designated (Inc : Set ParadefiniteTen → Prop) :
    (ppTenPNMatrix Inc).designated = {x | x.val ∈ ParadefiniteTen.designated} := rfl

/-- Membership characterization for designated elements of `ppTenPNMatrix Inc`. -/
theorem mem_ppTenPNMatrix_designated_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (ppTenPNMatrix Inc).designated ↔ x.val ∈ ParadefiniteTen.designated :=
  Iff.rfl

/-- Ten-valued PNmatrix $\mathfrak{M}_{\mathsf{up}}$ over `ppImpLang`. -/
@[expose] def ppTenUpPNMatrix : PNMatrix ppImpLang (ParadefiniteTenCarrier IncUp) :=
  ppTenPNMatrix IncUp

/-- Definitional expansion of `ppTenUpPNMatrix`. -/
theorem ppTenUpPNMatrix_def :
    ppTenUpPNMatrix = ppTenPNMatrix IncUp := rfl

/-- Designated truth values of `ppTenUpPNMatrix`. -/
@[simp] theorem ppTenUpPNMatrix_designated :
    ppTenUpPNMatrix.designated = {x | x.val ∈ ParadefiniteTen.designated} := rfl

/-- Ten-valued PNmatrix $\mathfrak{M}_{\leq}$ over `ppImpLang`. -/
@[expose] def ppTenLeqPNMatrix : PNMatrix ppImpLang (ParadefiniteTenCarrier IncLeq) :=
  ppTenPNMatrix IncLeq

/-- Definitional expansion of `ppTenLeqPNMatrix`. -/
theorem ppTenLeqPNMatrix_def :
    ppTenLeqPNMatrix = ppTenPNMatrix IncLeq := rfl

/-- Designated truth values of `ppTenLeqPNMatrix`. -/
@[simp] theorem ppTenLeqPNMatrix_designated :
    ppTenLeqPNMatrix.designated = {x | x.val ∈ ParadefiniteTen.designated} := rfl

/-- Canonical total component corresponding to `↑f` (`{.ef, .f+, .n+, .b+, .t+, .et}`). -/
@[expose] def compUpsetF {Inc : Set ParadefiniteTen → Prop} : Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fPos⟩, ⟨.nPos⟩, ⟨.bPos⟩, ⟨.tPos⟩, ⟨.et⟩}
/-- Canonical total component corresponding to `↑b` (`{.ef, .f-, .n-, .b+, .t+, .et}`). -/
@[expose] def compUpsetB {Inc : Set ParadefiniteTen → Prop} : Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bPos⟩, ⟨.tPos⟩, ⟨.et⟩}
/-- Canonical total component corresponding to `↑n` (`{.ef, .f-, .n+, .b-, .t+, .et}`). -/
@[expose] def compUpsetN {Inc : Set ParadefiniteTen → Prop} : Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nPos⟩, ⟨.bNeg⟩, ⟨.tPos⟩, ⟨.et⟩}
/-- Canonical total component corresponding to `↑t` (`{.ef, .f-, .n-, .b-, .t+, .et}`). -/
@[expose] def compUpsetT {Inc : Set ParadefiniteTen → Prop} : Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bNeg⟩, ⟨.tPos⟩, ⟨.et⟩}
/-- Canonical total component corresponding to `↑et` (`{.ef, .f-, .n-, .b-, .t-, .et}`). -/
@[expose] def compUpsetEt {Inc : Set ParadefiniteTen → Prop} : Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bNeg⟩, ⟨.tNeg⟩, ⟨.et⟩}

theorem compUpsetF_def (Inc : Set ParadefiniteTen → Prop) :
    (compUpsetF : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fPos⟩, ⟨.nPos⟩, ⟨.bPos⟩, ⟨.tPos⟩, ⟨.et⟩} := rfl
theorem compUpsetB_def (Inc : Set ParadefiniteTen → Prop) :
    (compUpsetB : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bPos⟩, ⟨.tPos⟩, ⟨.et⟩} := rfl
theorem compUpsetN_def (Inc : Set ParadefiniteTen → Prop) :
    (compUpsetN : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nPos⟩, ⟨.bNeg⟩, ⟨.tPos⟩, ⟨.et⟩} := rfl
theorem compUpsetT_def (Inc : Set ParadefiniteTen → Prop) :
    (compUpsetT : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bNeg⟩, ⟨.tPos⟩, ⟨.et⟩} := rfl
theorem compUpsetEt_def (Inc : Set ParadefiniteTen → Prop) :
    (compUpsetEt : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fNeg⟩, ⟨.nNeg⟩, ⟨.bNeg⟩, ⟨.tNeg⟩, ⟨.et⟩} := rfl

end CanonicalPNMatrices

/-! ### 3. Finite Checking Helpers, Maximal Total Components, and Consequence Relations -/

section MaximalTotalComponents

private theorem list_eq_insert_pair (a b : ParadefiniteTen) :
    {x | x ∈ [a, b]} = ({a, b} : Set ParadefiniteTen) := by
  ext x; simp

private theorem list_eq_insert_triple (a b c : ParadefiniteTen) :
    {x | x ∈ [a, b, c]} = ({a, b, c} : Set ParadefiniteTen) := by
  ext x; simp

private def mkStep0 (incList : List ParadefiniteTen → Bool)
    (f : ppImpLang.Functions 0) (y : ParadefiniteTen) : Bool :=
  @Structure.funMap ppImpLang Order.ParadefiniteSix _ 0 f ![] == y.toSix && !incList [y]

private def mkStep1 (incList : List ParadefiniteTen → Bool)
    (f : ppImpLang.Functions 1) (a₀ y : ParadefiniteTen) : Bool :=
  @Structure.funMap ppImpLang Order.ParadefiniteSix _ 1 f ![a₀.toSix] == y.toSix &&
    !incList [a₀, y]

private def mkStep2 (incList : List ParadefiniteTen → Bool)
    (f : ppImpLang.Functions 2) (a₀ a₁ y : ParadefiniteTen) : Bool :=
  @Structure.funMap ppImpLang Order.ParadefiniteSix _ 2 f ![a₀.toSix, a₁.toSix] == y.toSix &&
    !incList [a₀, a₁, y]

private def allTenList : List ParadefiniteTen :=
  [.ef, .fNeg, .nNeg, .bNeg, .tNeg, .fPos, .nPos, .bPos, .tPos, .et]

private def allFun0List : List (ppImpLang.Functions 0) :=
  [BLNullOp.bot, BLNullOp.top]

private def allFun1List : List (ppImpLang.Functions 1) :=
  [PPUnaryOp.neg, PPUnaryOp.cons]

private def allFun2List : List (ppImpLang.Functions 2) :=
  [DMImpBinOp.and, DMImpBinOp.or, DMImpBinOp.imp]

private theorem mem_allTenList (x : ParadefiniteTen) : x ∈ allTenList := by
  cases x <;> simp [allTenList]

private theorem mem_allFun0List : ∀ f : ppImpLang.Functions 0, f ∈ allFun0List
  | BLNullOp.bot => List.mem_cons_self
  | BLNullOp.top => List.mem_cons_of_mem _ List.mem_cons_self

private theorem mem_allFun1List : ∀ f : ppImpLang.Functions 1, f ∈ allFun1List
  | PPUnaryOp.neg => List.mem_cons_self
  | PPUnaryOp.cons => List.mem_cons_of_mem _ List.mem_cons_self

private theorem mem_allFun2List : ∀ f : ppImpLang.Functions 2, f ∈ allFun2List
  | DMImpBinOp.and => List.mem_cons_self
  | DMImpBinOp.or => List.mem_cons_of_mem _ List.mem_cons_self
  | DMImpBinOp.imp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private def checkCompBool (incList : List ParadefiniteTen → Bool)
    (p : ParadefiniteTen → Bool) : Bool :=
  (allTenList.any fun x ↦ p x) &&
  (allFun0List.all fun f ↦ allTenList.any fun y ↦ mkStep0 incList f y && p y) &&
  (allFun1List.all fun f ↦ allTenList.all fun a₀ ↦ !p a₀ ||
    allTenList.any fun y ↦ mkStep1 incList f a₀ y && p y) &&
  (allFun2List.all fun f ↦ allTenList.all fun a₀ ↦ allTenList.all fun a₁ ↦
    !p a₀ || !p a₁ || allTenList.any fun y ↦ mkStep2 incList f a₀ a₁ y && p y) &&
  (allTenList.all fun z ↦ p z ||
    (allFun2List.any fun f ↦ allTenList.any fun a₀ ↦
      p a₀ && allTenList.all fun y ↦ !mkStep2 incList f a₀ z y) ||
    (allFun2List.any fun f ↦ allTenList.any fun a₀ ↦ allTenList.any fun a₁ ↦
      p a₀ && p a₁ && allTenList.any fun w ↦
        (allTenList.all fun y ↦ !mkStep2 incList f a₀ a₁ y || y == w) &&
        allFun2List.any fun g ↦ allTenList.all fun u ↦ !mkStep2 incList g w z u))

private def hasEmptyBinBool (incList : List ParadefiniteTen → Bool)
    (a b : ParadefiniteTen) : Bool :=
  allFun2List.any fun f ↦ allTenList.all fun y ↦ !mkStep2 incList f a b y

private theorem hasEmptyBinBool_sound {incList : List ParadefiniteTen → Bool}
    {a b : ParadefiniteTen} (h : hasEmptyBinBool incList a b = true) :
    ∃ f : ppImpLang.Functions 2,
      ∀ y : ParadefiniteTen, mkStep2 incList f a b y = true → False := by
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp h
  refine ⟨f, fun y hy ↦ ?_⟩
  have hny := List.all_eq_true.mp hf y (mem_allTenList y)
  simp only [hy, Bool.not_true, Bool.false_eq_true] at hny

private def hasEmptyTernBool (incList : List ParadefiniteTen → Bool)
    (a b c : ParadefiniteTen) : Bool :=
  allFun2List.any fun f ↦ allTenList.any fun w ↦
    (allTenList.all fun y ↦ !mkStep2 incList f a b y || y == w) &&
    allFun2List.any fun g ↦ allTenList.all fun u ↦ !mkStep2 incList g w c u

private theorem hasEmptyTernBool_sound {incList : List ParadefiniteTen → Bool}
    {a b c : ParadefiniteTen} (h : hasEmptyTernBool incList a b c = true) :
    ∃ (f : ppImpLang.Functions 2) (w : ParadefiniteTen),
      (∀ y : ParadefiniteTen, mkStep2 incList f a b y = true → y = w) ∧
      ∃ g : ppImpLang.Functions 2,
        ∀ u : ParadefiniteTen, mkStep2 incList g w c u = true → False := by
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hf
  obtain ⟨huniq, hg⟩ := Bool.and_eq_true _ _ |>.mp hw
  obtain ⟨g, _, hg'⟩ := List.any_eq_true.mp hg
  refine ⟨f, w, fun y hy ↦ ?_, g, fun u hu ↦ ?_⟩
  · have hyw := List.all_eq_true.mp huniq y (mem_allTenList y)
    simp only [hy, Bool.not_true, Bool.false_or, beq_iff_eq] at hyw
    exact hyw
  · have hnu := List.all_eq_true.mp hg' u (mem_allTenList u)
    simp only [hu, Bool.not_true, Bool.false_eq_true] at hnu

private theorem mem_ppTenMultiFunMap_iff {Inc : Set ParadefiniteTen → Prop}
    {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S}) :
    (∀ (f : ppImpLang.Functions 0) (a : Fin 0 → ParadefiniteTen) (y : ParadefiniteTen),
      y ∈ ppTenMultiFunMap Inc f a ↔ mkStep0 incList f y = true) ∧
    (∀ (f : ppImpLang.Functions 1) (a : Fin 1 → ParadefiniteTen) (y : ParadefiniteTen),
      y ∈ ppTenMultiFunMap Inc f a ↔ mkStep1 incList f (a 0) y = true) ∧
    (∀ (f : ppImpLang.Functions 2) (a : Fin 2 → ParadefiniteTen) (y : ParadefiniteTen),
      y ∈ ppTenMultiFunMap Inc f a ↔ mkStep2 incList f (a 0) (a 1) y = true) := by
  refine ⟨fun f a y ↦ ?_, fun f a y ↦ ?_, fun f a y ↦ ?_⟩
  · change (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 0 f ![] = y.toSix ∧
      ¬ Inc {y}) ↔ _
    rw [show ({y} : Set ParadefiniteTen) = {x | x ∈ [y]} by ext x; simp, ← hinc]
    simp [mkStep0, beq_iff_eq]
  · change (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 1 f ![(a 0).toSix] = y.toSix ∧
      ¬ Inc {a 0, y}) ↔ _
    rw [← list_eq_insert_pair, ← hinc]
    simp [mkStep1, beq_iff_eq]
  · change (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 2 f
      ![(a 0).toSix, (a 1).toSix] = y.toSix ∧ ¬ Inc {a 0, a 1, y}) ↔ _
    rw [← list_eq_insert_triple, ← hinc]
    simp [mkStep2, beq_iff_eq]

private theorem mkStep2_of_mem {Inc : Set ParadefiniteTen → Prop}
    {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    {f : ppImpLang.Functions 2} {a b y : ParadefiniteTenCarrier Inc}
    (hy : y ∈ MultiStructure.multiFunMap f ![a, b]) :
    mkStep2 incList f a.val b.val y.val = true := by
  rw [ParadefiniteTenCarrier.mem_multiFunMap_iff,
    show (fun i : Fin 2 ↦ (![a, b] i).val) = ![a.val, b.val] from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at hy
  exact ((mem_ppTenMultiFunMap_iff hinc).2.2 f ![a.val, b.val] y.val).mp hy

private theorem isMaximalTotalComponent_of_checkCompBool
    {Inc : Set ParadefiniteTen → Prop} (incList : List ParadefiniteTen → Bool)
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    (X : Set (ParadefiniteTenCarrier Inc)) (p : ParadefiniteTen → Bool)
    (hp : ∀ x : ParadefiniteTenCarrier Inc, x ∈ X ↔ p x.val = true)
    (hchk : checkCompBool incList p = true) :
    (ppTenPNMatrix Inc).IsMaximalTotalComponent X := by
  simp only [checkCompBool, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨h0c, h1c⟩, h2c⟩, h3c⟩, h4c⟩
  obtain ⟨h0, h1, h2⟩ := mem_ppTenMultiFunMap_iff hinc
  have htot : (ppTenPNMatrix Inc).IsTotalComponent X := by
    rw [PNMatrix.isTotalComponent_iff]
    refine ⟨?_, fun {n} f a ha ↦ ?_⟩
    · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h0c
      exact ⟨⟨x⟩, (hp ⟨x⟩).mpr hx⟩
    · refine match n, f with
      | 0, f => by
        obtain ⟨y, _, hy⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1c f (mem_allFun0List f))
        obtain ⟨hy1, hy2⟩ := (Bool.and_eq_true _ _).mp hy
        exact ⟨⟨y⟩, (h0 f (fun i ↦ (a i).val) y).mpr hy1, (hp ⟨y⟩).mpr hy2⟩
      | 1, f => by
        have h := List.all_eq_true.mp (List.all_eq_true.mp h2c f (mem_allFun1List f)) (a 0).val
          (mem_allTenList (a 0).val)
        rw [(hp (a 0)).mp (ha 0), Bool.not_true, Bool.false_or] at h
        obtain ⟨y, _, hy⟩ := List.any_eq_true.mp h
        obtain ⟨hy1, hy2⟩ := (Bool.and_eq_true _ _).mp hy
        exact ⟨⟨y⟩, (h1 f (fun i ↦ (a i).val) y).mpr hy1, (hp ⟨y⟩).mpr hy2⟩
      | 2, f => by
        have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3c f
          (mem_allFun2List f)) (a 0).val (mem_allTenList (a 0).val)) (a 1).val
          (mem_allTenList (a 1).val)
        rw [(hp (a 0)).mp (ha 0), (hp (a 1)).mp (ha 1),
          Bool.not_true, Bool.false_or, Bool.false_or] at h
        obtain ⟨y, _, hy⟩ := List.any_eq_true.mp h
        obtain ⟨hy1, hy2⟩ := (Bool.and_eq_true _ _).mp hy
        exact ⟨⟨y⟩, (h2 f (fun i ↦ (a i).val) y).mpr hy1, (hp ⟨y⟩).mpr hy2⟩
      | _ + 3, f => PEmpty.elim f
  rw [PNMatrix.isMaximalTotalComponent_iff]
  refine ⟨htot, fun Y hY hXY ↦ Set.Subset.antisymm hXY fun z hzY ↦ ?_⟩
  rw [PNMatrix.isTotalComponent_iff] at hY
  by_contra hzX
  have hpz : p z.val = false := Bool.eq_false_iff.mpr fun h ↦ hzX ((hp z).mpr h)
  have h := List.all_eq_true.mp h4c z.val (mem_allTenList z.val)
  rw [hpz, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hcase1 | hcase2
  · obtain ⟨f, _, hf⟩ := List.any_eq_true.mp hcase1
    obtain ⟨a₀, _, ha₀⟩ := List.any_eq_true.mp hf
    obtain ⟨hpa₀, hall⟩ := (Bool.and_eq_true _ _).mp ha₀
    obtain ⟨y, hyfun, _⟩ := hY.2 f ![⟨a₀⟩, z]
      (fun i ↦ by fin_cases i <;> [exact hXY ((hp ⟨a₀⟩).mpr hpa₀); exact hzY])
    have hny := List.all_eq_true.mp hall y.val (mem_allTenList y.val)
    simp only [mkStep2_of_mem hinc hyfun, Bool.not_true, Bool.false_eq_true] at hny
  · obtain ⟨f, _, hf⟩ := List.any_eq_true.mp hcase2
    obtain ⟨a₀, _, ha₀⟩ := List.any_eq_true.mp hf
    obtain ⟨a₁, _, ha₁⟩ := List.any_eq_true.mp ha₀
    obtain ⟨hp01, hw⟩ := (Bool.and_eq_true _ _).mp ha₁
    obtain ⟨hpa₀, hpa₁⟩ := (Bool.and_eq_true _ _).mp hp01
    obtain ⟨w, _, hw'⟩ := List.any_eq_true.mp hw
    obtain ⟨huniq, hg⟩ := (Bool.and_eq_true _ _).mp hw'
    obtain ⟨g, _, hg'⟩ := List.any_eq_true.mp hg
    obtain ⟨y, hyfun, hyY⟩ := hY.2 f ![⟨a₀⟩, ⟨a₁⟩]
      (fun i ↦ by fin_cases i <;> [exact hXY ((hp ⟨a₀⟩).mpr hpa₀); exact hXY ((hp ⟨a₁⟩).mpr hpa₁)])
    have hyw := List.all_eq_true.mp huniq y.val (mem_allTenList y.val)
    simp only [mkStep2_of_mem hinc hyfun, Bool.not_true, Bool.false_or, beq_iff_eq] at hyw
    have hyw' : y = ⟨w⟩ := ParadefiniteTenCarrier.ext hyw
    subst hyw'
    obtain ⟨u, hufun, _⟩ := hY.2 g ![⟨w⟩, z] (fun i ↦ by fin_cases i <;> [exact hyY; exact hzY])
    have hnu := List.all_eq_true.mp hg' u.val (mem_allTenList u.val)
    simp only [mkStep2_of_mem hinc hufun, Bool.not_true, Bool.false_eq_true] at hnu

private def inCompFBool : ParadefiniteTen → Bool
  | .ef | .fPos | .nPos | .bPos | .tPos | .et => true | _ => false
private def inCompBBool : ParadefiniteTen → Bool
  | .ef | .fNeg | .nNeg | .bPos | .tPos | .et => true | _ => false
private def inCompNBool : ParadefiniteTen → Bool
  | .ef | .fNeg | .nPos | .bNeg | .tPos | .et => true | _ => false
private def inCompTBool : ParadefiniteTen → Bool
  | .ef | .fNeg | .nNeg | .bNeg | .tPos | .et => true | _ => false
private def inCompEtBool : ParadefiniteTen → Bool
  | .ef | .fNeg | .nNeg | .bNeg | .tNeg | .et => true | _ => false

private theorem mem_compUpsetF_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compUpsetF : Set (ParadefiniteTenCarrier Inc)) ↔ inCompFBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compUpsetF, inCompFBool]
private theorem mem_compUpsetB_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compUpsetB : Set (ParadefiniteTenCarrier Inc)) ↔ inCompBBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compUpsetB, inCompBBool]
private theorem mem_compUpsetN_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compUpsetN : Set (ParadefiniteTenCarrier Inc)) ↔ inCompNBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compUpsetN, inCompNBool]
private theorem mem_compUpsetT_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compUpsetT : Set (ParadefiniteTenCarrier Inc)) ↔ inCompTBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compUpsetT, inCompTBool]
private theorem mem_compUpsetEt_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compUpsetEt : Set (ParadefiniteTenCarrier Inc)) ↔ inCompEtBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compUpsetEt, inCompEtBool]

private def IsTenTotalComponent (Inc : Set ParadefiniteTen → Prop)
    (Y : Set ParadefiniteTen) : Prop :=
  Y.Nonempty ∧
    ∀ {n : ℕ} (f : ppImpLang.Functions n) (a : Fin n → ParadefiniteTen),
      (∀ i, a i ∈ Y) → (ppTenMultiFunMap Inc f a ∩ Y).Nonempty

private theorem val_mem_image_iff {Inc : Set ParadefiniteTen → Prop}
    {X : Set (ParadefiniteTenCarrier Inc)} {a : ParadefiniteTen} :
    a ∈ ParadefiniteTenCarrier.val '' X ↔ (⟨a⟩ : ParadefiniteTenCarrier Inc) ∈ X :=
  ⟨fun ⟨⟨b⟩, hb, hba⟩ ↦ by cases hba; exact hb, fun ha ↦ ⟨⟨a⟩, ha, rfl⟩⟩

private theorem isTotalComponent_iff_val {Inc : Set ParadefiniteTen → Prop}
    (X : Set (ParadefiniteTenCarrier Inc)) :
    (ppTenPNMatrix Inc).IsTotalComponent X ↔
      IsTenTotalComponent Inc (ParadefiniteTenCarrier.val '' X) := by
  rw [PNMatrix.isTotalComponent_iff]
  constructor
  · rintro ⟨⟨⟨x⟩, hx⟩, hclosed⟩
    refine ⟨⟨x, ⟨⟨x⟩, hx, rfl⟩⟩, fun {n} f a ha ↦ ?_⟩
    obtain ⟨⟨y⟩, hyfun, hyX⟩ := hclosed f (fun i ↦ ⟨a i⟩) (fun i ↦ val_mem_image_iff.mp (ha i))
    exact ⟨y, hyfun, ⟨⟨y⟩, hyX, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, hclosed⟩
    refine ⟨⟨⟨x⟩, val_mem_image_iff.mp hx⟩, fun {n} f a ha ↦ ?_⟩
    obtain ⟨y, hyfun, hyimg⟩ := hclosed f (fun i ↦ (a i).val) (fun i ↦ ⟨a i, ha i, rfl⟩)
    exact ⟨⟨y⟩, hyfun, val_mem_image_iff.mp hyimg⟩

private theorem hasEmptyBinBool_absurd {Inc : Set ParadefiniteTen → Prop}
    {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    {Y : Set ParadefiniteTen} (hY : IsTenTotalComponent Inc Y)
    {a b : ParadefiniteTen} (ha : a ∈ Y) (hb : b ∈ Y)
    (hchk : hasEmptyBinBool incList a b = true) : False := by
  obtain ⟨f, hno⟩ := hasEmptyBinBool_sound hchk
  obtain ⟨y, hy, _⟩ := hY.2 f ![a, b] (fun i ↦ by fin_cases i <;> assumption)
  exact hno y (((mem_ppTenMultiFunMap_iff hinc).2.2 f ![a, b] y).mp hy)

private theorem hasEmptyTernBool_absurd {Inc : Set ParadefiniteTen → Prop}
    {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    {Y : Set ParadefiniteTen} (hY : IsTenTotalComponent Inc Y)
    {a b c : ParadefiniteTen} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y)
    (hchk : hasEmptyTernBool incList a b c = true) : False := by
  have h2 := (mem_ppTenMultiFunMap_iff hinc).2.2
  obtain ⟨f, w, hw, g, hno⟩ := hasEmptyTernBool_sound hchk
  obtain ⟨y, hy, hyY⟩ := hY.2 f ![a, b] (fun i ↦ by fin_cases i <;> assumption)
  have hyw : y = w := hw y ((h2 f ![a, b] y).mp hy)
  subst hyw
  obtain ⟨u, hu, _⟩ := hY.2 g ![y, c] (fun i ↦ by fin_cases i <;> assumption)
  exact hno u ((h2 g ![y, c] u).mp hu)

private theorem up_isTotalComponent_val_subset {Y : Set ParadefiniteTen}
    (hY : IsTenTotalComponent IncUp Y) :
    (∀ x ∈ Y, inCompFBool x = true) ∨ (∀ x ∈ Y, inCompBBool x = true) ∨
    (∀ x ∈ Y, inCompNBool x = true) ∨ (∀ x ∈ Y, inCompTBool x = true) ∨
    (∀ x ∈ Y, inCompEtBool x = true) := by
  have hnot (a b : ParadefiniteTen) (ha : a ∈ Y) (hb : b ∈ Y)
      (hchk : hasEmptyBinBool incUpListBool a b = true) : False :=
    hasEmptyBinBool_absurd incUpListBool_iff_incUp hY ha hb hchk
  have hff : ¬ (.fNeg ∈ Y ∧ .fPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .fNeg .fPos h1 h2 (by decide)
  have hnn : ¬ (.nNeg ∈ Y ∧ .nPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .nNeg .nPos h1 h2 (by decide)
  have hbb : ¬ (.bNeg ∈ Y ∧ .bPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .bNeg .bPos h1 h2 (by decide)
  have htt : ¬ (.tNeg ∈ Y ∧ .tPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .tNeg .tPos h1 h2 (by decide)
  have hbf : ¬ (.bNeg ∈ Y ∧ .fPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .bNeg .fPos h1 h2 (by decide)
  have hnf : ¬ (.nNeg ∈ Y ∧ .fPos ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .nNeg .fPos h1 h2 (by decide)
  have hbt : ¬ (.bPos ∈ Y ∧ .tNeg ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .bPos .tNeg h1 h2 (by decide)
  have hnt : ¬ (.nPos ∈ Y ∧ .tNeg ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .nPos .tNeg h1 h2 (by decide)
  have hft : ¬ (.fPos ∈ Y ∧ .tNeg ∈ Y) := fun ⟨h1, h2⟩ ↦ hnot .fPos .tNeg h1 h2 (by decide)
  have hnbf : ¬ (.nPos ∈ Y ∧ .bPos ∈ Y ∧ .fNeg ∈ Y) := fun ⟨h1, h2, h3⟩ ↦
    hasEmptyTernBool_absurd incUpListBool_iff_incUp hY h1 h2 h3 (by decide)
  by_cases hfP : .fPos ∈ Y
  · left; intro x hx; cases x <;> simp_all [inCompFBool]
  · by_cases hbP : .bPos ∈ Y
    · by_cases hnP : .nPos ∈ Y
      · exfalso
        have hfNY : .fNeg ∈ Y := by
          obtain ⟨y, hy, hyY⟩ := hY.2 (n := 2) DMImpBinOp.and ![.nPos, .bPos]
            (fun i ↦ by fin_cases i <;> assumption)
          have hs : mkStep2 incUpListBool (DMImpBinOp.and : ppImpLang.Functions 2)
              .nPos .bPos y = true :=
            ((mem_ppTenMultiFunMap_iff incUpListBool_iff_incUp).2.2
              (DMImpBinOp.and : ppImpLang.Functions 2) ![.nPos, .bPos] y).mp hy
          have hyf : y = .fNeg ∨ y = .fPos :=
            (by decide : ∀ y₀ : ParadefiniteTen,
              mkStep2 incUpListBool (DMImpBinOp.and : ppImpLang.Functions 2) .nPos .bPos y₀ =
                true → y₀ = .fNeg ∨ y₀ = .fPos) y hs
          rcases hyf with rfl | rfl <;> [exact hyY; exact absurd hyY hfP]
        exact hnbf ⟨hnP, hbP, hfNY⟩
      · right; left; intro x hx; cases x <;> simp_all [inCompBBool]
    · by_cases hnP : .nPos ∈ Y
      · right; right; left; intro x hx; cases x <;> simp_all [inCompNBool]
      · by_cases htP : .tPos ∈ Y
        · right; right; right; left; intro x hx; cases x <;> simp_all [inCompTBool]
        · right; right; right; right; intro x hx; cases x <;> simp_all [inCompEtBool]

private theorem leq_isTotalComponent_val_subset {Y : Set ParadefiniteTen}
    (hY : IsTenTotalComponent IncLeq Y) :
    (∀ x ∈ Y, inCompFBool x = true) ∨ (∀ x ∈ Y, inCompBBool x = true) ∨
    (∀ x ∈ Y, inCompNBool x = true) ∨ (∀ x ∈ Y, inCompEtBool x = true) := by
  have hY_up : IsTenTotalComponent IncUp Y := by
    refine ⟨hY.1, fun {n} f a ha ↦ ?_⟩
    obtain ⟨y, hyfun, hyY⟩ := hY.2 f a ha
    refine ⟨y, ?_, hyY⟩
    cases n with
    | zero => exact ⟨hyfun.1, fun h ↦ hyfun.2 (Or.inl h)⟩
    | succ n => cases n with
      | zero => exact ⟨hyfun.1, fun h ↦ hyfun.2 (Or.inl h)⟩
      | succ n => cases n with
        | zero => exact ⟨hyfun.1, fun h ↦ hyfun.2 (Or.inl h)⟩
        | succ _ => exact PEmpty.elim f
  rcases up_isTotalComponent_val_subset hY_up with h | h | h | hT | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · by_cases htP : .tPos ∈ Y
    · have hnbt : ¬ (.nNeg ∈ Y ∧ .bNeg ∈ Y ∧ .tPos ∈ Y) := fun ⟨h1, h2, h3⟩ ↦
        hasEmptyTernBool_absurd incLeqListBool_iff_incLeq hY h1 h2 h3 (by decide)
      by_cases hbN : .bNeg ∈ Y
      · right; right; left; intro x hx
        have hxT := hT x hx
        have hnN : .nNeg ∉ Y := fun hnN ↦ hnbt ⟨hnN, hbN, htP⟩
        have hbP : .bPos ∉ Y := fun hbP ↦
          hasEmptyBinBool_absurd incLeqListBool_iff_incLeq hY hbN hbP (by decide)
        cases x <;> simp_all [inCompTBool, inCompNBool]
      · right; left; intro x hx
        have hxT := hT x hx; cases x <;> simp_all [inCompTBool, inCompBBool]
    · right; right; right; intro x hx
      have hxT := hT x hx; cases x <;> simp_all [inCompTBool, inCompEtBool]
  · exact Or.inr (Or.inr (Or.inr h))

private theorem up_isTotalComponent_subset {Y : Set (ParadefiniteTenCarrier IncUp)}
    (hY : ppTenUpPNMatrix.IsTotalComponent Y) :
    Y ⊆ compUpsetF ∨ Y ⊆ compUpsetB ∨ Y ⊆ compUpsetN ∨ Y ⊆ compUpsetT ∨ Y ⊆ compUpsetEt := by
  rcases up_isTotalComponent_val_subset ((isTotalComponent_iff_val Y).mp hY) with h | h | h | h | h
  · exact Or.inl fun x hx ↦ (mem_compUpsetF_iff x).mpr (h x.val ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inl fun x hx ↦ (mem_compUpsetB_iff x).mpr (h x.val ⟨x, hx, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl fun x hx ↦ (mem_compUpsetN_iff x).mpr (h x.val ⟨x, hx, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun x hx ↦
      (mem_compUpsetT_iff x).mpr (h x.val ⟨x, hx, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr fun x hx ↦
      (mem_compUpsetEt_iff x).mpr (h x.val ⟨x, hx, rfl⟩))))

private theorem leq_isTotalComponent_subset {Y : Set (ParadefiniteTenCarrier IncLeq)}
    (hY : ppTenLeqPNMatrix.IsTotalComponent Y) :
    Y ⊆ compUpsetF ∨ Y ⊆ compUpsetB ∨ Y ⊆ compUpsetN ∨ Y ⊆ compUpsetEt := by
  rcases leq_isTotalComponent_val_subset ((isTotalComponent_iff_val Y).mp hY) with h | h | h | h
  · exact Or.inl fun x hx ↦ (mem_compUpsetF_iff x).mpr (h x.val ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inl fun x hx ↦ (mem_compUpsetB_iff x).mpr (h x.val ⟨x, hx, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl fun x hx ↦ (mem_compUpsetN_iff x).mpr (h x.val ⟨x, hx, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr fun x hx ↦ (mem_compUpsetEt_iff x).mpr (h x.val ⟨x, hx, rfl⟩)))

private theorem up_isMaximalTotalComponent_of_inComp (X : Set (ParadefiniteTenCarrier IncUp))
    (p : ParadefiniteTen → Bool)
    (hpX : ∀ x : ParadefiniteTenCarrier IncUp, x ∈ X ↔ p x.val = true)
    (hp : p = inCompFBool ∨ p = inCompBBool ∨ p = inCompNBool ∨
      p = inCompTBool ∨ p = inCompEtBool) :
    ppTenUpPNMatrix.IsMaximalTotalComponent X :=
  isMaximalTotalComponent_of_checkCompBool incUpListBool incUpListBool_iff_incUp X p hpX
    (by rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem leq_isMaximalTotalComponent_of_inComp (X : Set (ParadefiniteTenCarrier IncLeq))
    (p : ParadefiniteTen → Bool)
    (hpX : ∀ x : ParadefiniteTenCarrier IncLeq, x ∈ X ↔ p x.val = true)
    (hp : p = inCompFBool ∨ p = inCompBBool ∨ p = inCompNBool ∨ p = inCompEtBool) :
    ppTenLeqPNMatrix.IsMaximalTotalComponent X :=
  isMaximalTotalComponent_of_checkCompBool incLeqListBool incLeqListBool_iff_incLeq X p hpX
    (by rcases hp with rfl | rfl | rfl | rfl <;> decide)

/-- Classification of the five maximal total components of `ppTenUpPNMatrix`:
`compUpsetF`, `compUpsetB`, `compUpsetN`, `compUpsetT`, and `compUpsetEt`. -/
theorem ppTenUpPNMatrix_isMaximalTotalComponent_iff (X : Set (ParadefiniteTenCarrier IncUp)) :
    ppTenUpPNMatrix.IsMaximalTotalComponent X ↔
      X = compUpsetF ∨ X = compUpsetB ∨ X = compUpsetN ∨ X = compUpsetT ∨ X = compUpsetEt := by
  have hmaxF := (ppTenUpPNMatrix.isMaximalTotalComponent_iff compUpsetF).mp
    (up_isMaximalTotalComponent_of_inComp compUpsetF inCompFBool mem_compUpsetF_iff (Or.inl rfl))
  have hmaxB := (ppTenUpPNMatrix.isMaximalTotalComponent_iff compUpsetB).mp
    (up_isMaximalTotalComponent_of_inComp compUpsetB inCompBBool mem_compUpsetB_iff
      (Or.inr (Or.inl rfl)))
  have hmaxN := (ppTenUpPNMatrix.isMaximalTotalComponent_iff compUpsetN).mp
    (up_isMaximalTotalComponent_of_inComp compUpsetN inCompNBool mem_compUpsetN_iff
      (Or.inr (Or.inr (Or.inl rfl))))
  have hmaxT := (ppTenUpPNMatrix.isMaximalTotalComponent_iff compUpsetT).mp
    (up_isMaximalTotalComponent_of_inComp compUpsetT inCompTBool mem_compUpsetT_iff
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hmaxEt := (ppTenUpPNMatrix.isMaximalTotalComponent_iff compUpsetEt).mp
    (up_isMaximalTotalComponent_of_inComp compUpsetEt inCompEtBool mem_compUpsetEt_iff
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [PNMatrix.isMaximalTotalComponent_iff]
  constructor
  · intro hX
    rcases up_isTotalComponent_subset hX.1 with hsub | hsub | hsub | hsub | hsub
    · exact Or.inl (hX.2 compUpsetF hmaxF.1 hsub)
    · exact Or.inr (Or.inl (hX.2 compUpsetB hmaxB.1 hsub))
    · exact Or.inr (Or.inr (Or.inl (hX.2 compUpsetN hmaxN.1 hsub)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hX.2 compUpsetT hmaxT.1 hsub))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hX.2 compUpsetEt hmaxEt.1 hsub))))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> [exact hmaxF; exact hmaxB; exact hmaxN;
      exact hmaxT; exact hmaxEt]

/-- Classification of the four maximal total components of `ppTenLeqPNMatrix`:
`compUpsetF`, `compUpsetB`, `compUpsetN`, and `compUpsetEt`. -/
theorem ppTenLeqPNMatrix_isMaximalTotalComponent_iff (X : Set (ParadefiniteTenCarrier IncLeq)) :
    ppTenLeqPNMatrix.IsMaximalTotalComponent X ↔
      X = compUpsetF ∨ X = compUpsetB ∨ X = compUpsetN ∨ X = compUpsetEt := by
  have hmaxF := (ppTenLeqPNMatrix.isMaximalTotalComponent_iff compUpsetF).mp
    (leq_isMaximalTotalComponent_of_inComp compUpsetF inCompFBool mem_compUpsetF_iff (Or.inl rfl))
  have hmaxB := (ppTenLeqPNMatrix.isMaximalTotalComponent_iff compUpsetB).mp
    (leq_isMaximalTotalComponent_of_inComp compUpsetB inCompBBool mem_compUpsetB_iff
      (Or.inr (Or.inl rfl)))
  have hmaxN := (ppTenLeqPNMatrix.isMaximalTotalComponent_iff compUpsetN).mp
    (leq_isMaximalTotalComponent_of_inComp compUpsetN inCompNBool mem_compUpsetN_iff
      (Or.inr (Or.inr (Or.inl rfl))))
  have hmaxEt := (ppTenLeqPNMatrix.isMaximalTotalComponent_iff compUpsetEt).mp
    (leq_isMaximalTotalComponent_of_inComp compUpsetEt inCompEtBool mem_compUpsetEt_iff
      (Or.inr (Or.inr (Or.inr rfl))))
  rw [PNMatrix.isMaximalTotalComponent_iff]
  constructor
  · intro hX
    rcases leq_isTotalComponent_subset hX.1 with hsub | hsub | hsub | hsub
    · exact Or.inl (hX.2 compUpsetF hmaxF.1 hsub)
    · exact Or.inr (Or.inl (hX.2 compUpsetB hmaxB.1 hsub))
    · exact Or.inr (Or.inr (Or.inl (hX.2 compUpsetN hmaxN.1 hsub)))
    · exact Or.inr (Or.inr (Or.inr (hX.2 compUpsetEt hmaxEt.1 hsub)))
  · rintro (rfl | rfl | rfl | rfl) <;> [exact hmaxF; exact hmaxB; exact hmaxN; exact hmaxEt]

private def compInvFun (f n b t : ParadefiniteTen) : Order.ParadefiniteSix → ParadefiniteTen
  | .ef => .ef | .f => f | .n => n | .b => b | .t => t | .et => .et

private def equivComp {Inc : Set ParadefiniteTen → Prop} (X : Set (ParadefiniteTenCarrier Inc))
    (p : ParadefiniteTen → Bool) (hp : ∀ x : ParadefiniteTenCarrier Inc, x ∈ X ↔ p x.val = true)
    (f n b t : ParadefiniteTen)
    (hmem : ∀ s, p (compInvFun f n b t s) = true)
    (hL : ∀ x : ParadefiniteTen, p x = true → compInvFun f n b t x.toSix = x)
    (hR : ∀ s : Order.ParadefiniteSix, (compInvFun f n b t s).toSix = s) :
    X ≃ Order.ParadefiniteSix where
  toFun x := x.1.val.toSix
  invFun s := ⟨⟨compInvFun f n b t s⟩, (hp _).mpr (hmem s)⟩
  left_inv x := Subtype.ext (ParadefiniteTenCarrier.ext (hL x.1.val ((hp x.1).mp x.2)))
  right_inv := hR

private def equivCompF {Inc : Set ParadefiniteTen → Prop} :
    (compUpsetF : Set (ParadefiniteTenCarrier Inc)) ≃ Order.ParadefiniteSix :=
  equivComp compUpsetF inCompFBool mem_compUpsetF_iff .fPos .nPos .bPos .tPos
    (fun s ↦ by cases s <;> rfl)
    (fun x hx ↦ by cases x <;> simp_all [inCompFBool, compInvFun])
    (fun s ↦ by cases s <;> rfl)

private def equivCompB {Inc : Set ParadefiniteTen → Prop} :
    (compUpsetB : Set (ParadefiniteTenCarrier Inc)) ≃ Order.ParadefiniteSix :=
  equivComp compUpsetB inCompBBool mem_compUpsetB_iff .fNeg .nNeg .bPos .tPos
    (fun s ↦ by cases s <;> rfl)
    (fun x hx ↦ by cases x <;> simp_all [inCompBBool, compInvFun])
    (fun s ↦ by cases s <;> rfl)

private def equivCompN {Inc : Set ParadefiniteTen → Prop} :
    (compUpsetN : Set (ParadefiniteTenCarrier Inc)) ≃ Order.ParadefiniteSix :=
  equivComp compUpsetN inCompNBool mem_compUpsetN_iff .fNeg .nPos .bNeg .tPos
    (fun s ↦ by cases s <;> rfl)
    (fun x hx ↦ by cases x <;> simp_all [inCompNBool, compInvFun])
    (fun s ↦ by cases s <;> rfl)

private def equivCompT {Inc : Set ParadefiniteTen → Prop} :
    (compUpsetT : Set (ParadefiniteTenCarrier Inc)) ≃ Order.ParadefiniteSix :=
  equivComp compUpsetT inCompTBool mem_compUpsetT_iff .fNeg .nNeg .bNeg .tPos
    (fun s ↦ by cases s <;> rfl)
    (fun x hx ↦ by cases x <;> simp_all [inCompTBool, compInvFun])
    (fun s ↦ by cases s <;> rfl)

private def equivCompEt {Inc : Set ParadefiniteTen → Prop} :
    (compUpsetEt : Set (ParadefiniteTenCarrier Inc)) ≃ Order.ParadefiniteSix :=
  equivComp compUpsetEt inCompEtBool mem_compUpsetEt_iff .fNeg .nNeg .bNeg .tNeg
    (fun s ↦ by cases s <;> rfl)
    (fun x hx ↦ by cases x <;> simp_all [inCompEtBool, compInvFun])
    (fun s ↦ by cases s <;> rfl)

private def sixLeBool : Order.ParadefiniteSix → Order.ParadefiniteSix → Bool
  | .ef, _ => true | .f, .ef => false | .f, _ => true
  | .n, .n | .n, .t | .n, .et => true | .n, _ => false
  | .b, .b | .b, .t | .b, .et => true | .b, _ => false
  | .t, .t | .t, .et => true | .t, _ => false
  | .et, .et => true | .et, _ => false

private theorem six_le_iff_sixLeBool (a z : Order.ParadefiniteSix) :
    a ≤ z ↔ sixLeBool a z = true := by
  rw [← sup_eq_right]
  cases a <;> cases z <;> simp [sixLeBool,
    Order.ParadefiniteSix.sup_ef_left, Order.ParadefiniteSix.sup_et_left,
    Order.ParadefiniteSix.sup_et_right, Order.ParadefiniteSix.sup_ef_right,
    Order.ParadefiniteSix.sup_f_n, Order.ParadefiniteSix.sup_n_f,
    Order.ParadefiniteSix.sup_f_b, Order.ParadefiniteSix.sup_b_f,
    Order.ParadefiniteSix.sup_f_t, Order.ParadefiniteSix.sup_t_f,
    Order.ParadefiniteSix.sup_n_t, Order.ParadefiniteSix.sup_t_n,
    Order.ParadefiniteSix.sup_b_t, Order.ParadefiniteSix.sup_t_b,
    Order.ParadefiniteSix.sup_n_b, Order.ParadefiniteSix.sup_b_n]

private def pCompatBool (incList : List ParadefiniteTen → Bool)
    (p : ParadefiniteTen → Bool) (a : Order.ParadefiniteSix) : Bool :=
  (allTenList.all fun y ↦ !p y || !incList [y]) &&
  (allTenList.all fun a₀ ↦ allTenList.all fun y ↦ !p a₀ || !p y || !incList [a₀, y]) &&
  (allTenList.all fun a₀ ↦ allTenList.all fun a₁ ↦ allTenList.all fun y ↦
    !p a₀ || !p a₁ || !p y || !incList [a₀, a₁, y]) &&
  (allTenList.all fun x ↦ !p x || (x.isDesignatedBool == sixLeBool a x.toSix))

private theorem restrict_ppTen_eq_six
    {Inc : Set ParadefiniteTen → Prop} {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    (X : Set (ParadefiniteTenCarrier Inc)) (a : Order.ParadefiniteSix) (p : ParadefiniteTen → Bool)
    (hpX : ∀ x : ParadefiniteTenCarrier Inc, x ∈ X ↔ p x.val = true)
    (e : X ≃ Order.ParadefiniteSix) (he : ∀ x : X, e x = x.1.val.toSix)
    (hcomp : pCompatBool incList p a = true) (instX : Nonempty X) (P : Type*) :
    @PNMatrix.setSetRel ppImpLang X (MultiStructure.restrict ppImpLang X) instX
        ((ppTenPNMatrix Inc).restrict X) P =
      (⟨{z : Order.ParadefiniteSix | a ≤ z}⟩ :
        LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P := by
  let _ : MultiStructure ppImpLang X := MultiStructure.restrict ppImpLang X
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix :=
    MultiStructure.ofStructure ppImpLang Order.ParadefiniteSix
  simp only [pCompatBool, Bool.and_eq_true] at hcomp
  rcases hcomp with ⟨⟨⟨h0c, h1c⟩, h2c⟩, hdc⟩
  rw [← PNMatrix.setSetRel_ofLogicalMatrix_eq]
  refine PNMatrix.setSetRel_eq_of_equiv ((ppTenPNMatrix Inc).restrict X)
    (PNMatrix.ofLogicalMatrix ⟨{z : Order.ParadefiniteSix | a ≤ z}⟩) e ?_ ?_ P
  · intro n f args y
    rw [MultiStructure.multiFunMap_ofStructure, Set.mem_singleton_iff,
      MultiStructure.mem_multiFunMap_restrict, ParadefiniteTenCarrier.mem_multiFunMap_iff, eq_comm]
    refine match n, f with
    | 0, f => by
      have ha0 : (e ∘ args) = ![] := Matrix.empty_eq _
      have ha1 : (fun i : Fin 0 ↦ (args i).1.val) = ![] := Matrix.empty_eq _
      rw [ha0, ha1, he y]
      refine ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun hInc ↦ ?_⟩⟩
      rw [show ({y.1.val} : Set ParadefiniteTen) = {z | z ∈ [y.1.val]} by ext z; simp,
        ← hinc] at hInc
      have h := List.all_eq_true.mp h0c y.1.val (mem_allTenList y.1.val)
      rw [(hpX y.1).mp y.2, hInc] at h; cases h
    | 1, f => by
      have ha0 : (e ∘ args) = ![e (args 0)] := funext (Fin.forall_fin_one.mpr rfl)
      rw [ha0, he y, he (args 0)]
      refine ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun hInc ↦ ?_⟩⟩
      rw [← list_eq_insert_pair, ← hinc] at hInc
      have h := List.all_eq_true.mp (List.all_eq_true.mp h1c (args 0).1.val
        (mem_allTenList (args 0).1.val)) y.1.val (mem_allTenList y.1.val)
      rw [(hpX (args 0).1).mp (args 0).2, (hpX y.1).mp y.2, hInc] at h; cases h
    | 2, f => by
      have ha0 : (e ∘ args) = ![e (args 0), e (args 1)] :=
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [ha0, he y, he (args 0), he (args 1)]
      refine ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun hInc ↦ ?_⟩⟩
      rw [← list_eq_insert_triple, ← hinc] at hInc
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2c
        (args 0).1.val (mem_allTenList _)) (args 1).1.val (mem_allTenList _)) y.1.val
        (mem_allTenList _)
      rw [(hpX (args 0).1).mp (args 0).2, (hpX (args 1).1).mp (args 1).2,
        (hpX y.1).mp y.2, hInc] at h; cases h
    | _ + 3, f => PEmpty.elim f
  · intro x
    rw [PNMatrix.mem_designated_restrict (ppTenPNMatrix Inc) X x, ppTenPNMatrix_designated,
      PNMatrix.designated_ofLogicalMatrix]
    have h := List.all_eq_true.mp hdc x.1.val (mem_allTenList x.1.val)
    rw [(hpX x.1).mp x.2, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    simp only [Set.mem_ofPred_eq, ParadefiniteTen.designated_def, he x, six_le_iff_sixLeBool, h]

private theorem swapBN_himp_six (x y : Order.ParadefiniteSix) :
    Order.ParadefiniteSix.swapBN (x ⇨ y) =
      Order.ParadefiniteSix.swapBN x ⇨ Order.ParadefiniteSix.swapBN y := by
  cases x <;> cases y <;> simp only [
    Order.ParadefiniteSix.himp_ef, Order.ParadefiniteSix.himp_f_ef, Order.ParadefiniteSix.himp_f_f,
    Order.ParadefiniteSix.himp_f_n, Order.ParadefiniteSix.himp_f_b, Order.ParadefiniteSix.himp_f_t,
    Order.ParadefiniteSix.himp_f_et, Order.ParadefiniteSix.himp_n_ef,
    Order.ParadefiniteSix.himp_n_f, Order.ParadefiniteSix.himp_n_n, Order.ParadefiniteSix.himp_n_b,
    Order.ParadefiniteSix.himp_n_t, Order.ParadefiniteSix.himp_n_et,
    Order.ParadefiniteSix.himp_b_ef, Order.ParadefiniteSix.himp_b_f, Order.ParadefiniteSix.himp_b_n,
    Order.ParadefiniteSix.himp_b_b, Order.ParadefiniteSix.himp_b_t,
    Order.ParadefiniteSix.himp_b_et, Order.ParadefiniteSix.himp_t_ef,
    Order.ParadefiniteSix.himp_t_f, Order.ParadefiniteSix.himp_t_n, Order.ParadefiniteSix.himp_t_b,
    Order.ParadefiniteSix.himp_t_t, Order.ParadefiniteSix.himp_t_et, Order.ParadefiniteSix.himp_et,
    Order.ParadefiniteSix.swapBN_ef, Order.ParadefiniteSix.swapBN_f,
    Order.ParadefiniteSix.swapBN_n, Order.ParadefiniteSix.swapBN_b,
    Order.ParadefiniteSix.swapBN_t, Order.ParadefiniteSix.swapBN_et]

private theorem swapBN_funMap_six {n : ℕ} (f : ppImpLang.Functions n)
    (a : Fin n → Order.ParadefiniteSix) :
    Order.ParadefiniteSix.swapBN (@Structure.funMap ppImpLang Order.ParadefiniteSix _ n f a) =
      @Structure.funMap ppImpLang Order.ParadefiniteSix _ n f
        (Order.ParadefiniteSix.swapBN ∘ a) := by
  refine match n, f with
  | 0, BLNullOp.bot => by simp [Structure.funMap]
  | 0, BLNullOp.top => by simp [Structure.funMap]
  | 1, PPUnaryOp.neg => by simp [Structure.funMap, Order.PerfectParadefiniteHom.map_inv]
  | 1, PPUnaryOp.cons => by simp [Structure.funMap, Order.PerfectParadefiniteHom.map_cons]
  | 2, DMImpBinOp.and => by simp [Structure.funMap, map_inf]
  | 2, DMImpBinOp.or => by simp [Structure.funMap, map_sup]
  | 2, DMImpBinOp.imp => swapBN_himp_six (a 0) (a 1)
  | _ + 3, f => PEmpty.elim f

private theorem six_upsetN_setSetRel_eq_upsetB (P : Type*) :
    (⟨{x : Order.ParadefiniteSix | Order.ParadefiniteSix.n ≤ x}⟩ :
        LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P =
      (⟨{x : Order.ParadefiniteSix | Order.ParadefiniteSix.b ≤ x}⟩ :
        LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P := by
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix :=
    MultiStructure.ofStructure ppImpLang Order.ParadefiniteSix
  rw [← PNMatrix.setSetRel_ofLogicalMatrix_eq, ← PNMatrix.setSetRel_ofLogicalMatrix_eq]
  let e : Order.ParadefiniteSix ≃ Order.ParadefiniteSix :=
    Function.Involutive.toPerm Order.ParadefiniteSix.swapBN Order.ParadefiniteSix.swapBN_swapBN
  refine PNMatrix.setSetRel_eq_of_equiv
    (PNMatrix.ofLogicalMatrix ⟨{x : Order.ParadefiniteSix | Order.ParadefiniteSix.n ≤ x}⟩)
    (PNMatrix.ofLogicalMatrix ⟨{x : Order.ParadefiniteSix | Order.ParadefiniteSix.b ≤ x}⟩)
    e ?_ ?_ P
  · intro n f a y
    simp only [MultiStructure.multiFunMap_ofStructure, Set.mem_singleton_iff]
    have he : ∀ x, e x = Order.ParadefiniteSix.swapBN x := fun _ ↦ rfl
    rw [he y, show (e ∘ a) = Order.ParadefiniteSix.swapBN ∘ a from funext fun i ↦ he (a i),
      ← swapBN_funMap_six]
    exact ⟨fun hy ↦ hy ▸ rfl, fun hy ↦ by
      have h2 := congrArg Order.ParadefiniteSix.swapBN hy
      simpa only [Order.ParadefiniteSix.swapBN_swapBN] using h2⟩
  · intro x
    simp only [PNMatrix.designated_ofLogicalMatrix, Set.mem_ofPred_eq]
    have he : e x = Order.ParadefiniteSix.swapBN x := rfl
    rw [he, ← Order.ParadefiniteSix.mem_upsetB_iff_le]
    exact (Order.ParadefiniteSix.swapBN_mem_upsetB_iff x).symm

/-- Consequence characterization for `ppTenUpPNMatrix`: $\rhd_{\mathfrak{M}_{\mathsf{up}}}$
coincides with the intersection of the four principal-filter matrices
$\langle \mathbf{PP}_6^{\Rightarrow_{\mathrm{H}}}, {\uparrow}a \rangle$ for
$a \in \{\mathbf{f}, \mathbf{b}, \mathbf{t}, \hat{\mathbf{t}}\}$. -/
theorem ppTenUpPNMatrix_setSetRel_iff (P : Type*) (Γ Δ : Set (ppImpLang.Term P)) :
    ppTenUpPNMatrix.setSetRel P Γ Δ ↔
      ∀ a ∈ ({Order.ParadefiniteSix.f, Order.ParadefiniteSix.b,
          Order.ParadefiniteSix.t, Order.ParadefiniteSix.et} : Set Order.ParadefiniteSix),
        (⟨{x : Order.ParadefiniteSix | a ≤ x}⟩ :
          LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P Γ Δ := by
  have _ : Nonempty (ppImpLang.Term P) := ⟨ppImpBot⟩
  rw [ppTenUpPNMatrix.setSetRel_eq_maximalTotalComponents]
  let mk (X : Set (ParadefiniteTenCarrier IncUp)) a p hpX e he hc (i : Nonempty X) :
      @PNMatrix.setSetRel ppImpLang X (MultiStructure.restrict ppImpLang X) i
          (ppTenUpPNMatrix.restrict X) P =
        (⟨{z : Order.ParadefiniteSix | a ≤ z}⟩ :
          LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P :=
    restrict_ppTen_eq_six incUpListBool_iff_incUp X a p hpX e he hc i P
  have hF := mk compUpsetF .f inCompFBool mem_compUpsetF_iff equivCompF (fun _ ↦ rfl) (by decide)
  have hB := mk compUpsetB .b inCompBBool mem_compUpsetB_iff equivCompB (fun _ ↦ rfl) (by decide)
  have hN := mk compUpsetN .n inCompNBool mem_compUpsetN_iff equivCompN (fun _ ↦ rfl) (by decide)
  have hT := mk compUpsetT .t inCompTBool mem_compUpsetT_iff equivCompT (fun _ ↦ rfl) (by decide)
  have hEt := mk compUpsetEt .et inCompEtBool mem_compUpsetEt_iff equivCompEt
    (fun _ ↦ rfl) (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h a ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact congrFun (congrFun (hF _) Γ) Δ |>.mp
        (h compUpsetF ((ppTenUpPNMatrix_isMaximalTotalComponent_iff _).mpr (Or.inl rfl)))
    · exact congrFun (congrFun (hB _) Γ) Δ |>.mp
        (h compUpsetB ((ppTenUpPNMatrix_isMaximalTotalComponent_iff _).mpr (Or.inr (Or.inl rfl))))
    · exact congrFun (congrFun (hT _) Γ) Δ |>.mp
        (h compUpsetT ((ppTenUpPNMatrix_isMaximalTotalComponent_iff _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact congrFun (congrFun (hEt _) Γ) Δ |>.mp
        (h compUpsetEt ((ppTenUpPNMatrix_isMaximalTotalComponent_iff _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · intro h X hX
    rcases (ppTenUpPNMatrix_isMaximalTotalComponent_iff X).mp hX with
      rfl | rfl | rfl | rfl | rfl
    · exact congrFun (congrFun (hF _) Γ) Δ |>.mpr (h .f (Or.inl rfl))
    · exact congrFun (congrFun (hB _) Γ) Δ |>.mpr (h .b (Or.inr (Or.inl rfl)))
    · rw [congrFun (congrFun (hN _) Γ) Δ, six_upsetN_setSetRel_eq_upsetB]
      exact h .b (Or.inr (Or.inl rfl))
    · exact congrFun (congrFun (hT _) Γ) Δ |>.mpr (h .t (Or.inr (Or.inr (Or.inl rfl))))
    · exact congrFun (congrFun (hEt _) Γ) Δ |>.mpr (h .et (Or.inr (Or.inr (Or.inr rfl))))

/-- Consequence characterization for `ppTenLeqPNMatrix`: $\rhd_{\mathfrak{M}_{\leq}}$
coincides with the intersection of the three prime-filter matrices
$\langle \mathbf{PP}_6^{\Rightarrow_{\mathrm{H}}}, {\uparrow}a \rangle$ for
$a \in \{\mathbf{f}, \mathbf{b}, \hat{\mathbf{t}}\}$. -/
theorem ppTenLeqPNMatrix_setSetRel_iff (P : Type*) (Γ Δ : Set (ppImpLang.Term P)) :
    ppTenLeqPNMatrix.setSetRel P Γ Δ ↔
      ∀ a ∈ ({Order.ParadefiniteSix.f, Order.ParadefiniteSix.b,
          Order.ParadefiniteSix.et} : Set Order.ParadefiniteSix),
        (⟨{x : Order.ParadefiniteSix | a ≤ x}⟩ :
          LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P Γ Δ := by
  have _ : Nonempty (ppImpLang.Term P) := ⟨ppImpBot⟩
  rw [ppTenLeqPNMatrix.setSetRel_eq_maximalTotalComponents]
  let mk (X : Set (ParadefiniteTenCarrier IncLeq)) a p hpX e he hc (i : Nonempty X) :
      @PNMatrix.setSetRel ppImpLang X (MultiStructure.restrict ppImpLang X) i
          (ppTenLeqPNMatrix.restrict X) P =
        (⟨{z : Order.ParadefiniteSix | a ≤ z}⟩ :
          LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P :=
    restrict_ppTen_eq_six incLeqListBool_iff_incLeq X a p hpX e he hc i P
  have hF := mk compUpsetF .f inCompFBool mem_compUpsetF_iff equivCompF (fun _ ↦ rfl) (by decide)
  have hB := mk compUpsetB .b inCompBBool mem_compUpsetB_iff equivCompB (fun _ ↦ rfl) (by decide)
  have hN := mk compUpsetN .n inCompNBool mem_compUpsetN_iff equivCompN (fun _ ↦ rfl) (by decide)
  have hEt := mk compUpsetEt .et inCompEtBool mem_compUpsetEt_iff equivCompEt
    (fun _ ↦ rfl) (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h a ha
    rcases ha with rfl | rfl | rfl
    · exact congrFun (congrFun (hF _) Γ) Δ |>.mp
        (h compUpsetF ((ppTenLeqPNMatrix_isMaximalTotalComponent_iff _).mpr (Or.inl rfl)))
    · exact congrFun (congrFun (hB _) Γ) Δ |>.mp
        (h compUpsetB ((ppTenLeqPNMatrix_isMaximalTotalComponent_iff _).mpr (Or.inr (Or.inl rfl))))
    · exact congrFun (congrFun (hEt _) Γ) Δ |>.mp
        (h compUpsetEt ((ppTenLeqPNMatrix_isMaximalTotalComponent_iff _).mpr
          (Or.inr (Or.inr (Or.inr rfl)))))
  · intro h X hX
    rcases (ppTenLeqPNMatrix_isMaximalTotalComponent_iff X).mp hX with rfl | rfl | rfl | rfl
    · exact congrFun (congrFun (hF _) Γ) Δ |>.mpr (h .f (Or.inl rfl))
    · exact congrFun (congrFun (hB _) Γ) Δ |>.mpr (h .b (Or.inr (Or.inl rfl)))
    · rw [congrFun (congrFun (hN _) Γ) Δ, six_upsetN_setSetRel_eq_upsetB]
      exact h .b (Or.inr (Or.inl rfl))
    · exact congrFun (congrFun (hEt _) Γ) Δ |>.mpr (h .et (Or.inr (Or.inr rfl)))

end MaximalTotalComponents

/-! ### 4. Non-Monadicity of the Ten-Valued PNMatrices -/

section NonMonadicity

private theorem mem_swapBN_image_iff (a : ParadefiniteTen) (X : Set ParadefiniteTen) :
    a ∈ ParadefiniteTen.swapBN '' X ↔ ParadefiniteTen.swapBN a ∈ X :=
  ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ (ParadefiniteTen.swapBN_swapBN x).symm ▸ hx,
   fun ha ↦ ⟨ParadefiniteTen.swapBN a, ha, ParadefiniteTen.swapBN_swapBN a⟩⟩

private theorem swapBN_incUp (X : Set ParadefiniteTen) :
    IncUp (ParadefiniteTen.swapBN '' X) ↔ IncUp X := by
  simp only [incUp_iff, pair_subset_iff, triple_subset_iff, mem_swapBN_image_iff,
    ParadefiniteTen.swapBN_apply, ParadefiniteTen.swapBNFun]
  tauto

private theorem swapBN_incLeq (X : Set ParadefiniteTen) :
    IncLeq (ParadefiniteTen.swapBN '' X) ↔ IncLeq X := by
  simp only [incLeq_iff, swapBN_incUp, triple_subset_iff, mem_swapBN_image_iff,
    ParadefiniteTen.swapBN_apply, ParadefiniteTen.swapBNFun]
  tauto

private theorem swapBN_funMap_six_eq {n : ℕ} (f : ppImpLang.Functions n)
    (a : Fin n → ParadefiniteTen) (y : ParadefiniteTen) :
    @Structure.funMap ppImpLang Order.ParadefiniteSix _ n f
        (fun i ↦ (ParadefiniteTen.swapBN (a i)).toSix) = (ParadefiniteTen.swapBN y).toSix ↔
      @Structure.funMap ppImpLang Order.ParadefiniteSix _ n f (fun i ↦ (a i).toSix) =
        y.toSix := by
  have hcomp : (fun i ↦ (ParadefiniteTen.swapBN (a i)).toSix) =
      Order.ParadefiniteSix.swapBN ∘ (fun i ↦ (a i).toSix) :=
    funext fun i ↦ ParadefiniteTen.toSix_swapBN (a i)
  rw [hcomp, ← swapBN_funMap_six, ParadefiniteTen.toSix_swapBN]
  exact ⟨fun h ↦ by
    have h2 := congrArg Order.ParadefiniteSix.swapBN h
    simpa only [Order.ParadefiniteSix.swapBN_swapBN] using h2, fun h ↦ congrArg _ h⟩

private def swapBNAut (Inc : Set ParadefiniteTen → Prop)
    (hInc : ∀ X : Set ParadefiniteTen, Inc (ParadefiniteTen.swapBN '' X) ↔ Inc X) :
    PNMatrix.Equiv (ppTenPNMatrix Inc) (ppTenPNMatrix Inc) where
  toEquiv :=
    { toFun := fun x ↦ ⟨ParadefiniteTen.swapBN x.val⟩
      invFun := fun x ↦ ⟨ParadefiniteTen.swapBN x.val⟩
      left_inv := fun ⟨x⟩ ↦ congrArg ParadefiniteTenCarrier.mk (ParadefiniteTen.swapBN_swapBN x)
      right_inv := fun ⟨x⟩ ↦ congrArg ParadefiniteTenCarrier.mk (ParadefiniteTen.swapBN_swapBN x) }
  map_multiFun_iff' {n} f a y := by
    dsimp only [Equiv.coe_fn_mk, Function.comp_apply]
    simp only [ParadefiniteTenCarrier.mem_multiFunMap_iff]
    refine match n, f with
    | 0, f => by
      change (_ = y.val.toSix ∧ ¬ Inc {y.val}) ↔
        (_ = (ParadefiniteTen.swapBN y.val).toSix ∧ ¬ Inc {ParadefiniteTen.swapBN y.val})
      have hfun : @Structure.funMap ppImpLang Order.ParadefiniteSix _ 0 f ![] =
          (ParadefiniteTen.swapBN y.val).toSix ↔
          @Structure.funMap ppImpLang Order.ParadefiniteSix _ 0 f ![] = y.val.toSix := by
        simpa only [Matrix.empty_eq] using swapBN_funMap_six_eq f Fin.elim0 y.val
      rw [hfun, show ({ParadefiniteTen.swapBN y.val} : Set ParadefiniteTen) =
        ParadefiniteTen.swapBN '' {y.val} from (Set.image_singleton).symm, hInc]
    | 1, f => by
      change (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 1 f ![(a 0).val.toSix] =
          y.val.toSix ∧ ¬ Inc {(a 0).val, y.val}) ↔
        (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 1 f
            ![(ParadefiniteTen.swapBN (a 0).val).toSix] = (ParadefiniteTen.swapBN y.val).toSix ∧
          ¬ Inc {ParadefiniteTen.swapBN (a 0).val, ParadefiniteTen.swapBN y.val})
      rw [show ![(ParadefiniteTen.swapBN (a 0).val).toSix] =
          (fun i : Fin 1 ↦ (ParadefiniteTen.swapBN (a i).val).toSix) from
          funext (Fin.forall_fin_one.mpr rfl),
        show ![(a 0).val.toSix] = (fun i : Fin 1 ↦ (a i).val.toSix) from
          funext (Fin.forall_fin_one.mpr rfl),
        swapBN_funMap_six_eq,
        show ({ParadefiniteTen.swapBN (a 0).val, ParadefiniteTen.swapBN y.val} :
            Set ParadefiniteTen) = ParadefiniteTen.swapBN '' {(a 0).val, y.val} by
          ext z; simp [or_comm], hInc]
    | 2, f => by
      change (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 2 f
            ![(a 0).val.toSix, (a 1).val.toSix] = y.val.toSix ∧
          ¬ Inc {(a 0).val, (a 1).val, y.val}) ↔
        (@Structure.funMap ppImpLang Order.ParadefiniteSix _ 2 f
            ![(ParadefiniteTen.swapBN (a 0).val).toSix,
              (ParadefiniteTen.swapBN (a 1).val).toSix] = (ParadefiniteTen.swapBN y.val).toSix ∧
          ¬ Inc {ParadefiniteTen.swapBN (a 0).val, ParadefiniteTen.swapBN (a 1).val,
            ParadefiniteTen.swapBN y.val})
      rw [show ![(ParadefiniteTen.swapBN (a 0).val).toSix,
              (ParadefiniteTen.swapBN (a 1).val).toSix] =
          (fun i : Fin 2 ↦ (ParadefiniteTen.swapBN (a i).val).toSix) from
          funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
        show ![(a 0).val.toSix, (a 1).val.toSix] = (fun i : Fin 2 ↦ (a i).val.toSix) from
          funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
        swapBN_funMap_six_eq,
        show ({ParadefiniteTen.swapBN (a 0).val, ParadefiniteTen.swapBN (a 1).val,
              ParadefiniteTen.swapBN y.val} : Set ParadefiniteTen) =
            ParadefiniteTen.swapBN '' {(a 0).val, (a 1).val, y.val} by
          ext z; simp [or_comm, or_left_comm], hInc]
    | _ + 3, f => PEmpty.elim f
  mem_designated_iff' x := by
    rw [ppTenPNMatrix_designated]; exact (ParadefiniteTen.swapBN_mem_designated_iff x.val).symm

private theorem not_isMonadic_of_inc {Inc : Set ParadefiniteTen → Prop}
    (hInc : ∀ X : Set ParadefiniteTen, Inc (ParadefiniteTen.swapBN '' X) ↔ Inc X)
    (hmax : (ppTenPNMatrix Inc).IsMaximalTotalComponent compUpsetF) :
    ¬ (ppTenPNMatrix Inc).IsMonadic :=
  (ppTenPNMatrix Inc).not_isMonadic_of_totalComponent_aut
    (swapBNAut Inc hInc) ((ppTenPNMatrix Inc).isMaximalTotalComponent_iff compUpsetF |>.mp hmax).1
    (x := ⟨.nPos⟩) (y := ⟨.bPos⟩) (by simp [compUpsetF]) (by intro h; cases h) rfl

/-- `ppTenUpPNMatrix` is not monadic, since the automorphism induced by `ParadefiniteTen.swapBN`
swaps `.nPos` and `.bPos` inside the total component `compUpsetF`. -/
theorem ppTenUpPNMatrix_not_isMonadic : ¬ ppTenUpPNMatrix.IsMonadic :=
  not_isMonadic_of_inc swapBN_incUp
    ((ppTenUpPNMatrix_isMaximalTotalComponent_iff compUpsetF).mpr (Or.inl rfl))

/-- `ppTenLeqPNMatrix` is not monadic. -/
theorem ppTenLeqPNMatrix_not_isMonadic : ¬ ppTenLeqPNMatrix.IsMonadic :=
  not_isMonadic_of_inc swapBN_incLeq
    ((ppTenLeqPNMatrix_isMaximalTotalComponent_iff compUpsetF).mpr (Or.inl rfl))

end NonMonadicity

/-! ### 5. Minimality of the Incompatibility Set: Necessity of `{f+, t-}` -/

section IncompatibilityMinimality

/-- Reduced incompatibility predicate $\mathsf{inc}_{\mathsf{up}}^-$ on `Set ParadefiniteTen`
obtained from `IncUp` by omitting the pair `{.fPos, .tNeg}`. -/
@[expose] def IncUpWithoutFPosTNeg (X : Set ParadefiniteTen) : Prop :=
  ({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
  ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
  ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.nPos, .bPos, .fNeg} ⊆ X)

/-- Definitional expansion of `IncUpWithoutFPosTNeg`. -/
theorem incUpWithoutFPosTNeg_def (X : Set ParadefiniteTen) :
    IncUpWithoutFPosTNeg X =
      (({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
       ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
       ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.nPos, .bPos, .fNeg} ⊆ X)) := rfl

/-- Characterization of `IncUpWithoutFPosTNeg`. -/
theorem incUpWithoutFPosTNeg_iff (X : Set ParadefiniteTen) :
    IncUpWithoutFPosTNeg X ↔
      ({.fNeg, .fPos} ⊆ X) ∨ ({.nNeg, .nPos} ⊆ X) ∨ ({.bNeg, .bPos} ⊆ X) ∨
      ({.tNeg, .tPos} ⊆ X) ∨ ({.bNeg, .fPos} ⊆ X) ∨ ({.nNeg, .fPos} ⊆ X) ∨
      ({.bPos, .tNeg} ⊆ X) ∨ ({.nPos, .tNeg} ⊆ X) ∨ ({.nPos, .bPos, .fNeg} ⊆ X) := Iff.rfl

/-- Reduced incompatibility predicate $\mathsf{inc}_{\leq}^-$ on `Set ParadefiniteTen`
obtained from `IncLeq` by omitting the pair `{.fPos, .tNeg}`. -/
@[expose] def IncLeqWithoutFPosTNeg (X : Set ParadefiniteTen) : Prop :=
  IncUpWithoutFPosTNeg X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X)

/-- Definitional expansion of `IncLeqWithoutFPosTNeg`. -/
theorem incLeqWithoutFPosTNeg_def (X : Set ParadefiniteTen) :
    IncLeqWithoutFPosTNeg X =
      (IncUpWithoutFPosTNeg X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X)) := rfl

/-- Characterization of `IncLeqWithoutFPosTNeg`. -/
theorem incLeqWithoutFPosTNeg_iff (X : Set ParadefiniteTen) :
    IncLeqWithoutFPosTNeg X ↔
      IncUpWithoutFPosTNeg X ∨ ({.nNeg, .bNeg, .tPos} ⊆ X) := Iff.rfl

private theorem incUpNoFTListBool_iff (S : List ParadefiniteTen) :
    incUpNoFTListBool S = true ↔ IncUpWithoutFPosTNeg {x | x ∈ S} := by
  simp only [incUpNoFTListBool, memPairBool, memTripleBool, List.contains_eq_mem,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, incUpWithoutFPosTNeg_iff,
    pair_subset_iff, triple_subset_iff, Set.mem_ofPred_eq]
  tauto

private theorem incLeqNoFTListBool_iff (S : List ParadefiniteTen) :
    incLeqNoFTListBool S = true ↔ IncLeqWithoutFPosTNeg {x | x ∈ S} := by
  simp only [incLeqNoFTListBool, incUpNoFTListBool_iff, memTripleBool,
    List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    incLeqWithoutFPosTNeg_iff, triple_subset_iff, Set.mem_ofPred_eq]
  tauto

/-- Ten-valued PNmatrix $\mathfrak{M}_{\mathsf{up}}^-$ induced by `IncUpWithoutFPosTNeg`. -/
@[expose] def ppTenUpWithoutFPosTNegPNMatrix :
    PNMatrix ppImpLang (ParadefiniteTenCarrier IncUpWithoutFPosTNeg) :=
  ppTenPNMatrix IncUpWithoutFPosTNeg

/-- Definitional expansion of `ppTenUpWithoutFPosTNegPNMatrix`. -/
theorem ppTenUpWithoutFPosTNegPNMatrix_def :
    ppTenUpWithoutFPosTNegPNMatrix = ppTenPNMatrix IncUpWithoutFPosTNeg := rfl

/-- Designated truth values of `ppTenUpWithoutFPosTNegPNMatrix`. -/
@[simp] theorem ppTenUpWithoutFPosTNegPNMatrix_designated :
    ppTenUpWithoutFPosTNegPNMatrix.designated = {x | x.val ∈ ParadefiniteTen.designated} := rfl

/-- Ten-valued PNmatrix $\mathfrak{M}_{\leq}^-$ induced by `IncLeqWithoutFPosTNeg`. -/
@[expose] def ppTenLeqWithoutFPosTNegPNMatrix :
    PNMatrix ppImpLang (ParadefiniteTenCarrier IncLeqWithoutFPosTNeg) :=
  ppTenPNMatrix IncLeqWithoutFPosTNeg

/-- Definitional expansion of `ppTenLeqWithoutFPosTNegPNMatrix`. -/
theorem ppTenLeqWithoutFPosTNegPNMatrix_def :
    ppTenLeqWithoutFPosTNegPNMatrix = ppTenPNMatrix IncLeqWithoutFPosTNeg := rfl

/-- Designated truth values of `ppTenLeqWithoutFPosTNegPNMatrix`. -/
@[simp] theorem ppTenLeqWithoutFPosTNegPNMatrix_designated :
    ppTenLeqWithoutFPosTNegPNMatrix.designated = {x | x.val ∈ ParadefiniteTen.designated} := rfl

private def inCompFPosTNegBool : ParadefiniteTen → Bool
  | .ef | .fPos | .tNeg | .et => true | _ => false

/-- The four-element subset `{.ef, .fPos, .tNeg, .et}` forming an anomalous maximal total
component when `{.fPos, .tNeg}` is omitted from the incompatibility predicates. -/
@[expose] def compFPosTNeg {Inc : Set ParadefiniteTen → Prop} :
    Set (ParadefiniteTenCarrier Inc) :=
  {⟨.ef⟩, ⟨.fPos⟩, ⟨.tNeg⟩, ⟨.et⟩}

/-- Definitional expansion of `compFPosTNeg`. -/
theorem compFPosTNeg_def (Inc : Set ParadefiniteTen → Prop) :
    (compFPosTNeg : Set (ParadefiniteTenCarrier Inc)) =
      {⟨.ef⟩, ⟨.fPos⟩, ⟨.tNeg⟩, ⟨.et⟩} := rfl

private theorem mem_compFPosTNeg_iff {Inc : Set ParadefiniteTen → Prop}
    (x : ParadefiniteTenCarrier Inc) :
    x ∈ (compFPosTNeg : Set (ParadefiniteTenCarrier Inc)) ↔ inCompFPosTNegBool x.val = true := by
  rcases x with ⟨x⟩; cases x <;> simp [compFPosTNeg, inCompFPosTNegBool]

/-- When `{.fPos, .tNeg}` is omitted from the incompatibility predicates, `compFPosTNeg` is a
maximal total component of both `ppTenUpWithoutFPosTNegPNMatrix` and
`ppTenLeqWithoutFPosTNegPNMatrix`. -/
theorem compFPosTNeg_isMaximalTotalComponent_withoutFPosTNeg :
    ppTenUpWithoutFPosTNegPNMatrix.IsMaximalTotalComponent compFPosTNeg ∧
    ppTenLeqWithoutFPosTNegPNMatrix.IsMaximalTotalComponent compFPosTNeg :=
  ⟨isMaximalTotalComponent_of_checkCompBool incUpNoFTListBool incUpNoFTListBool_iff
      compFPosTNeg inCompFPosTNegBool mem_compFPosTNeg_iff (by decide),
   isMaximalTotalComponent_of_checkCompBool incLeqNoFTListBool incLeqNoFTListBool_iff
      compFPosTNeg inCompFPosTNegBool mem_compFPosTNeg_iff (by decide)⟩

private theorem compFPosTNeg_or_eq_tNeg {Inc : Set ParadefiniteTen → Prop}
    {incList : List ParadefiniteTen → Bool}
    (hinc : ∀ S : List ParadefiniteTen, incList S = true ↔ Inc {x | x ∈ S})
    (hdec : ∀ y₀ : ParadefiniteTen,
      mkStep2 incList (DMImpBinOp.or : ppImpLang.Functions 2) .fPos .tNeg y₀ = true → y₀ = .tNeg)
    (y : ParadefiniteTenCarrier Inc) :
    y ∈ MultiStructure.multiFunMap (L := ppImpLang) (n := 2)
        (DMImpBinOp.or : ppImpLang.Functions 2) ![⟨.fPos⟩, ⟨.tNeg⟩] →
      y.val = .tNeg := by
  intro hy
  have hy' : y.val ∈ ppTenMultiFunMap Inc (n := 2) (DMImpBinOp.or : ppImpLang.Functions 2)
      ![.fPos, .tNeg] := by
    rw [← show (fun i : Fin 2 ↦ (![(⟨.fPos⟩ : ParadefiniteTenCarrier Inc), ⟨.tNeg⟩] i).val) =
        ![.fPos, .tNeg] from funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]
    exact (ParadefiniteTenCarrier.mem_multiFunMap_iff (n := 2)
      (DMImpBinOp.or : ppImpLang.Functions 2) ![⟨.fPos⟩, ⟨.tNeg⟩] y).mp hy
  exact hdec y.val (((mem_ppTenMultiFunMap_iff hinc).2.2
    (DMImpBinOp.or : ppImpLang.Functions 2) ![.fPos, .tNeg] y.val).mp hy')

private theorem not_or_intro_of_withoutFPosTNeg {Inc : Set ParadefiniteTen → Prop}
    (htot : @MultiStructure.IsTotal ppImpLang (compFPosTNeg : Set (ParadefiniteTenCarrier Inc))
      (MultiStructure.restrict ppImpLang compFPosTNeg))
    (hor : ∀ y : ParadefiniteTenCarrier Inc,
      y ∈ MultiStructure.multiFunMap (L := ppImpLang) (n := 2)
          (DMImpBinOp.or : ppImpLang.Functions 2) ![⟨.fPos⟩, ⟨.tNeg⟩] →
        y.val = .tNeg)
    {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ (ppTenPNMatrix Inc).setSetRel P {Term.var p} {ppImpOr (Term.var p) (Term.var q)} := by
  classical
  let _ : MultiStructure ppImpLang (compFPosTNeg : Set (ParadefiniteTenCarrier Inc)) :=
    MultiStructure.restrict ppImpLang compFPosTNeg
  let g : P → (compFPosTNeg : Set (ParadefiniteTenCarrier Inc)) := fun x ↦
    if x = p then ⟨⟨.fPos⟩, by simp [compFPosTNeg]⟩ else ⟨⟨.tNeg⟩, by simp [compFPosTNeg]⟩
  obtain ⟨vX, hvX, hvX_var⟩ :=
    MultiStructure.exists_isValuation_extending_var (L := ppImpLang)
      (A := (compFPosTNeg : Set (ParadefiniteTenCarrier Inc))) htot g
  let v : ppImpLang.Term P → ParadefiniteTenCarrier Inc := fun t ↦ (vX t).1
  have hv : MultiStructure.IsValuation v :=
    (PNMatrix.isValuation_restrict_iff compFPosTNeg vX).mp hvX
  intro hrel
  rw [PNMatrix.setSetRel_iff] at hrel
  obtain ⟨δ, hδ, hδD⟩ := hrel v hv fun γ hγ ↦ by
    rw [Set.mem_singleton_iff] at hγ; subst hγ
    have hvp : v (Term.var p) = ⟨.fPos⟩ := by
      simpa [v, g] using congrArg Subtype.val (hvX_var p)
    rw [ppTenPNMatrix_designated, Set.mem_ofPred_eq, hvp, ParadefiniteTen.mem_designated_iff]
    exact Or.inl rfl
  rw [Set.mem_singleton_iff] at hδ; subst hδ
  have hv_or : (v (ppImpOr (Term.var p) (Term.var q))).val = .tNeg := by
    refine hor _ ?_
    rw [ppImpOr_def]
    have hv' : ∀ {n : ℕ} (f : ppImpLang.Functions n) (ts : Fin n → ppImpLang.Term P),
        v (Term.func f ts) ∈ MultiStructure.multiFunMap f (fun i ↦ v (ts i)) :=
      (MultiStructure.isValuation_iff v).mp hv
    have hval := hv' (n := 2) DMImpBinOp.or ![Term.var p, Term.var q]
    have hargs : (fun i : Fin 2 ↦ v (![Term.var p, Term.var q] i)) = ![⟨.fPos⟩, ⟨.tNeg⟩] := by
      funext i; fin_cases i
      · simpa [v, g] using congrArg Subtype.val (hvX_var p)
      · simpa [v, g, hpq.symm] using congrArg Subtype.val (hvX_var q)
    rwa [← hargs]
  rw [ppTenPNMatrix_designated, Set.mem_ofPred_eq, ParadefiniteTen.mem_designated_iff, hv_or] at hδD
  rcases hδD with h | h | h | h | h <;> cases h

/-- Minimality of `IncUp` and `IncLeq`: without `{.fPos, .tNeg}`, disjunction introduction
`p ▷ p ∨ q` fails in both `ppTenUpWithoutFPosTNegPNMatrix` and
`ppTenLeqWithoutFPosTNegPNMatrix` whenever `p ≠ q` (witnessed on `compFPosTNeg` by
`v(p) = .fPos`, `v(q) = .tNeg`). -/
theorem ppTenWithoutFPosTNegPNMatrix_not_or_intro {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ ppTenUpWithoutFPosTNegPNMatrix.setSetRel P
        {Term.var p} {ppImpOr (Term.var p) (Term.var q)} ∧
    ¬ ppTenLeqWithoutFPosTNegPNMatrix.setSetRel P
        {Term.var p} {ppImpOr (Term.var p) (Term.var q)} := by
  let _ : Nonempty (compFPosTNeg : Set (ParadefiniteTenCarrier IncUpWithoutFPosTNeg)) :=
    ⟨⟨.ef⟩, by simp [compFPosTNeg]⟩
  let _ : Nonempty (compFPosTNeg : Set (ParadefiniteTenCarrier IncLeqWithoutFPosTNeg)) :=
    ⟨⟨.ef⟩, by simp [compFPosTNeg]⟩
  exact ⟨not_or_intro_of_withoutFPosTNeg
      ((ppTenUpWithoutFPosTNegPNMatrix.isTotalComponent_iff_isTotal compFPosTNeg).mp
        ((ppTenUpWithoutFPosTNegPNMatrix.isMaximalTotalComponent_iff compFPosTNeg).mp
          compFPosTNeg_isMaximalTotalComponent_withoutFPosTNeg.1).1).2
      (compFPosTNeg_or_eq_tNeg incUpNoFTListBool_iff (by decide)) hpq,
   not_or_intro_of_withoutFPosTNeg
      ((ppTenLeqWithoutFPosTNegPNMatrix.isTotalComponent_iff_isTotal compFPosTNeg).mp
        ((ppTenLeqWithoutFPosTNegPNMatrix.isMaximalTotalComponent_iff compFPosTNeg).mp
          compFPosTNeg_isMaximalTotalComponent_withoutFPosTNeg.2).1).2
      (compFPosTNeg_or_eq_tNeg incLeqNoFTListBool_iff (by decide)) hpq⟩

private theorem swapBN_incUpWithoutFPosTNeg (X : Set ParadefiniteTen) :
    IncUpWithoutFPosTNeg (ParadefiniteTen.swapBN '' X) ↔ IncUpWithoutFPosTNeg X := by
  simp only [incUpWithoutFPosTNeg_iff, pair_subset_iff, triple_subset_iff, mem_swapBN_image_iff,
    ParadefiniteTen.swapBN_apply, ParadefiniteTen.swapBNFun]
  tauto

private theorem swapBN_incLeqWithoutFPosTNeg (X : Set ParadefiniteTen) :
    IncLeqWithoutFPosTNeg (ParadefiniteTen.swapBN '' X) ↔ IncLeqWithoutFPosTNeg X := by
  simp only [incLeqWithoutFPosTNeg_iff, swapBN_incUpWithoutFPosTNeg, triple_subset_iff,
    mem_swapBN_image_iff, ParadefiniteTen.swapBN_apply, ParadefiniteTen.swapBNFun]
  tauto

/-- Neither `ppTenUpWithoutFPosTNegPNMatrix` nor `ppTenLeqWithoutFPosTNegPNMatrix` is monadic. -/
theorem ppTenWithoutFPosTNegPNMatrix_not_isMonadic :
    ¬ ppTenUpWithoutFPosTNegPNMatrix.IsMonadic ∧
    ¬ ppTenLeqWithoutFPosTNegPNMatrix.IsMonadic :=
  ⟨not_isMonadic_of_inc swapBN_incUpWithoutFPosTNeg
      (isMaximalTotalComponent_of_checkCompBool incUpNoFTListBool incUpNoFTListBool_iff
        compUpsetF inCompFBool mem_compUpsetF_iff (by decide)),
   not_isMonadic_of_inc swapBN_incLeqWithoutFPosTNeg
      (isMaximalTotalComponent_of_checkCompBool incLeqNoFTListBool incLeqNoFTListBool_iff
        compUpsetF inCompFBool mem_compUpsetF_iff (by decide))⟩

end IncompatibilityMinimality

end PaperLib.Logic.MatrixLogic
