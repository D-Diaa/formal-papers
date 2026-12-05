module

public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
public import PaperLib.Algebra.MVAlgebra.Perfect
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
public import PaperLib.Algebra.Tropical.RumpSemifield
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Tactic.Abel

/-!
# Di Nola–Lettieri Equivalence Between Abelian $\ell$-Groups and Perfect MV-Algebras

This module develops Di Nola and Lettieri's categorical equivalence between abelian
lattice-ordered groups and perfect MV-algebras (`MVAlgebra.abelianLGroupEquivPerfectCat`),
together with the Di Nola–Lettieri lexicographic construction `MVAlgebra.Delta`, the bundled
concrete categories `MVAlgebra.VCCat` (Chang's variety $V(C)$) and `MVAlgebra.PerfectCat`
(perfect MV-algebras), a canonical `Classical.choose`-free inverse functor
`MVAlgebra.deltaInvFunctor`, and concrete witnesses on `ℤ`, `ℚ`, `PUnit`, and
`MVAlgebra.ChangChain`. All results are proved under standard Lean axioms.

## Main declarations

- `MVAlgebra.Delta`, `MVAlgebra.Delta.instMVAlgebraDelta`, `MVAlgebra.Delta.instDistribLattice`,
  `MVAlgebra.Delta.ofZero`, `MVAlgebra.Delta.ofOne`, `MVAlgebra.Delta.dichotomy`,
  `MVAlgebra.Delta.cases`, `MVAlgebra.Delta.isPerfect`, `MVAlgebra.Delta.mem_radical_iff`,
  `MVAlgebra.Delta.mem_coradical_iff`, `MVAlgebra.Delta.radicalOrderIso`,
  `MVAlgebra.Delta.map`, `MVAlgebra.Delta.equivUnitInterval`: the Di Nola–Lettieri MV-algebra
  $\Delta(G) = \Gamma(\mathbb{Z} \times_{\mathrm{lex}} G, (1, 0))$, radical–coradical
  classification, order-additive isomorphism on the radical, functoriality, and unit-interval
  identification.
- `MVAlgebra.VCCat`, `MVAlgebra.PerfectCat`, `MVAlgebra.VCCat.forgetToCat`,
  `MVAlgebra.PerfectCat.forgetToVCCat`, `MVAlgebra.PerfectCat.forgetToCat`: bundled concrete
  categories of MV-algebras in $V(C)$ and perfect MV-algebras with full and faithful forgetful
  functors.
- `MVAlgebra.boolEquivUnitIntervalInt`, `MVAlgebra.IsPerfect.universalGroupProj`,
  `MVAlgebra.IsPerfect.toBoolHom_comp`, `MVAlgebra.IsPerfect.universalGroupProj_comp`,
  `MVAlgebra.deltaInvCarrier`, `MVAlgebra.IsPerfect.ker_nonneg_le_universalUnit`,
  `MVAlgebra.IsPerfect.deltaEquiv`, `MVAlgebra.deltaFunctor`, `MVAlgebra.deltaInvFunctor`,
  `MVAlgebra.abelianLGroupEquivPerfectCat`: canonical inverse construction via the universal
  unital $\ell$-group projection to $\mathbb{Z}$ and the Di Nola–Lettieri equivalence
  `Order.AbelianLGroupCat ≌ MVAlgebra.PerfectCat`.
- `MVAlgebra.Delta.changChainEquiv`, `MVAlgebra.Delta.isPerfect_int`,
  `MVAlgebra.Delta.isPerfect_rat`, `MVAlgebra.Delta.punitEquivBool`: explicit witnesses on
  `ChangChain`, `ℤ`, `ℚ`, and `PUnit`.
-/

@[expose] public section

universe u

namespace MVAlgebra

/-! ### Section 1: Di Nola–Lettieri Construction `MVAlgebra.Delta` and Functoriality -/

/-- The Di Nola–Lettieri MV-algebra $\Delta(G) = \Gamma(\mathbb{Z} \times_{\mathrm{lex}} G,
(1, 0))$ associated to an abelian lattice-ordered group `G`. -/
structure Delta (G : Type u) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] : Type u where
  /-- Underlying element of `UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩`. -/
  val : UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩

namespace Delta

section StructureAPI
variable {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Extensionality for `MVAlgebra.Delta G`. -/
@[ext] theorem ext {x y : Delta G} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- Injectivity of `Delta.val`. -/
theorem val_injective : Function.Injective (Delta.val (G := G)) := fun _ _ ↦ ext

/-- First (integer) coordinate of `x : Delta G`. -/
def fst (x : Delta G) : ℤ := x.val.val.fst

/-- Definitional unfolding of `Delta.fst`. -/
theorem fst_def (x : Delta G) : x.fst = x.val.val.fst := rfl

/-- Second (fiber) coordinate of `x : Delta G` in `G`. -/
def snd (x : Delta G) : G := x.val.val.snd

/-- Definitional unfolding of `Delta.snd`. -/
theorem snd_def (x : Delta G) : x.snd = x.val.val.snd := rfl

@[simp, grind =] lemma mk_fst (v : UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩) :
    (Delta.mk v).fst = v.val.fst := rfl

@[simp, grind =] lemma mk_snd (v : UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩) :
    (Delta.mk v).snd = v.val.snd := rfl

/-- Coordinatewise extensionality for `Delta G`. -/
theorem ext_coords {x y : Delta G} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  ext (UnitIntervalPseudoMV.ext (LexLatticeProd.ext h₁ h₂))

/-- Canonical `DistribLattice` instance on `Delta G` inherited from `UnitIntervalPseudoMV`. -/
instance instDistribLattice : DistribLattice (Delta G) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy hyx)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)

@[simp, grind =] theorem le_def {x y : Delta G} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =] theorem val_sup_eq (x y : Delta G) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =] theorem val_inf_eq (x y : Delta G) : (x ⊓ y).val = x.val ⊓ y.val := rfl

end StructureAPI

section DeltaUnitIntervalBridge

local instance instIsOrderedAddMonoidLexLatticeProdDelta {H K : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K] :
    IsOrderedAddMonoid (LexLatticeProd H K) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- Global `MVAlgebra` instance on `MVAlgebra.Delta G`, sharing operations with
`UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩`. -/
instance instMVAlgebraDelta {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    MVAlgebra (Delta G) where
  mvAdd x y := ⟨mvAdd x.val y.val⟩
  mvNeg x := ⟨mvNeg x.val⟩
  mvZero := ⟨mvZero⟩
  mvAdd_assoc x y z := ext (mvAdd_assoc x.val y.val z.val)
  mvAdd_comm x y := ext (mvAdd_comm x.val y.val)
  mvAdd_zero x := ext (mvAdd_zero x.val)
  mvNeg_neg x := ext (mvNeg_neg x.val)
  mvAdd_neg_zero x := ext (mvAdd_neg_zero x.val)
  lukasiewicz x y := ext (lukasiewicz x.val y.val)

/-- Canonical MV-algebra isomorphism between `Delta G` and
`UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩` under the local `IsOrderedAddMonoid`
instance on `LexLatticeProd ℤ G`. -/
def equivUnitInterval (G : Type u) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    MVEquiv (Delta G) (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩) where
  toFun := Delta.val
  invFun := Delta.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mvZero' := rfl
  map_mvNeg' _ := rfl
  map_mvAdd' _ _ := rfl

variable {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Definitional forward evaluation of `Delta.equivUnitInterval G`. -/
@[simp, grind =] theorem equivUnitInterval_apply (x : Delta G) :
    equivUnitInterval G x = x.val := rfl

/-- Definitional inverse evaluation of `Delta.equivUnitInterval G`. -/
@[simp, grind =] theorem equivUnitInterval_symm_apply
    (v : UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩) :
    (equivUnitInterval G).symm v = ⟨v⟩ := rfl

@[simp, grind =] theorem val_mvZero : (mvZero : Delta G).val.val = 0 := rfl

@[simp, grind =] theorem val_mvOne : (mvOne : Delta G).val.val = ⟨1, 0⟩ :=
  LexLatticeProd.ext (sub_zero 1) (sub_zero 0)

@[simp, grind =] theorem val_mvNeg (x : Delta G) :
    (mvNeg x).val.val = ⟨1, 0⟩ - x.val.val := rfl

@[simp, grind =] theorem val_mvAdd (x y : Delta G) :
    (mvAdd x y).val.val = (x.val.val + y.val.val) ⊓ ⟨1, 0⟩ := rfl

@[simp, grind =] theorem mvZero_fst : (mvZero : Delta G).fst = 0 := rfl

@[simp, grind =] theorem mvZero_snd : (mvZero : Delta G).snd = 0 := rfl

@[simp, grind =] theorem mvOne_fst : (mvOne : Delta G).fst = 1 := sub_zero 1

@[simp, grind =] theorem mvOne_snd : (mvOne : Delta G).snd = 0 := sub_zero 0

@[simp, grind =] theorem mvNeg_fst (x : Delta G) : (mvNeg x).fst = 1 - x.fst := rfl

@[simp, grind =] theorem mvNeg_snd (x : Delta G) : (mvNeg x).snd = -x.snd := zero_sub x.snd

@[simp, grind =] theorem val_mvMul (x y : Delta G) :
    (mvMul x y).val.val = (x.val.val + y.val.val - ⟨1, 0⟩) ⊔ 0 := by
  rw [mvMul_def, val_mvNeg, val_mvAdd, val_mvNeg, val_mvNeg]
  have hsub : ∀ a u : LexLatticeProd ℤ G, u - (a ⊓ u) = (u - a) ⊔ 0 := fun a u ↦ by
    rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self]
  rw [hsub]; congr 1; abel

@[simp, grind =] theorem val_mvSub (x y : Delta G) :
    (mvSub x y).val.val = (x.val.val - y.val.val) ⊔ 0 := by
  rw [mvSub_def, val_mvMul, val_mvNeg]; congr 1; abel

/-- In `Delta G`, the natural MV-order `mvLe` coincides with `≤`. -/
theorem mvLe_iff_le {x y : Delta G} : mvLe x y ↔ x ≤ y := by
  rw [mvLe_def, show mvAdd (mvNeg x) y = mvOne ↔
    (mvAdd (mvNeg x) y).val.val = (mvOne : Delta G).val.val from
    ⟨congrArg (fun z : Delta G ↦ z.val.val), fun h ↦ ext (UnitIntervalPseudoMV.ext h)⟩]
  rw [val_mvAdd, val_mvNeg, val_mvOne, inf_eq_right]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x.val.val = ⟨1, 0⟩ + x.val.val - ⟨1, 0⟩ := by abel
      _ ≤ (⟨1, 0⟩ - x.val.val + y.val.val) + x.val.val - ⟨1, 0⟩ :=
          sub_le_sub_right (add_le_add_left h x.val.val) ⟨1, 0⟩
      _ = y.val.val := by abel
  · calc (⟨1, 0⟩ : LexLatticeProd ℤ G) = ⟨1, 0⟩ - x.val.val + x.val.val := by abel
      _ ≤ ⟨1, 0⟩ - x.val.val + y.val.val :=
          add_le_add_right (show x.val.val ≤ y.val.val from h) _

@[simp, grind =] theorem mvLe_iff {x y : Delta G} : mvLe x y ↔ x.val.val ≤ y.val.val :=
  mvLe_iff_le

/-- In `Delta G`, the derived MV-join `mvSup` coincides with `⊔`. -/
@[simp, grind =] theorem mvSup_eq_sup (x y : Delta G) : mvSup x y = x ⊔ y :=
  mvLe_antisymm (mvSup_le (mvLe_iff_le.mpr le_sup_left) (mvLe_iff_le.mpr le_sup_right))
    (mvLe_iff_le.mpr (sup_le (mvLe_iff_le.mp (mvLe_mvSup_left x y))
      (mvLe_iff_le.mp (mvLe_mvSup_right x y))))

/-- In `Delta G`, the derived MV-meet `mvInf` coincides with `⊓`. -/
@[simp, grind =] theorem mvInf_eq_inf (x y : Delta G) : mvInf x y = x ⊓ y :=
  mvLe_antisymm (mvLe_iff_le.mpr (le_inf (mvLe_iff_le.mp (mvInf_le_left x y))
    (mvLe_iff_le.mp (mvInf_le_right x y))))
    (le_mvInf (mvLe_iff_le.mpr inf_le_left) (mvLe_iff_le.mpr inf_le_right))

end DeltaUnitIntervalBridge

section ElementsAndRadical
variable {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Embed a nonnegative element `g : G` (`0 ≤ g`) into the lower fiber `{0} × G⁺` of `Delta G`. -/
def ofZero {g : G} (hg : 0 ≤ g) : Delta G :=
  ⟨⟨⟨0, g⟩, LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, hg⟩),
    LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)⟩⟩

/-- Embed a nonpositive element `g : G` (`g ≤ 0`) into the upper fiber `{1} × G⁻` of `Delta G`. -/
def ofOne {g : G} (hg : g ≤ 0) : Delta G :=
  ⟨⟨⟨1, g⟩, LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one),
    LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, hg⟩)⟩⟩

@[simp, grind =] theorem ofZero_val {g : G} (hg : 0 ≤ g) : (ofZero hg).val.val = ⟨0, g⟩ := rfl

@[simp, grind =] theorem ofOne_val {g : G} (hg : g ≤ 0) : (ofOne hg).val.val = ⟨1, g⟩ := rfl

@[simp, grind =] theorem ofZero_fst {g : G} (hg : 0 ≤ g) : (ofZero hg).fst = 0 := rfl

@[simp, grind =] theorem ofZero_snd {g : G} (hg : 0 ≤ g) : (ofZero hg).snd = g := rfl

@[simp, grind =] theorem ofOne_fst {g : G} (hg : g ≤ 0) : (ofOne hg).fst = 1 := rfl

@[simp, grind =] theorem ofOne_snd {g : G} (hg : g ≤ 0) : (ofOne hg).snd = g := rfl

@[simp] theorem ofZero_zero : ofZero (le_rfl : (0 : G) ≤ 0) = mvZero := ext_coords rfl rfl

@[simp] theorem ofOne_zero : ofOne (le_rfl : (0 : G) ≤ 0) = mvOne :=
  ext_coords mvOne_fst.symm mvOne_snd.symm

@[simp, grind =] theorem ofZero_inj {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    ofZero h₁ = ofZero h₂ ↔ g₁ = g₂ :=
  ⟨fun h ↦ congrArg snd h, fun h ↦ ext_coords rfl h⟩

@[simp, grind =] theorem ofOne_inj {g₁ g₂ : G} (h₁ : g₁ ≤ 0) (h₂ : g₂ ≤ 0) :
    ofOne h₁ = ofOne h₂ ↔ g₁ = g₂ :=
  ⟨fun h ↦ congrArg snd h, fun h ↦ ext_coords rfl h⟩

@[simp, grind =] theorem mvNeg_ofZero {g : G} (hg : 0 ≤ g) :
    mvNeg (ofZero hg) = ofOne (neg_nonpos.mpr hg) :=
  ext_coords (by simp) (by simp)

@[simp, grind =] theorem mvNeg_ofOne {g : G} (hg : g ≤ 0) :
    mvNeg (ofOne hg) = ofZero (neg_nonneg.mpr hg) :=
  ext_coords (by simp) (by simp)

@[simp, grind =] theorem mvAdd_ofZero_ofZero {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    mvAdd (ofZero h₁) (ofZero h₂) = ofZero (add_nonneg h₁ h₂) := by
  apply ext; apply UnitIntervalPseudoMV.ext
  rw [val_mvAdd, ofZero_val, ofZero_val, ofZero_val]
  have hsum : (⟨0, g₁⟩ : LexLatticeProd ℤ G) + ⟨0, g₂⟩ = ⟨0, g₁ + g₂⟩ :=
    LexLatticeProd.ext (add_zero 0) rfl
  rw [hsum, inf_eq_left.mpr (LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one))]

@[simp, grind =] theorem mvAdd_ofZero_ofOne {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : g₂ ≤ 0) :
    mvAdd (ofZero h₁) (ofOne h₂) = ofOne (inf_le_right : (g₁ + g₂) ⊓ 0 ≤ 0) := by
  apply ext; apply UnitIntervalPseudoMV.ext
  rw [val_mvAdd, ofZero_val, ofOne_val, ofOne_val]
  have hsum : (⟨0, g₁⟩ : LexLatticeProd ℤ G) + ⟨1, g₂⟩ = ⟨1, g₁ + g₂⟩ :=
    LexLatticeProd.ext (zero_add 1) rfl
  rw [hsum, LexLatticeProd.inf_same]

@[simp, grind =] theorem mvAdd_ofOne_ofZero {g₁ g₂ : G} (h₁ : g₁ ≤ 0) (h₂ : 0 ≤ g₂) :
    mvAdd (ofOne h₁) (ofZero h₂) = ofOne (inf_le_right : (g₂ + g₁) ⊓ 0 ≤ 0) := by
  rw [mvAdd_comm, mvAdd_ofZero_ofOne h₂ h₁]

@[simp, grind =] theorem mvAdd_ofOne_ofOne {g₁ g₂ : G} (h₁ : g₁ ≤ 0) (h₂ : g₂ ≤ 0) :
    mvAdd (ofOne h₁) (ofOne h₂) = mvOne := by
  apply ext; apply UnitIntervalPseudoMV.ext
  rw [val_mvAdd, ofOne_val, ofOne_val, val_mvOne]
  have hsum : (⟨1, g₁⟩ : LexLatticeProd ℤ G) + ⟨1, g₂⟩ = ⟨2, g₁ + g₂⟩ :=
    LexLatticeProd.ext rfl rfl
  have hlt : (⟨1, 0⟩ : LexLatticeProd ℤ G) ≤ ⟨2, g₁ + g₂⟩ :=
    LexLatticeProd.le_iff.mpr (Or.inl (show (1 : ℤ) < 2 by decide))
  rw [hsum, inf_eq_right.mpr hlt]

@[simp, grind =] theorem mvNSMul_ofZero (n : ℕ) {g : G} (hg : 0 ≤ g) :
    mvNSMul n (ofZero hg) = ofZero (nsmul_nonneg hg n) := by
  induction n with
  | zero => rw [mvNSMul_zero]; exact ext_coords rfl (zero_nsmul g).symm
  | succ n ih =>
    rw [mvNSMul_succ, ih, mvAdd_ofZero_ofZero]
    exact ext_coords rfl (succ_nsmul g n).symm

theorem mvInf_ofZero_ofZero {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    mvInf (ofZero h₁) (ofZero h₂) = ofZero (le_inf h₁ h₂) := by
  rw [mvInf_eq_inf]; exact ext (UnitIntervalPseudoMV.ext (LexLatticeProd.inf_same 0 g₁ g₂))

theorem mvSup_ofZero_ofZero {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    mvSup (ofZero h₁) (ofZero h₂) = ofZero (le_sup_of_le_left h₁ : 0 ≤ g₁ ⊔ g₂) := by
  rw [mvSup_eq_sup]; exact ext (UnitIntervalPseudoMV.ext (LexLatticeProd.sup_same 0 g₁ g₂))

theorem ofZero_le_ofZero_iff {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    ofZero h₁ ≤ ofZero h₂ ↔ g₁ ≤ g₂ := by
  rw [le_def, UnitIntervalPseudoMV.le_def, ofZero_val, ofZero_val, LexLatticeProd.le_iff]
  exact ⟨fun | Or.inl hlt => absurd hlt (lt_irrefl 0) | Or.inr ⟨_, hle⟩ => hle,
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

theorem ofOne_le_ofOne_iff {g₁ g₂ : G} (h₁ : g₁ ≤ 0) (h₂ : g₂ ≤ 0) :
    ofOne h₁ ≤ ofOne h₂ ↔ g₁ ≤ g₂ := by
  rw [le_def, UnitIntervalPseudoMV.le_def, ofOne_val, ofOne_val, LexLatticeProd.le_iff]
  exact ⟨fun | Or.inl hlt => absurd hlt (lt_irrefl 1) | Or.inr ⟨_, hle⟩ => hle,
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

theorem ofZero_le_ofOne {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : g₂ ≤ 0) :
    ofZero h₁ ≤ ofOne h₂ :=
  LexLatticeProd.le_iff.mpr (Or.inl zero_lt_one)

/-- Every element `x : Delta G` lies either in `{0} × G⁺` or in `{1} × G⁻`. -/
theorem dichotomy (x : Delta G) : (x.fst = 0 ∧ 0 ≤ x.snd) ∨ (x.fst = 1 ∧ x.snd ≤ 0) := by
  have hmem := (LexLatticeProd.mem_Icc_zero_mk_zero_iff zero_lt_one x.fst x.snd).mp
    ⟨x.val.val_nonneg, x.val.val_le_unit⟩
  rcases hmem with h0 | ⟨h0, h1⟩ | h1
  · exact Or.inl h0
  · omega
  · exact Or.inr h1

/-- Eliminator splitting any `x : Delta G` into `ofZero hg` or `ofOne hg`. -/
@[elab_as_elim]
def cases {motive : Delta G → Sort*}
    (ofZeroCase : ∀ (g : G) (hg : 0 ≤ g), motive (ofZero hg))
    (ofOneCase : ∀ (g : G) (hg : g ≤ 0), motive (ofOne hg)) (x : Delta G) : motive x :=
  if h0 : x.fst = 0 then
    have hsnd : 0 ≤ x.snd := (dichotomy x).elim And.right fun h1 ↦
      absurd (h0.symm.trans h1.1) (by decide)
    cast (congrArg motive (ext_coords (x := ofZero hsnd) (y := x) h0.symm rfl))
      (ofZeroCase x.snd hsnd)
  else
    have h1 : x.fst = 1 ∧ x.snd ≤ 0 := (dichotomy x).resolve_left fun h ↦ h0 h.1
    cast (congrArg motive (ext_coords (x := ofOne h1.2) (y := x) h1.1.symm rfl))
      (ofOneCase x.snd h1.2)

/-- Membership in `radical (Delta G)` is characterized by `x.fst = 0`. -/
theorem mem_radical_iff {x : Delta G} : x ∈ radical (Delta G) ↔ x.fst = 0 := by
  rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]
  refine ⟨fun h ↦ ?_, fun hx n ↦ ?_⟩
  · have h1 := h 1; rw [mvNSMul_one, mvLe_iff] at h1
    rcases dichotomy x with ⟨h0, _⟩ | ⟨h1', _⟩
    · exact h0
    · have hle := LexLatticeProd.le_iff.mp h1
      rw [val_mvNeg, LexLatticeProd.sub_fst, LexLatticeProd.sub_snd] at hle
      change x.fst < 1 - x.fst ∨ x.fst = 1 - x.fst ∧ x.snd ≤ 0 - x.snd at hle
      rcases hle with hlt | ⟨heq, _⟩ <;> exfalso <;> omega
  · have hsnd : 0 ≤ x.snd := (dichotomy x).elim And.right fun h1 ↦
      absurd (hx.symm.trans h1.1) (by decide)
    have hx_eq : x = ofZero hsnd := ext_coords hx rfl
    rw [hx_eq, mvNSMul_ofZero, mvNeg_ofZero, mvLe_iff_le]
    exact ofZero_le_ofOne (nsmul_nonneg hsnd n) (neg_nonpos.mpr hsnd)

/-- Membership in `coradical (Delta G)` is characterized by `x.fst = 1`. -/
theorem mem_coradical_iff {x : Delta G} :
    x ∈ coradical (Delta G) ↔ x.fst = 1 := by
  rw [MVAlgebra.mem_coradical_iff, mem_radical_iff, mvNeg_fst]
  rcases dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩ <;> simp_all

/-- For every abelian lattice-ordered group `G`, `Delta G` is a perfect MV-algebra. -/
theorem isPerfect : IsPerfect (Delta G) := by
  refine ⟨⟨⟨mvZero, mvOne, fun h ↦ ?_⟩⟩, fun x ↦ ?_⟩
  · have hf := congrArg fst h; rw [mvZero_fst, mvOne_fst] at hf; exact zero_ne_one hf
  · rcases dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl (mem_radical_iff.mpr h0)
    · right; rw [mem_radical_iff, mvNeg_fst, h1, sub_self]

end ElementsAndRadical

section RadicalOrderIso

/-- Order isomorphism `radical (Delta G) ≃o {g : G // 0 ≤ g}` preserving `0`,
`⊕`/`+`, `∧`, and `∨`. -/
def radicalOrderIso (G : Type u) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    radical (Delta G) ≃o {g : G // 0 ≤ g} where
  toFun x := ⟨x.1.snd, (dichotomy x.1).elim And.right fun h1 ↦
    absurd ((mem_radical_iff.mp x.2).symm.trans h1.1) (by decide)⟩
  invFun g := ⟨ofZero g.2, mem_radical_iff.mpr rfl⟩
  left_inv x := Subtype.ext (ext_coords (mem_radical_iff.mp x.2).symm rfl)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hx : x.1.fst = 0 := mem_radical_iff.mp x.2
    have hy : y.1.fst = 0 := mem_radical_iff.mp y.2
    change x.1.snd ≤ y.1.snd ↔ x.1 ≤ y.1
    rw [le_def, UnitIntervalPseudoMV.le_def, LexLatticeProd.le_iff]
    change x.1.snd ≤ y.1.snd ↔ x.1.fst < y.1.fst ∨ x.1.fst = y.1.fst ∧ x.1.snd ≤ y.1.snd
    rw [hx, hy]
    exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩,
      fun | Or.inl hlt => absurd hlt (lt_irrefl 0) | Or.inr ⟨_, h⟩ => h⟩

variable {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Definitional underlying function of `Delta.radicalOrderIso G`. -/
theorem radicalOrderIso_def :
    ⇑(radicalOrderIso G) = fun x : radical (Delta G) ↦
      (⟨x.1.snd, (dichotomy x.1).elim And.right fun h1 ↦
        absurd ((mem_radical_iff.mp x.2).symm.trans h1.1) (by decide)⟩ : {g : G // 0 ≤ g}) := rfl

@[simp, grind =] theorem radicalOrderIso_apply (x : radical (Delta G)) :
    (radicalOrderIso G x : G) = x.1.snd := rfl

@[simp, grind =] theorem radicalOrderIso_symm_apply (g : {g : G // 0 ≤ g}) :
    ((radicalOrderIso G).symm g : Delta G) = ofZero g.2 := rfl

theorem radicalOrderIso_zero :
    (radicalOrderIso G ⟨mvZero, (radical (Delta G)).mvZero_mem⟩ : G) = 0 := rfl

/-- `Delta.radicalOrderIso G` preserves addition (`mvAdd` to `+`). -/
theorem radicalOrderIso_mvAdd (x y : radical (Delta G)) :
    (radicalOrderIso G ⟨mvAdd x.1 y.1, (radical (Delta G)).mvAdd_mem x.2 y.2⟩ : G) =
      (radicalOrderIso G x : G) + (radicalOrderIso G y : G) := by
  have hx0 : x.1 = ofZero (radicalOrderIso G x).2 := ext_coords (mem_radical_iff.mp x.2) rfl
  have hy0 : y.1 = ofZero (radicalOrderIso G y).2 := ext_coords (mem_radical_iff.mp y.2) rfl
  change (mvAdd x.1 y.1).snd = x.1.snd + y.1.snd
  conv_lhs => rw [hx0, hy0, mvAdd_ofZero_ofZero]
  rfl

/-- `Delta.radicalOrderIso G` preserves binary meets (`mvInf` to `⊓`). -/
theorem radicalOrderIso_mvInf (x y : radical (Delta G)) :
    (radicalOrderIso G ⟨mvInf x.1 y.1, (radical (Delta G)).mvInf_mem_left x.2 y.1⟩ : G) =
      (radicalOrderIso G x : G) ⊓ (radicalOrderIso G y : G) := by
  have hx0 : x.1 = ofZero (radicalOrderIso G x).2 := ext_coords (mem_radical_iff.mp x.2) rfl
  have hy0 : y.1 = ofZero (radicalOrderIso G y).2 := ext_coords (mem_radical_iff.mp y.2) rfl
  change (mvInf x.1 y.1).snd = x.1.snd ⊓ y.1.snd
  conv_lhs => rw [hx0, hy0, mvInf_ofZero_ofZero]
  rfl

/-- `Delta.radicalOrderIso G` preserves binary joins (`mvSup` to `⊔`). -/
theorem radicalOrderIso_mvSup (x y : radical (Delta G)) :
    (radicalOrderIso G
      ⟨mvSup x.1 y.1, (radical (Delta G)).mvSup_mem_iff.mpr ⟨x.2, y.2⟩⟩ : G) =
      (radicalOrderIso G x : G) ⊔ (radicalOrderIso G y : G) := by
  have hx0 : x.1 = ofZero (radicalOrderIso G x).2 := ext_coords (mem_radical_iff.mp x.2) rfl
  have hy0 : y.1 = ofZero (radicalOrderIso G y).2 := ext_coords (mem_radical_iff.mp y.2) rfl
  change (mvSup x.1 y.1).snd = x.1.snd ⊔ y.1.snd
  conv_lhs => rw [hx0, hy0, mvSup_ofZero_ofZero]
  rfl

end RadicalOrderIso

section Functoriality
variable {G H K : Type u}
  [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
  [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K]

/-- Any `LatticeAddMonoidHom` preserves nonnegativity (`0 ≤ g → 0 ≤ f g`). -/
lemma map_nonneg_of_map_inf {G₁ G₂ : Type*} [AddZeroClass G₁] [Lattice G₁]
    [AddZeroClass G₂] [Lattice G₂] (f : LatticeAddMonoidHom G₁ G₂) {g : G₁} (hg : 0 ≤ g) :
    0 ≤ f g :=
  inf_eq_left.mp (by rw [← map_zero f, ← map_inf f, inf_eq_left.mpr hg])

/-- Any `LatticeAddMonoidHom` preserves nonpositivity (`g ≤ 0 → f g ≤ 0`). -/
lemma map_nonpos_of_map_inf {G₁ G₂ : Type*} [AddZeroClass G₁] [Lattice G₁]
    [AddZeroClass G₂] [Lattice G₂] (f : LatticeAddMonoidHom G₁ G₂) {g : G₁} (hg : g ≤ 0) :
    f g ≤ 0 :=
  inf_eq_left.mp (by rw [← map_zero f, ← map_inf f, inf_eq_left.mpr hg])

/-- Functorial MV-homomorphism `Delta.map f : MVHom (Delta G) (Delta H)` induced by
`f : LatticeAddMonoidHom G H`. -/
def map (f : LatticeAddMonoidHom G H) : MVHom (Delta G) (Delta H) where
  toFun x := ⟨⟨⟨x.fst, f x.snd⟩,
    LexLatticeProd.le_iff.mpr <| (dichotomy x).elim
      (fun ⟨h0, hs⟩ ↦ Or.inr ⟨h0.symm, map_nonneg_of_map_inf f hs⟩)
      (fun ⟨h1, _⟩ ↦ Or.inl (by rw [h1]; exact zero_lt_one)),
    LexLatticeProd.le_iff.mpr <| (dichotomy x).elim
      (fun ⟨h0, _⟩ ↦ Or.inl (by rw [h0]; exact zero_lt_one))
      (fun ⟨h1, hs⟩ ↦ Or.inr ⟨h1, map_nonpos_of_map_inf f hs⟩)⟩⟩
  map_mvZero' := ext_coords rfl (map_zero f)
  map_mvNeg' x := ext_coords rfl (by
    change f (0 - x.snd) = 0 - f x.snd
    rw [map_sub, map_zero])
  map_mvAdd' x y := by
    let φ : LexLatticeProd ℤ G → LexLatticeProd ℤ H := fun p ↦ ⟨p.fst, f p.snd⟩
    have hinf : ∀ p q : LexLatticeProd ℤ G, φ (p ⊓ q) = φ p ⊓ φ q := fun p q ↦ by
      rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
      · rw [LexLatticeProd.inf_of_lt hlt]
        exact (LexLatticeProd.inf_of_lt (p := φ p) (q := φ q) hlt).symm
      · cases p; cases q; dsimp only at heq; subst heq
        simp only [φ, LexLatticeProd.inf_same, map_inf]
      · rw [LexLatticeProd.inf_of_gt hgt]
        exact (LexLatticeProd.inf_of_gt (p := φ p) (q := φ q) hgt).symm
    apply ext; apply UnitIntervalPseudoMV.ext
    change φ (mvAdd x y).val.val = ((φ x.val.val) + (φ y.val.val)) ⊓ ⟨1, 0⟩
    rw [val_mvAdd, hinf]; congr 1
    · exact LexLatticeProd.ext rfl (map_add f _ _)
    · exact LexLatticeProd.ext rfl (map_zero f)

/-- Definitional underlying function of `Delta.map f`. -/
theorem map_def (f : LatticeAddMonoidHom G H) :
    ⇑(map f) = fun x : Delta G ↦
      (⟨⟨⟨x.fst, f x.snd⟩,
        LexLatticeProd.le_iff.mpr <| (dichotomy x).elim
          (fun ⟨h0, hs⟩ ↦ Or.inr ⟨h0.symm, map_nonneg_of_map_inf f hs⟩)
          (fun ⟨h1, _⟩ ↦ Or.inl (by rw [h1]; exact zero_lt_one)),
        LexLatticeProd.le_iff.mpr <| (dichotomy x).elim
          (fun ⟨h0, _⟩ ↦ Or.inl (by rw [h0]; exact zero_lt_one))
          (fun ⟨h1, hs⟩ ↦ Or.inr ⟨h1, map_nonpos_of_map_inf f hs⟩)⟩⟩ :
      Delta H) := rfl

@[simp, grind =] theorem map_fst (f : LatticeAddMonoidHom G H) (x : Delta G) :
    (map f x).fst = x.fst := rfl

@[simp, grind =] theorem map_snd (f : LatticeAddMonoidHom G H) (x : Delta G) :
    (map f x).snd = f x.snd := rfl

@[simp, grind =] theorem map_ofZero (f : LatticeAddMonoidHom G H) {g : G} (hg : 0 ≤ g) :
    map f (ofZero hg) = ofZero (map_nonneg_of_map_inf f hg) :=
  ext_coords rfl rfl

@[simp, grind =] theorem map_ofOne (f : LatticeAddMonoidHom G H) {g : G} (hg : g ≤ 0) :
    map f (ofOne hg) = ofOne (map_nonpos_of_map_inf f hg) :=
  ext_coords rfl rfl

@[simp, grind =] theorem map_id : map (LatticeAddMonoidHom.id G) = MVHom.id (Delta G) :=
  MVHom.ext fun _ ↦ ext_coords rfl rfl

@[simp, grind =] theorem map_comp (g : LatticeAddMonoidHom H K) (f : LatticeAddMonoidHom G H) :
    map (g.comp f) = (map g).comp (map f) :=
  MVHom.ext fun _ ↦ ext_coords rfl rfl

end Functoriality

end Delta

/-! ### Section 2: Bundled Concrete Categories `MVAlgebra.VCCat` and `MVAlgebra.PerfectCat` -/

open CategoryTheory Order

/-- Bundled category `MVAlgebra.VCCat` of MV-algebras in Chang's variety $V(C)$ and `MVHom`s. -/
structure VCCat : Type (u + 1) where
  /-- Construct an object of `MVAlgebra.VCCat` from a carrier, `MVAlgebra`, and `IsInVC`. -/
  of ::
  /-- Underlying carrier type of the MV-algebra in $V(C)$. -/
  carrier : Type u
  /-- Canonical `MVAlgebra` instance on the carrier. -/
  [instMVAlgebra : MVAlgebra carrier]
  /-- Proof that `carrier` belongs to Chang's variety $V(C)$. -/
  isInVC : IsInVC carrier

attribute [instance] VCCat.instMVAlgebra

namespace VCCat

/-- Coercion from an object of `MVAlgebra.VCCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort VCCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier

/-- Morphisms in `MVAlgebra.VCCat`, wrapping `MVHom`. -/
@[ext] structure Hom (X Y : VCCat.{u}) where
  /-- Construct a morphism in `MVAlgebra.VCCat`. -/
  mk ::
  /-- Underlying `MVHom`. -/
  hom' : MVHom X Y

/-- `LargeCategory` structure on `MVAlgebra.VCCat`. -/
instance instLargeCategory : LargeCategory.{u} VCCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨MVHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

/-- `ConcreteCategory` structure on `MVAlgebra.VCCat`. -/
instance instConcreteCategory : ConcreteCategory VCCat.{u} (fun X Y ↦ MVHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `MVHom` of a morphism in `MVAlgebra.VCCat`. -/
abbrev Hom.hom {X Y : VCCat.{u}} (f : X ⟶ Y) : MVHom X Y := f.hom'

/-- Lift an `MVHom` into a morphism of `MVAlgebra.VCCat`. -/
abbrev ofHom {X Y : VCCat.{u}} (f : MVHom X Y) : X ⟶ Y := ⟨f⟩

/-- Extensionality for morphisms in `MVAlgebra.VCCat`. -/
@[ext] theorem ext {X Y : VCCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

/-- Full and faithful forgetful functor `MVAlgebra.VCCat ⥤ MVAlgebra.Cat`. -/
def forgetToCat : VCCat.{u} ⥤ Cat.{u} where
  obj X := Cat.of X
  map f := Cat.ofHom f.hom
  map_id _ := Cat.ext fun _ ↦ rfl
  map_comp _ _ := Cat.ext fun _ ↦ rfl

/-- `VCCat.forgetToCat` is full. -/
instance instFullForgetToCat : forgetToCat.Full where
  map_surjective f := ⟨ofHom f.hom, rfl⟩

/-- `VCCat.forgetToCat` is faithful. -/
instance instFaithfulForgetToCat : forgetToCat.Faithful where
  map_injective h := ext fun x ↦ congrArg (fun φ ↦ φ x) h

end VCCat

/-- Bundled category `MVAlgebra.PerfectCat` of perfect MV-algebras and `MVHom`s. -/
structure PerfectCat : Type (u + 1) where
  /-- Construct an object of `MVAlgebra.PerfectCat` from a carrier, `MVAlgebra`, and `IsPerfect`.
  -/
  of ::
  /-- Underlying carrier type of the perfect MV-algebra. -/
  carrier : Type u
  /-- Canonical `MVAlgebra` instance on the carrier. -/
  [instMVAlgebra : MVAlgebra carrier]
  /-- Proof that `carrier` is a perfect MV-algebra. -/
  isPerfect : IsPerfect carrier

attribute [instance] PerfectCat.instMVAlgebra

namespace PerfectCat

/-- Coercion from an object of `MVAlgebra.PerfectCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PerfectCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier

/-- Morphisms in `MVAlgebra.PerfectCat`, wrapping `MVHom`. -/
@[ext] structure Hom (X Y : PerfectCat.{u}) where
  /-- Construct a morphism in `MVAlgebra.PerfectCat`. -/
  mk ::
  /-- Underlying `MVHom`. -/
  hom' : MVHom X Y

/-- `LargeCategory` structure on `MVAlgebra.PerfectCat`. -/
instance instLargeCategory : LargeCategory.{u} PerfectCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨MVHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }

/-- `ConcreteCategory` structure on `MVAlgebra.PerfectCat`. -/
instance instConcreteCategory : ConcreteCategory PerfectCat.{u} (fun X Y ↦ MVHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }

/-- Unwrap the underlying `MVHom` of a morphism in `MVAlgebra.PerfectCat`. -/
abbrev Hom.hom {X Y : PerfectCat.{u}} (f : X ⟶ Y) : MVHom X Y := f.hom'

/-- Lift an `MVHom` into a morphism of `MVAlgebra.PerfectCat`. -/
abbrev ofHom {X Y : PerfectCat.{u}} (f : MVHom X Y) : X ⟶ Y := ⟨f⟩

/-- Extensionality for morphisms in `MVAlgebra.PerfectCat`. -/
@[ext] theorem ext {X Y : PerfectCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

/-- Full and faithful forgetful functor `MVAlgebra.PerfectCat ⥤ MVAlgebra.VCCat`. -/
def forgetToVCCat : PerfectCat.{u} ⥤ VCCat.{u} where
  obj X := VCCat.of X X.isPerfect.isInVC
  map f := VCCat.ofHom f.hom
  map_id _ := VCCat.ext fun _ ↦ rfl
  map_comp _ _ := VCCat.ext fun _ ↦ rfl

/-- Full and faithful forgetful functor `MVAlgebra.PerfectCat ⥤ MVAlgebra.Cat`. -/
def forgetToCat : PerfectCat.{u} ⥤ Cat.{u} where
  obj X := Cat.of X
  map f := Cat.ofHom f.hom
  map_id _ := Cat.ext fun _ ↦ rfl
  map_comp _ _ := Cat.ext fun _ ↦ rfl

/-- `PerfectCat.forgetToVCCat` is full. -/
instance instFullForgetToVCCat : forgetToVCCat.Full where
  map_surjective f := ⟨ofHom f.hom, rfl⟩

/-- `PerfectCat.forgetToVCCat` is faithful. -/
instance instFaithfulForgetToVCCat : forgetToVCCat.Faithful where
  map_injective h := ext fun x ↦ congrArg (fun φ ↦ φ x) h

/-- `PerfectCat.forgetToCat` is full. -/
instance instFullForgetToCat : forgetToCat.Full where
  map_surjective f := ⟨ofHom f.hom, rfl⟩

/-- `PerfectCat.forgetToCat` is faithful. -/
instance instFaithfulForgetToCat : forgetToCat.Faithful where
  map_injective h := ext fun x ↦ congrArg (fun φ ↦ φ x) h

/-- Compatibility of forgetful functors: `forgetToVCCat ⋙ VCCat.forgetToCat = forgetToCat`. -/
theorem forgetToVCCat_comp_forgetToCat :
    forgetToVCCat.{u} ⋙ VCCat.forgetToCat.{u} = forgetToCat.{u} := rfl

end PerfectCat

/-! ### Section 3: Canonical Inverse via Universal Group Projection and Kernel $\ell$-Group -/

section UniversalGroupProjection

/-- Canonical MV-algebra isomorphism between `Bool` (under `MVAlgebra.ofBooleanAlgebra Bool`)
and `UnitIntervalPseudoMV ℤ 1`. -/
def boolEquivUnitIntervalInt :
    @MVEquiv Bool (UnitIntervalPseudoMV ℤ 1) (ofBooleanAlgebra Bool)
      UnitIntervalPseudoMV.instMVAlgebra :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  { toFun := fun b ↦ if b then (1 : UnitIntervalPseudoMV ℤ 1) else 0
    invFun := fun x ↦ decide (x.val ≠ 0)
    left_inv := fun b ↦ by cases b <;> decide
    right_inv := fun x ↦ by
      apply UnitIntervalPseudoMV.ext
      have h0 := x.val_nonneg; have h1 := x.val_le_unit
      rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx | hx <;> simp [hx]
    map_mvZero' := rfl
    map_mvNeg' := fun b ↦ by
      cases b <;> apply UnitIntervalPseudoMV.ext <;> simp [ofBooleanAlgebra_mvNeg]
    map_mvAdd' := fun a b ↦ by
      cases a <;> cases b <;> apply UnitIntervalPseudoMV.ext <;>
        simp [ofBooleanAlgebra_mvAdd] }

@[simp, grind =] theorem boolEquivUnitIntervalInt_false :
    boolEquivUnitIntervalInt false = (0 : UnitIntervalPseudoMV ℤ 1) := rfl

@[simp, grind =] theorem boolEquivUnitIntervalInt_true :
    boolEquivUnitIntervalInt true = (1 : UnitIntervalPseudoMV ℤ 1) := rfl

@[simp, grind =] theorem boolEquivUnitIntervalInt_symm_apply (x : UnitIntervalPseudoMV ℤ 1) :
    (@MVEquiv.symm Bool (UnitIntervalPseudoMV ℤ 1) (ofBooleanAlgebra Bool) _
      boolEquivUnitIntervalInt) x = decide (x.val ≠ 0) := rfl

@[simp, grind =] theorem boolEquivUnitIntervalInt_val (b : Bool) :
    (boolEquivUnitIntervalInt b).val = if b then (1 : ℤ) else 0 := by
  cases b <;> rfl

/-- Canonical unital $\ell$-group projection `mvUniversalGroup P → ℤ` of a perfect MV-algebra
`P`, lifting `boolEquivUnitIntervalInt.toMVHom.comp hP.toBoolHom` across `mvUniversalMVEquiv P`.
-/
noncomputable def IsPerfect.universalGroupProj {P : Type u} [MVAlgebra P] (hP : IsPerfect P) :
    UnitalLatticeAddMonoidHom (mvUniversalGroup P) ℤ (mvUniversalUnit P) 1 :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let φ : MVHom (UnitIntervalPseudoMV (mvUniversalGroup P) (mvUniversalUnit P))
      (UnitIntervalPseudoMV ℤ 1) :=
    (boolEquivUnitIntervalInt.toMVHom.comp hP.toBoolHom).comp (mvUniversalMVEquiv P).symm.toMVHom
  UnitIntervalPseudoMV.liftUnitalHom (mvUniversalUnit_isStrongOrderUnit P)
    (PseudoMVHom.ofMapPNegL ⟨⟨φ, φ.map_mvZero⟩, φ.map_mvAdd⟩ φ.map_mvNeg)

@[simp, grind =] theorem IsPerfect.universalGroupProj_val {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (x : P) :
    hP.universalGroupProj (mvUniversalMVEquiv P x).val =
      (boolEquivUnitIntervalInt (hP.toBoolHom x)).val := by
  dsimp only [universalGroupProj]
  rw [UnitIntervalPseudoMV.liftUnitalHom_val (mvUniversalUnit_isStrongOrderUnit P)]
  change (boolEquivUnitIntervalInt (hP.toBoolHom ((mvUniversalMVEquiv P).symm
    (mvUniversalMVEquiv P x)))).val = _
  rw [(mvUniversalMVEquiv P).symm_apply_apply]

/-- A unit-interval element maps to `0` under `universalGroupProj` iff it lies in `radical P`.
-/
theorem IsPerfect.universalGroupProj_val_eq_zero_iff {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (x : P) :
    hP.universalGroupProj (mvUniversalMVEquiv P x).val = 0 ↔ x ∈ radical P := by
  rw [hP.universalGroupProj_val, boolEquivUnitIntervalInt_val, ← hP.toBoolHom_eq_false_iff]
  cases hP.toBoolHom x <;> decide

/-- A unit-interval element maps to `1` under `universalGroupProj` iff it lies in `coradical P`.
-/
theorem IsPerfect.universalGroupProj_val_eq_one_iff {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (x : P) :
    hP.universalGroupProj (mvUniversalMVEquiv P x).val = 1 ↔ x ∈ coradical P := by
  rw [hP.universalGroupProj_val, boolEquivUnitIntervalInt_val, ← hP.toBoolHom_eq_true_iff]
  cases hP.toBoolHom x <;> decide

/-- Naturality of `IsPerfect.toBoolHom` for every MV-homomorphism `φ : MVHom P Q` between
perfect MV-algebras. -/
theorem IsPerfect.toBoolHom_comp {P Q : Type*} [MVAlgebra P] [MVAlgebra Q]
    (hP : IsPerfect P) (hQ : IsPerfect Q) (φ : MVHom P Q) :
    @MVHom.comp P Q Bool _ _ (ofBooleanAlgebra Bool) hQ.toBoolHom φ = hP.toBoolHom := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  have hrad : ∀ z : P, z ∈ radical P → φ z ∈ radical Q := fun z hz ↦ by
    rw [mem_radical_iff_isInfinitesimal, isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hz ⊢
    intro n
    have hle := φ.map_mvLe (hz n)
    rwa [φ.map_mvNSMul, φ.map_mvNeg] at hle
  ext x
  change hQ.toBoolHom (φ x) = hP.toBoolHom x
  rcases hP.mem_radical_or_mvNeg x with hx | hnx
  · rw [hP.toBoolHom_eq_false_iff.mpr hx, hQ.toBoolHom_eq_false_iff.mpr (hrad x hx)]
  · rw [hP.toBoolHom_eq_true_iff.mpr hnx, hQ.toBoolHom_eq_true_iff,
      MVAlgebra.mem_coradical_iff, ← φ.map_mvNeg]
    exact hrad (mvNeg x) hnx

/-- Naturality of `IsPerfect.universalGroupProj` with respect to every `φ : MVHom P Q`. -/
theorem IsPerfect.universalGroupProj_comp {P Q : Type u} [MVAlgebra P] [MVAlgebra Q]
    (hP : IsPerfect P) (hQ : IsPerfect Q) (φ : MVHom P Q) :
    hQ.universalGroupProj.comp (mvUniversalGroupMap φ) = hP.universalGroupProj := by
  refine UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom
    (mvUniversalUnit_isStrongOrderUnit P) ?_
  ext y
  rw [UnitIntervalPseudoMV.val_mapHom_apply, UnitIntervalPseudoMV.val_mapHom_apply,
    UnitalLatticeAddMonoidHom.comp_apply]
  obtain ⟨x, hx⟩ := (mvUniversalMVEquiv P).surjective y
  rw [← hx, MVEquiv.toEquiv_apply, mvUniversalGroupMap_val, hQ.universalGroupProj_val,
    hP.universalGroupProj_val]
  have hb := DFunLike.congr_fun (IsPerfect.toBoolHom_comp hP hQ φ) x
  change hQ.toBoolHom (φ x) = hP.toBoolHom x at hb
  rw [hb]

/-- Canonical abelian $\ell$-group carrier attached to a perfect MV-algebra `(P, hP)`,
defined as the kernel of `hP.universalGroupProj : mvUniversalGroup P →+ ℤ`. -/
def deltaInvCarrier (P : Type u) [MVAlgebra P] (hP : IsPerfect P) : Type u :=
  ↥(hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker

namespace deltaInvCarrier
variable {P : Type u} [MVAlgebra P] {hP : IsPerfect P}

/-- Underlying element in `mvUniversalGroup P` of `x : deltaInvCarrier P hP`. -/
def val (x : deltaInvCarrier P hP) : mvUniversalGroup P := x.1

/-- Membership proof that `x.val` lies in the kernel of `hP.universalGroupProj`. -/
theorem prop (x : deltaInvCarrier P hP) : hP.universalGroupProj x.val = 0 := x.2

/-- Construct `x : deltaInvCarrier P hP` from `k : mvUniversalGroup P` with
`hP.universalGroupProj k = 0`. -/
def mk (k : mvUniversalGroup P) (hk : hP.universalGroupProj k = 0) : deltaInvCarrier P hP :=
  ⟨k, hk⟩

/-- Extensionality for `deltaInvCarrier P hP`. -/
@[ext] theorem ext {x y : deltaInvCarrier P hP} (h : x.val = y.val) : x = y := Subtype.ext h

/-- `AddCommGroup` instance on `deltaInvCarrier P hP`. -/
noncomputable instance instAddCommGroup : AddCommGroup (deltaInvCarrier P hP) :=
  inferInstanceAs
    (AddCommGroup (hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker)

/-- `Lattice` instance on `deltaInvCarrier P hP`. -/
noncomputable instance instLattice : Lattice (deltaInvCarrier P hP) :=
  inferInstanceAs
    (Lattice (hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker)

/-- `IsOrderedAddMonoid` instance on `deltaInvCarrier P hP`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (deltaInvCarrier P hP) :=
  let _ : AddLeftMono (deltaInvCarrier P hP) := inferInstanceAs
    (AddLeftMono (hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker)
  let _ : AddRightMono (deltaInvCarrier P hP) := inferInstanceAs
    (AddRightMono (hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker)
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

@[simp, grind =] theorem val_zero : (0 : deltaInvCarrier P hP).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : deltaInvCarrier P hP) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : deltaInvCarrier P hP) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : deltaInvCarrier P hP) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_sup (x y : deltaInvCarrier P hP) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =] theorem val_inf (x y : deltaInvCarrier P hP) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp, grind =] theorem le_iff {x y : deltaInvCarrier P hP} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

end deltaInvCarrier

private lemma le_val_sum_of_mem_univ {K : Type*} [AddCommGroup K] [Lattice K]
    [IsOrderedAddMonoid K] {v : K} {x : UnitIntervalPseudoMV K v} :
    ∀ {l : List (UnitIntervalPseudoMV K v)}, x ∈ l →
      x.val ≤ (l.map UnitIntervalPseudoMV.val).sum
  | [], hx => by simp at hx
  | y :: ys, hx => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_add_of_nonneg_right (List.sum_nonneg fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.val_nonneg)
    · exact (le_val_sum_of_mem_univ hmem).trans (le_add_of_nonneg_left y.val_nonneg)

/-- Every nonnegative element in the kernel of `hP.universalGroupProj` is bounded above by
`mvUniversalUnit P`. -/
theorem IsPerfect.ker_nonneg_le_universalUnit {P : Type u} [MVAlgebra P] (hP : IsPerfect P)
    {k : mvUniversalGroup P}
    (hk_ker : k ∈ (hP.universalGroupProj.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker)
    (hk0 : 0 ≤ k) : k ≤ mvUniversalUnit P := by
  let v := mvUniversalUnit P
  let πHat := hP.universalGroupProj
  let I := (πHat.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker
  have hv : Order.IsStrongOrderUnit v := mvUniversalUnit_isStrongOrderUnit P
  have hπ_mono : ∀ {a b : mvUniversalGroup P}, a ≤ b → πHat a ≤ πHat b := fun hab ↦
    OrderHomClass.mono πHat hab
  have hrad_add : ∀ {x z : UnitIntervalPseudoMV (mvUniversalGroup P) v},
      x.val ∈ I → z.val ∈ I → x.val + z.val ≤ v := fun {x z} hx hz ↦ by
    let η := mvUniversalMVEquiv P
    have hx_rad : η.symm x ∈ radical P := by
      rw [← hP.universalGroupProj_val_eq_zero_iff]
      change πHat (η (η.symm x)).val = 0; rw [η.apply_symm_apply]; exact hx
    have hz_rad : η.symm z ∈ radical P := by
      rw [← hP.universalGroupProj_val_eq_zero_iff]
      change πHat (η (η.symm z)).val = 0; rw [η.apply_symm_apply]; exact hz
    have h1 := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg _).mp
      (mem_radical_iff_isInfinitesimal.mp ((radical P).mvAdd_mem hx_rad hz_rad)) 1
    rw [mvNSMul_one, ← isPartialAddDefined_iff_mvLe_mvNeg, isPartialAddDefined_iff] at h1
    have hmul_zero : mvMul (η.symm x) (η.symm z) = mvZero :=
      mvLe_zero_iff.mp (h1 ▸ mvMul_mono (mvLe_mvAdd_left _ _) (mvLe_mvAdd_right _ _))
    have hmul_uv : mvMul x z = mvZero := by
      have hm := congrArg η hmul_zero
      rwa [η.map_mvMul, η.apply_symm_apply, η.apply_symm_apply, η.map_mvZero] at hm
    have hv_val : (mvMul x z).val = 0 := congrArg UnitIntervalPseudoMV.val hmul_uv
    rw [mvMul_def, UnitIntervalPseudoMV.val_mvNeg, UnitIntervalPseudoMV.val_mvAdd,
      UnitIntervalPseudoMV.val_mvNeg, UnitIntervalPseudoMV.val_mvNeg] at hv_val
    have hle_inf : v ≤ ((v - x.val) + (v - z.val)) ⊓ v :=
      sub_nonpos.mp (hv_val.le)
    have hle_sum : v ≤ (v - x.val) + (v - z.val) := hle_inf.trans inf_le_left
    calc x.val + z.val = (v + x.val + z.val) - v := by abel
      _ ≤ (((v - x.val) + (v - z.val)) + x.val + z.val) - v :=
          sub_le_sub_right (add_le_add_left (add_le_add_left hle_sum x.val) z.val) v
      _ = v := by abel
  obtain ⟨l, hl⟩ := UnitIntervalPseudoMV.exists_list_map_val_sum_eq hv hk0
  have hl_mem : ∀ y ∈ l, y.val ∈ I := fun y hy ↦ by
    have hy0 : (0 : ℤ) ≤ πHat y.val := by
      have h0 := hπ_mono y.val_nonneg
      rwa [map_zero] at h0
    have hyk : πHat y.val ≤ πHat (l.map UnitIntervalPseudoMV.val).sum :=
      hπ_mono (le_val_sum_of_mem_univ hy)
    have hk_eq : πHat (l.map UnitIntervalPseudoMV.val).sum = 0 := by
      rw [hl]; exact hk_ker
    rw [hk_eq] at hyk
    exact le_antisymm hyk hy0
  have hsum : ∀ {ys : List (UnitIntervalPseudoMV (mvUniversalGroup P) v)},
      (∀ y ∈ ys, y.val ∈ I) →
      ∃ z : UnitIntervalPseudoMV (mvUniversalGroup P) v,
        z.val = (ys.map UnitIntervalPseudoMV.val).sum ∧ z.val ∈ I := by
    intro ys hys
    induction ys with
    | nil => exact ⟨0, rfl, I.zero_mem⟩
    | cons x xs ih =>
      obtain ⟨z, hz_eq, hzI⟩ := ih fun y hy ↦ hys y (List.mem_cons_of_mem x hy)
      have hxI : x.val ∈ I := hys x List.mem_cons_self
      refine ⟨⟨x.val + z.val, add_nonneg x.val_nonneg z.val_nonneg, hrad_add hxI hzI⟩,
        ?_, I.add_mem hxI hzI⟩
      dsimp only; rw [List.map_cons, List.sum_cons, hz_eq]
  obtain ⟨z, hz_eq, _⟩ := hsum hl_mem
  rw [← hl, ← hz_eq]
  exact z.val_le_unit

section EquivConstruction

local instance instIsOrderedAddMonoidLexLatticeProdEquiv {H K : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K] :
    IsOrderedAddMonoid (LexLatticeProd H K) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- Canonical unital $\ell$-group isomorphism
`LexLatticeProd ℤ (deltaInvCarrier P hP) ≃+o mvUniversalGroup P` sending `⟨1, 0⟩` to
`mvUniversalUnit P`. -/
noncomputable def IsPerfect.lexKernelOrderIso {P : Type u} [MVAlgebra P] (hP : IsPerfect P) :
    UnitalOrderAddMonoidIso (LexLatticeProd ℤ (deltaInvCarrier P hP)) (mvUniversalGroup P)
      ⟨1, 0⟩ (mvUniversalUnit P) :=
  let v := mvUniversalUnit P
  let πHat := hP.universalGroupProj
  let fwdFn (p : LexLatticeProd ℤ (deltaInvCarrier P hP)) : mvUniversalGroup P :=
    p.fst • v + p.snd.val
  let invFn (k : mvUniversalGroup P) : LexLatticeProd ℤ (deltaInvCarrier P hP) :=
    ⟨πHat k, deltaInvCarrier.mk (k - (πHat k) • v) (by
      change πHat (k - (πHat k) • v) = 0
      rw [map_sub, map_zsmul, πHat.map_unit]
      simp)⟩
  have hleft : ∀ p : LexLatticeProd ℤ (deltaInvCarrier P hP), invFn (fwdFn p) = p := fun p ↦ by
    have hfst : πHat (p.fst • v + p.snd.val) = p.fst := by
      rw [map_add, map_zsmul, πHat.map_unit, p.snd.prop, add_zero]
      simp
    refine LexLatticeProd.ext hfst (deltaInvCarrier.ext ?_)
    dsimp only [invFn, fwdFn, deltaInvCarrier.mk, deltaInvCarrier.val]
    calc (p.fst • v + p.snd.val) - πHat (p.fst • v + p.snd.val) • v
        = (p.fst • v + p.snd.val) - p.fst • v := by rw [hfst]
      _ = p.snd.val := add_sub_cancel_left _ _
  have hright : ∀ k : mvUniversalGroup P, fwdFn (invFn k) = k := fun k ↦ by
    dsimp only [fwdFn, invFn, deltaInvCarrier.mk, deltaInvCarrier.val]
    exact add_sub_cancel ((πHat k) • v) k
  have hmap_add : ∀ p q : LexLatticeProd ℤ (deltaInvCarrier P hP),
      fwdFn (p + q) = fwdFn p + fwdFn q := fun p q ↦ by
    dsimp only [fwdFn]
    rw [LexLatticeProd.add_fst, LexLatticeProd.add_snd, deltaInvCarrier.val_add, add_zsmul]
    abel
  have hnonneg_iff : ∀ r : LexLatticeProd ℤ (deltaInvCarrier P hP), 0 ≤ fwdFn r ↔ 0 ≤ r :=
    fun r ↦ by
      rcases lt_trichotomy 0 r.fst with hpos | heq | hneg
      · refine ⟨fun _ ↦ LexLatticeProd.le_iff.mpr (Or.inl hpos), fun _ ↦ ?_⟩
        have habs_ker : |r.snd.val| ∈
            (πHat.toLatticeAddMonoidHom : mvUniversalGroup P →+ ℤ).ker := by
          rw [AddMonoidHom.mem_ker]
          change πHat |r.snd.val| = 0
          rw [LatticeHomClass.map_abs, r.snd.prop, abs_zero]
        have habs_le : |r.snd.val| ≤ v :=
          hP.ker_nonneg_le_universalUnit habs_ker (abs_nonneg _)
        have h1le : v ≤ r.fst • v := by
          have h1 : (1 : ℤ) ≤ r.fst := hpos
          calc v = (1 : ℤ) • v := (one_zsmul v).symm
            _ ≤ r.fst • v := zsmul_le_zsmul_left (mvUniversalUnit_isStrongOrderUnit P).nonneg h1
        have hneg_le : -r.snd.val ≤ r.fst • v := (neg_le_abs _).trans (habs_le.trans h1le)
        have h0 := add_le_add_right hneg_le r.snd.val
        simpa [fwdFn, add_comm, neg_add_cancel] using h0
      · rw [LexLatticeProd.le_iff]
        dsimp only [fwdFn, LexLatticeProd.zero_fst, LexLatticeProd.zero_snd]
        rw [← heq, zero_zsmul, zero_add]
        exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩,
          fun | Or.inl hlt => absurd hlt (lt_irrefl 0) | Or.inr ⟨_, hg⟩ => hg⟩
      · refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · have hm := OrderHomClass.mono πHat h0
          dsimp only [fwdFn] at hm
          rw [map_zero, map_add, map_zsmul, πHat.map_unit, r.snd.prop, add_zero] at hm
          simp only [zsmul_eq_mul, mul_one] at hm
          exact absurd hm (not_le_of_gt hneg)
        · exact (LexLatticeProd.le_iff.mp h0).elim (fun hlt ↦ absurd hlt (not_lt_of_gt hneg))
            fun ⟨he0, _⟩ ↦ absurd he0.symm hneg.ne
  let addEqv : LexLatticeProd ℤ (deltaInvCarrier P hP) ≃+ mvUniversalGroup P :=
    ⟨⟨fwdFn, invFn, hleft, hright⟩, hmap_add⟩
  { toOrderAddMonoidIso :=
      { toAddEquiv := addEqv
        map_le_map_iff' {p q} := by
          change addEqv p ≤ addEqv q ↔ p ≤ q
          have h1 : addEqv p ≤ addEqv q ↔ 0 ≤ -addEqv p + addEqv q :=
            ⟨fun h ↦ by simpa [neg_add_cancel] using add_le_add_right h (-addEqv p),
             fun h ↦ by simpa [add_neg_cancel_left] using add_le_add_right h (addEqv p)⟩
          have h2 : p ≤ q ↔ 0 ≤ -p + q :=
            ⟨fun h ↦ by simpa [neg_add_cancel] using add_le_add_right h (-p),
             fun h ↦ by simpa [add_neg_cancel_left] using add_le_add_right h p⟩
          rw [h1, h2, ← map_neg addEqv, ← map_add addEqv]
          exact hnonneg_iff (-p + q) }
    map_unit' := by
      change (1 : ℤ) • v + (0 : deltaInvCarrier P hP).val = v
      rw [one_zsmul, deltaInvCarrier.val_zero, add_zero] }

@[simp, grind =] theorem IsPerfect.lexKernelOrderIso_apply {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (p : LexLatticeProd ℤ (deltaInvCarrier P hP)) :
    hP.lexKernelOrderIso p = p.fst • mvUniversalUnit P + p.snd.val := rfl

@[simp, grind =] theorem IsPerfect.lexKernelOrderIso_symm_fst {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (k : mvUniversalGroup P) :
    (hP.lexKernelOrderIso.symm k).fst = hP.universalGroupProj k := rfl

@[simp, grind =] theorem IsPerfect.lexKernelOrderIso_symm_snd_val {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (k : mvUniversalGroup P) :
    (hP.lexKernelOrderIso.symm k).snd.val = k - hP.universalGroupProj k • mvUniversalUnit P := rfl

/-- Canonical MV-algebra isomorphism `Delta (deltaInvCarrier P hP) ≃_MV P` for any perfect
MV-algebra `P`. -/
noncomputable def IsPerfect.deltaEquiv {P : Type u} [MVAlgebra P] (hP : IsPerfect P) :
    MVEquiv (Delta (deltaInvCarrier P hP)) P :=
  let e := hP.lexKernelOrderIso
  let f := unitIntervalToMVHom e.toUnitalLatticeAddMonoidHom
  let g := unitIntervalToMVHom e.symm.toUnitalLatticeAddMonoidHom
  let mid : MVEquiv (UnitIntervalPseudoMV (LexLatticeProd ℤ (deltaInvCarrier P hP)) ⟨1, 0⟩)
      (UnitIntervalPseudoMV (mvUniversalGroup P) (mvUniversalUnit P)) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ UnitIntervalPseudoMV.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ UnitIntervalPseudoMV.ext (e.apply_symm_apply y.val)
      map_mvZero' := f.map_mvZero
      map_mvNeg' := f.map_mvNeg
      map_mvAdd' := f.map_mvAdd }
  (Delta.equivUnitInterval (deltaInvCarrier P hP)).trans (mid.trans (mvUniversalMVEquiv P).symm)

@[simp, grind =] theorem IsPerfect.mvUniversalMVEquiv_deltaEquiv {P : Type u} [MVAlgebra P]
    (hP : IsPerfect P) (x : Delta (deltaInvCarrier P hP)) :
    (mvUniversalMVEquiv P (hP.deltaEquiv x)).val =
      x.fst • mvUniversalUnit P + x.snd.val := by
  dsimp only [IsPerfect.deltaEquiv]
  rw [MVEquiv.trans_apply, MVEquiv.trans_apply, (mvUniversalMVEquiv P).apply_symm_apply]
  rfl

end EquivConstruction

end UniversalGroupProjection

/-! ### Section 4: Di Nola–Lettieri Categorical Equivalence `abelianLGroupEquivPerfectCat` -/

section CategoricalEquivalence

/-- Di Nola–Lettieri functor `Δ : Order.AbelianLGroupCat ⥤ MVAlgebra.PerfectCat`. -/
def deltaFunctor : AbelianLGroupCat.{u} ⥤ PerfectCat.{u} where
  obj G := PerfectCat.of (Delta G) Delta.isPerfect
  map f := PerfectCat.ofHom (Delta.map f.hom)
  map_id _ := PerfectCat.ext fun _ ↦ Delta.ext_coords rfl rfl
  map_comp _ _ := PerfectCat.ext fun _ ↦ Delta.ext_coords rfl rfl

theorem deltaFunctor_obj_carrier (G : AbelianLGroupCat.{u}) :
    (deltaFunctor.obj G : Type u) = Delta G := rfl

@[simp, grind =] theorem deltaFunctor_map_apply {G H : AbelianLGroupCat.{u}}
    (f : G ⟶ H) (x : Delta G) :
    (deltaFunctor.map f).hom x = Delta.map f.hom x := rfl

/-- Object map of the canonical inverse functor `MVAlgebra.deltaInvFunctor`. -/
noncomputable abbrev deltaInvObj (P : PerfectCat.{u}) : AbelianLGroupCat.{u} :=
  AbelianLGroupCat.of (deltaInvCarrier P P.isPerfect)

/-- Morphism map of the canonical inverse functor `MVAlgebra.deltaInvFunctor`, restricting
`mvUniversalGroupMap φ.hom` to the kernel of `universalGroupProj`. -/
noncomputable def deltaInvMap {P Q : PerfectCat.{u}} (φ : P ⟶ Q) :
    deltaInvObj P ⟶ deltaInvObj Q :=
  AbelianLGroupCat.ofHom
    { toFun := fun g ↦ deltaInvCarrier.mk (mvUniversalGroupMap φ.hom g.val) (by
        have hnat := DFunLike.congr_fun
          (IsPerfect.universalGroupProj_comp P.isPerfect Q.isPerfect φ.hom) g.val
        change Q.isPerfect.universalGroupProj (mvUniversalGroupMap φ.hom g.val) =
          P.isPerfect.universalGroupProj g.val at hnat
        rw [hnat, g.prop])
      map_zero' := deltaInvCarrier.ext (map_zero (mvUniversalGroupMap φ.hom))
      map_add' := fun _ _ ↦ deltaInvCarrier.ext (map_add (mvUniversalGroupMap φ.hom) _ _)
      map_sup' := fun _ _ ↦ deltaInvCarrier.ext (map_sup (mvUniversalGroupMap φ.hom) _ _)
      map_inf' := fun _ _ ↦ deltaInvCarrier.ext (map_inf (mvUniversalGroupMap φ.hom) _ _) }

@[simp, grind =] theorem deltaInvMap_val {P Q : PerfectCat.{u}} (φ : P ⟶ Q)
    (g : deltaInvCarrier P P.isPerfect) :
    (deltaInvMap φ g).val = mvUniversalGroupMap φ.hom g.val := rfl

/-- Canonical inverse functor `MVAlgebra.PerfectCat ⥤ Order.AbelianLGroupCat` sending `(P, hP)` to
`ker (hP.universalGroupProj)` without arbitrary choice. -/
noncomputable def deltaInvFunctor : PerfectCat.{u} ⥤ AbelianLGroupCat.{u} where
  obj := deltaInvObj
  map := deltaInvMap
  map_id P := AbelianLGroupCat.ext fun g ↦ deltaInvCarrier.ext <| by
    change mvUniversalGroupMap (MVHom.id P) g.val = g.val
    let cP := Cat.of P
    have hid := universalGroupFunctor.map_id cP
    exact congrArg (fun u : universalGroupFunctor.obj cP ⟶ universalGroupFunctor.obj cP ↦
      u g.val) hid
  map_comp {P Q R} φ ψ := AbelianLGroupCat.ext fun g ↦ deltaInvCarrier.ext <| by
    change mvUniversalGroupMap (ψ.hom.comp φ.hom) g.val =
      mvUniversalGroupMap ψ.hom (mvUniversalGroupMap φ.hom g.val)
    let φ' : Cat.of P ⟶ Cat.of Q := Cat.ofHom φ.hom
    let ψ' : Cat.of Q ⟶ Cat.of R := Cat.ofHom ψ.hom
    have hcmp := universalGroupFunctor.map_comp φ' ψ'
    exact congrArg (fun u : universalGroupFunctor.obj (Cat.of P) ⟶
      universalGroupFunctor.obj (Cat.of R) ↦ u g.val) hcmp

section UnitAndCounit

local instance instIsOrderedAddMonoidLexLatticeProdCat {H K : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [AddCommGroup K] [Lattice K] [IsOrderedAddMonoid K] :
    IsOrderedAddMonoid (LexLatticeProd H K) :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }

/-- Canonical unital $\ell$-group isomorphism
`LexLatticeProd ℤ G ≃+o mvUniversalGroup (Delta G)`. -/
noncomputable def deltaUnitLexIso (G : AbelianLGroupCat.{u}) :
    UnitalOrderAddMonoidIso (LexLatticeProd ℤ G) (mvUniversalGroup (Delta G))
      ⟨1, 0⟩ (mvUniversalUnit (Delta G)) :=
  let U : UnitalAbelianLGroupCat.{u} :=
    UnitalAbelianLGroupCat.of (LexLatticeProd ℤ G) ⟨1, 0⟩
      (LexLatticeProd.isStrongOrderUnit_mk_of_pos isStrongOrderUnit_one_int zero_lt_one 0)
  let gIso := gammaUnitOrderIso U
  let fwd : UnitalLatticeAddMonoidHom (mvUniversalGroup (UnitIntervalPseudoMV (LexLatticeProd ℤ G)
      ⟨1, 0⟩)) (mvUniversalGroup (Delta G))
      (mvUniversalUnit (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩))
      (mvUniversalUnit (Delta G)) :=
    mvUniversalGroupMap (Delta.equivUnitInterval G).symm.toMVHom
  let bwd : UnitalLatticeAddMonoidHom (mvUniversalGroup (Delta G))
      (mvUniversalGroup (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩))
      (mvUniversalUnit (Delta G))
      (mvUniversalUnit (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩)) :=
    mvUniversalGroupMap (Delta.equivUnitInterval G).toMVHom
  let hbij : Function.Bijective fwd := by
    let c₁ := Cat.of (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩)
    let c₂ := Cat.of (Delta G)
    let e₁ : c₁ ⟶ c₂ := Cat.ofHom (Delta.equivUnitInterval G).symm.toMVHom
    let e₂ : c₂ ⟶ c₁ := Cat.ofHom (Delta.equivUnitInterval G).toMVHom
    have hl : ∀ y, bwd (fwd y) = y := fun y ↦ by
      have hc : (universalGroupFunctor.map e₁ ≫ universalGroupFunctor.map e₂) = 𝟙 _ := by
        rw [← universalGroupFunctor.map_comp]
        have hcomp : e₁ ≫ e₂ = 𝟙 _ := Cat.ext fun _ ↦ rfl
        rw [hcomp, universalGroupFunctor.map_id]
      exact DFunLike.congr_fun (congrArg UnitalAbelianLGroupCat.Hom.hom hc) y
    have hr : ∀ z, fwd (bwd z) = z := fun z ↦ by
      have hc : (universalGroupFunctor.map e₂ ≫ universalGroupFunctor.map e₁) = 𝟙 _ := by
        rw [← universalGroupFunctor.map_comp]
        have hcomp : e₂ ≫ e₁ = 𝟙 _ := Cat.ext fun _ ↦ rfl
        rw [hcomp, universalGroupFunctor.map_id]
      exact DFunLike.congr_fun (congrArg UnitalAbelianLGroupCat.Hom.hom hc) z
    exact ⟨fun _ _ h ↦ by simpa [hl] using congrArg bwd h, fun z ↦ ⟨bwd z, hr z⟩⟩
  let dIso : UnitalOrderAddMonoidIso
      (mvUniversalGroup (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩))
      (mvUniversalGroup (Delta G))
      (mvUniversalUnit (UnitIntervalPseudoMV (LexLatticeProd ℤ G) ⟨1, 0⟩))
      (mvUniversalUnit (Delta G)) :=
    ⟨fwd.toLatticeAddMonoidHom.toOrderAddMonoidIso hbij, fwd.map_unit⟩
  { toOrderAddMonoidIso := gIso.toOrderAddMonoidIso.trans dIso.toOrderAddMonoidIso
    map_unit' := by
      change dIso (gIso U.unit) = mvUniversalUnit (Delta G)
      rw [gIso.map_unit, dIso.map_unit] }

/-- Evaluation of `deltaUnitLexIso G` on elements of `Delta G`. -/
theorem deltaUnitLexIso_val (G : AbelianLGroupCat.{u}) (x : Delta G) :
    deltaUnitLexIso G x.val.val = (mvUniversalMVEquiv (Delta G) x).val := by
  dsimp only [deltaUnitLexIso, OrderAddMonoidIso.trans_apply,
    LatticeAddMonoidHom.toOrderAddMonoidIso_apply]
  change mvUniversalGroupMap (Delta.equivUnitInterval G).symm.toMVHom
    (gammaUnitOrderIso (UnitalAbelianLGroupCat.of (LexLatticeProd ℤ G) ⟨1, 0⟩ _) x.val.val) = _
  rw [gammaUnitOrderIso_val, mvUniversalGroupMap_val]
  rfl

/-- `Delta.isPerfect.universalGroupProj ∘ deltaUnitLexIso G` is the first-coordinate projection.
-/
theorem universalGroupProj_deltaUnitLexIso (G : AbelianLGroupCat.{u})
    (p : LexLatticeProd ℤ G) :
    Delta.isPerfect.universalGroupProj (deltaUnitLexIso G p) = p.fst := by
  let f₁ : UnitalLatticeAddMonoidHom (LexLatticeProd ℤ G) ℤ ⟨1, 0⟩ 1 :=
    Delta.isPerfect.universalGroupProj.comp (deltaUnitLexIso G).toUnitalLatticeAddMonoidHom
  let f₂ : UnitalLatticeAddMonoidHom (LexLatticeProd ℤ G) ℤ ⟨1, 0⟩ 1 :=
    LexLatticeProd.fstUnitalHom G 1
  suffices h : f₁ = f₂ from DFunLike.congr_fun h p
  refine UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom
    (LexLatticeProd.isStrongOrderUnit_mk_of_pos isStrongOrderUnit_one_int zero_lt_one 0) ?_
  ext v
  rw [UnitIntervalPseudoMV.val_mapHom_apply, UnitIntervalPseudoMV.val_mapHom_apply]
  let x : Delta G := ⟨v⟩
  change Delta.isPerfect.universalGroupProj (deltaUnitLexIso G x.val.val) = x.fst
  rw [deltaUnitLexIso_val, IsPerfect.universalGroupProj_val, boolEquivUnitIntervalInt_val]
  rcases Delta.dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩
  · rw [Delta.isPerfect.toBoolHom_eq_false_iff.mpr (Delta.mem_radical_iff.mpr h0), h0]; rfl
  · rw [Delta.isPerfect.toBoolHom_eq_true_iff.mpr (Delta.mem_coradical_iff.mpr h1), h1]; rfl

/-- Canonical $\ell$-group isomorphism `G ≃+o deltaInvCarrier (Delta G) Delta.isPerfect` forming
the unit component of `abelianLGroupEquivPerfectCat`. -/
noncomputable def deltaUnitOrderIso (G : AbelianLGroupCat.{u}) :
    G ≃+o deltaInvCarrier (Delta G) Delta.isPerfect where
  toFun g := deltaInvCarrier.mk (deltaUnitLexIso G ⟨0, g⟩)
    (universalGroupProj_deltaUnitLexIso G ⟨0, g⟩)
  invFun k := ((deltaUnitLexIso G).symm k.val).snd
  left_inv g := by change ((deltaUnitLexIso G).symm (deltaUnitLexIso G ⟨0, g⟩)).snd = g; simp
  right_inv k := deltaInvCarrier.ext <| by
    let p := (deltaUnitLexIso G).symm k.val
    have hp : p.fst = 0 := by
      have heq := congrArg Delta.isPerfect.universalGroupProj
        ((deltaUnitLexIso G).apply_symm_apply k.val)
      rw [universalGroupProj_deltaUnitLexIso, k.prop] at heq; exact heq
    have hmk : (⟨0, p.snd⟩ : LexLatticeProd ℤ G) = p := LexLatticeProd.ext hp.symm rfl
    change deltaUnitLexIso G ⟨0, p.snd⟩ = k.val
    rw [hmk]; exact (deltaUnitLexIso G).apply_symm_apply k.val
  map_add' g₁ g₂ := deltaInvCarrier.ext <| by
    change deltaUnitLexIso G ⟨0, g₁ + g₂⟩ = deltaUnitLexIso G ⟨0, g₁⟩ + deltaUnitLexIso G ⟨0, g₂⟩
    rw [← map_add (deltaUnitLexIso G)]
    rfl
  map_le_map_iff' {g₁ g₂} := by
    change deltaUnitLexIso G ⟨0, g₁⟩ ≤ deltaUnitLexIso G ⟨0, g₂⟩ ↔ g₁ ≤ g₂
    rw [OrderIsoClass.map_le_map_iff (deltaUnitLexIso G), LexLatticeProd.le_iff]
    exact ⟨fun | Or.inl h => absurd h (lt_irrefl 0) | Or.inr ⟨_, h⟩ => h,
      fun h ↦ Or.inr ⟨rfl, h⟩⟩

/-- Naturality of `deltaUnitOrderIso` with respect to $\ell$-group morphisms `f : G ⟶ H`. -/
theorem deltaUnitOrderIso_naturality {G H : AbelianLGroupCat.{u}} (f : G ⟶ H) (g : G) :
    deltaUnitOrderIso H (f g) = deltaInvMap (deltaFunctor.map f) (deltaUnitOrderIso G g) := by
  let lexF : UnitalLatticeAddMonoidHom (LexLatticeProd ℤ G) (LexLatticeProd ℤ H) ⟨1, 0⟩ ⟨1, 0⟩ :=
    { toFun := fun p ↦ ⟨p.fst, f.hom p.snd⟩
      map_zero' := LexLatticeProd.ext rfl (map_zero f.hom)
      map_add' := fun _ _ ↦ LexLatticeProd.ext rfl (map_add f.hom _ _)
      map_sup' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.sup_of_lt hlt]
          exact (LexLatticeProd.sup_of_lt (p := ⟨p.fst, f.hom p.snd⟩)
            (q := ⟨q.fst, f.hom q.snd⟩) hlt).symm
        · cases p; cases q; dsimp only at heq; subst heq
          simp [LexLatticeProd.sup_same, map_sup f.hom]
        · rw [LexLatticeProd.sup_of_gt hgt]
          exact (LexLatticeProd.sup_of_gt (p := ⟨p.fst, f.hom p.snd⟩)
            (q := ⟨q.fst, f.hom q.snd⟩) hgt).symm
      map_inf' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.inf_of_lt hlt]
          exact (LexLatticeProd.inf_of_lt (p := ⟨p.fst, f.hom p.snd⟩)
            (q := ⟨q.fst, f.hom q.snd⟩) hlt).symm
        · cases p; cases q; dsimp only at heq; subst heq
          simp [LexLatticeProd.inf_same, map_inf f.hom]
        · rw [LexLatticeProd.inf_of_gt hgt]
          exact (LexLatticeProd.inf_of_gt (p := ⟨p.fst, f.hom p.snd⟩)
            (q := ⟨q.fst, f.hom q.snd⟩) hgt).symm
      map_unit' := LexLatticeProd.ext rfl (map_zero f.hom) }
  have hlex : (deltaUnitLexIso H).toUnitalLatticeAddMonoidHom.comp lexF =
      (mvUniversalGroupMap (Delta.map f.hom)).comp
        (deltaUnitLexIso G).toUnitalLatticeAddMonoidHom := by
    refine UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom
      (LexLatticeProd.isStrongOrderUnit_mk_of_pos isStrongOrderUnit_one_int zero_lt_one 0) ?_
    ext v
    rw [UnitIntervalPseudoMV.val_mapHom_apply, UnitIntervalPseudoMV.val_mapHom_apply,
      UnitalLatticeAddMonoidHom.comp_apply, UnitalLatticeAddMonoidHom.comp_apply]
    let x : Delta G := ⟨v⟩
    have hx1 : lexF v.val = (Delta.map f.hom x).val.val := rfl
    change deltaUnitLexIso H (lexF v.val) =
      mvUniversalGroupMap (Delta.map f.hom) (deltaUnitLexIso G x.val.val)
    rw [hx1, deltaUnitLexIso_val, deltaUnitLexIso_val, mvUniversalGroupMap_val]
  apply deltaInvCarrier.ext
  change deltaUnitLexIso H (lexF ⟨0, g⟩) =
    mvUniversalGroupMap (Delta.map f.hom) (deltaUnitLexIso G ⟨0, g⟩)
  exact DFunLike.congr_fun hlex ⟨0, g⟩

/-- Naturality of `IsPerfect.deltaEquiv` with respect to `φ : P ⟶ Q` in `PerfectCat`. -/
theorem deltaEquiv_naturality {P Q : PerfectCat.{u}} (φ : P ⟶ Q)
    (x : Delta (deltaInvCarrier P P.isPerfect)) :
    Q.isPerfect.deltaEquiv (Delta.map (deltaInvMap φ).hom x) =
      φ.hom (P.isPerfect.deltaEquiv x) := by
  apply EquivLike.injective (mvUniversalMVEquiv Q)
  apply UnitIntervalPseudoMV.ext
  rw [IsPerfect.mvUniversalMVEquiv_deltaEquiv, Delta.map_fst, Delta.map_snd]
  change x.fst • mvUniversalUnit Q + mvUniversalGroupMap φ.hom x.snd.val =
    (mvUniversalMVEquiv Q (φ.hom (P.isPerfect.deltaEquiv x))).val
  rw [← mvUniversalGroupMap_val φ.hom (P.isPerfect.deltaEquiv x),
    IsPerfect.mvUniversalMVEquiv_deltaEquiv, map_add, map_zsmul,
    (mvUniversalGroupMap φ.hom).map_unit]

end UnitAndCounit

/-- **Di Nola–Lettieri Equivalence**: the functor `Δ : Order.AbelianLGroupCat ⥤
MVAlgebra.PerfectCat` is an equivalence of categories with canonical `Classical.choose`-free
inverse `MVAlgebra.deltaInvFunctor`. -/
noncomputable def abelianLGroupEquivPerfectCat : AbelianLGroupCat.{u} ≌ PerfectCat.{u} where
  functor := deltaFunctor
  inverse := deltaInvFunctor
  unitIso := NatIso.ofComponents
    (fun G ↦ ⟨AbelianLGroupCat.ofHom (deltaUnitOrderIso G).toLatticeAddMonoidHom,
      AbelianLGroupCat.ofHom (deltaUnitOrderIso G).symm.toLatticeAddMonoidHom,
      AbelianLGroupCat.ext (deltaUnitOrderIso G).symm_apply_apply,
      AbelianLGroupCat.ext (deltaUnitOrderIso G).apply_symm_apply⟩)
    (fun f ↦ AbelianLGroupCat.ext (deltaUnitOrderIso_naturality f))
  counitIso := NatIso.ofComponents
    (fun P ↦ ⟨PerfectCat.ofHom P.isPerfect.deltaEquiv.toMVHom,
      PerfectCat.ofHom P.isPerfect.deltaEquiv.symm.toMVHom,
      PerfectCat.ext fun x ↦ P.isPerfect.deltaEquiv.symm_apply_apply x,
      PerfectCat.ext fun y ↦ P.isPerfect.deltaEquiv.apply_symm_apply y⟩)
    (fun φ ↦ PerfectCat.ext (deltaEquiv_naturality φ))
  functor_unitIso_comp G := PerfectCat.ext fun x ↦ by
    dsimp only [deltaFunctor] at x
    apply EquivLike.injective (mvUniversalMVEquiv (Delta G))
    apply UnitIntervalPseudoMV.ext
    change (mvUniversalMVEquiv (Delta G) (Delta.isPerfect.deltaEquiv
      (Delta.map (deltaUnitOrderIso G).toLatticeAddMonoidHom x))).val =
      (mvUniversalMVEquiv (Delta G) x).val
    rw [IsPerfect.mvUniversalMVEquiv_deltaEquiv, Delta.map_fst, Delta.map_snd]
    have hval : ((deltaUnitOrderIso G).toLatticeAddMonoidHom x.snd).val =
        deltaUnitLexIso G ⟨0, x.snd⟩ := rfl
    have hpair : x.fst • (⟨1, 0⟩ : LexLatticeProd ℤ G) + ⟨0, x.snd⟩ = x.val.val :=
      LexLatticeProd.ext (by simp; rfl) (by simp; rfl)
    rw [hval, ← deltaUnitLexIso_val, ← hpair, map_add, map_zsmul, (deltaUnitLexIso G).map_unit]

end CategoricalEquivalence

/-! ### Section 5: Concrete Witnesses (`ChangChain`, `ℤ`, `ℚ`, `PUnit`) -/

section Witnesses

/-- Canonical MV-algebra isomorphism `Delta ℤ ≃_MV ChangChain`. -/
def Delta.changChainEquiv : MVEquiv (Delta ℤ) ChangChain where
  toFun x := ⟨LexLatticeProd.orderAddEquivProdLex x.val.val,
    (LexLatticeProd.orderAddEquivProdLex.map_le_map_iff' (a := 0) (b := x.val.val)).mpr
      x.val.val_nonneg,
    (LexLatticeProd.orderAddEquivProdLex.map_le_map_iff' (a := x.val.val) (b := ⟨1, 0⟩)).mpr
      x.val.val_le_unit⟩
  invFun y := ⟨⟨LexLatticeProd.orderAddEquivProdLex.symm y.1,
    (LexLatticeProd.orderAddEquivProdLex.symm.map_le_map_iff' (a := 0) (b := y.1)).mpr y.2.1,
    (LexLatticeProd.orderAddEquivProdLex.symm.map_le_map_iff' (a := y.1)
      (b := changUnit)).mpr y.2.2⟩⟩
  left_inv x := Delta.ext (UnitIntervalPseudoMV.ext
    (LexLatticeProd.orderAddEquivProdLex.symm_apply_apply _))
  right_inv y := Subtype.ext (LexLatticeProd.orderAddEquivProdLex.apply_symm_apply _)
  map_mvZero' := Subtype.ext rfl
  map_mvNeg' x := Subtype.ext <| by
    rw [coe_mvNeg_icc]
    change LexLatticeProd.orderAddEquivProdLex (mvNeg x).val.val =
      changUnit - LexLatticeProd.orderAddEquivProdLex x.val.val
    rw [Delta.val_mvNeg]
    exact map_sub LexLatticeProd.orderAddEquivProdLex ⟨1, 0⟩ x.val.val
  map_mvAdd' x y := Subtype.ext <| by
    rw [coe_mvAdd_icc]
    change LexLatticeProd.orderAddEquivProdLex (mvAdd x y).val.val =
      (LexLatticeProd.orderAddEquivProdLex x.val.val +
        LexLatticeProd.orderAddEquivProdLex y.val.val) ⊓ changUnit
    rw [Delta.val_mvAdd]
    exact (map_inf LexLatticeProd.orderAddEquivProdLex (x.val.val + y.val.val) ⟨1, 0⟩).trans
      (by rw [map_add LexLatticeProd.orderAddEquivProdLex]; rfl)

/-- For any linearly ordered abelian group `G`, `Delta G` is an MV-chain. -/
theorem Delta.isMVChain_of_linearOrder {G : Type u}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : IsMVChain (Delta G) := by
  refine ⟨Delta.isPerfect.nontrivial, fun x y ↦ ?_⟩
  rw [Delta.mvLe_iff, Delta.mvLe_iff, LexLatticeProd.le_iff, LexLatticeProd.le_iff]
  rcases lt_trichotomy x.fst y.fst with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total x.snd y.snd with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

/-- Whenever `G` has a strictly positive element `0 < g`, `Delta G` is not simple. -/
theorem Delta.not_isSimple_of_pos {G : Type u} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {g : G} (hg : 0 < g) : ¬ IsSimple (Delta G) := by
  intro hsimp
  have harch := (isSimple_iff_isArchimedean_and_isChain (Delta G)).mp hsimp |>.1
  have hinf : IsInfinitesimal (Delta.ofZero hg.le) :=
    mem_radical_iff_isInfinitesimal.mp (Delta.mem_radical_iff.mpr rfl)
  have h0 := congrArg Delta.snd (harch hinf)
  exact hg.ne' h0

/-- Witness: `Delta ℤ` is a perfect MV-algebra. -/
theorem Delta.isPerfect_int : IsPerfect (Delta ℤ) := Delta.isPerfect

/-- Witness: `Delta ℤ` is not simple (non-Archimedean). -/
theorem Delta.not_isSimple_int : ¬ IsSimple (Delta ℤ) := Delta.not_isSimple_of_pos zero_lt_one

/-- Witness: `Delta ℚ` is a perfect MV-algebra. -/
theorem Delta.isPerfect_rat : IsPerfect (Delta ℚ) := Delta.isPerfect

/-- Witness: `Delta ℚ` is an MV-chain. -/
theorem Delta.isMVChain_rat : IsMVChain (Delta ℚ) := Delta.isMVChain_of_linearOrder

/-- Witness: `Delta ℚ` is not simple (non-Archimedean). -/
theorem Delta.not_isSimple_rat : ¬ IsSimple (Delta ℚ) := Delta.not_isSimple_of_pos zero_lt_one

/-- Witness: `Delta PUnit.{u + 1}` is MV-isomorphic to the two-element Boolean algebra `Bool`. -/
def Delta.punitEquivBool :
    @MVEquiv (Delta PUnit.{u + 1}) Bool _ (ofBooleanAlgebra Bool) :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  { toFun := fun x ↦ decide (x.fst ≠ 0)
    invFun := fun b ↦ if b then mvOne else mvZero
    left_inv := fun x ↦ by
      dsimp only
      rcases Delta.dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩
      · split_ifs with h
        · exfalso; exact absurd h (by rw [h0]; decide)
        · exact (Delta.ext_coords h0 (Subsingleton.elim _ _)).symm
      · split_ifs with h
        · exact (Delta.ext_coords (h1.trans Delta.mvOne_fst.symm) (Subsingleton.elim _ _)).symm
        · exfalso; exact h (by rw [h1]; decide)
    right_inv := fun b ↦ by cases b <;> decide
    map_mvZero' := by decide
    map_mvNeg' := fun x ↦ by
      rcases Delta.dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩ <;> simp_all [ofBooleanAlgebra_mvNeg]
    map_mvAdd' := fun x y ↦ by
      rcases Delta.dichotomy x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
        rcases Delta.dichotomy y with ⟨hy, _⟩ | ⟨hy, _⟩
      · have hx0 : x = mvZero := Delta.ext_coords hx (Subsingleton.elim _ _)
        have hy0 : y = mvZero := Delta.ext_coords hy (Subsingleton.elim _ _)
        subst hx0; subst hy0; simp [ofBooleanAlgebra_mvAdd]
      · have hx0 : x = mvZero := Delta.ext_coords hx (Subsingleton.elim _ _)
        have hy1 : y = mvOne := Delta.ext_coords (hy.trans Delta.mvOne_fst.symm)
          (Subsingleton.elim _ _)
        subst hx0; subst hy1; simp [ofBooleanAlgebra_mvAdd]
      · have hx1 : x = mvOne := Delta.ext_coords (hx.trans Delta.mvOne_fst.symm)
          (Subsingleton.elim _ _)
        have hy0 : y = mvZero := Delta.ext_coords hy (Subsingleton.elim _ _)
        subst hx1; subst hy0; simp [ofBooleanAlgebra_mvAdd]
      · have hx1 : x = mvOne := Delta.ext_coords (hx.trans Delta.mvOne_fst.symm)
          (Subsingleton.elim _ _)
        have hy1 : y = mvOne := Delta.ext_coords (hy.trans Delta.mvOne_fst.symm)
          (Subsingleton.elim _ _)
        subst hx1; subst hy1; simp [ofBooleanAlgebra_mvAdd] }

/-- Witness: `Delta PUnit.{u + 1}` is simple (`≃ Bool`). -/
theorem Delta.isSimple_punit : IsSimple (Delta PUnit.{u + 1}) := by
  rw [isSimple_iff_isArchimedean_and_isChain]
  refine ⟨fun x hx ↦ ?_, Delta.isMVChain_of_linearOrder⟩
  rcases Delta.dichotomy x with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact Delta.ext_coords h0 (Subsingleton.elim _ _)
  · exfalso
    have hrad : x ∈ radical (Delta PUnit.{u + 1}) := mem_radical_iff_isInfinitesimal.mpr hx
    rw [Delta.mem_radical_iff] at hrad
    omega

end Witnesses

end MVAlgebra
