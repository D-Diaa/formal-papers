module

public import PaperLib.CategoryTheory.Presentable.OmegaCocontinuous
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Adámek's Initial Algebra Theorem via $\omega$-Chains

We construct the initial $\omega$-chain `adamekOmegaChain F : ℕ ⥤ C` of an endofunctor
`F : C ⥤ C` on a category `C` with an initial object `⊥_ C`, prove Adámek's initial algebra
theorem when `C` has sequential colimits preserved by `F`, establish Lambek's lemma that the
structure morphism of any initial `F`-algebra is an isomorphism, specialize to
`OmegaCocontFunctor.{w', w} C C`, and exhibit concrete `Type u` witnesses for natural numbers
(`1 + X`) and lists (`1 + A × X`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.adamekOmegaChainObj`, `adamekOmegaChainStep`, `adamekOmegaChainMap`,
  `adamekOmegaChain`: the initial $\omega$-chain $0 \to F(0) \to F^2(0) \to \cdots$.
- `CategoryTheory.adamekShiftNatTrans`, `adamekShiftCocone`, `adamekInitialCocone`,
  `isColimitAdamekInitialCocone`: the shifted chain and colimit cocone.
- `CategoryTheory.adamekAlgebra`, `isInitialAdamekAlgebra`: Adámek's initial algebra theorem.
- `CategoryTheory.lambekInv`, `isIso_str_of_isInitial`, `lambekIso`,
  `isIso_adamekAlgebra_str`, `adamekAlgebraIso`: Lambek's lemma and structure isomorphism.
- `CategoryTheory.OmegaCocontFunctor.adamekAlgebra`,
  `OmegaCocontFunctor.isInitialAdamekAlgebra`, `OmegaCocontFunctor.isIso_adamekAlgebra_str`,
  `OmegaCocontFunctor.adamekAlgebraIso`: specialization to $\omega$-cocontinuous endofunctors.
- `CategoryTheory.OmegaCocontFunctor.natStepFunctor`, `natStepAdamekAlgebra`,
  `uliftNatAlgebra`, `natStepAdamekAlgebraIsoULiftNat`, `listStepFunctor`,
  `listStepAdamekAlgebra`, `uliftListAlgebra`, `listStepAdamekAlgebraIsoULiftList`:
  concrete `Type u` witnesses.
-/

public section

namespace CategoryTheory

open Limits ConcreteCategory

universe w' w v₁ u₁ u

section OmegaChain

variable {C : Type u₁} [Category.{v₁} C]

/-- Object at stage `n : ℕ` of the initial $\omega$-chain of an endofunctor `F : C ⥤ C`,
defined recursively by `0 ↦ ⊥_ C` and `n + 1 ↦ F.obj (adamekOmegaChainObj F n)`. -/
@[expose] noncomputable def adamekOmegaChainObj (F : C ⥤ C) [HasInitial C] : ℕ → C
  | 0 => ⊥_ C
  | n + 1 => F.obj (adamekOmegaChainObj F n)

@[simp] theorem adamekOmegaChainObj_zero (F : C ⥤ C) [HasInitial C] :
    adamekOmegaChainObj F 0 = ⊥_ C := rfl

@[simp] theorem adamekOmegaChainObj_succ (F : C ⥤ C) [HasInitial C] (n : ℕ) :
    adamekOmegaChainObj F (n + 1) = F.obj (adamekOmegaChainObj F n) := rfl

/-- Connecting step morphism `adamekOmegaChainObj F n ⟶ adamekOmegaChainObj F (n + 1)` at stage
`n : ℕ`, starting with `initial.to (F.obj (⊥_ C))` at `0` and iterating `F.map`. -/
@[expose] noncomputable def adamekOmegaChainStep (F : C ⥤ C) [HasInitial C] :
    (n : ℕ) → adamekOmegaChainObj F n ⟶ adamekOmegaChainObj F (n + 1)
  | 0 => initial.to (F.obj (⊥_ C))
  | n + 1 => F.map (adamekOmegaChainStep F n)

@[simp] theorem adamekOmegaChainStep_zero (F : C ⥤ C) [HasInitial C] :
    adamekOmegaChainStep F 0 = initial.to (F.obj (⊥_ C)) := rfl

@[simp] theorem adamekOmegaChainStep_succ (F : C ⥤ C) [HasInitial C] (n : ℕ) :
    adamekOmegaChainStep F (n + 1) = F.map (adamekOmegaChainStep F n) := rfl

/-- Transition morphism `adamekOmegaChainObj F m ⟶ adamekOmegaChainObj F n` for `m ≤ n`,
constructed by `Nat.leRec` composition of the connecting step morphisms. -/
@[expose] noncomputable def adamekOmegaChainMap (F : C ⥤ C) [HasInitial C] {m n : ℕ}
    (h : m ≤ n) : adamekOmegaChainObj F m ⟶ adamekOmegaChainObj F n :=
  Nat.leRec (motive := fun k _ ↦ adamekOmegaChainObj F m ⟶ adamekOmegaChainObj F k)
    (𝟙 (adamekOmegaChainObj F m)) (fun {k} _ ih ↦ ih ≫ adamekOmegaChainStep F k) h

/-- Definitional unfolding of `adamekOmegaChainMap`. -/
theorem adamekOmegaChainMap_def (F : C ⥤ C) [HasInitial C] {m n : ℕ} (h : m ≤ n) :
    adamekOmegaChainMap F h =
      Nat.leRec (motive := fun k _ ↦ adamekOmegaChainObj F m ⟶ adamekOmegaChainObj F k)
        (𝟙 (adamekOmegaChainObj F m)) (fun {k} _ ih ↦ ih ≫ adamekOmegaChainStep F k) h := rfl

@[simp] theorem adamekOmegaChainMap_refl (F : C ⥤ C) [HasInitial C] (m : ℕ) (h : m ≤ m) :
    adamekOmegaChainMap F h = 𝟙 (adamekOmegaChainObj F m) :=
  Nat.leRec_self _ _

theorem adamekOmegaChainMap_le_succ (F : C ⥤ C) [HasInitial C] {m k : ℕ} (h : m ≤ k) :
    adamekOmegaChainMap F (Nat.le_succ_of_le h) =
      adamekOmegaChainMap F h ≫ adamekOmegaChainStep F k :=
  Nat.leRec_succ _ _ h

@[simp] theorem adamekOmegaChainMap_succ_self (F : C ⥤ C) [HasInitial C] (n : ℕ) :
    adamekOmegaChainMap F (Nat.le_succ n) = adamekOmegaChainStep F n := by
  rw [adamekOmegaChainMap, Nat.leRec_succ', Category.id_comp]

theorem adamekOmegaChainMap_comp (F : C ⥤ C) [HasInitial C] {m k n : ℕ}
    (h₁ : m ≤ k) (h₂ : k ≤ n) :
    adamekOmegaChainMap F (h₁.trans h₂) =
      adamekOmegaChainMap F h₁ ≫ adamekOmegaChainMap F h₂ :=
  Nat.leRec (motive := fun l h₂' ↦
      adamekOmegaChainMap F (h₁.trans h₂') =
        adamekOmegaChainMap F h₁ ≫ adamekOmegaChainMap F h₂')
    (by rw [adamekOmegaChainMap_refl, Category.comp_id])
    (fun {l} h₂' ih ↦
      (adamekOmegaChainMap_le_succ F (h₁.trans h₂')).trans
        ((congrArg (· ≫ adamekOmegaChainStep F l) ih).trans
          ((Category.assoc _ _ _).trans
            (congrArg (adamekOmegaChainMap F h₁ ≫ ·)
              (adamekOmegaChainMap_le_succ F h₂').symm))))
    h₂

@[simp] theorem adamekOmegaChainMap_zero (F : C ⥤ C) [HasInitial C] {n : ℕ} (h : 0 ≤ n) :
    adamekOmegaChainMap F h = initial.to (adamekOmegaChainObj F n) :=
  initial.hom_ext _ _

theorem adamekOmegaChainMap_succ (F : C ⥤ C) [HasInitial C] {m n : ℕ} (h : m ≤ n) :
    adamekOmegaChainMap F (Nat.succ_le_succ h) = F.map (adamekOmegaChainMap F h) :=
  Nat.leRec (motive := fun l h' ↦
      adamekOmegaChainMap F (Nat.succ_le_succ h') = F.map (adamekOmegaChainMap F h'))
    (by
      rw [adamekOmegaChainMap_refl, adamekOmegaChainMap_refl, Functor.map_id]
      simp only [adamekOmegaChainObj_succ])
    (fun {l} h' ih ↦
      (adamekOmegaChainMap_le_succ F (Nat.succ_le_succ h')).trans
        ((congrArg (· ≫ adamekOmegaChainStep F (l + 1)) ih).trans
          ((F.map_comp _ _).symm.trans
            (congrArg F.map (adamekOmegaChainMap_le_succ F h').symm))))
    h

/-- The initial $\omega$-chain functor `ℕ ⥤ C` associated to an endofunctor `F : C ⥤ C` on a
category `C` with an initial object. -/
@[expose] noncomputable def adamekOmegaChain (F : C ⥤ C) [HasInitial C] : ℕ ⥤ C where
  obj := adamekOmegaChainObj F
  map f := adamekOmegaChainMap F f.le
  map_id n := adamekOmegaChainMap_refl F n (le_refl n)
  map_comp f g := adamekOmegaChainMap_comp F f.le g.le

/-- Definitional unfolding of `adamekOmegaChain`. -/
theorem adamekOmegaChain_def (F : C ⥤ C) [HasInitial C] :
    adamekOmegaChain F =
      { obj := adamekOmegaChainObj F
        map := fun f ↦ adamekOmegaChainMap F f.le
        map_id := fun n ↦ adamekOmegaChainMap_refl F n (le_refl n)
        map_comp := fun f g ↦ adamekOmegaChainMap_comp F f.le g.le } := rfl

@[simp] theorem adamekOmegaChain_obj (F : C ⥤ C) [HasInitial C] (n : ℕ) :
    (adamekOmegaChain F).obj n = adamekOmegaChainObj F n := rfl

@[simp] theorem adamekOmegaChain_map (F : C ⥤ C) [HasInitial C] {m n : ℕ} (f : m ⟶ n) :
    (adamekOmegaChain F).map f = adamekOmegaChainMap F f.le := rfl

@[simp] theorem adamekOmegaChain_map_homOfLE (F : C ⥤ C) [HasInitial C] {m n : ℕ} (h : m ≤ n) :
    (adamekOmegaChain F).map (homOfLE h) = adamekOmegaChainMap F h := rfl

theorem adamekOmegaChain_map_succ (F : C ⥤ C) [HasInitial C] {m n : ℕ} (h : m ≤ n) :
    (adamekOmegaChain F).map (homOfLE (Nat.succ_le_succ h)) =
      F.map ((adamekOmegaChain F).map (homOfLE h)) :=
  adamekOmegaChainMap_succ F h

/-- Canonical natural transformation `adamekOmegaChain F ⟶ adamekOmegaChain F ⋙ F` given at
stage `n : ℕ` by the connecting morphism `adamekOmegaChainStep F n`. -/
@[expose] noncomputable def adamekShiftNatTrans (F : C ⥤ C) [HasInitial C] :
    adamekOmegaChain F ⟶ adamekOmegaChain F ⋙ F where
  app := adamekOmegaChainStep F
  naturality m n f := by
    have h1 : adamekOmegaChainMap F f.le ≫ adamekOmegaChainStep F n =
        adamekOmegaChainMap F (f.le.trans (Nat.le_succ n)) :=
      (congrArg (adamekOmegaChainMap F f.le ≫ ·)
        (adamekOmegaChainMap_succ_self F n).symm).trans
        (adamekOmegaChainMap_comp F f.le (Nat.le_succ n)).symm
    have h2 : adamekOmegaChainStep F m ≫ F.map (adamekOmegaChainMap F f.le) =
        adamekOmegaChainMap F ((Nat.le_succ m).trans (Nat.succ_le_succ f.le)) :=
      (congrArg₂ (· ≫ ·) (adamekOmegaChainMap_succ_self F m).symm
        (adamekOmegaChainMap_succ F f.le).symm).trans
        (adamekOmegaChainMap_comp F (Nat.le_succ m) (Nat.succ_le_succ f.le)).symm
    exact h1.trans h2.symm

/-- Definitional unfolding of `adamekShiftNatTrans`. -/
theorem adamekShiftNatTrans_def (F : C ⥤ C) [HasInitial C] :
    adamekShiftNatTrans F =
      { app := adamekOmegaChainStep F
        naturality := (adamekShiftNatTrans F).naturality } := rfl

@[simp] theorem adamekShiftNatTrans_app (F : C ⥤ C) [HasInitial C] (n : ℕ) :
    (adamekShiftNatTrans F).app n = adamekOmegaChainStep F n := rfl

/-- Given any cocone `c` over `adamekOmegaChain F`, the shifted cocone over
`adamekOmegaChain F ⋙ F` with vertex `c.pt` and `n`-th leg `c.ι.app (n + 1)`. -/
@[expose] noncomputable def adamekShiftCocone (F : C ⥤ C) [HasInitial C]
    (c : Cocone (adamekOmegaChain F)) : Cocone (adamekOmegaChain F ⋙ F) where
  pt := c.pt
  ι :=
    { app := fun n ↦ c.ι.app (n + 1)
      naturality := fun m n f ↦ by
        have hw : adamekOmegaChainMap F (Nat.succ_le_succ f.le) ≫ c.ι.app (n + 1) =
            c.ι.app (m + 1) := c.w (homOfLE (Nat.succ_le_succ f.le))
        have hstep : F.map (adamekOmegaChainMap F f.le) ≫ c.ι.app (n + 1) =
            c.ι.app (m + 1) :=
          (congrArg (· ≫ c.ι.app (n + 1)) (adamekOmegaChainMap_succ F f.le).symm).trans hw
        exact hstep.trans (Category.comp_id (c.ι.app (m + 1))).symm }

/-- Definitional unfolding of `adamekShiftCocone`. -/
theorem adamekShiftCocone_def (F : C ⥤ C) [HasInitial C] (c : Cocone (adamekOmegaChain F)) :
    adamekShiftCocone F c =
      { pt := c.pt
        ι := { app := fun n ↦ c.ι.app (n + 1), naturality :=
          (adamekShiftCocone F c).ι.naturality } } :=
  rfl

@[simp] theorem adamekShiftCocone_pt (F : C ⥤ C) [HasInitial C] (c : Cocone (adamekOmegaChain F)) :
    (adamekShiftCocone F c).pt = c.pt := rfl

@[simp] theorem adamekShiftCocone_ι_app (F : C ⥤ C) [HasInitial C]
    (c : Cocone (adamekOmegaChain F)) (n : ℕ) :
    (adamekShiftCocone F c).ι.app n = c.ι.app (n + 1) := rfl

/-- The chosen colimit cocone of `adamekOmegaChain F` when `C` has `ℕ`-indexed colimits. -/
@[expose] noncomputable def adamekInitialCocone (F : C ⥤ C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : Cocone (adamekOmegaChain F) :=
  colimit.cocone (adamekOmegaChain F)

/-- Definitional unfolding of `adamekInitialCocone`. -/
theorem adamekInitialCocone_def (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C] :
    adamekInitialCocone F = colimit.cocone (adamekOmegaChain F) := rfl

@[simp] theorem adamekInitialCocone_pt (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C] :
    (adamekInitialCocone F).pt = colimit (adamekOmegaChain F) := rfl

@[simp] theorem adamekInitialCocone_ι_app (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    (n : ℕ) : (adamekInitialCocone F).ι.app n = colimit.ι (adamekOmegaChain F) n := rfl

/-- `adamekInitialCocone F` is a colimit cocone. -/
@[expose]
noncomputable def isColimitAdamekInitialCocone (F : C ⥤ C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : IsColimit (adamekInitialCocone F) :=
  colimit.isColimit (adamekOmegaChain F)

end OmegaChain

section AdamekInitialAlgebra

variable {C : Type u₁} [Category.{v₁} C]

/-- Adámek's algebra on the colimit of the initial $\omega$-chain of `F`, with structure morphism
induced by the colimit property of `F.mapCocone (adamekInitialCocone F)` into the shifted
cocone. -/
@[expose] noncomputable def adamekAlgebra (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] : Endofunctor.Algebra F where
  a := (adamekInitialCocone F).pt
  str := (isColimitOfPreserves F (isColimitAdamekInitialCocone F)).desc
    (adamekShiftCocone F (adamekInitialCocone F))

/-- Definitional unfolding of `adamekAlgebra`. -/
theorem adamekAlgebra_def (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] :
    adamekAlgebra F =
      { a := (adamekInitialCocone F).pt
        str := (isColimitOfPreserves F (isColimitAdamekInitialCocone F)).desc
          (adamekShiftCocone F (adamekInitialCocone F)) } := rfl

@[simp] theorem adamekAlgebra_a (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] :
    (adamekAlgebra F).a = (adamekInitialCocone F).pt := rfl

@[reassoc] theorem adamekAlgebra_str_fac (F : C ⥤ C) [HasInitial C]
    [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ F] (n : ℕ) :
    F.map ((adamekInitialCocone F).ι.app n) ≫ (adamekAlgebra F).str =
      (adamekInitialCocone F).ι.app (n + 1) :=
  (isColimitOfPreserves F (isColimitAdamekInitialCocone F)).fac
    (adamekShiftCocone F (adamekInitialCocone F)) n

private noncomputable def adamekAlgebraCoconeApp (F : C ⥤ C) [HasInitial C]
    (B : Endofunctor.Algebra F) : (n : ℕ) → adamekOmegaChainObj F n ⟶ B.a
  | 0 => initial.to B.a
  | n + 1 => F.map (adamekAlgebraCoconeApp F B n) ≫ B.str

private lemma adamekOmegaChainStep_comp_coconeApp (F : C ⥤ C) [HasInitial C]
    (B : Endofunctor.Algebra F) (n : ℕ) :
    adamekOmegaChainStep F n ≫ adamekAlgebraCoconeApp F B (n + 1) =
      adamekAlgebraCoconeApp F B n := by
  induction n with
  | zero =>
    exact initial.hom_ext _ _
  | succ n ih =>
    exact (Category.assoc (F.map (adamekOmegaChainStep F n))
      (F.map (adamekAlgebraCoconeApp F B (n + 1))) B.str).symm.trans
      (congrArg (· ≫ B.str) ((F.map_comp _ _).symm.trans (congrArg F.map ih)))

private lemma adamekOmegaChainMap_comp_coconeApp (F : C ⥤ C) [HasInitial C]
    (B : Endofunctor.Algebra F) {m n : ℕ} (h : m ≤ n) :
    adamekOmegaChainMap F h ≫ adamekAlgebraCoconeApp F B n =
      adamekAlgebraCoconeApp F B m :=
  Nat.leRec (motive := fun l h' ↦
      adamekOmegaChainMap F h' ≫ adamekAlgebraCoconeApp F B l =
        adamekAlgebraCoconeApp F B m)
    (by rw [adamekOmegaChainMap_refl, Category.id_comp])
    (fun {l} _ ih ↦
      (congrArg (· ≫ adamekAlgebraCoconeApp F B (l + 1))
        (adamekOmegaChainMap_le_succ F _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (adamekOmegaChainMap F _ ≫ ·)
            (adamekOmegaChainStep_comp_coconeApp F B l)).trans ih)))
    h

private noncomputable def adamekAlgebraCocone (F : C ⥤ C) [HasInitial C]
    (B : Endofunctor.Algebra F) : Cocone (adamekOmegaChain F) where
  pt := B.a
  ι :=
    { app := adamekAlgebraCoconeApp F B
      naturality := fun m _ f ↦
        (adamekOmegaChainMap_comp_coconeApp F B f.le).trans
          (Category.comp_id (adamekAlgebraCoconeApp F B m)).symm }

private lemma adamekAlgebra_hom_comm (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] (B : Endofunctor.Algebra F) :
    F.map ((isColimitAdamekInitialCocone F).desc (adamekAlgebraCocone F B)) ≫ B.str =
      (adamekAlgebra F).str ≫
        (isColimitAdamekInitialCocone F).desc (adamekAlgebraCocone F B) := by
  have hcF := isColimitOfPreserves F (isColimitAdamekInitialCocone F)
  let c := adamekInitialCocone F
  let ι (k : ℕ) : adamekOmegaChainObj F k ⟶ c.pt := c.ι.app k
  let ιSucc (k : ℕ) : F.obj (adamekOmegaChainObj F k) ⟶ c.pt := c.ι.app (k + 1)
  let str : F.obj c.pt ⟶ c.pt := (adamekAlgebra F).str
  let u : c.pt ⟶ B.a := (isColimitAdamekInitialCocone F).desc (adamekAlgebraCocone F B)
  apply hcF.hom_ext
  intro n
  have hfac0 : ι n ≫ u = adamekAlgebraCoconeApp F B n :=
    (isColimitAdamekInitialCocone F).fac (adamekAlgebraCocone F B) n
  have hfac1 : ιSucc n ≫ u = F.map (adamekAlgebraCoconeApp F B n) ≫ B.str :=
    (isColimitAdamekInitialCocone F).fac (adamekAlgebraCocone F B) (n + 1)
  have hstr : F.map (ι n) ≫ str = ιSucc n :=
    adamekAlgebra_str_fac F n
  have hlhs : F.map (ι n) ≫ (F.map u ≫ B.str) =
      F.map (adamekAlgebraCoconeApp F B n) ≫ B.str := by
    rw [← Category.assoc, ← F.map_comp, hfac0]
  have hrhs : F.map (ι n) ≫ (str ≫ u) =
      F.map (adamekAlgebraCoconeApp F B n) ≫ B.str := by
    rw [← Category.assoc, hstr, hfac1]
  exact hlhs.trans hrhs.symm

/-- **Adámek's Initial Algebra Theorem**: if `C` has an initial object and `ℕ`-indexed colimits
preserved by `F : C ⥤ C`, then `adamekAlgebra F` is an initial object in `Endofunctor.Algebra F`. -/
noncomputable def isInitialAdamekAlgebra (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] : Limits.IsInitial (adamekAlgebra F) :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := (isColimitAdamekInitialCocone F).desc (adamekAlgebraCocone F B)
        h := adamekAlgebra_hom_comm F B })
    (fun B g ↦ by
      ext
      let c := adamekInitialCocone F
      let ι (k : ℕ) : adamekOmegaChainObj F k ⟶ c.pt := c.ι.app k
      let ιSucc (k : ℕ) : F.obj (adamekOmegaChainObj F k) ⟶ c.pt := c.ι.app (k + 1)
      let str : F.obj c.pt ⟶ c.pt := (adamekAlgebra F).str
      let gf : c.pt ⟶ B.a := g.f
      apply (isColimitAdamekInitialCocone F).hom_ext
      intro n
      have hfac : ι n ≫
          (isColimitAdamekInitialCocone F).desc (adamekAlgebraCocone F B) =
          adamekAlgebraCoconeApp F B n :=
        (isColimitAdamekInitialCocone F).fac (adamekAlgebraCocone F B) n
      suffices h : ι n ≫ gf = adamekAlgebraCoconeApp F B n from h.trans hfac.symm
      induction n with
      | zero =>
        exact initial.hom_ext _ _
      | succ n ih =>
        have hstr : F.map (ι n) ≫ str = ιSucc n :=
          adamekAlgebra_str_fac F n
        have gh : F.map gf ≫ B.str = str ≫ gf := g.h
        have hstep : ιSucc n ≫ gf =
            F.map (adamekAlgebraCoconeApp F B n) ≫ B.str := by
          rw [← hstr, Category.assoc, ← gh, ← Category.assoc, ← F.map_comp,
            ih ((isColimitAdamekInitialCocone F).fac (adamekAlgebraCocone F B) n)]
        exact hstep)

theorem isInitialAdamekAlgebra_to_f_ι_zero (F : C ⥤ C) [HasInitial C]
    [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ F] (B : Endofunctor.Algebra F) :
    (adamekInitialCocone F).ι.app 0 ≫ ((isInitialAdamekAlgebra F).to B).f = initial.to B.a :=
  initial.hom_ext _ _

theorem isInitialAdamekAlgebra_to_f_ι_succ (F : C ⥤ C) [HasInitial C]
    [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ F] (B : Endofunctor.Algebra F) (n : ℕ) :
    (adamekInitialCocone F).ι.app (n + 1) ≫ ((isInitialAdamekAlgebra F).to B).f =
      F.map ((adamekInitialCocone F).ι.app n ≫ ((isInitialAdamekAlgebra F).to B).f) ≫ B.str := by
  let c := adamekInitialCocone F
  let ι (k : ℕ) : adamekOmegaChainObj F k ⟶ c.pt := c.ι.app k
  let ιSucc (k : ℕ) : F.obj (adamekOmegaChainObj F k) ⟶ c.pt := c.ι.app (k + 1)
  let str : F.obj c.pt ⟶ c.pt := (adamekAlgebra F).str
  let u : c.pt ⟶ B.a := ((isInitialAdamekAlgebra F).to B).f
  have hstr : F.map (ι n) ≫ str = ιSucc n :=
    adamekAlgebra_str_fac F n
  have uh : F.map u ≫ B.str = str ≫ u :=
    ((isInitialAdamekAlgebra F).to B).h
  have hstep : ιSucc n ≫ u = F.map (ι n ≫ u) ≫ B.str := by
    rw [← hstr, Category.assoc, ← uh, ← Category.assoc, ← F.map_comp]
  exact hstep

end AdamekInitialAlgebra

section Lambek

variable {C : Type u₁} [Category.{v₁} C]

/-- The canonical inverse `A.a ⟶ F.obj A.a` of the structure morphism of an initial
`F`-algebra `A`, obtained by initiality into `⟨F.obj A.a, F.map A.str⟩`. -/
@[expose] def lambekInv {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    A.a ⟶ F.obj A.a :=
  Endofunctor.Algebra.Initial.strInv hA

/-- Definitional unfolding of `lambekInv`. -/
theorem lambekInv_def {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    lambekInv hA = (hA.to ⟨F.obj A.a, F.map A.str⟩).f := rfl

@[simp, reassoc] theorem lambekInv_comp_str {F : C ⥤ C} {A : Endofunctor.Algebra F}
    (hA : Limits.IsInitial A) : lambekInv hA ≫ A.str = 𝟙 A.a :=
  Endofunctor.Algebra.Initial.left_inv hA

@[simp, reassoc] theorem str_comp_lambekInv {F : C ⥤ C} {A : Endofunctor.Algebra F}
    (hA : Limits.IsInitial A) : A.str ≫ lambekInv hA = 𝟙 (F.obj A.a) :=
  Endofunctor.Algebra.Initial.right_inv hA

/-- **Lambek's Lemma**: the structure morphism `A.str : F.obj A.a ⟶ A.a` of any initial
`F`-algebra `A` is an isomorphism in `C`. -/
theorem isIso_str_of_isInitial {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    IsIso A.str :=
  Endofunctor.Algebra.Initial.str_isIso hA

/-- Lambek's isomorphism `F.obj A.a ≅ A.a` for any initial `F`-algebra `A`. -/
@[expose] def lambekIso {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    F.obj A.a ≅ A.a where
  hom := A.str
  inv := lambekInv hA
  hom_inv_id := str_comp_lambekInv hA
  inv_hom_id := lambekInv_comp_str hA

/-- Definitional unfolding of `lambekIso`. -/
theorem lambekIso_def {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    lambekIso hA = ⟨A.str, lambekInv hA, str_comp_lambekInv hA, lambekInv_comp_str hA⟩ := rfl

@[simp] theorem lambekIso_hom {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    (lambekIso hA).hom = A.str := rfl

@[simp] theorem lambekIso_inv {F : C ⥤ C} {A : Endofunctor.Algebra F} (hA : Limits.IsInitial A) :
    (lambekIso hA).inv = lambekInv hA := rfl

/-- The structure morphism of Adámek's initial algebra is an isomorphism. -/
theorem isIso_adamekAlgebra_str (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] : IsIso (adamekAlgebra F).str :=
  isIso_str_of_isInitial (isInitialAdamekAlgebra F)

/-- Canonical Lambek isomorphism `F.obj (adamekAlgebra F).a ≅ (adamekAlgebra F).a`. -/
@[expose] noncomputable def adamekAlgebraIso (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] : F.obj (adamekAlgebra F).a ≅ (adamekAlgebra F).a :=
  lambekIso (isInitialAdamekAlgebra F)

/-- Definitional unfolding of `adamekAlgebraIso`. -/
theorem adamekAlgebraIso_def (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] :
    adamekAlgebraIso F = lambekIso (isInitialAdamekAlgebra F) := rfl

@[simp] theorem adamekAlgebraIso_hom (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] : (adamekAlgebraIso F).hom = (adamekAlgebra F).str := rfl

@[simp] theorem adamekAlgebraIso_inv (F : C ⥤ C) [HasInitial C] [HasColimitsOfShape ℕ C]
    [PreservesColimitsOfShape ℕ F] :
    (adamekAlgebraIso F).inv = lambekInv (isInitialAdamekAlgebra F) := rfl

end Lambek

namespace OmegaCocontFunctor

section OmegaCocontSpecialization

variable {C : Type u₁} [Category.{v₁} C]

/-- Adámek's initial algebra for an $\omega$-cocontinuous endofunctor
`F : OmegaCocontFunctor.{w', w} C C`, inferring sequential colimit preservation automatically. -/
@[expose] noncomputable def adamekAlgebra (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : Endofunctor.Algebra F.toFunctor :=
  have := F.preservesColimitsOfShape_nat
  CategoryTheory.adamekAlgebra F.toFunctor

/-- Definitional unfolding of `OmegaCocontFunctor.adamekAlgebra`. -/
theorem adamekAlgebra_def (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] :
    F.adamekAlgebra =
      (have := F.preservesColimitsOfShape_nat; CategoryTheory.adamekAlgebra F.toFunctor) := rfl

/-- Initiality of `F.adamekAlgebra` for every $\omega$-cocontinuous endofunctor `F`. -/
noncomputable def isInitialAdamekAlgebra (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : Limits.IsInitial F.adamekAlgebra :=
  have := F.preservesColimitsOfShape_nat
  CategoryTheory.isInitialAdamekAlgebra F.toFunctor

/-- The structure map of `F.adamekAlgebra` is an isomorphism for every $\omega$-cocontinuous
endofunctor `F`. -/
theorem isIso_adamekAlgebra_str (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : IsIso F.adamekAlgebra.str :=
  isIso_str_of_isInitial F.isInitialAdamekAlgebra

/-- Lambek isomorphism `F.obj F.adamekAlgebra.a ≅ F.adamekAlgebra.a` for an
$\omega$-cocontinuous endofunctor `F`. -/
@[expose] noncomputable def adamekAlgebraIso (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : F.obj F.adamekAlgebra.a ≅ F.adamekAlgebra.a :=
  lambekIso F.isInitialAdamekAlgebra

/-- Definitional unfolding of `OmegaCocontFunctor.adamekAlgebraIso`. -/
theorem adamekAlgebraIso_def (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] :
    F.adamekAlgebraIso = lambekIso F.isInitialAdamekAlgebra := rfl

@[simp] theorem adamekAlgebraIso_hom (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] : F.adamekAlgebraIso.hom = F.adamekAlgebra.str := rfl

@[simp] theorem adamekAlgebraIso_inv (F : OmegaCocontFunctor.{w', w} C C) [HasInitial C]
    [HasColimitsOfShape ℕ C] :
    F.adamekAlgebraIso.inv = lambekInv F.isInitialAdamekAlgebra := rfl

end OmegaCocontSpecialization

section TypeWitnesses

/-- The polynomial endofunctor `X ↦ 1 + X` on `Type u` as an `OmegaCocontFunctor`. -/
@[expose] def natStepFunctor : OmegaCocontFunctor.{u, u} (Type u) (Type u) :=
  sumType (oneType (Type u)) (id (Type u))

/-- Definitional unfolding of `natStepFunctor`. -/
theorem natStepFunctor_def :
    natStepFunctor.{u} = sumType (oneType (Type u)) (id (Type u)) := rfl

@[simp] theorem natStepFunctor_obj (X : Type u) :
    natStepFunctor.{u}.obj X = (PUnit.{u + 1} ⊕ X) := rfl

/-- Adámek's initial algebra for `X ↦ 1 + X` on `Type u`. -/
@[expose] noncomputable def natStepAdamekAlgebra :
    Endofunctor.Algebra natStepFunctor.{u}.toFunctor :=
  natStepFunctor.{u}.adamekAlgebra

/-- Definitional unfolding of `natStepAdamekAlgebra`. -/
theorem natStepAdamekAlgebra_def :
    natStepAdamekAlgebra.{u} = natStepFunctor.{u}.adamekAlgebra := rfl

/-- Initiality witness for `natStepAdamekAlgebra`. -/
@[expose]
noncomputable def isInitialNatStepAdamekAlgebra :
    Limits.IsInitial natStepAdamekAlgebra.{u} :=
  natStepFunctor.{u}.isInitialAdamekAlgebra

/-- Structure-isomorphism witness for `natStepAdamekAlgebra`. -/
theorem isIso_natStepAdamekAlgebra_str : IsIso natStepAdamekAlgebra.{u}.str :=
  natStepFunctor.{u}.isIso_adamekAlgebra_str

/-- The canonical Peano algebra on `ULift.{u} ℕ` for `X ↦ 1 + X`. -/
@[expose] def uliftNatAlgebra : Endofunctor.Algebra natStepFunctor.{u}.toFunctor where
  a := ULift.{u} ℕ
  str := ↾fun z ↦ match z with
    | Sum.inl _ => ULift.up 0
    | Sum.inr n => ULift.up (n.down + 1)

/-- Definitional unfolding of `uliftNatAlgebra`. -/
theorem uliftNatAlgebra_def :
    uliftNatAlgebra.{u} =
      { a := ULift.{u} ℕ
        str := ↾fun z ↦ match z with
          | Sum.inl _ => ULift.up 0
          | Sum.inr n => ULift.up (n.down + 1) } := rfl

@[simp] theorem uliftNatAlgebra_a : uliftNatAlgebra.{u}.a = ULift.{u} ℕ := rfl

theorem uliftNatAlgebra_str_inl (u₀ : PUnit.{u + 1}) :
    uliftNatAlgebra.{u}.str (Sum.inl u₀) = ULift.up 0 := rfl

theorem uliftNatAlgebra_str_inr (n : ULift.{u} ℕ) :
    uliftNatAlgebra.{u}.str (Sum.inr n) = ULift.up (n.down + 1) := rfl

/-- The Peano algebra `uliftNatAlgebra` is initial for `X ↦ 1 + X`. -/
@[expose]
def isInitialULiftNatAlgebra : Limits.IsInitial uliftNatAlgebra.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ↾fun n ↦ Nat.rec (B.str (Sum.inl ⟨⟩)) (fun _ ih ↦ B.str (Sum.inr ih)) n.down
        h := by
          ext z
          rcases z with _ | ⟨n⟩
          · rfl
          · rfl })
    (fun B g ↦ by
      ext ⟨n⟩
      induction n with
      | zero =>
        exact congr($(g.h) (Sum.inl ⟨⟩)).symm
      | succ n ih =>
        have hstep := congr($(g.h) (Sum.inr (ULift.up n))).symm
        exact hstep.trans (congrArg (fun x ↦ B.str (Sum.inr x)) ih))

/-- Canonical isomorphism in `Endofunctor.Algebra` between Adámek's colimit algebra
`natStepAdamekAlgebra` and the Peano algebra `uliftNatAlgebra`. -/
@[expose] noncomputable def natStepAdamekAlgebraIsoULiftNat :
    natStepAdamekAlgebra.{u} ≅ uliftNatAlgebra.{u} :=
  isInitialNatStepAdamekAlgebra.uniqueUpToIso isInitialULiftNatAlgebra

/-- Definitional unfolding of `natStepAdamekAlgebraIsoULiftNat`. -/
theorem natStepAdamekAlgebraIsoULiftNat_def :
    natStepAdamekAlgebraIsoULiftNat.{u} =
      isInitialNatStepAdamekAlgebra.uniqueUpToIso isInitialULiftNatAlgebra := rfl

/-- The list endofunctor `X ↦ 1 + A × X` on `Type u` as an `OmegaCocontFunctor`. -/
@[expose] def listStepFunctor (A : Type u) : OmegaCocontFunctor.{u, u} (Type u) (Type u) :=
  sumType (oneType (Type u)) (prodType (const (Type u) (Type u) A) (id (Type u)))

/-- Definitional unfolding of `listStepFunctor`. -/
theorem listStepFunctor_def (A : Type u) :
    listStepFunctor A =
      sumType (oneType (Type u)) (prodType (const (Type u) (Type u) A) (id (Type u))) := rfl

@[simp] theorem listStepFunctor_obj (A X : Type u) :
    (listStepFunctor A).obj X = (PUnit.{u + 1} ⊕ (A × X)) := rfl

/-- Adámek's initial algebra for `X ↦ 1 + A × X` on `Type u`. -/
@[expose] noncomputable def listStepAdamekAlgebra (A : Type u) :
    Endofunctor.Algebra (listStepFunctor A).toFunctor :=
  (listStepFunctor A).adamekAlgebra

/-- Definitional unfolding of `listStepAdamekAlgebra`. -/
theorem listStepAdamekAlgebra_def (A : Type u) :
    listStepAdamekAlgebra A = (listStepFunctor A).adamekAlgebra := rfl

/-- Initiality witness for `listStepAdamekAlgebra A`. -/
@[expose]
noncomputable def isInitialListStepAdamekAlgebra (A : Type u) :
    Limits.IsInitial (listStepAdamekAlgebra A) :=
  (listStepFunctor A).isInitialAdamekAlgebra

/-- Structure-isomorphism witness for `listStepAdamekAlgebra A`. -/
theorem isIso_listStepAdamekAlgebra_str (A : Type u) : IsIso (listStepAdamekAlgebra A).str :=
  (listStepFunctor A).isIso_adamekAlgebra_str

/-- The canonical list algebra on `ULift.{u} (List A)` for `X ↦ 1 + A × X`. -/
@[expose] def uliftListAlgebra (A : Type u) :
    Endofunctor.Algebra (listStepFunctor A).toFunctor where
  a := ULift.{u} (List A)
  str := ↾fun z ↦ match z with
    | Sum.inl _ => ULift.up []
    | Sum.inr p => ULift.up (p.1 :: p.2.down)

/-- Definitional unfolding of `uliftListAlgebra`. -/
theorem uliftListAlgebra_def (A : Type u) :
    uliftListAlgebra A =
      { a := ULift.{u} (List A)
        str := ↾fun z ↦ match z with
          | Sum.inl _ => ULift.up []
          | Sum.inr p => ULift.up (p.1 :: p.2.down) } := rfl

@[simp] theorem uliftListAlgebra_a (A : Type u) :
    (uliftListAlgebra A).a = ULift.{u} (List A) := rfl

theorem uliftListAlgebra_str_inl (A : Type u) (u₀ : PUnit.{u + 1}) :
    (uliftListAlgebra A).str (Sum.inl u₀) = ULift.up [] := rfl

theorem uliftListAlgebra_str_inr (A : Type u) (p : A × ULift.{u} (List A)) :
    (uliftListAlgebra A).str (Sum.inr p) = ULift.up (p.1 :: p.2.down) := rfl

/-- The list algebra `uliftListAlgebra A` is initial for `X ↦ 1 + A × X`. -/
@[expose]
def isInitialULiftListAlgebra (A : Type u) : Limits.IsInitial (uliftListAlgebra A) :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ↾fun xs ↦ List.rec (B.str (Sum.inl ⟨⟩))
          (fun a _ ih ↦ B.str (Sum.inr (a, ih))) xs.down
        h := by
          ext z
          rcases z with _ | ⟨a, ⟨xs⟩⟩
          · rfl
          · rfl })
    (fun B g ↦ by
      ext ⟨xs⟩
      induction xs with
      | nil =>
        exact congr($(g.h) (Sum.inl ⟨⟩)).symm
      | cons a xs ih =>
        have hstep := congr($(g.h) (Sum.inr (a, ULift.up xs))).symm
        exact hstep.trans (congrArg (fun x ↦ B.str (Sum.inr (a, x))) ih))

/-- Canonical isomorphism in `Endofunctor.Algebra` between Adámek's colimit algebra
`listStepAdamekAlgebra A` and the list algebra `uliftListAlgebra A`. -/
@[expose] noncomputable def listStepAdamekAlgebraIsoULiftList (A : Type u) :
    listStepAdamekAlgebra A ≅ uliftListAlgebra A :=
  (isInitialListStepAdamekAlgebra A).uniqueUpToIso (isInitialULiftListAlgebra A)

/-- Definitional unfolding of `listStepAdamekAlgebraIsoULiftList`. -/
theorem listStepAdamekAlgebraIsoULiftList_def (A : Type u) :
    listStepAdamekAlgebraIsoULiftList A =
      (isInitialListStepAdamekAlgebra A).uniqueUpToIso (isInitialULiftListAlgebra A) := rfl

end TypeWitnesses

end OmegaCocontFunctor

end CategoryTheory
