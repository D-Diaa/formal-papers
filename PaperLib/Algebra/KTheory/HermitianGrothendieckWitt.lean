module

public import PaperLib.Algebra.KTheory.ProjectiveBilinearSpace
public import PaperLib.Algebra.KTheory.QuillenQConstruction
public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.Algebra.Homology.ShortComplex.Biproduct
public import TauCeti.CategoryTheory.Exact.Biproduct
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.SepClosed
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# Hermitian $K$-Theory, Grothendieck–Witt Rings, and Classical Field Computations

Following J. Milnor and D. Husemoller (*Symmetric Bilinear Forms*, Springer, 1973), M. Karoubi
(*Le théorème fondamental de la $K$-théorie hermitienne*, *Ann. of Math. (2)* 112 (1980), 259–282),
and M. Schlichting (*Hermitian $K$-theory of exact categories*, *J. K-Theory* 5 (2010), 105–165;
*Geom. Topol.* 21 (2017), 3313–3438), this module develops:

1. **Exact categories with duality**: `ExactCategoryWithDuality E`, skew-duality `skew`,
   $4$-periodic shifted dualities `shifted`, unimodular symmetric spaces `HermitianSpace D`,
   hyperbolic spaces `hyperbolicSpace D P`, Lagrangians and metabolic spaces `IsMetabolic`,
   `grothendieckWittGroup D`, `wittGroup D`, `hyperbolicHom`, `forgetHom`, `forget_comp_hyperbolic`,
   `witt_neg_eq`, `gw_coker_eq_witt`, `karoubi_c2_coinvariant_exact`, $4$-periodicity, and the
   $C_2$-duality self-equivalence `quillenQDualityEquiv` on `QuillenQ E`.
2. **Classical field computations**: diagonal binary sum identity `binary_sum_iso_of_add_ne_zero`,
   complete unconditional computations of `ringGW0` and `ringWittGroup` over separably/algebraically
   closed fields ($\mathbb{C}$), real closed fields ($\mathbb{R}$), and finite fields $\mathbb{F}_q$
   of odd cardinality (`GaloisField p k`), together with `symplecticGW0 K ≃+ ℤ` and vanishing of
   `symplecticWittGroup K` over arbitrary fields.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Matrix QuadraticMap
open scoped ZeroObject

namespace HermitianKTheory

/-! ### 1. Exact Categories with Duality, $\mathrm{GW}_0(\mathcal{E})$, and $W(\mathcal{E})$ -/

section CategoryWithDuality

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A **duality structure** $(*, \varpi)$ on a Quillen exact category `(C, E)` (Schlichting,
*J. K-Theory* 5 (2010), §2): a contravariant conflation-exact additive functor `dual : Cᵒᵖ ⥤ C`
with natural double-dual isomorphisms `can X : X ≅ X**` satisfying `ϖ_{X*} ≫ (ϖ_X)* = 𝟙`. -/
structure ExactCategoryWithDuality (E : TauCeti.ExactStructure C) : Type (max u v) where
  /-- Contravariant duality functor `(-)* : Cᵒᵖ ⥤ C`. -/
  dual : Cᵒᵖ ⥤ C
  /-- Additivity of the contravariant duality functor. -/
  additive_dual : dual.Additive := by infer_instance
  /-- Conflation-exactness of `dual` from `E.op` to `E`. -/
  exact_dual : E.op.IsConflationExact E dual
  /-- Canonical double-dual evaluation isomorphism `ϖ_X : X ≅ (X*)*`. -/
  can : ∀ X : C, X ≅ dual.obj (op (dual.obj (op X)))
  /-- Naturality of `can` with respect to morphisms `f : X ⟶ Y`. -/
  can_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    f ≫ (can Y).hom = (can X).hom ≫ dual.map (dual.map f.op).op
  /-- Duality coherence `ϖ_{X*} ≫ (ϖ_X)* = 𝟙_{X*}`. -/
  can_dual_comp_dual_can : ∀ X : C,
    (can (dual.obj (op X))).hom ≫ dual.map (can X).hom.op = 𝟙 (dual.obj (op X))

attribute [instance] ExactCategoryWithDuality.additive_dual

namespace ExactCategoryWithDuality

/-- Dual object `X* = D.dual.obj (op X)`. -/
abbrev objDual {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X : C) : C :=
  D.dual.obj (op X)

/-- Dual morphism `f* = D.dual.map f.op : Y* ⟶ X*` for `f : X ⟶ Y`. -/
abbrev homDual {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) {X Y : C}
    (f : X ⟶ Y) : D.objDual Y ⟶ D.objDual X :=
  D.dual.map f.op

@[simp]
theorem homDual_id {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X : C) :
    D.homDual (𝟙 X) = 𝟙 (D.objDual X) := D.dual.map_id (op X)

theorem homDual_comp {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.homDual (f ≫ g) = D.homDual g ≫ D.homDual f := D.dual.map_comp g.op f.op

@[simp]
theorem homDual_zero {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X Y : C) :
    D.homDual (0 : X ⟶ Y) = 0 := by
  simp [homDual]

@[simp]
theorem homDual_add {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    {X Y : C} (f g : X ⟶ Y) :
    D.homDual (f + g) = D.homDual f + D.homDual g := by
  simp [homDual]

@[simp]
theorem homDual_neg {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    {X Y : C} (f : X ⟶ Y) :
    D.homDual (-f) = -D.homDual f := by
  simp [homDual]

@[simp]
theorem homDual_sub {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    {X Y : C} (f g : X ⟶ Y) :
    D.homDual (f - g) = D.homDual f - D.homDual g := by
  simp [homDual]

theorem comp_can_comp_homDual {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ D.objDual Y) :
    f ≫ (D.can Y).hom ≫ D.homDual g = (D.can X).hom ≫ D.homDual (g ≫ D.homDual f) := by
  rw [← Category.assoc, D.can_naturality f, Category.assoc, ← D.homDual_comp]

theorem homDual_can_inv {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X : C) :
    D.homDual (D.can X).inv = (D.can (D.objDual X)).hom := by
  have h1 : D.homDual (D.can X).hom ≫ D.homDual (D.can X).inv = 𝟙 _ := by
    rw [← D.homDual_comp, (D.can X).inv_hom_id, D.homDual_id]
  have h2 := D.can_dual_comp_dual_can X
  calc D.homDual (D.can X).inv
    _ = ((D.can (D.objDual X)).hom ≫ D.homDual (D.can X).hom) ≫ D.homDual (D.can X).inv := by
        rw [h2, Category.id_comp]
    _ = (D.can (D.objDual X)).hom := by rw [Category.assoc, h1, Category.comp_id]

/-- Skew-dual structure `(C, E, *, -ϖ)` flipping the sign of `can`. -/
def skew {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    ExactCategoryWithDuality E where
  dual := D.dual
  additive_dual := D.additive_dual
  exact_dual := D.exact_dual
  can X :=
    { hom := -(D.can X).hom
      inv := -(D.can X).inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  can_naturality f := by simp [D.can_naturality f]
  can_dual_comp_dual_can X := by
    dsimp only
    rw [op_neg, Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
    exact D.can_dual_comp_dual_can X

@[simp]
theorem skew_skew {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    D.skew.skew = D := by
  cases D; dsimp [skew]; congr 1; funext X; ext; exact neg_neg _

/-- Four-periodic shifted duality structure `D.shifted n` ($n \in \mathbb{Z}$), equal to `D` on
residue classes $0, 1 \pmod{4}$ and `D.skew` on residue classes $2, 3 \pmod{4}$. -/
def shifted {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (n : ℤ) :
    ExactCategoryWithDuality E :=
  if n % 4 = 2 ∨ n % 4 = 3 then D.skew else D

@[simp]
theorem shifted_zero {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    D.shifted 0 = D := by simp [shifted]

@[simp]
theorem shifted_two {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    D.shifted 2 = D.skew := by simp [shifted]

@[simp]
theorem shifted_add_four {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (n : ℤ) :
    D.shifted (n + 4) = D.shifted n := by
  have hmod : (n + 4) % 4 = n % 4 := by omega
  simp [shifted, hmod]

/-- Canonical biproduct duality isomorphism `(X ⊞ Y)* ≅ X* ⊞ Y*`. -/
def biprodDualIso {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X Y : C) :
    D.objDual (X ⊞ Y) ≅ D.objDual X ⊞ D.objDual Y where
  hom := biprod.lift (D.homDual biprod.inl) (D.homDual biprod.inr)
  inv := biprod.desc (D.homDual biprod.fst) (D.homDual biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← D.homDual_comp, ← D.homDual_comp, ← D.homDual_add, biprod.total,
      D.homDual_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← D.homDual_comp]

end ExactCategoryWithDuality

/-- A **unimodular symmetric (Hermitian) space** `(M, φ)` in `(E, D)` consists of an object `M : C`
and an isomorphism `φ : M ≅ M*` satisfying `ϖ_M ≫ φ* = φ`. -/
structure HermitianSpace {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    Type (max u v) where
  /-- Underlying object `M : C`. -/
  carrier : C
  /-- Unimodular form isomorphism `φ : M ≅ M*`. -/
  form : carrier ≅ D.objDual carrier
  /-- Symmetry condition `ϖ_M ≫ φ* = φ`. -/
  symm : (D.can carrier).hom ≫ D.homDual form.hom = form.hom

namespace HermitianSpace

/-- An **isometry** `(M, φ) ≅ (N, ψ)` is an isomorphism `f : M ≅ N` with `f ≫ ψ ≫ f* = φ`. -/
structure Isometry {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M N : HermitianSpace D) : Type v where
  /-- Underlying isomorphism `M.carrier ≅ N.carrier`. -/
  iso : M.carrier ≅ N.carrier
  /-- Form compatibility `f ≫ ψ ≫ f* = φ`. -/
  preserve_form : iso.hom ≫ N.form.hom ≫ D.homDual iso.hom = M.form.hom

/-- Identity isometry on `M`. -/
def Isometry.refl {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) : Isometry M M where
  iso := Iso.refl M.carrier
  preserve_form := by simp

/-- Inverse of an isometry. -/
def Isometry.symm {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    {M N : HermitianSpace D} (f : Isometry M N) : Isometry N M where
  iso := f.iso.symm
  preserve_form := by
    calc f.iso.inv ≫ M.form.hom ≫ D.homDual f.iso.inv
      _ = (f.iso.inv ≫ f.iso.hom) ≫ N.form.hom ≫
            (D.homDual f.iso.hom ≫ D.homDual f.iso.inv) := by
          rw [← f.preserve_form]; simp only [Category.assoc]
      _ = N.form.hom := by
          rw [f.iso.inv_hom_id, Category.id_comp, ← D.homDual_comp, f.iso.inv_hom_id,
            D.homDual_id, Category.comp_id]

/-- Composition of isometries. -/
def Isometry.trans {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    {L M N : HermitianSpace D} (f : Isometry L M) (g : Isometry M N) : Isometry L N where
  iso := f.iso ≪≫ g.iso
  preserve_form := by
    simp only [Iso.trans_hom, D.homDual_comp, Category.assoc]
    rw [reassoc_of% g.preserve_form, f.preserve_form]

/-- Negated symmetric space `(M, -φ)`. -/
@[reducible] def neg {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) : HermitianSpace D where
  carrier := M.carrier
  form :=
    { hom := -M.form.hom
      inv := -M.form.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  symm := by dsimp only; rw [D.homDual_neg, Preadditive.comp_neg, M.symm]

/-- Orthogonal sum `(M, φ) ⊥ (N, ψ)` on `M ⊞ N`. -/
@[reducible] def orthSum {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M N : HermitianSpace D) : HermitianSpace D where
  carrier := M.carrier ⊞ N.carrier
  form := (biprod.mapIso M.form N.form) ≪≫ (D.biprodDualIso M.carrier N.carrier).symm
  symm := by
    simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom,
      ExactCategoryWithDuality.biprodDualIso]
    have hmap : biprod.map M.form.hom N.form.hom ≫
        biprod.desc (D.homDual biprod.fst) (D.homDual biprod.snd) =
        biprod.fst ≫ M.form.hom ≫ D.homDual biprod.fst +
          biprod.snd ≫ N.form.hom ≫ D.homDual biprod.snd := by
      apply biprod.hom_ext' <;> simp
    rw [hmap, D.homDual_add, Preadditive.comp_add]
    apply biprod.hom_ext'
    · rw [Preadditive.comp_add, D.comp_can_comp_homDual, D.comp_can_comp_homDual]
      simp only [Category.assoc, ← D.homDual_comp, biprod.inl_fst, biprod.inl_snd,
        D.homDual_id, D.homDual_zero, comp_zero, Category.comp_id, add_zero]
      rw [D.homDual_comp, ← Category.assoc, M.symm]; simp
    · rw [Preadditive.comp_add, D.comp_can_comp_homDual, D.comp_can_comp_homDual]
      simp only [Category.assoc, ← D.homDual_comp, biprod.inr_fst, biprod.inr_snd,
        D.homDual_id, D.homDual_zero, comp_zero, Category.comp_id, zero_add]
      rw [D.homDual_comp, ← Category.assoc, N.symm]; simp

end HermitianSpace

/-- The **hyperbolic space** $\mathbb{H}(P) = (P \oplus P^*, \bigl(\begin{smallmatrix} 0 & 1 \\
\varpi_P & 0 \end{smallmatrix}\bigr))$ associated to `P : C` (Schlichting, *J. K-Theory* 5, §2). -/
@[reducible] def hyperbolicSpace {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) (P : C) : HermitianSpace D where
  carrier := P ⊞ D.objDual P
  form :=
    { hom := biprod.fst ≫ (D.can P).hom ≫ D.homDual biprod.snd + biprod.snd ≫ D.homDual biprod.fst
      inv := D.homDual biprod.inr ≫ (D.can P).inv ≫ biprod.inl + D.homDual biprod.inl ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext
        · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, add_zero, Category.id_comp]
          rw [← Category.assoc (D.homDual biprod.snd), ← D.homDual_comp]; simp
        · simp [← D.homDual_comp]
        · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, Category.id_comp]
          rw [← Category.assoc, ← D.homDual_comp]; simp
        · simp [← D.homDual_comp]
      inv_hom_id := by
        have h1 : (D.homDual (biprod.inr : D.objDual P ⟶ P ⊞ D.objDual P) ≫ (D.can P).inv ≫
              biprod.inl + D.homDual biprod.inl ≫ biprod.inr) ≫
            (biprod.fst ≫ (D.can P).hom ≫ D.homDual biprod.snd +
              biprod.snd ≫ D.homDual biprod.fst) =
            D.homDual biprod.inr ≫ D.homDual biprod.snd +
              D.homDual biprod.inl ≫ D.homDual biprod.fst := by
          simp
        rw [h1, ← D.homDual_comp, ← D.homDual_comp, add_comm, ← D.homDual_add, biprod.total,
          D.homDual_id] }
  symm := by
    dsimp only
    rw [D.homDual_add, Preadditive.comp_add]
    apply biprod.hom_ext'
    · rw [Preadditive.comp_add,
        D.comp_can_comp_homDual biprod.inl (biprod.fst ≫ (D.can P).hom ≫ D.homDual biprod.snd),
        D.comp_can_comp_homDual biprod.inl (biprod.snd ≫ D.homDual biprod.fst)]
      simp [← D.homDual_comp]
    · rw [Preadditive.comp_add,
        D.comp_can_comp_homDual biprod.inr (biprod.fst ≫ (D.can P).hom ≫ D.homDual biprod.snd),
        D.comp_can_comp_homDual biprod.inr (biprod.snd ≫ D.homDual biprod.fst)]
      have harg1 :
          ((biprod.fst : P ⊞ D.objDual P ⟶ P) ≫ (D.can P).hom ≫ D.homDual biprod.snd) ≫
            D.homDual (biprod.inr : D.objDual P ⟶ P ⊞ D.objDual P) =
          biprod.fst ≫ (D.can P).hom := by
        simp [Category.assoc, ← D.homDual_comp]
      have harg2 :
          ((biprod.snd : P ⊞ D.objDual P ⟶ D.objDual P) ≫ D.homDual biprod.fst) ≫
            D.homDual (biprod.inr : D.objDual P ⟶ P ⊞ D.objDual P) = 0 := by
        simp [Category.assoc, ← D.homDual_comp]
      rw [harg1, harg2, D.homDual_zero, comp_zero, add_zero, D.homDual_comp,
        reassoc_of% (D.can_dual_comp_dual_can P),
        Preadditive.comp_add, biprod.inr_fst_assoc, zero_comp, zero_add, biprod.inr_snd_assoc]

/-- Canonical swap isometry $\mathbb{H}(Q^*) \xrightarrow{\sim} \mathbb{H}(Q)$. -/
def hyperbolicDualIso {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (Q : C) :
    (hyperbolicSpace D (D.objDual Q)).Isometry (hyperbolicSpace D Q) where
  iso :=
    { hom := biprod.fst ≫ biprod.inr + biprod.snd ≫ (D.can Q).inv ≫ biprod.inl
      inv := biprod.fst ≫ (D.can Q).hom ≫ biprod.inr + biprod.snd ≫ biprod.inl
      hom_inv_id := by
        dsimp [hyperbolicSpace]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
      inv_hom_id := by
        dsimp [hyperbolicSpace]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  preserve_form := by
    dsimp [hyperbolicSpace]
    rw [D.homDual_add]
    apply biprod.hom_ext'
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        zero_comp, comp_zero, add_zero, zero_add, ← D.homDual_comp, biprod.inr_fst, biprod.inl_fst,
        D.homDual_zero, Category.comp_id]
      rw [D.homDual_comp, D.homDual_can_inv]
    · simp [← D.homDual_comp]

/-- `IsLagrangian D M i` expresses that `i : L ⟶ M.carrier` exhibits `L` as a Lagrangian of the
symmetric space `M`: `L —i→ M —(φ ≫ i*)→ L*` is a conflation in `E`. -/
def IsLagrangian {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (M : HermitianSpace D) {L : C} (i : L ⟶ M.carrier) : Prop :=
  ∃ hz : i ≫ (M.form.hom ≫ D.homDual i) = 0,
    E.Conflation (ShortComplex.mk i (M.form.hom ≫ D.homDual i) hz)

/-- A symmetric space `M` is **metabolic** if it admits a Lagrangian `i : L ↣ M` in `E`. -/
def IsMetabolic {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (M : HermitianSpace D) : Prop :=
  ∃ (L : C) (i : L ⟶ M.carrier), IsLagrangian D M i

/-- Every hyperbolic space $\mathbb{H}(P)$ is metabolic with Lagrangian `P ↣ P ⊞ P*`. -/
theorem isMetabolic_hyperbolicSpace {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) (P : C) :
    IsMetabolic D (hyperbolicSpace D P) := by
  let i : P ⟶ (hyperbolicSpace D P).carrier := (biprod.inl : P ⟶ P ⊞ D.objDual P)
  refine ⟨P, i, ?_⟩
  have hproj : (hyperbolicSpace D P).form.hom ≫ D.homDual i =
      (biprod.snd : P ⊞ D.objDual P ⟶ D.objDual P) := by
    dsimp [hyperbolicSpace, i]
    simp [Preadditive.add_comp, Category.assoc, ← D.homDual_comp]
  have hz : i ≫ ((hyperbolicSpace D P).form.hom ≫ D.homDual i) = 0 := by
    rw [hproj]; exact biprod.inl_snd
  refine ⟨hz, ?_⟩
  have hS := E.conflation_biprodShortComplex P (D.objDual P)
  refine E.conflation_of_iso (S := TauCeti.biprodShortComplex P (D.objDual P))
    (T := ShortComplex.mk i ((hyperbolicSpace D P).form.hom ≫ D.homDual i) hz)
    (ShortComplex.isoMk (Iso.refl P) (Iso.refl (hyperbolicSpace D P).carrier)
      (Iso.refl (D.objDual P))
      (by change 𝟙 P ≫ i = i ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 (hyperbolicSpace D P).carrier ≫ ((hyperbolicSpace D P).form.hom ≫ D.homDual i) =
          (biprod.snd : (hyperbolicSpace D P).carrier ⟶ D.objDual P) ≫ 𝟙 _
        rw [hproj, Category.id_comp, Category.comp_id])) hS

/-- Diagonal Lagrangian witness showing `(M, φ) ⊥ (M, -φ)` is metabolic with Lagrangian `M`. -/
theorem isLagrangian_diag_orthSum_neg {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) (M : HermitianSpace D) :
    IsLagrangian D (M.orthSum M.neg)
      (show M.carrier ⟶ (M.orthSum M.neg).carrier from
        biprod.lift (𝟙 M.carrier) (𝟙 M.carrier)) := by
  let Δ : M.carrier ⟶ (M.orthSum M.neg).carrier :=
    (biprod.lift (𝟙 M.carrier) (𝟙 M.carrier) : M.carrier ⟶ M.carrier ⊞ M.carrier)
  have hp : (M.orthSum M.neg).form.hom ≫ D.homDual Δ =
      ((biprod.fst - biprod.snd : M.carrier ⊞ M.carrier ⟶ M.carrier) ≫ M.form.hom) := by
    dsimp [HermitianSpace.orthSum, HermitianSpace.neg, ExactCategoryWithDuality.biprodDualIso, Δ]
    have hΔ : (biprod.lift (𝟙 M.carrier) (𝟙 M.carrier) : M.carrier ⟶ M.carrier ⊞ M.carrier) =
        biprod.inl + biprod.inr := by apply biprod.hom_ext <;> simp
    rw [hΔ, D.homDual_add]
    apply biprod.hom_ext' <;> simp [← D.homDual_comp, Preadditive.sub_comp]
  have hz : Δ ≫ ((M.orthSum M.neg).form.hom ≫ D.homDual Δ) = 0 := by
    change (biprod.lift (𝟙 M.carrier) (𝟙 M.carrier) : M.carrier ⟶ M.carrier ⊞ M.carrier) ≫
      ((M.orthSum M.neg).form.hom ≫ D.homDual Δ) = 0
    rw [hp]; simp [Preadditive.comp_sub, Preadditive.sub_comp]
  refine ⟨hz, ?_⟩
  let α : (M.orthSum M.neg).carrier ≅ M.carrier ⊞ D.objDual M.carrier :=
    { hom := biprod.lift biprod.fst ((biprod.fst - biprod.snd) ≫ M.form.hom)
      inv := biprod.lift biprod.fst (biprod.fst - biprod.snd ≫ M.form.inv)
      hom_inv_id := by
        dsimp [HermitianSpace.orthSum, HermitianSpace.neg]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Preadditive.comp_sub, Preadditive.sub_comp]
      inv_hom_id := by
        dsimp [HermitianSpace.orthSum, HermitianSpace.neg]
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Preadditive.sub_comp] }
  have hS := E.conflation_biprodShortComplex M.carrier (D.objDual M.carrier)
  refine E.conflation_of_iso (S := TauCeti.biprodShortComplex M.carrier (D.objDual M.carrier))
    (T := ShortComplex.mk Δ ((M.orthSum M.neg).form.hom ≫ D.homDual Δ) hz)
    (ShortComplex.isoMk (Iso.refl M.carrier) α.symm (Iso.refl (D.objDual M.carrier)) ?_ ?_) hS
  · dsimp [TauCeti.biprodShortComplex, α, Δ, HermitianSpace.orthSum, HermitianSpace.neg]
    apply biprod.hom_ext <;> simp
  · change α.inv ≫ ((M.orthSum M.neg).form.hom ≫ D.homDual Δ) = biprod.snd ≫ 𝟙 _
    rw [hp, Category.comp_id]
    dsimp [α, HermitianSpace.orthSum, HermitianSpace.neg]
    apply biprod.hom_ext' <;> simp [Preadditive.sub_comp]

theorem isMetabolic_orthSum_neg {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) (M : HermitianSpace D) :
    IsMetabolic D (M.orthSum M.neg) :=
  ⟨M.carrier, _, isLagrangian_diag_orthSum_neg D M⟩

/-- For every conflation `S : P' ↣ P ↠ P''` in `E`, `P' ⊞ (P'')*` embeds as a Lagrangian in
$\mathbb{H}(P)$, proving additivity of $\mathbb{H}(-)$ on short exact sequences. -/
theorem isLagrangian_hyperbolic_of_conflation {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) {S : ShortComplex C} (hS : E.Conflation S) :
    IsLagrangian D (hyperbolicSpace D S.X₂)
      (show S.X₁ ⊞ D.objDual S.X₃ ⟶ (hyperbolicSpace D S.X₂).carrier from
        biprod.map S.f (D.homDual S.g)) := by
  let L := S.X₁ ⊞ D.objDual S.X₃
  let i : L ⟶ (hyperbolicSpace D S.X₂).carrier :=
    (biprod.map S.f (D.homDual S.g) : L ⟶ S.X₂ ⊞ D.objDual S.X₂)
  let rhsMap : (hyperbolicSpace D S.X₂).carrier ⟶ D.objDual S.X₁ ⊞ D.objDual (D.objDual S.X₃) :=
    (biprod.braiding S.X₂ (D.objDual S.X₂)).hom ≫
      biprod.map (D.homDual S.f) (S.g ≫ (D.can S.X₃).hom)
  have hcomp_iso : ((hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i) ≫
      (D.biprodDualIso S.X₁ (D.objDual S.X₃)).hom = rhsMap := by
    dsimp [hyperbolicSpace, ExactCategoryWithDuality.biprodDualIso, i, L, rhsMap]
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [← D.homDual_comp]
    · simp [← D.homDual_comp, ← D.can_naturality S.g]
    · simp [← D.homDual_comp]
    · simp [← D.homDual_comp]
  have hp : (hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i =
      rhsMap ≫ (D.biprodDualIso S.X₁ (D.objDual S.X₃)).inv := by
    calc (hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i
      _ = (((hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i) ≫
            (D.biprodDualIso S.X₁ (D.objDual S.X₃)).hom) ≫
            (D.biprodDualIso S.X₁ (D.objDual S.X₃)).inv := by
          rw [Category.assoc _ (D.biprodDualIso _ _).hom, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [hcomp_iso]
  have hz : i ≫ ((hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i) = 0 := by
    rw [hp, ← Category.assoc]
    have hmid : i ≫ rhsMap = 0 := by
      dsimp [i, rhsMap]
      apply biprod.hom_ext' <;> apply biprod.hom_ext
      · simp
      · simp [Category.assoc, reassoc_of% S.zero]
      · simp [← D.homDual_comp, S.zero]
      · simp
    rw [hmid, zero_comp]
  refine ⟨hz, ?_⟩
  have hSop : E.op.Conflation S.op := (E.op_conflation S.op).mpr (by cases S; exact hS)
  have hSdual : E.Conflation (S.op.map D.dual) := D.exact_dual.map_conflation hSop
  let S₁ : ShortComplex C :=
    ShortComplex.mk S.f (S.g ≫ (D.can S.X₃).hom) (by rw [← Category.assoc, S.zero, zero_comp])
  have hS₁ : E.Conflation S₁ :=
    E.conflation_of_iso (S := S) (T := S₁)
      (ShortComplex.isoMk (Iso.refl S.X₁) (Iso.refl S.X₂) (D.can S.X₃)
        (by dsimp [S₁]; rw [Category.id_comp, Category.comp_id])
        (by dsimp [S₁]; rw [Category.id_comp])) hS
  have hBip : E.Conflation (S₁.biprod (S.op.map D.dual)) := E.conflation_biprod hS₁ hSdual
  let T : ShortComplex C := ShortComplex.mk i ((hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i) hz
  let isoX₃ : (S₁.biprod (S.op.map D.dual)).X₃ ≅ T.X₃ :=
    (biprod.braiding (D.objDual (D.objDual S.X₃)) (D.objDual S.X₁)) ≪≫
      (D.biprodDualIso S.X₁ (D.objDual S.X₃)).symm
  refine E.conflation_of_iso (S := S₁.biprod (S.op.map D.dual)) (T := T)
    (ShortComplex.isoMk (Iso.refl L) (Iso.refl (hyperbolicSpace D S.X₂).carrier) isoX₃ ?_ ?_) hBip
  · change 𝟙 L ≫ i = (S₁.biprod (S.op.map D.dual)).f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]; rfl
  · change 𝟙 (hyperbolicSpace D S.X₂).carrier ≫ ((hyperbolicSpace D S.X₂).form.hom ≫ D.homDual i) =
      (S₁.biprod (S.op.map D.dual)).g ≫ isoX₃.hom
    rw [Category.id_comp, hp]
    have hbr : biprod.map (S.g ≫ (D.can S.X₃).hom) (D.homDual S.f) ≫
        (biprod.braiding (D.objDual (D.objDual S.X₃)) (D.objDual S.X₁)).hom = rhsMap := by
      dsimp [rhsMap]
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
    change rhsMap ≫ (D.biprodDualIso S.X₁ (D.objDual S.X₃)).inv =
      biprod.map (S.g ≫ (D.can S.X₃).hom) (D.homDual S.f) ≫
        ((biprod.braiding (D.objDual (D.objDual S.X₃)) (D.objDual S.X₁)).hom ≫
          (D.biprodDualIso S.X₁ (D.objDual S.X₃)).inv)
    rw [← Category.assoc, hbr]

end CategoryWithDuality

/-! ### 1b. $\mathrm{GW}_0(\mathcal{E})$, $W(\mathcal{E})$, Exact Sequences, and $Q$-Duality -/

section GrothendieckWittGroup

universe u

variable {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Defining relation inductive inside `FreeAbelianGroup (HermitianSpace D)` for $\mathrm{GW}_0$. -/
inductive GWRel {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    FreeAbelianGroup (HermitianSpace D) → Prop
  /-- Orthogonal-sum additivity `[M ⊥ N] - [M] - [N]`. -/
  | orthSum (M N : HermitianSpace D) :
      GWRel D (FreeAbelianGroup.of (M.orthSum N) - FreeAbelianGroup.of M - FreeAbelianGroup.of N)
  /-- Isometry invariance `[M] - [N]` for `M ≅ N`. -/
  | isometry {M N : HermitianSpace D} (f : M.Isometry N) :
      GWRel D (FreeAbelianGroup.of M - FreeAbelianGroup.of N)
  /-- Metabolic relation `[M] - [H(L)]` for a Lagrangian `i : L ↣ M`. -/
  | metabolic {M : HermitianSpace D} {L : C} {i : L ⟶ M.carrier} (hi : IsLagrangian D M i) :
      GWRel D (FreeAbelianGroup.of M - FreeAbelianGroup.of (hyperbolicSpace D L))

/-- Relation subgroup inside `FreeAbelianGroup (HermitianSpace D)` defining $\mathrm{GW}_0$. -/
def gwRelSubgroup {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    AddSubgroup (FreeAbelianGroup (HermitianSpace D)) :=
  AddSubgroup.closure {x | GWRel D x}

/-- **Grothendieck–Witt group** $\mathrm{GW}_0(\mathcal{E}, *, \varpi)$ of a small exact category
with duality `(E, D)` (Schlichting, *J. K-Theory* 5 (2010), Definition 2.3). -/
def grothendieckWittGroup {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    Type u :=
  FreeAbelianGroup (HermitianSpace D) ⧸ gwRelSubgroup D

instance instAddCommGroupGrothendieckWitt {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) : AddCommGroup (grothendieckWittGroup D) :=
  QuotientAddGroup.Quotient.addCommGroup (gwRelSubgroup D)

/-- Class `[M, φ]` of a unimodular symmetric space in `grothendieckWittGroup D`. -/
def grothendieckWittOf {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) : grothendieckWittGroup D :=
  QuotientAddGroup.mk' (gwRelSubgroup D) (FreeAbelianGroup.of M)

@[simp]
theorem grothendieckWittOf_orthSum {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M N : HermitianSpace D) :
    grothendieckWittOf (M.orthSum N) = grothendieckWittOf M + grothendieckWittOf N := by
  have hmem : FreeAbelianGroup.of (M.orthSum N) -
      (FreeAbelianGroup.of M + FreeAbelianGroup.of N) ∈ gwRelSubgroup D := by
    rw [sub_add_eq_sub_sub]
    exact AddSubgroup.subset_closure (GWRel.orthSum M N)
  exact QuotientAddGroup.eq.mpr (by simpa [neg_add_eq_sub] using (gwRelSubgroup D).neg_mem hmem)

theorem grothendieckWittOf_isometry {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    {M N : HermitianSpace D} (f : M.Isometry N) :
    grothendieckWittOf M = grothendieckWittOf N := by
  have hmem : FreeAbelianGroup.of M - FreeAbelianGroup.of N ∈ gwRelSubgroup D :=
    AddSubgroup.subset_closure (GWRel.isometry f)
  exact QuotientAddGroup.eq.mpr (by simpa [neg_add_eq_sub] using (gwRelSubgroup D).neg_mem hmem)

theorem grothendieckWittOf_of_isLagrangian {E : TauCeti.ExactStructure C}
    {D : ExactCategoryWithDuality E} {M : HermitianSpace D} {L : C} {i : L ⟶ M.carrier}
    (hi : IsLagrangian D M i) :
    grothendieckWittOf M = grothendieckWittOf (hyperbolicSpace D L) := by
  have hmem : FreeAbelianGroup.of M - FreeAbelianGroup.of (hyperbolicSpace D L) ∈ gwRelSubgroup D :=
    AddSubgroup.subset_closure (GWRel.metabolic hi)
  exact QuotientAddGroup.eq.mpr (by simpa [neg_add_eq_sub] using (gwRelSubgroup D).neg_mem hmem)

/-- Universal property of `grothendieckWittGroup D`. -/
def grothendieckWittLift {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    {A : Type*} [AddCommGroup A] (f : HermitianSpace D → A)
    (horth : ∀ M N, f (M.orthSum N) = f M + f N)
    (hiso : ∀ {M N}, M.Isometry N → f M = f N)
    (hmet : ∀ {M : HermitianSpace D} {L : C} {i : L ⟶ M.carrier},
      IsLagrangian D M i → f M = f (hyperbolicSpace D L)) :
    grothendieckWittGroup D →+ A :=
  QuotientAddGroup.lift (gwRelSubgroup D) (FreeAbelianGroup.lift f) fun x hx ↦ by
    refine AddSubgroup.closure_induction (p := fun y _ ↦ FreeAbelianGroup.lift f y = 0)
      (fun y hy ↦ ?_) (map_zero _)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ h1 ↦ by rw [map_neg, h1, neg_zero]) hx
    rcases hy with ⟨M, N⟩ | ⟨g⟩ | ⟨hi⟩
    · simp [horth M N]
    · simp [hiso g]
    · simp [hmet hi]

@[simp]
theorem grothendieckWittLift_of {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    {A : Type*} [AddCommGroup A] (f : HermitianSpace D → A)
    (horth : ∀ M N, f (M.orthSum N) = f M + f N)
    (hiso : ∀ {M N}, M.Isometry N → f M = f N)
    (hmet : ∀ {M : HermitianSpace D} {L : C} {i : L ⟶ M.carrier},
      IsLagrangian D M i → f M = f (hyperbolicSpace D L))
    (M : HermitianSpace D) :
    grothendieckWittLift f horth hiso hmet (grothendieckWittOf M) = f M := by
  change (FreeAbelianGroup.lift f) (FreeAbelianGroup.of M) = f M
  simp

/-- Subgroup of `grothendieckWittGroup D` generated by hyperbolic classes $[\mathbb{H}(P)]$. -/
def hyperbolicSubgroup {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    AddSubgroup (grothendieckWittGroup D) :=
  AddSubgroup.closure (Set.range fun P : C ↦ grothendieckWittOf (hyperbolicSpace D P))

/-- **Witt group** $W(\mathcal{E}, *, \varpi) = \mathrm{GW}_0(\mathcal{E}) / \langle [\mathbb{H}(P)]
\rangle$ of a small exact category with duality `(E, D)`. -/
def wittGroup {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) : Type u :=
  grothendieckWittGroup D ⧸ hyperbolicSubgroup D

instance instAddCommGroupWittGroup {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) : AddCommGroup (wittGroup D) :=
  QuotientAddGroup.Quotient.addCommGroup (hyperbolicSubgroup D)

/-- Canonical quotient homomorphism $\mathrm{GW}_0(\mathcal{E}) \to_+ W(\mathcal{E})$. -/
def wittQuotientHom {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    grothendieckWittGroup D →+ wittGroup D :=
  QuotientAddGroup.mk' (hyperbolicSubgroup D)

/-- Witt class `[M, φ]` in `wittGroup D`. -/
def wittOf {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) : wittGroup D :=
  wittQuotientHom D (grothendieckWittOf M)

@[simp]
theorem wittOf_hyperbolicSpace {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (P : C) : wittOf (hyperbolicSpace D P) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨P, rfl⟩)

/-- Contravariant duality endomorphism $[P] \mapsto [P^*]$ on $K_0(\mathcal{E})$. -/
def dualK0Endo {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    TauCeti.ExactK0.{u} E →+ TauCeti.ExactK0.{u} E :=
  TauCeti.ExactK0.lift
    { obj := fun X ↦ TauCeti.ExactK0.of (E := E) (D.objDual X)
      map_conflation := fun {S} hS ↦ by
        have hSop : E.op.Conflation S.op := (E.op_conflation S.op).mpr (by cases S; exact hS)
        have hSd := TauCeti.ExactK0.of_conflation (E := E) (D.exact_dual.map_conflation hSop)
        change TauCeti.ExactK0.of (D.objDual S.X₂) =
          TauCeti.ExactK0.of (D.objDual S.X₃) + TauCeti.ExactK0.of (D.objDual S.X₁) at hSd
        rw [hSd, add_comm] }

@[simp]
theorem dualK0Endo_of {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (X : C) :
    dualK0Endo D (TauCeti.ExactK0.of X) = TauCeti.ExactK0.of (D.objDual X) :=
  TauCeti.ExactK0.lift_of _ X

@[simp]
theorem dualK0Endo_involutive {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (x : TauCeti.ExactK0.{u} E) : dualK0Endo D (dualK0Endo D x) = x := by
  refine DFunLike.congr_fun (TauCeti.ExactK0.hom_ext (f := (dualK0Endo D).comp (dualK0Endo D))
    (g := AddMonoidHom.id _) fun X ↦ ?_) x
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, dualK0Endo_of, AddMonoidHom.id_apply]
  exact TauCeti.ExactK0.of_congr (E := E) (D.can X).symm

/-- Canonical orthogonal-sum isometry $\mathbb{H}(A \oplus B) \simeq \mathbb{H}(A) \perp
\mathbb{H}(B)$. -/
def hyperbolicBiprodIso {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (A B : C) :
    (hyperbolicSpace D (A ⊞ B)).Isometry ((hyperbolicSpace D A).orthSum (hyperbolicSpace D B)) where
  iso :=
    { hom := biprod.lift
        (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ D.homDual biprod.inl))
        (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ D.homDual biprod.inr))
      inv := biprod.lift
        (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
        (biprod.fst ≫ biprod.snd ≫ D.homDual biprod.fst +
          biprod.snd ≫ biprod.snd ≫ D.homDual biprod.snd)
      hom_inv_id := by
        dsimp [hyperbolicSpace, HermitianSpace.orthSum]
        apply biprod.hom_ext'
        · apply biprod.hom_ext' <;> apply biprod.hom_ext
          · apply biprod.hom_ext <;> simp
          · simp [← D.homDual_comp]
          · apply biprod.hom_ext <;> simp
          · simp [← D.homDual_comp]
        · apply biprod.hom_ext
          · apply biprod.hom_ext <;> simp
          · simp only [Preadditive.comp_add, Category.assoc, biprod.lift_fst_assoc,
              biprod.lift_snd_assoc, biprod.lift_snd, biprod.inr_snd_assoc, biprod.inr_snd,
              Category.comp_id]
            rw [← D.homDual_comp, ← D.homDual_comp, ← D.homDual_add, biprod.total,
              D.homDual_id]
      inv_hom_id := by
        dsimp [hyperbolicSpace, HermitianSpace.orthSum]
        apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
          apply biprod.hom_ext <;> apply biprod.hom_ext <;> simp [← D.homDual_comp] }
  preserve_form := by
    let φA : A ⊞ D.objDual A ⟶ D.objDual (A ⊞ D.objDual A) :=
      (hyperbolicSpace D A).form.hom
    let φB : B ⊞ D.objDual B ⟶ D.objDual (B ⊞ D.objDual B) :=
      (hyperbolicSpace D B).form.hom
    change biprod.lift
          (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ D.homDual biprod.inl))
          (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ D.homDual biprod.inr)) ≫
        (biprod.map φA φB ≫
          biprod.desc
            (D.homDual (biprod.fst : (A ⊞ D.objDual A) ⊞ (B ⊞ D.objDual B) ⟶ A ⊞ D.objDual A))
            (D.homDual (biprod.snd : (A ⊞ D.objDual A) ⊞ (B ⊞ D.objDual B) ⟶ B ⊞ D.objDual B))) ≫
        D.homDual (biprod.lift
          (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ D.homDual biprod.inl))
          (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ D.homDual biprod.inr))) =
      biprod.fst ≫ (D.can (A ⊞ B)).hom ≫ D.homDual biprod.snd + biprod.snd ≫ D.homDual biprod.fst
    have hmid : biprod.map φA φB ≫
        biprod.desc
          (D.homDual (biprod.fst : (A ⊞ D.objDual A) ⊞ (B ⊞ D.objDual B) ⟶ A ⊞ D.objDual A))
          (D.homDual (biprod.snd : (A ⊞ D.objDual A) ⊞ (B ⊞ D.objDual B) ⟶ B ⊞ D.objDual B)) =
        biprod.fst ≫ φA ≫ D.homDual biprod.fst +
          biprod.snd ≫ φB ≫ D.homDual biprod.snd := by
      apply biprod.hom_ext' <;> simp
    rw [hmid]
    dsimp [φA, φB, hyperbolicSpace]
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.inl_fst_assoc,
          biprod.inl_snd_assoc, zero_comp, add_zero]
        rw [D.comp_can_comp_homDual]
        simp only [← D.homDual_comp]; congr 2; simp
      · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.inl_fst_assoc,
          biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
          zero_comp, zero_add, add_zero]
        rw [D.comp_can_comp_homDual]
        simp only [← D.homDual_comp]; congr 2; simp
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        zero_comp, zero_add]
      simp only [← D.homDual_comp, ← D.homDual_add]
      congr 1; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- **Hyperbolic homomorphism** $H : K_0(\mathcal{E}) \to_+ \mathrm{GW}_0(\mathcal{E})$ sending
$[P] \mapsto [\mathbb{H}(P)]$. -/
def hyperbolicHom {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    TauCeti.ExactK0.{u} E →+ grothendieckWittGroup D :=
  TauCeti.ExactK0.lift
    { obj := fun P ↦ grothendieckWittOf (hyperbolicSpace D P)
      map_conflation := fun {S} hS ↦ by
        rw [grothendieckWittOf_of_isLagrangian (isLagrangian_hyperbolic_of_conflation D hS),
          grothendieckWittOf_isometry (hyperbolicBiprodIso D S.X₁ (D.objDual S.X₃)),
          grothendieckWittOf_orthSum, grothendieckWittOf_isometry (hyperbolicDualIso D S.X₃)] }

@[simp]
theorem hyperbolicHom_of {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (P : C) :
    hyperbolicHom D (TauCeti.ExactK0.of P) = grothendieckWittOf (hyperbolicSpace D P) :=
  TauCeti.ExactK0.lift_of _ P

/-- **Forgetful homomorphism** $F : \mathrm{GW}_0(\mathcal{E}) \to_+ K_0(\mathcal{E})$ sending
$[M, \varphi] \mapsto [M]$. -/
def forgetHom {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    grothendieckWittGroup D →+ TauCeti.ExactK0.{u} E :=
  grothendieckWittLift (fun M ↦ TauCeti.ExactK0.of (E := E) M.carrier)
    (fun M N ↦ TauCeti.ExactK0.of_biprod (E := E) M.carrier N.carrier)
    (fun f ↦ TauCeti.ExactK0.of_congr (E := E) f.iso)
    (fun {M L _} ⟨_, hS⟩ ↦ by
      rw [TauCeti.ExactK0.of_conflation (E := E) hS]
      exact (TauCeti.ExactK0.of_biprod (E := E) L (D.objDual L)).symm)

@[simp]
theorem forgetHom_of {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (M : HermitianSpace D) :
    forgetHom D (grothendieckWittOf M) = TauCeti.ExactK0.of (E := E) M.carrier := by
  change (FreeAbelianGroup.lift _) (FreeAbelianGroup.of M) = _; simp

/-- Symmetry $H(x^*) = H(x)$ of `hyperbolicHom`. -/
theorem hyperbolicHom_dual {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (x : TauCeti.ExactK0.{u} E) :
    hyperbolicHom D (dualK0Endo D x) = hyperbolicHom D x := by
  refine DFunLike.congr_fun (TauCeti.ExactK0.hom_ext
    (f := (hyperbolicHom D).comp (dualK0Endo D)) (g := hyperbolicHom D) fun P ↦ ?_) x
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, dualK0Endo_of, hyperbolicHom_of]
  exact grothendieckWittOf_isometry (hyperbolicDualIso D P)

/-- Self-duality $F(y)^* = F(y)$ of `forgetHom`. -/
theorem dualK0Endo_forgetHom {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (y : grothendieckWittGroup D) :
    dualK0Endo D (forgetHom D y) = forgetHom D y := by
  refine QuotientAddGroup.induction_on y fun z ↦ ?_
  let φ₁ := ((dualK0Endo D).comp (forgetHom D)).comp (QuotientAddGroup.mk' (gwRelSubgroup D))
  let φ₂ := (forgetHom D).comp (QuotientAddGroup.mk' (gwRelSubgroup D))
  have heq : φ₁ = φ₂ := FreeAbelianGroup.lift.symm.injective (funext fun M ↦ by
    change dualK0Endo D (forgetHom D (grothendieckWittOf M)) = forgetHom D (grothendieckWittOf M)
    rw [forgetHom_of, dualK0Endo_of]
    exact TauCeti.ExactK0.of_congr (E := E) M.form.symm)
  exact DFunLike.congr_fun heq z

/-- Composite identity $F(H(x)) = x + x^*$ on $K_0(\mathcal{E})$. -/
theorem forget_comp_hyperbolic {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E)
    (x : TauCeti.ExactK0.{u} E) :
    forgetHom D (hyperbolicHom D x) = x + dualK0Endo D x := by
  refine DFunLike.congr_fun (TauCeti.ExactK0.hom_ext
    (f := (forgetHom D).comp (hyperbolicHom D))
    (g := AddMonoidHom.id _ + dualK0Endo D) fun P ↦ ?_) x
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, hyperbolicHom_of, forgetHom_of,
    AddMonoidHom.add_apply, AddMonoidHom.id_apply, dualK0Endo_of]
  exact TauCeti.ExactK0.of_biprod (E := E) P (D.objDual P)

/-- Diagonal metabolic relation $[M, \varphi] + [M, -\varphi] = [\mathbb{H}(M)]$ in
$\mathrm{GW}_0(\mathcal{E})$. -/
theorem grothendieckWittOf_add_neg {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) :
    grothendieckWittOf M + grothendieckWittOf M.neg =
      grothendieckWittOf (hyperbolicSpace D M.carrier) := by
  rw [← grothendieckWittOf_orthSum]
  exact grothendieckWittOf_of_isLagrangian (isLagrangian_diag_orthSum_neg D M)

/-- **Witt Cancellation Inverse**: $[M, -\varphi] = -[M, \varphi]$ in $W(\mathcal{E})$. -/
theorem witt_neg_eq {E : TauCeti.ExactStructure C} {D : ExactCategoryWithDuality E}
    (M : HermitianSpace D) : wittOf M.neg = -wittOf M := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  change wittQuotientHom D (grothendieckWittOf M + grothendieckWittOf M.neg) = 0
  rw [grothendieckWittOf_add_neg]
  exact wittOf_hyperbolicSpace D M.carrier

/-- **Exactness of $K_0(\mathcal{E}) \xrightarrow{H} \mathrm{GW}_0(\mathcal{E}) \to W(\mathcal{E})
\to 0$**: `wittQuotientHom D` is surjective with kernel equal to `(hyperbolicHom D).range`. -/
theorem gw_coker_eq_witt {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    Function.Surjective (wittQuotientHom D) ∧
      (wittQuotientHom D).ker = (hyperbolicHom D).range := by
  refine ⟨QuotientAddGroup.mk'_surjective _, ?_⟩
  have hker : (wittQuotientHom D).ker = hyperbolicSubgroup D :=
    QuotientAddGroup.ker_mk' (hyperbolicSubgroup D)
  rw [hker]
  refine le_antisymm ?_ ?_
  · dsimp [hyperbolicSubgroup]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨P, rfl⟩; exact ⟨TauCeti.ExactK0.of P, by simp⟩
  · rintro _ ⟨x, rfl⟩
    have hz : (QuotientAddGroup.mk' (hyperbolicSubgroup D)).comp (hyperbolicHom D) = 0 :=
      TauCeti.ExactK0.hom_ext fun P ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, hyperbolicHom_of,
          AddMonoidHom.zero_apply]
        exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨P, rfl⟩)
    exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun hz x)

/-- $C_2$-coinvariant group $K_0(\mathcal{E})_{C_2} = K_0(\mathcal{E}) / \{x - x^*\}$. -/
def k0Coinvariants {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) : Type u :=
  TauCeti.ExactK0.{u} E ⧸ (AddMonoidHom.id _ - dualK0Endo D).range

instance instAddCommGroupK0Coinvariants {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) : AddCommGroup (k0Coinvariants D) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Descended hyperbolic homomorphism $\bar{H} : K_0(\mathcal{E})_{C_2} \to_+
\mathrm{GW}_0(\mathcal{E})$. -/
def coinvariantHyperbolicHom {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    k0Coinvariants D →+ grothendieckWittGroup D :=
  QuotientAddGroup.lift _ (hyperbolicHom D) fun _ ⟨x, hx⟩ ↦ by
    rw [← hx]; simp [hyperbolicHom_dual]

/-- **Karoubi $C_2$-Coinvariant Exact Sequence**: $K_0(\mathcal{E})_{C_2} \xrightarrow{\bar{H}}
\mathrm{GW}_0(\mathcal{E}) \to W(\mathcal{E}) \to 0$ is exact. -/
theorem karoubi_c2_coinvariant_exact {E : TauCeti.ExactStructure C}
    (D : ExactCategoryWithDuality E) :
    Function.Surjective (wittQuotientHom D) ∧
      (wittQuotientHom D).ker = (coinvariantHyperbolicHom D).range := by
  obtain ⟨hsurj, hker⟩ := gw_coker_eq_witt D
  refine ⟨hsurj, hker.trans (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨QuotientAddGroup.mk' _ x, rfl⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact ⟨x, rfl⟩

/-- Four-periodicity isomorphism $\mathrm{GW}_0^{[n+4]}(\mathcal{E}) \simeq_+
\mathrm{GW}_0^{[n]}(\mathcal{E})$. -/
def gw0PeriodicFourEquiv {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (n : ℤ) :
    grothendieckWittGroup (D.shifted (n + 4)) ≃+ grothendieckWittGroup (D.shifted n) :=
  D.shifted_add_four n ▸ AddEquiv.refl _

theorem gw0_periodic_four {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) (n : ℤ) :
    Nonempty (grothendieckWittGroup (D.shifted (n + 4)) ≃+ grothendieckWittGroup (D.shifted n)) :=
  ⟨gw0PeriodicFourEquiv D n⟩

/-- Identification $\mathrm{GW}_0^{[2]}(\mathcal{E}) \simeq_+ \mathrm{GW}_0^{-\varpi}(\mathcal{E})$
of the degree-$2$ shifted Grothendieck–Witt group with the skew-dual Grothendieck–Witt group. -/
def gw0ShiftTwoSkewEquiv {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    grothendieckWittGroup (D.shifted 2) ≃+ grothendieckWittGroup D.skew :=
  D.shifted_two ▸ AddEquiv.refl _

theorem gw0_shift_two_eq_skew {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    Nonempty (grothendieckWittGroup (D.shifted 2) ≃+ grothendieckWittGroup D.skew) :=
  ⟨gw0ShiftTwoSkewEquiv D⟩

/-- Identity functor isomorphism `Q(𝟭) ≅ 𝟭_{QE}` on Quillen's $Q$-category. -/
def quillenQMapIdIso {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasZeroObject D₀]
    [HasBinaryBiproducts D₀] (E₀ : TauCeti.ExactStructure D₀) :
    CategoryTheory.QuillenExact.QuillenQ.map (𝟭 D₀) TauCeti.ExactStructure.IsConflationExact.id ≅
      𝟭 (CategoryTheory.QuillenExact.QuillenQ E₀) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := 𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ X.obj)
        inv := 𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ X.obj)
        hom_inv_id := Category.comp_id (𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ X.obj))
        inv_hom_id := Category.comp_id (𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ X.obj)) })
    fun {X Y} f ↦ by
      cases X; cases Y
      refine _root_.Quotient.inductionOn f fun R ↦ ?_
      change CategoryTheory.QuillenExact.QuillenQ.mkHom
          (CategoryTheory.QuillenExact.QuillenQ.Roof.map (𝟭 D₀) _ R) ≫
        𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ _) =
        𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₀ _) ≫
          CategoryTheory.QuillenExact.QuillenQ.mkHom R
      rw [Category.comp_id, Category.id_comp]; rfl

/-- Composition functor isomorphism `QF ⋙ QG ≅ Q(F ⋙ G)` on Quillen's $Q$-category. -/
def quillenQMapCompIso {D₁ D₂ D₃ : Type*}
    [Category D₁] [Preadditive D₁] [HasZeroObject D₁] [HasBinaryBiproducts D₁]
    [Category D₂] [Preadditive D₂] [HasZeroObject D₂] [HasBinaryBiproducts D₂]
    [Category D₃] [Preadditive D₃] [HasZeroObject D₃] [HasBinaryBiproducts D₃]
    {E₁ : TauCeti.ExactStructure D₁} {E₂ : TauCeti.ExactStructure D₂}
    {E₃ : TauCeti.ExactStructure D₃} (F : D₁ ⥤ D₂) [F.Additive] (G : D₂ ⥤ D₃) [G.Additive]
    (hF : E₁.IsConflationExact E₂ F) (hG : E₂.IsConflationExact E₃ G) :
    CategoryTheory.QuillenExact.QuillenQ.map F hF ⋙
        CategoryTheory.QuillenExact.QuillenQ.map G hG ≅
      CategoryTheory.QuillenExact.QuillenQ.map (F ⋙ G) (hF.comp hG) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := 𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj X.obj)))
        inv := 𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj X.obj)))
        hom_inv_id := Category.comp_id
          (𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj X.obj))))
        inv_hom_id := Category.comp_id
          (𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj X.obj)))) })
    fun {X Y} f ↦ by
      refine _root_.Quotient.inductionOn f fun R ↦ ?_
      change CategoryTheory.QuillenExact.QuillenQ.mkHom
          (CategoryTheory.QuillenExact.QuillenQ.Roof.map G hG
            (CategoryTheory.QuillenExact.QuillenQ.Roof.map F hF R)) ≫
        𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj Y.obj))) =
        𝟙 (CategoryTheory.QuillenExact.QuillenQ.of E₃ (G.obj (F.obj X.obj))) ≫
          CategoryTheory.QuillenExact.QuillenQ.mkHom
            (CategoryTheory.QuillenExact.QuillenQ.Roof.map (F ⋙ G) (hF.comp hG) R)
      rw [Category.comp_id, Category.id_comp]; rfl

/-- Contravariant $C_2$-duality self-equivalence $Q\mathcal{E} \simeq Q\mathcal{E}$ induced by
composing $(Q\mathcal{E} \simeq Q(\mathcal{E}^{\mathrm{op}}))$ with $Q((-)^*)$. -/
def quillenQDualityEquiv {E : TauCeti.ExactStructure C} (D : ExactCategoryWithDuality E) :
    CategoryTheory.QuillenExact.QuillenQ E ≌ CategoryTheory.QuillenExact.QuillenQ E := by
  let dualInv : C ⥤ Cᵒᵖ :=
    { obj := fun X ↦ op (D.objDual X)
      map := fun f ↦ (D.homDual f).op
      map_id := fun X ↦ by simp
      map_comp := fun f g ↦ by simp [D.homDual_comp] }
  have hAddInv : dualInv.Additive :=
    ⟨by intro X Y f g; apply Quiver.Hom.unop_inj; simp [dualInv]⟩
  have hExactInv : E.IsConflationExact E.op dualInv :=
    ⟨fun {S} hS ↦ by
      have hSop : E.op.Conflation S.op := (E.op_conflation S.op).mpr (by cases S; exact hS)
      have hSd : E.Conflation (S.op.map D.dual) := D.exact_dual.map_conflation hSop
      exact (E.op_conflation (S.map dualInv)).mpr hSd⟩
  have hComp1 : dualInv ⋙ D.dual ≅ 𝟭 C :=
    (NatIso.ofComponents (fun X ↦ D.can X) fun f ↦ D.can_naturality f).symm
  have hComp2 : D.dual ⋙ dualInv ≅ 𝟭 Cᵒᵖ :=
    NatIso.ofComponents (fun X ↦ (D.can X.unop).op) fun {X Y} f ↦
      Quiver.Hom.unop_inj (D.can_naturality f.unop).symm
  let unitDual : 𝟭 (CategoryTheory.QuillenExact.QuillenQ E.op) ≅
      CategoryTheory.QuillenExact.QuillenQ.map D.dual D.exact_dual ⋙
        CategoryTheory.QuillenExact.QuillenQ.map dualInv hExactInv :=
    (quillenQMapIdIso E.op).symm ≪≫
      (CategoryTheory.QuillenExact.QuillenQ.mapNatIso
        (D.exact_dual.comp hExactInv) TauCeti.ExactStructure.IsConflationExact.id hComp2).symm ≪≫
      (quillenQMapCompIso D.dual dualInv D.exact_dual hExactInv).symm
  let counitDual : CategoryTheory.QuillenExact.QuillenQ.map dualInv hExactInv ⋙
        CategoryTheory.QuillenExact.QuillenQ.map D.dual D.exact_dual ≅
      𝟭 (CategoryTheory.QuillenExact.QuillenQ E) :=
    quillenQMapCompIso dualInv D.dual hExactInv D.exact_dual ≪≫
      CategoryTheory.QuillenExact.QuillenQ.mapNatIso
        (hExactInv.comp D.exact_dual) TauCeti.ExactStructure.IsConflationExact.id hComp1 ≪≫
      quillenQMapIdIso E
  let eDual : CategoryTheory.QuillenExact.QuillenQ E.op ≌
      CategoryTheory.QuillenExact.QuillenQ E :=
    CategoryTheory.Equivalence.mk
      (CategoryTheory.QuillenExact.QuillenQ.map D.dual D.exact_dual)
      (CategoryTheory.QuillenExact.QuillenQ.map dualInv hExactInv) unitDual counitDual
  exact (CategoryTheory.QuillenExact.QuillenQ.opEquiv E).symm.trans eDual

end GrothendieckWittGroup

/-! ### 2. Classical Computations over $\mathbb{C}$, $\mathbb{R}$, $\mathbb{F}_q$, and Fields -/

section ClassicalComputations

universe u

/-- Binary diagonal identity $\langle a, b \rangle = \langle a + b, ab(a + b) \rangle$ in
`TauCeti.RegularFormClass K` whenever $a + b \ne 0$. -/
theorem binary_sum_iso_of_add_ne_zero {K : Type u} [Field K]
    (a b : Kˣ) (hab : (a : K) + (b : K) ≠ 0) :
    let s : Kˣ := Units.mk0 ((a : K) + (b : K)) hab
    Quotient.mk (TauCeti.regularFormSetoid K) ⟨2, ![a, b]⟩ =
      Quotient.mk (TauCeti.regularFormSetoid K) ⟨2, ![s, a * b * s]⟩ := by
  intro s
  refine (TauCeti.RegularFormClass.mk_eq_mk_iff).mpr ⟨QuadraticMap.IsometryEquiv.symm ?_⟩
  let sinv : K := ↑s⁻¹
  have hs_mul : sinv * ((a : K) + (b : K)) = 1 := s.inv_mul
  refine
    { toFun := fun u ↦ ![u 0 + (b : K) * u 1, u 0 - (a : K) * u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun z ↦ ![sinv * ((a : K) * z 0 + (b : K) * z 1), sinv * (z 0 - z 1)]
      left_inv := fun u ↦ by
        ext i; fin_cases i
        · dsimp; calc sinv * ((a : K) * (u 0 + b * u 1) + b * (u 0 - a * u 1))
            _ = (sinv * ((a : K) + b)) * u 0 := by ring
            _ = u 0 := by rw [hs_mul, one_mul]
        · dsimp; calc sinv * ((u 0 + (b : K) * u 1) - (u 0 - a * u 1))
            _ = (sinv * ((a : K) + b)) * u 1 := by ring
            _ = u 1 := by rw [hs_mul, one_mul]
      right_inv := fun z ↦ by
        ext i; fin_cases i
        · dsimp; calc sinv * ((a : K) * z 0 + b * z 1) + b * (sinv * (z 0 - z 1))
            _ = (sinv * ((a : K) + b)) * z 0 := by ring
            _ = z 0 := by rw [hs_mul, one_mul]
        · dsimp; calc sinv * ((a : K) * z 0 + b * z 1) - a * (sinv * (z 0 - z 1))
            _ = (sinv * ((a : K) + b)) * z 1 := by ring
            _ = z 1 := by rw [hs_mul, one_mul]
      map_app' := fun u ↦ by
        rw [TauCeti.presentedForm_two, TauCeti.presentedForm_two]
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, s, Units.val_mk0]
        ring }

/-- **Grothendieck–Witt Ring of a Separably/Algebraically Closed Field**: dimension induces
`ringGW0 K ≃+* ℤ` whenever `[IsSepClosed K] [Invertible (2 : K)]`. -/
def gw0AlgClosedEquiv (K : Type u) [Field K] [IsSepClosed K] [Invertible (2 : K)] :
    ringGW0 K ≃+* ℤ := by
  have hbij : Function.Bijective (TauCeti.WittGrothendieckRing.rank (K := K)) := by
    refine ⟨fun x y hxy ↦ ?_, fun n ↦ ⟨n, map_intCast _ n⟩⟩
    obtain ⟨a₁, b₁, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck x
    obtain ⟨a₂, b₂, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck y
    simp only [map_sub, TauCeti.WittGrothendieckRing.rank_toWittGrothendieck] at hxy
    have hnat : (a₁ + b₂).rank = (a₂ + b₁).rank := by
      rw [TauCeti.RegularFormClass.rank_add, TauCeti.RegularFormClass.rank_add]; omega
    have heq := TauCeti.RegularFormClass.rank_injective_of_isSepClosed hnat
    have hgw := congrArg (TauCeti.toWittGrothendieck (K := K)) heq
    rw [map_add, map_add] at hgw; linear_combination hgw
  exact (ringGW0FieldEquiv K).trans (RingEquiv.ofBijective _ hbij)

theorem gw0_algClosed_equiv (K : Type u) [Field K] [IsAlgClosed K] [Invertible (2 : K)] :
    Nonempty (ringGW0 K ≃+* ℤ) :=
  ⟨gw0AlgClosedEquiv K⟩

/-- **Witt Ring of a Separably/Algebraically Closed Field**: dimension modulo $2$ induces
`ringWittGroup K ≃+* ZMod 2` whenever `[IsSepClosed K] [Invertible (2 : K)]`. -/
def wittAlgClosedEquivZMod2 (K : Type u) [Field K] [IsSepClosed K] [Invertible (2 : K)] :
    ringWittGroup K ≃+* ZMod 2 :=
  (ringWittGroupFieldEquiv K).trans (TauCeti.WittRing.equivZModTwoOfIsSepClosed (K := K))

theorem witt_algClosed_equiv_zmod2 (K : Type u) [Field K] [IsAlgClosed K] [Invertible (2 : K)] :
    Nonempty (ringWittGroup K ≃+* ZMod 2) :=
  ⟨wittAlgClosedEquivZMod2 K⟩

/-- Concrete complex-number witness `ringGW0 ℂ ≃+* ℤ`. -/
def gw0ComplexEquiv : ringGW0 ℂ ≃+* ℤ :=
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  gw0AlgClosedEquiv ℂ

/-- Parity subring $\{(r, s) \in \mathbb{Z} \times \mathbb{Z} \mid 2 \mid (r - s)\}$ classifying
`(rank, signature)` over real closed fields. -/
def realParitySubring : Subring (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | Even (p.1 - p.2)}
  mul_mem' := fun {a b} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ by
    refine ⟨k₁ * b.1 + a.2 * k₂, ?_⟩
    change a.1 * b.1 - a.2 * b.2 = _
    have ha : a.1 = a.2 + 2 * k₁ := by linarith
    have hb : b.1 = b.2 + 2 * k₂ := by linarith
    rw [ha, hb]; ring
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
    ⟨k₁ + k₂, by change (a.1 + b.1) - (a.2 + b.2) = _; linarith⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun {a} ⟨k, hk⟩ ↦ ⟨-k, by change -a.1 - -a.2 = _; linarith⟩

/-- **Sylvester Law of Inertia Ring Isomorphism**: `(rank, signature)` identifies `ringGW0 ℝ` as a
ring with `realParitySubring`. -/
def gw0RealParitySubringEquiv : ringGW0 ℝ ≃+* realParitySubring := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let rk := TauCeti.WittGrothendieckRing.rank (K := ℝ)
  let sg := TauCeti.WittGrothendieckRing.signature (K := ℝ)
  let gNeg : TauCeti.WittGrothendieckRing ℝ :=
    TauCeti.toWittGrothendieck (Quotient.mk (TauCeti.regularFormSetoid ℝ) ⟨1, fun _ ↦ (-1 : ℝˣ)⟩)
  have hrk_g : rk gNeg = 1 := by simp [rk, gNeg]
  have hsg_g : sg gNeg = -1 := by
    dsimp [sg, gNeg]
    rw [TauCeti.WittGrothendieckRing.signature_toWittGrothendieck,
      TauCeti.RegularFormClass.signature_mk_rankOne]
    norm_num
  have heven_reg (x : TauCeti.RegularFormClass ℝ) :
      Even ((x.rank : ℤ) - TauCeti.RegularFormClass.signature x) := by
    refine TauCeti.RegularFormClass.induction_on_rankOne x ⟨0, by simp⟩ fun y a ⟨k, hk⟩ ↦ ?_
    rw [TauCeti.RegularFormClass.rank_add, TauCeti.RegularFormClass.rank_mk,
      TauCeti.RegularFormClass.signature_add, TauCeti.RegularFormClass.signature_mk_rankOne]
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha
    · refine ⟨k + 1, ?_⟩; simp [not_lt_of_gt ha]; omega
    · refine ⟨k, ?_⟩; simp [ha]; omega
  have hmem (z : TauCeti.WittGrothendieckRing ℝ) : (rk z, sg z) ∈ realParitySubring := by
    obtain ⟨x, y, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck z
    obtain ⟨k₁, hk₁⟩ := heven_reg x
    obtain ⟨k₂, hk₂⟩ := heven_reg y
    refine ⟨k₁ - k₂, ?_⟩
    simp only [rk, sg, map_sub, TauCeti.WittGrothendieckRing.rank_toWittGrothendieck,
      TauCeti.WittGrothendieckRing.signature_toWittGrothendieck]
    linarith
  let φ : TauCeti.WittGrothendieckRing ℝ →+* realParitySubring :=
    (RingHom.prod rk sg).codRestrict realParitySubring hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨⟨r, s⟩, k, hk⟩ ↦ ?_⟩
    · have hrk : rk x = rk y := congrArg (fun p : realParitySubring ↦ p.1.1) hxy
      have hsg : sg x = sg y := congrArg (fun p : realParitySubring ↦ p.1.2) hxy
      obtain ⟨a₁, b₁, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck x
      obtain ⟨a₂, b₂, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck y
      simp only [rk, sg, map_sub, TauCeti.WittGrothendieckRing.rank_toWittGrothendieck,
        TauCeti.WittGrothendieckRing.signature_toWittGrothendieck] at hrk hsg
      have heq : a₁ + b₂ = a₂ + b₁ :=
        (TauCeti.RegularFormClass.eq_iff_rank_eq_and_signature_eq (K := ℝ)).mpr
          ⟨by rw [TauCeti.RegularFormClass.rank_add, TauCeti.RegularFormClass.rank_add]; omega,
           by rw [TauCeti.RegularFormClass.signature_add,
                TauCeti.RegularFormClass.signature_add]; linarith⟩
      have hgw := congrArg (TauCeti.toWittGrothendieck (K := ℝ)) heq
      rw [map_add, map_add] at hgw; linear_combination hgw
    · dsimp at hk
      let p : ℤ := s + k
      let q : ℤ := k
      refine ⟨p • (1 : TauCeti.WittGrothendieckRing ℝ) + q • gNeg, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change rk _ = r; simp [map_add, hrk_g, p, q]; omega
      · change sg _ = s; simp [map_add, hsg_g, sg, p, q]
  exact (ringGW0FieldEquiv ℝ).trans (RingEquiv.ofBijective φ hbij)

/-- **Sylvester Law of Inertia Additive Isomorphism**: `(rk_+, rk_-)` identifies
`ringGW0 ℝ ≃+ ℤ × ℤ`. -/
def gw0RealAddEquiv : ringGW0 ℝ ≃+ ℤ × ℤ :=
  gw0RealParitySubringEquiv.toAddEquiv.trans
    { toFun := fun p ↦ ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
      invFun := fun q ↦ ⟨(q.1 + q.2, q.1 - q.2), q.2, by dsimp; ring⟩
      left_inv := fun ⟨⟨r, s⟩, k, hk⟩ ↦ by
        dsimp at hk; apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)
      right_inv := fun ⟨a, b⟩ ↦ by dsimp; apply Prod.ext <;> omega
      map_add' := fun ⟨⟨r₁, s₁⟩, k₁, hk₁⟩ ⟨⟨r₂, s₂⟩, k₂, hk₂⟩ ↦ by
        dsimp at hk₁ hk₂ ⊢; apply Prod.ext <;> omega }

theorem gw0_real_equiv_int_prod_int : Nonempty (ringGW0 ℝ ≃+ ℤ × ℤ) :=
  ⟨gw0RealAddEquiv⟩

/-- **Real Witt Ring Isomorphism**: signature induces `ringWittGroup ℝ ≃+* ℤ`. -/
def wittRealEquivInt : ringWittGroup ℝ ≃+* ℤ :=
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  (ringWittGroupFieldEquiv ℝ).trans (TauCeti.WittRing.equivInt (K := ℝ))

theorem witt_real_equiv_int : Nonempty (ringWittGroup ℝ ≃+* ℤ) :=
  ⟨wittRealEquivInt⟩

/-- **Grothendieck–Witt Group of a Finite Field of Odd Characteristic**: `(rank, discr)` induces an
additive isomorphism `ringGW0 K ≃+ ℤ × ZMod 2`. -/
def gw0FiniteFieldOddAddEquiv (K : Type u) [Field K] [Finite K] [Invertible (2 : K)] :
    ringGW0 K ≃+ ℤ × ZMod 2 := by
  have hchar : ringChar K ≠ 2 :=
    fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd
  let c : K := (_root_.FiniteField.exists_nonsquare hchar).choose
  have hc : ¬IsSquare c := (_root_.FiniteField.exists_nonsquare hchar).choose_spec
  let u : Kˣ := Units.mk0 c (fun hc0 ↦ hc (hc0 ▸ IsSquare.zero))
  have hu_ne : TauCeti.squareClass u ≠ 0 := by
    rw [Ne, TauCeti.squareClass_eq_zero_iff, ← Units.isSquare_coe_iff]; exact hc
  have hcard2 : Nat.card (TauCeti.SquareClassGroup K) = 2 :=
    TauCeti.natCard_squareClassGroup_of_finite (K := K)
  have hsc_cases (s : TauCeti.SquareClassGroup K) : s = 0 ∨ s = TauCeti.squareClass u := by
    classical
    have : Finite (TauCeti.SquareClassGroup K) :=
      Nat.finite_of_card_ne_zero (by rw [hcard2]; decide)
    let _ : Fintype (TauCeti.SquareClassGroup K) := Fintype.ofFinite _
    have hcard_fs : ({0, TauCeti.squareClass u} : Finset _).card =
        Fintype.card (TauCeti.SquareClassGroup K) := by
      rw [Finset.card_pair hu_ne.symm, ← Nat.card_eq_fintype_card, hcard2]
    have huniv : ({0, TauCeti.squareClass u} : Finset _) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard_fs
    have hmem : s ∈ ({0, TauCeti.squareClass u} : Finset _) := huniv ▸ Finset.mem_univ s
    simpa using hmem
  let scEquiv : TauCeti.SquareClassGroup K ≃+ ZMod 2 :=
    { toFun := fun s ↦ @ite _ (s = 0) (Classical.propDecidable _) 0 1
      invFun := fun z ↦ if z = 0 then 0 else TauCeti.squareClass u
      left_inv := fun s ↦ by rcases hsc_cases s with rfl | rfl <;> simp [hu_ne]
      right_inv := fun z ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp [hu_ne]
      map_add' := fun s₁ s₂ ↦ by
        have h2u : TauCeti.squareClass u + TauCeti.squareClass u = 0 := by
          simpa [two_nsmul] using ZModModule.char_nsmul_eq_zero 2 (TauCeti.squareClass u)
        rcases hsc_cases s₁ with rfl | rfl <;> rcases hsc_cases s₂ with rfl | rfl
        · simp
        · simp [hu_ne]
        · simp [hu_ne]
        · have h0 : @ite (ZMod 2) ((0 : TauCeti.SquareClassGroup K) = 0)
              (Classical.propDecidable _) 0 1 = 0 := by simp
          have h1 : @ite (ZMod 2) (TauCeti.squareClass u = 0)
              (Classical.propDecidable _) 0 1 = 1 := by simp [hu_ne]
          rw [h2u, h0, h1]; decide }
  let gwDiscr : TauCeti.WittGrothendieckRing K →+ TauCeti.SquareClassGroup K :=
    (Algebra.GrothendieckAddGroup.lift TauCeti.RegularFormClass.discrHom).comp
      (TauCeti.WittGrothendieckRing.equivGrothendieck (K := K)).toAddMonoidHom
  have hgwDiscr_of (x : TauCeti.RegularFormClass K) :
      gwDiscr (TauCeti.toWittGrothendieck x) = TauCeti.RegularFormClass.discr x := by
    dsimp [gwDiscr]
    rw [TauCeti.toWittGrothendieck_apply, Algebra.GrothendieckAddGroup.lift_apply_of]
    exact TauCeti.RegularFormClass.discrHom_apply x
  let φ : TauCeti.WittGrothendieckRing K →+ ℤ × ZMod 2 :=
    (TauCeti.WittGrothendieckRing.rank (K := K)).toAddMonoidHom.prod
      (scEquiv.toAddMonoidHom.comp gwDiscr)
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨n, z⟩ ↦ ?_⟩
    · have hrk : TauCeti.WittGrothendieckRing.rank x = TauCeti.WittGrothendieckRing.rank y :=
        congrArg Prod.fst hxy
      have hd : gwDiscr x = gwDiscr y := scEquiv.injective (congrArg Prod.snd hxy)
      obtain ⟨a₁, b₁, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck x
      obtain ⟨a₂, b₂, rfl⟩ := TauCeti.exists_eq_sub_toWittGrothendieck y
      simp only [map_sub, TauCeti.WittGrothendieckRing.rank_toWittGrothendieck, hgwDiscr_of]
        at hrk hd
      have heq : a₁ + b₂ = a₂ + b₁ :=
        (TauCeti.RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite (a₁ + b₂) (a₂ + b₁)).mpr
          ⟨by rw [TauCeti.RegularFormClass.rank_add, TauCeti.RegularFormClass.rank_add]; omega,
           by rw [TauCeti.RegularFormClass.discr_add, TauCeti.RegularFormClass.discr_add]
              exact sub_eq_sub_iff_add_eq_add.mp hd⟩
      have hgw := congrArg (TauCeti.toWittGrothendieck (K := K)) heq
      rw [map_add, map_add] at hgw; linear_combination hgw
    · let eu : TauCeti.WittGrothendieckRing K :=
        TauCeti.toWittGrothendieck (Quotient.mk (TauCeti.regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1
      have hrk_eu : TauCeti.WittGrothendieckRing.rank eu = 0 := by simp [eu]
      have hgw1 : gwDiscr 1 = 0 := by
        rw [← map_one TauCeti.toWittGrothendieck, hgwDiscr_of,
          TauCeti.RegularFormClass.discr_one]
      have hd_eu : gwDiscr eu = TauCeti.squareClass u := by
        dsimp [eu]
        rw [map_sub, hgwDiscr_of, hgw1, sub_zero, TauCeti.RegularFormClass.discr_mk,
          Fin.prod_univ_one]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
      · refine ⟨n • (1 : TauCeti.WittGrothendieckRing K), Prod.ext ?_ ?_⟩
        · change TauCeti.WittGrothendieckRing.rank (n • 1) = n; simp
        · change scEquiv (gwDiscr (n • 1)) = 0
          rw [map_zsmul, ← map_one TauCeti.toWittGrothendieck, hgwDiscr_of,
            TauCeti.RegularFormClass.discr_one, zsmul_zero, map_zero]
      · refine ⟨n • (1 : TauCeti.WittGrothendieckRing K) + eu, Prod.ext ?_ ?_⟩
        · change TauCeti.WittGrothendieckRing.rank (n • 1 + eu) = n
          simp [map_add, hrk_eu]
        · change scEquiv (gwDiscr (n • 1 + eu)) = 1
          rw [map_add, map_zsmul, ← map_one TauCeti.toWittGrothendieck, hgwDiscr_of,
            TauCeti.RegularFormClass.discr_one, zsmul_zero, zero_add, hd_eu]
          dsimp [scEquiv]; simp [hu_ne]
  exact (ringGW0FieldEquiv K).toAddEquiv.trans (AddEquiv.ofBijective φ hbij)

/-- **Finite-Field Odd Witt Cardinality and $\mathrm{GW}_0$ Structure**: over any finite field `K`
with `2 ∈ Kˣ`, `Nat.card (ringWittGroup K) = 4` and `ringGW0 K ≃+ ℤ × ZMod 2`. -/
theorem gw0_finiteField_odd_card_four (K : Type u) [Field K] [Finite K] [Invertible (2 : K)] :
    Nat.card (ringWittGroup K) = 4 ∧ Nonempty (ringGW0 K ≃+ ℤ × ZMod 2) :=
  ⟨(Nat.card_congr (ringWittGroupFieldEquiv K).toEquiv).trans
      (TauCeti.WittRing.natCard_of_finite (K := K)),
    ⟨gw0FiniteFieldOddAddEquiv K⟩⟩

/-- Combined real and odd-prime-power `GaloisField p k` computation (`p ≠ 2`). -/
theorem gw0_and_witt_real_and_finiteField (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    Nonempty (ringGW0 ℝ ≃+ ℤ × ℤ) ∧ Nonempty (ringWittGroup ℝ ≃+* ℤ) ∧
      (let _ : Invertible (2 : GaloisField p k) := by
        refine invertibleOfNonzero fun h20 ↦ ?_
        have hp_prime : p.Prime := Fact.out
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p k) p 2).mp h20
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | rfl
        · exact hp_prime.ne_one hp1
        · exact hp rfl
       Nat.card (ringWittGroup (GaloisField p k)) = 4) := by
  refine ⟨gw0_real_equiv_int_prod_int, witt_real_equiv_int, ?_⟩
  let _ : Invertible (2 : GaloisField p k) := by
    refine invertibleOfNonzero fun h20 ↦ ?_
    have hp_prime : p.Prime := Fact.out
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p k) p 2).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | rfl
    · exact hp_prime.ne_one hp1
    · exact hp rfl
  exact (gw0_finiteField_odd_card_four (GaloisField p k)).1

/-- **Symplectic Field Grothendieck–Witt Isomorphism**: half-dimension induces
`symplecticGW0 K ≃+ ℤ` over any field `K` of arbitrary characteristic. -/
def gw0SymplecticFieldEquivInt (K : Type u) [Field K] : symplecticGW0 K ≃+ ℤ := by
  have hbij : Function.Bijective (symplecticHalfRankHom K) := by
    have hplane : symplecticHalfRankHom K (symplecticGW0Of (ProjAltSpace.stdPlane K)) = 1 := by
      change ((Module.finrank K
        (LinearMap.range (ProjAltSpace.stdPlane K).proj.mulVecLin) / 2 : ℕ) : ℤ) = 1
      let Pstd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := (ProjAltSpace.stdPlane K).proj
      have hid : Pstd = 1 := by
        dsimp [Pstd]
        ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      change ((Module.finrank K (LinearMap.range Pstd.mulVecLin) / 2 : ℕ) : ℤ) = 1
      rw [hid, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      norm_num
    have hS_eq (S : ProjAltSpace K) :
        symplecticGW0Of S =
          symplecticHalfRankHom K (symplecticGW0Of S) •
            symplecticGW0Of (ProjAltSpace.stdPlane K) := by
      let V := LinearMap.range S.proj.mulVecLin
      let B := (S.gram.toBilin').restrict V
      have hAlt : LinearMap.BilinForm.IsAlt B :=
        fun v ↦ by simpa [B, Matrix.toBilin'_apply'] using S.gram_alt v.1
      have hmem (v : V) : S.proj.mulVec v.1 = v.1 := by
        obtain ⟨u, hu⟩ := v.2; rw [← hu]
        change S.proj.mulVec (S.proj.mulVec u) = S.proj.mulVec u
        rw [Matrix.mulVec_mulVec, S.isIdem]
      have hnd : B.Nondegenerate :=
        (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr fun v hv ↦ by
          obtain ⟨B', hB'1, _, _, hB'4⟩ := S.unimodular
          ext i; simp only [Submodule.coe_zero, Pi.zero_apply]
          let w : S.idx.toType → K := B'.mulVec (Pi.single i 1)
          have hw : w ∈ V :=
            ⟨w, by change S.proj.mulVec (B'.mulVec _) = _; rw [Matrix.mulVec_mulVec, hB'1]⟩
          have h0 : dotProduct v.1 (S.gram.mulVec w) = 0 := by
            simpa [B, Matrix.toBilin'_apply'] using hv ⟨w, hw⟩
          dsimp [w] at h0
          rw [Matrix.mulVec_mulVec, hB'4, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            hmem v, dotProduct_single, mul_one] at h0
          exact h0
      obtain ⟨m, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J hAlt hnd
      have hfinV : Module.finrank K V = 2 * m := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
      have hhrk : symplecticHalfRankHom K (symplecticGW0Of S) = (m : ℤ) := by
        change ((Module.finrank K V / 2 : ℕ) : ℤ) = (m : ℤ)
        rw [hfinV, Nat.mul_div_cancel_left m zero_lt_two]
      let U : Matrix S.idx.toType (Fin m ⊕ Fin m) K := fun j k ↦ (b k).1 j
      let W : Matrix (Fin m ⊕ Fin m) S.idx.toType K := fun k j ↦
        b.repr ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
      have hW_repr (v : V) (k : Fin m ⊕ Fin m) : (W.mulVec v.1) k = b.repr v k := by
        let rk : V →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
        have hv_eq : v = ∑ j, v.1 j • ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
          apply Subtype.ext; rw [Submodule.coe_sum]
          calc v.1 = S.proj.mulVec v.1 := (hmem v).symm
            _ = S.proj.mulVec (∑ j, v.1 j • Pi.single j 1) := by
                congr 1; ext i; simp [Finset.sum_apply, Pi.single_apply]
            _ = ∑ j, v.1 j • S.proj.mulVec (Pi.single j 1) := by
                rw [Matrix.mulVec_sum]
                exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
        have hrepr := congrArg rk hv_eq
        rw [map_sum] at hrepr; change ∑ j, W k j * v.1 j = rk v; rw [hrepr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]; exact mul_comm _ _
      have hU_sum (x : Fin m ⊕ Fin m → K) : U.mulVec x = (∑ k, x k • b k).1 := by
        rw [Submodule.coe_sum]; ext j
        simp only [U, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hWP : W * S.proj = W := by
        ext k j
        let vj : V := ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
        have hmul : (W * S.proj) k j = (W.mulVec vj.1) k := by
          rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun l _ ↦ by dsimp [vj]; rw [Matrix.mulVec_single_one]; rfl
        rw [hmul, hW_repr vj k]
      let Hm : ProjAltSpace K := ProjAltSpace.hyperbolic ⟨.fin m, 1, by simp⟩
      let PHm : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := Hm.proj
      have hid_Hm : PHm = 1 := by
        dsimp [PHm, Hm]
        ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      have eSHm : Hm.Isometry S :=
        { hom := U, inv := W,
          proj_mul_hom := by
            apply Matrix.ext_of_mulVec_single fun k ↦ ?_
            rw [← Matrix.mulVec_mulVec, hU_sum, hmem]
          hom_mul_proj := by change U * PHm = U; rw [hid_Hm, Matrix.mul_one]
          proj_mul_inv := by change PHm * W = W; rw [hid_Hm, Matrix.one_mul]
          inv_mul_proj := hWP
          inv_mul_hom := by
            change W * U = PHm; rw [hid_Hm]
            apply Matrix.ext_of_mulVec_single fun k ↦ ?_
            rw [← Matrix.mulVec_mulVec, hU_sum]
            ext l; rw [hW_repr _ l, Matrix.one_mulVec]
            have hsum_single :
                ∑ x, (Pi.single k (1 : K) : Fin m ⊕ Fin m → K) x • b x = b k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
            rw [hsum_single, b.repr_self, Finsupp.single_apply, Pi.single_apply]
            rcases eq_or_ne k l with rfl | hkl
            · simp
            · simp [hkl, hkl.symm]
          hom_mul_inv := by
            apply Matrix.ext_of_mulVec_single fun j ↦ ?_
            conv_lhs => rw [← hWP]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            let vj : V := ⟨S.proj.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
            change U.mulVec (W.mulVec vj.1) = vj.1; rw [hU_sum]
            have hsum_v : ∑ k, (W.mulVec vj.1) k • b k = vj := by
              conv_rhs => rw [← b.sum_repr vj]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [hW_repr vj k]
            rw [hsum_v]
          preserve_gram := by
            change U.transpose * S.gram * U =
              Matrix.fromBlocks 0 (-(1 : Matrix (Fin m) (Fin m) K).transpose) 1 0
            ext k l
            have hUk (x : Fin m ⊕ Fin m) : U.mulVec (Pi.single x 1) = (b x).1 := by
              ext i; simp [U, Matrix.mulVec, dotProduct_single]
            have hentry : (U.transpose * S.gram * U) k l = B (b k) (b l) := by
              calc (U.transpose * S.gram * U) k l
                _ = dotProduct (Pi.single k 1)
                      ((U.transpose * S.gram * U).mulVec (Pi.single l 1)) := by
                    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl
                _ = dotProduct (b k).1 (S.gram.mulVec (b l).1) := by
                    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                      Matrix.vecMul_transpose, hUk, hUk]
                _ = B (b k) (b l) := by simp [B, Matrix.toBilin'_apply']
            have hBkl : B (b k) (b l) = Matrix.J (Fin m) K k l := by
              rw [← LinearMap.BilinForm.toMatrix_apply b B k l, hb]
            rw [hentry, hBkl]
            rcases k with k | k <;> rcases l with l | l <;> simp [Matrix.J] }
      have horth_gw (A₁ A₂ : ProjAltSpace K) :
          symplecticGW0Of (A₁.orthSum A₂) = symplecticGW0Of A₁ + symplecticGW0Of A₂ := by
        have hm : FreeAbelianGroup.of (A₁.orthSum A₂) -
            (FreeAbelianGroup.of A₁ + FreeAbelianGroup.of A₂) ∈ altGWRelSubgroup K := by
          rw [sub_add_eq_sub_sub]; exact AddSubgroup.subset_closure (AltGWRel.orthSum A₁ A₂)
        exact QuotientAddGroup.eq.mpr
          (by simpa [neg_add_eq_sub] using (altGWRelSubgroup K).neg_mem hm)
      have hiso_gw {A₁ A₂ : ProjAltSpace K} (e : A₁.Isometry A₂) :
          symplecticGW0Of A₁ = symplecticGW0Of A₂ :=
        QuotientAddGroup.eq.mpr <| by
          simpa [neg_add_eq_sub] using (altGWRelSubgroup K).neg_mem
            (AddSubgroup.subset_closure (AltGWRel.isometry e))
      have heq1 : symplecticGW0Of S = symplecticGW0Of Hm := hiso_gw eSHm.symm
      obtain ⟨ePow⟩ := symplecticHyperbolic_iso_iterStdPlane K m
      have heq2 : symplecticGW0Of Hm = (m : ℤ) • symplecticGW0Of (ProjAltSpace.stdPlane K) := by
        have hrec : ∀ k : ℕ, symplecticGW0Of
            (Nat.rec (ProjAltSpace.zero K)
              (fun _ acc ↦ (ProjAltSpace.stdPlane K).orthSum acc) k) =
            (k : ℤ) • symplecticGW0Of (ProjAltSpace.stdPlane K) := by
          intro k; induction k with
          | zero =>
            simp only [Nat.cast_zero, zero_smul]
            have h2z := horth_gw (ProjAltSpace.zero K) (ProjAltSpace.zero K)
            have ezz : ((ProjAltSpace.zero K).orthSum (ProjAltSpace.zero K)).Isometry
                (ProjAltSpace.zero K) :=
              { hom := 0, inv := 0,
                proj_mul_hom := by ext i; exact PEmpty.elim i,
                hom_mul_proj := by ext i; exact PEmpty.elim i,
                proj_mul_inv := by ext i; rcases i with i | i <;> exact PEmpty.elim i,
                inv_mul_proj := by ext i; rcases i with i | i <;> exact PEmpty.elim i,
                inv_mul_hom := by ext i; rcases i with i | i <;> exact PEmpty.elim i,
                hom_mul_inv := by ext i; exact PEmpty.elim i,
                preserve_gram := by ext i; rcases i with i | i <;> exact PEmpty.elim i }
            rw [hiso_gw ezz] at h2z; exact add_left_cancel (h2z.symm.trans (add_zero _).symm)
          | succ k ihk =>
            dsimp only; rw [horth_gw, ihk, Nat.cast_succ, add_comm (k : ℤ) 1, add_smul, one_smul]
        exact (hiso_gw ePow).trans (hrec m)
      rw [hhrk, heq1, heq2]
    let ψ : ℤ →+ symplecticGW0 K := zmultiplesHom _ (symplecticGW0Of (ProjAltSpace.stdPlane K))
    have hφψ (n : ℤ) : symplecticHalfRankHom K (ψ n) = n := by
      dsimp [ψ]; rw [map_zsmul, hplane, smul_eq_mul, mul_one]
    let f₁ := (ψ.comp (symplecticHalfRankHom K)).comp (QuotientAddGroup.mk' _)
    let f₂ := QuotientAddGroup.mk' (altGWRelSubgroup K)
    have hf : f₁ = f₂ := FreeAbelianGroup.lift.symm.injective (funext fun S ↦ (hS_eq S).symm)
    have hψφ (z : symplecticGW0 K) : ψ (symplecticHalfRankHom K z) = z :=
      QuotientAddGroup.induction_on z fun w ↦ DFunLike.congr_fun hf w
    exact ⟨Function.LeftInverse.injective hψφ, fun n ↦ ⟨ψ n, hφψ n⟩⟩
  exact AddEquiv.ofBijective (symplecticHalfRankHom K) hbij

theorem gw0_symplectic_field_equiv_int (K : Type u) [Field K] :
    Nonempty (symplecticGW0 K ≃+ ℤ) :=
  ⟨gw0SymplecticFieldEquivInt K⟩

/-- **Vanishing of the Symplectic Witt Group over a Field**: $W^{-1}(K) = 0$ for every field `K`
of arbitrary characteristic. -/
theorem witt_symplectic_field_subsingleton (K : Type u) [Field K] :
    Subsingleton (symplecticWittGroup K) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices ∀ z : symplecticWittGroup K, z = 0 by rw [this x, this y]
  intro z
  let q : symplecticGW0 K →+ symplecticWittGroup K := QuotientAddGroup.mk' _
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  change q g = 0
  have hg : g = gw0SymplecticFieldEquivInt K g • symplecticGW0Of (ProjAltSpace.stdPlane K) := by
    apply (gw0SymplecticFieldEquivInt K).injective
    have h1 : gw0SymplecticFieldEquivInt K (symplecticGW0Of (ProjAltSpace.stdPlane K)) = 1 := by
      let Pstd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := (ProjAltSpace.stdPlane K).proj
      have hid : Pstd = 1 := by
        dsimp [Pstd]
        ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      change ((Module.finrank K (LinearMap.range Pstd.mulVecLin) / 2 : ℕ) : ℤ) = 1
      rw [hid, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      norm_num
    rw [map_zsmul, h1, smul_eq_mul, mul_one]
  have h0 : q (symplecticGW0Of (ProjAltSpace.stdPlane K)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure ⟨⟨.fin 1, 1, by simp⟩, rfl⟩)
  rw [hg, map_zsmul, h0, zsmul_zero]

instance instSubsingletonSymplecticWittGroup (K : Type u) [Field K] :
    Subsingleton (symplecticWittGroup K) :=
  witt_symplectic_field_subsingleton K

end ClassicalComputations

end HermitianKTheory
