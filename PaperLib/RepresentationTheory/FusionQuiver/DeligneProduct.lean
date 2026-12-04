module

public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Rigid
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra

/-!
# Künneth Grothendieck Ring, Kronecker $S$-Matrix, and Modular Witnesses for Deligne Products

Extends the canonical categorical Deligne tensor product `CategoryTheory.DeligneProd` from
`PaperLib.CategoryTheory.FusionCategory.DeligneProduct` with:

* Künneth $\mathbb{Z}$-linear, additive, and ring equivalences on split Grothendieck groups and
  rings `TauCeti.SplitK0`:
  `CategoryTheory.deligneSplitK0BasisEquiv`, `CategoryTheory.deligneSplitK0BasisEquiv_simpleBasis`,
  `CategoryTheory.deligneSplitK0LinearEquiv`, `CategoryTheory.deligneSplitK0AddEquiv`,
  `CategoryTheory.deligneSplitK0BasisEquiv_of`, `CategoryTheory.deligneSplitK0AddEquiv_of`, and
  `CategoryTheory.deligneSplitK0RingEquiv`;
* the matrix-level Kronecker factorization `CategoryTheory.reindex_categoricalSMatrix_deligneProd`
  of `CategoryTheory.categoricalSMatrix` along `CategoryTheory.deligneSimpleClassesEquiv`;
* the modularity convenience theorem `CategoryTheory.isModularCategory_deligneProd`; and
* concrete non-degenerate intended-domain fusion and modular witnesses
  `CategoryTheory.deligneProd_pointedSemion_zmodThree_witness` and
  `CategoryTheory.exists_isModularCategory_deligneProd`,

all proved under standard Lean axioms.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory
open scoped Matrix TensorProduct Kronecker

universe w w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory

section SplitK0Kunneth

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X₁ X₂ : C, FiniteDimensional k (X₁ ⟶ X₂)] [Finite (TauCeti.SimpleClasses C)]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [Linear k D] [TauCeti.IsFiniteSemisimpleCategory D]
  [∀ Y₁ Y₂ : D, FiniteDimensional k (Y₁ ⟶ Y₂)] [Finite (TauCeti.SimpleClasses D)]

/-- Forward Künneth $\mathbb{Z}$-linear equivalence
$K_0(\mathcal{C}) \otimes_{\mathbb{Z}} K_0(\mathcal{D}) \simeq_{\mathbb{Z}}
K_0(\mathcal{C} \boxtimes_k \mathcal{D})$ mapping simple basis tensors to simple classes. -/
def deligneSplitK0BasisEquiv [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    (TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) ≃ₗ[ℤ]
      TauCeti.SplitK0.{w} (DeligneProd k C D) :=
  let e := ((TauCeti.SplitK0.simpleBasis C).tensorProduct (TauCeti.SplitK0.simpleBasis D)).equiv
    (TauCeti.SplitK0.simpleBasis (DeligneProd k C D))
    (deligneSimpleClassesEquiv k (C := C) (D := D))
  { toAddEquiv := e.toAddEquiv
    map_smul' := fun r x ↦ by
      change e.toAddEquiv (r • x) = r • e.toAddEquiv x
      exact map_zsmul e.toAddEquiv r x }

/-- Evaluation of `deligneSplitK0BasisEquiv` on simple basis tensors. -/
theorem deligneSplitK0BasisEquiv_simpleBasis [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]
    (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
    deligneSplitK0BasisEquiv k C D
      (TauCeti.SplitK0.simpleBasis C p.1 ⊗ₜ[ℤ] TauCeti.SplitK0.simpleBasis D p.2) =
      TauCeti.SplitK0.simpleBasis (DeligneProd k C D)
        (deligneSimpleClassesEquiv k (C := C) (D := D) p) := by
  rw [← Module.Basis.tensorProduct_apply]
  exact Module.Basis.equiv_apply _ _ _ _

/-- Künneth $\mathbb{Z}$-linear equivalence on split Grothendieck groups. -/
def deligneSplitK0LinearEquiv [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    TauCeti.SplitK0.{w} (DeligneProd k C D) ≃ₗ[ℤ]
      (TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) :=
  (deligneSplitK0BasisEquiv k C D).symm

/-- Definitional characterization of `deligneSplitK0LinearEquiv`. -/
theorem deligneSplitK0LinearEquiv_def [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    deligneSplitK0LinearEquiv k C D = (deligneSplitK0BasisEquiv k C D).symm := by rfl

@[simp] theorem deligneSplitK0LinearEquiv_symm_apply [EssentiallySmall.{w₁} C]
    [EssentiallySmall.{w₂} D] (x : TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) :
    (deligneSplitK0LinearEquiv k C D).symm x = deligneSplitK0BasisEquiv k C D x := by rfl

/-- Künneth additive equivalence on split Grothendieck groups. -/
def deligneSplitK0AddEquiv [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    TauCeti.SplitK0.{w} (DeligneProd k C D) ≃+
      (TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) :=
  (deligneSplitK0LinearEquiv k C D).toAddEquiv

/-- Definitional characterization of `deligneSplitK0AddEquiv`. -/
theorem deligneSplitK0AddEquiv_def [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    deligneSplitK0AddEquiv k C D = (deligneSplitK0LinearEquiv k C D).toAddEquiv := by rfl

/-- `deligneSplitK0BasisEquiv` maps $[X] \otimes [Y]$ to $[X \boxtimes_k Y]$. -/
@[simp] theorem deligneSplitK0BasisEquiv_of [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]
    (X : C) (Y : D) :
    deligneSplitK0BasisEquiv k C D (TauCeti.SplitK0.of X ⊗ₜ[ℤ] TauCeti.SplitK0.of Y) =
      TauCeti.SplitK0.of (deligneBox k X Y) := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  have hbase (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
      deligneSplitK0BasisEquiv k C D
        (TauCeti.SplitK0.simpleBasis C p.1 ⊗ₜ[ℤ] TauCeti.SplitK0.simpleBasis D p.2) =
      TauCeti.SplitK0.of (deligneBox k p.1.repr p.2.repr) := by
    rw [deligneSplitK0BasisEquiv_simpleBasis, TauCeti.SplitK0.simpleBasis_apply]
    exact TauCeti.SplitK0.of_congr (deligneSimpleClassesEquivReprIso k p)
  obtain ⟨α, hα, f, hf, hbf, ⟨eX⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  obtain ⟨β, hβ, g, hg, hbg, ⟨eY⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  let _ := hα; let _ := hf; let _ := hbf; let _ := hβ; let _ := hg; let _ := hbg
  let clsX (a : α) := TauCeti.SimpleClasses.classOf (f a)
  let clsY (b : β) := TauCeti.SimpleClasses.classOf (g b)
  have hbox : TauCeti.SplitK0.of (deligneBox k X Y) =
      ∑ a : α, ∑ b : β, TauCeti.SplitK0.of (deligneBox k (clsX a).repr (clsY b).repr) := by
    rw [TauCeti.SplitK0.of_congr (deligneBoxIso k eX eY ≪≫ deligneBoxBiproductIso k f g),
      TauCeti.SplitK0.of_biproduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      TauCeti.SplitK0.of_congr <| deligneBoxIso k
        (TauCeti.SimpleClasses.classOfReprIso (f a)).symm
        (TauCeti.SimpleClasses.classOfReprIso (g b)).symm
  have hX : TauCeti.SplitK0.of X = ∑ a : α, TauCeti.SplitK0.simpleBasis C (clsX a) := by
    rw [TauCeti.SplitK0.of_congr eX, TauCeti.SplitK0.of_biproduct]
    exact Finset.sum_congr rfl fun a _ ↦ TauCeti.SplitK0.of_eq_simpleBasis (f a)
  have hY : TauCeti.SplitK0.of Y = ∑ b : β, TauCeti.SplitK0.simpleBasis D (clsY b) := by
    rw [TauCeti.SplitK0.of_congr eY, TauCeti.SplitK0.of_biproduct]
    exact Finset.sum_congr rfl fun b _ ↦ TauCeti.SplitK0.of_eq_simpleBasis (g b)
  rw [hX, hY, hbox, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ hbase (clsX a, clsY b)

@[simp] theorem deligneSplitK0LinearEquiv_of [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]
    (X : C) (Y : D) :
    deligneSplitK0LinearEquiv k C D (TauCeti.SplitK0.of (deligneBox k X Y)) =
      TauCeti.SplitK0.of X ⊗ₜ[ℤ] TauCeti.SplitK0.of Y := by
  rw [deligneSplitK0LinearEquiv_def, ← deligneSplitK0BasisEquiv_of, LinearEquiv.symm_apply_apply]

@[simp] theorem deligneSplitK0AddEquiv_of [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]
    (X : C) (Y : D) :
    deligneSplitK0AddEquiv k C D (TauCeti.SplitK0.of (deligneBox k X Y)) =
      TauCeti.SplitK0.of X ⊗ₜ[ℤ] TauCeti.SplitK0.of Y :=
  deligneSplitK0LinearEquiv_of k C D X Y

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Künneth ring isomorphism on split Grothendieck rings:
$K_0(\mathcal{C} \boxtimes_k \mathcal{D}) \simeq_{+\ast} K_0(\mathcal{C}) \otimes_{\mathbb{Z}}
K_0(\mathcal{D})$. -/
def deligneSplitK0RingEquiv [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    TauCeti.SplitK0.{w} (DeligneProd k C D) ≃+*
      (TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) := by
  let e := deligneSplitK0BasisEquiv k C D
  have hmul_tmul (x₁ x₂ : TauCeti.SplitK0.{w₁} C) (y₁ y₂ : TauCeti.SplitK0.{w₂} D) :
      e ((x₁ ⊗ₜ[ℤ] y₁) * (x₂ ⊗ₜ[ℤ] y₂)) = e (x₁ ⊗ₜ[ℤ] y₁) * e (x₂ ⊗ₜ[ℤ] y₂) := by
    let F : TauCeti.SplitK0.{w₁} C →+ TauCeti.SplitK0.{w₂} D →+ TauCeti.SplitK0.{w₁} C →+
        TauCeti.SplitK0.{w₂} D →+ TauCeti.SplitK0.{w} (DeligneProd k C D) :=
      AddMonoidHom.mk' (fun a₁ ↦ AddMonoidHom.mk' (fun b₁ ↦ AddMonoidHom.mk' (fun a₂ ↦
        AddMonoidHom.mk' (fun b₂ ↦ e ((a₁ ⊗ₜ[ℤ] b₁) * (a₂ ⊗ₜ[ℤ] b₂)))
          fun _ _ ↦ by rw [TensorProduct.tmul_add, mul_add, map_add])
        fun _ _ ↦ by ext _; simp [TensorProduct.add_tmul, mul_add, map_add])
        fun _ _ ↦ by ext _ _; simp [TensorProduct.tmul_add, add_mul, map_add])
        fun _ _ ↦ by ext _ _ _; simp [TensorProduct.add_tmul, add_mul, map_add]
    let G : TauCeti.SplitK0.{w₁} C →+ TauCeti.SplitK0.{w₂} D →+ TauCeti.SplitK0.{w₁} C →+
        TauCeti.SplitK0.{w₂} D →+ TauCeti.SplitK0.{w} (DeligneProd k C D) :=
      AddMonoidHom.mk' (fun a₁ ↦ AddMonoidHom.mk' (fun b₁ ↦ AddMonoidHom.mk' (fun a₂ ↦
        AddMonoidHom.mk' (fun b₂ ↦ e (a₁ ⊗ₜ[ℤ] b₁) * e (a₂ ⊗ₜ[ℤ] b₂))
          fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add, mul_add])
        fun _ _ ↦ by ext _; simp [TensorProduct.add_tmul, map_add, mul_add])
        fun _ _ ↦ by ext _ _; simp [TensorProduct.tmul_add, map_add, add_mul])
        fun _ _ ↦ by ext _ _ _; simp [TensorProduct.add_tmul, map_add, add_mul]
    have hFG : F = G := by
      refine TauCeti.SplitK0.hom_ext fun X₁ ↦ TauCeti.SplitK0.hom_ext fun Y₁ ↦
        TauCeti.SplitK0.hom_ext fun X₂ ↦ TauCeti.SplitK0.hom_ext fun Y₂ ↦ ?_
      change e ((TauCeti.SplitK0.of X₁ ⊗ₜ[ℤ] TauCeti.SplitK0.of Y₁) *
          (TauCeti.SplitK0.of X₂ ⊗ₜ[ℤ] TauCeti.SplitK0.of Y₂)) =
        e (TauCeti.SplitK0.of X₁ ⊗ₜ[ℤ] TauCeti.SplitK0.of Y₁) *
          e (TauCeti.SplitK0.of X₂ ⊗ₜ[ℤ] TauCeti.SplitK0.of Y₂)
      rw [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.SplitK0.of_mul_of,
        TauCeti.SplitK0.of_mul_of, deligneSplitK0BasisEquiv_of, deligneSplitK0BasisEquiv_of,
        deligneSplitK0BasisEquiv_of, TauCeti.SplitK0.of_mul_of]
      exact TauCeti.SplitK0.of_congr (deligneBoxTensorIso k X₁ X₂ Y₁ Y₂).symm
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
      (DFunLike.congr_fun hFG x₁) y₁) x₂) y₂
  have hmul (u v : TauCeti.SplitK0.{w₁} C ⊗[ℤ] TauCeti.SplitK0.{w₂} D) :
      e (u * v) = e u * e v := by
    induction u using TensorProduct.inductionOn with
    | tmul x₁ y₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul x₂ y₂ => exact hmul_tmul x₁ x₂ y₁ y₂
      | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
    | add a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
  exact
    { toEquiv := (deligneSplitK0LinearEquiv k C D).toEquiv
      map_mul' := fun x y ↦ by
        obtain ⟨u, rfl⟩ := e.surjective x; obtain ⟨v, rfl⟩ := e.surjective y
        change e.symm (e u * e v) = e.symm (e u) * e.symm (e v)
        rw [← hmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply]
      map_add' := fun x y ↦ map_add (deligneSplitK0LinearEquiv k C D) x y }

/-- Underlying additive equivalence of `deligneSplitK0RingEquiv`. -/
theorem deligneSplitK0RingEquiv_toAddEquiv [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] :
    (deligneSplitK0RingEquiv k C D).toAddEquiv = deligneSplitK0AddEquiv k C D := by rfl

@[simp] theorem deligneSplitK0RingEquiv_of [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]
    (X : C) (Y : D) :
    deligneSplitK0RingEquiv k C D (TauCeti.SplitK0.of (deligneBox k X Y)) =
      TauCeti.SplitK0.of X ⊗ₜ[ℤ] TauCeti.SplitK0.of Y :=
  deligneSplitK0AddEquiv_of k C D X Y

@[simp] theorem deligneSplitK0RingEquiv_symm_tmul [EssentiallySmall.{w₁} C]
    [EssentiallySmall.{w₂} D] (X : C) (Y : D) :
    (deligneSplitK0RingEquiv k C D).symm (TauCeti.SplitK0.of X ⊗ₜ[ℤ] TauCeti.SplitK0.of Y) =
      TauCeti.SplitK0.of (deligneBox k X Y) :=
  deligneSplitK0BasisEquiv_of k C D X Y

/-- Reindexing `categoricalSMatrix k (DeligneProd k C D)` along `deligneSimpleClassesEquiv` yields
the Kronecker product `categoricalSMatrix k C ⊗ₖ categoricalSMatrix k D`. -/
theorem reindex_categoricalSMatrix_deligneProd [BraidedCategory C] [RigidCategory C]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [Simple (𝟙_ C)]
    [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D]
    [TauCeti.SphericalCategory D] [Simple (𝟙_ D)] :
    Matrix.reindex (deligneSimpleClassesEquiv k (C := C) (D := D)).symm
        (deligneSimpleClassesEquiv k (C := C) (D := D)).symm
        (categoricalSMatrix k (DeligneProd k C D)) =
      categoricalSMatrix k C ⊗ₖ categoricalSMatrix k D := by
  ext p q
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply]
  exact categoricalSMatrix_deligneProd k p q

end Monoidal

end SplitK0Kunneth

section ModularDeligne

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X₁ X₂ : C, FiniteDimensional k (X₁ ⟶ X₂)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [Simple (𝟙_ C)] [Fintype (TauCeti.SimpleClasses C)] [IsModularCategory k C]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [Linear k D] [TauCeti.IsFiniteSemisimpleCategory D]
  [∀ Y₁ Y₂ : D, FiniteDimensional k (Y₁ ⟶ Y₂)]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D]
  [Simple (𝟙_ D)] [Fintype (TauCeti.SimpleClasses D)] [IsModularCategory k D]

/-- The Deligne tensor product of two $k$-linear modular tensor categories is modular. -/
theorem isModularCategory_deligneProd :
    IsModularCategory k (DeligneProd k C D) :=
  (isModularCategory_deligneProd_iff k).mpr ⟨inferInstance, inferInstance⟩

end ModularDeligne

section ConcreteWitnesses

open CategoryTheory.MonoidalCategory

private lemma essentiallySmall_zero_of_finite_simpleClasses {E : Type u₁} [Category.{0} E]
    [Abelian E] [TauCeti.IsFiniteSemisimpleCategory E] [Finite (TauCeti.SimpleClasses E)] :
    EssentiallySmall.{0} E := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hinj : Function.Injective
      (fun X : Skeleton E ↦ TauCeti.simpleMultiplicities X.out) := by
    intro X Y hXY
    rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
    exact Quot.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
  classical
  let _ : Fintype (TauCeti.SimpleClasses E) := Fintype.ofFinite _
  obtain ⟨e⟩ := Fintype.truncEquivFin (TauCeti.SimpleClasses E)
  have _ : Small.{0} (TauCeti.SimpleClasses E →₀ ℕ) :=
    small_of_injective (f := fun m : TauCeti.SimpleClasses E →₀ ℕ ↦
      fun i : Fin (Fintype.card (TauCeti.SimpleClasses E)) ↦ m (e.symm i))
      fun m₁ m₂ h ↦ by ext S; simpa using congrFun h (e S)
  exact small_of_injective hinj

/-- Non-degenerate rank-$6$ braided fusion witness: the Deligne product of the rank-$2$ semion
category $\mathrm{Vec}_{\mathbb{Z}/2\mathbb{Z}}^{\omega_{\mathrm{sem}}}$ and the rank-$3$
pointed category $\mathrm{Vec}_{\mathbb{Z}/3\mathbb{Z}}$ has $6$ simple classes and satisfies
$\mathrm{FPdim}((\mathbf{1} \oplus \mathbf{1}) \boxtimes (\mathbf{1} \oplus \mathbf{1} \oplus
\mathbf{1})) = 6$. -/
theorem deligneProd_pointedSemion_zmodThree_witness :
    let C := PointedGradedVec ℂ (Multiplicative (ZMod 2))
      (AbelianThreeCocycle.zmodTwoSemion Complex.I Complex.I_mul_I).toNormalizedThreeCocycle
    let D := PointedGradedVec ℂ (Multiplicative (ZMod 3))
      (AbelianThreeCocycle.trivial (Multiplicative (ZMod 3)) ℂ).toNormalizedThreeCocycle
    Nat.card (TauCeti.SimpleClasses (DeligneProd ℂ C D)) = 6 ∧
      TauCeti.frobeniusPerronDim.{0} ℂ
        (deligneBox ℂ (𝟙_ C ⊞ 𝟙_ C) (𝟙_ D ⊞ 𝟙_ D ⊞ 𝟙_ D)) = 6 := by
  intro C D
  let _ : EssentiallySmall.{0} C := essentiallySmall_zero_of_finite_simpleClasses
  let _ : EssentiallySmall.{0} D := essentiallySmall_zero_of_finite_simpleClasses
  refine ⟨?_, ?_⟩
  · let e := (deligneSimpleClassesEquiv ℂ (C := C) (D := D)).symm.trans
      (Equiv.prodCongr PointedGradedVec.simpleClassesEquiv PointedGradedVec.simpleClassesEquiv)
    rw [Nat.card_congr e, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · rw [frobeniusPerronDim_deligneBox, TauCeti.frobeniusPerronDim_biprod,
      TauCeti.frobeniusPerronDim_biprod, TauCeti.frobeniusPerronDim_biprod,
      TauCeti.frobeniusPerronDim_tensorUnit, TauCeti.frobeniusPerronDim_tensorUnit]
    norm_num

/-- Concrete modular witness: the trivial complex modular category admits a modular Deligne
self-product $\mathcal{C} \boxtimes_{\mathbb{C}} \mathcal{C}$. -/
theorem exists_isModularCategory_deligneProd :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : TauCeti.IsFiniteSemisimpleCategory C)
      (_ : ∀ X₁ X₂ : C, FiniteDimensional ℂ (X₁ ⟶ X₂))
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : BraidedCategory C) (_ : RigidCategory C) (_ : TauCeti.PivotalCategory C)
      (_ : TauCeti.SphericalCategory C) (_ : Simple (𝟙_ C))
      (_ : Fintype (TauCeti.SimpleClasses C)),
      IsModularCategory ℂ C ∧ IsModularCategory ℂ (DeligneProd ℂ C C) := by
  rcases existsModularRealization_trivial with ⟨C, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e, h⟩
  let _ : ∀ X₁ X₂ : C, FiniteDimensional ℂ (X₁ ⟶ X₂) := finiteDimensional_hom_of_simple_unit
  let _ : Fintype (TauCeti.SimpleClasses C) := Fintype.ofEquiv Unit e
  let _ : IsModularCategory ℂ C := isModularCategory_of_isModularRealization h
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    isModularCategory_deligneProd ℂ C C⟩

end ConcreteWitnesses

end CategoryTheory
