module

public import PaperLib.RepresentationTheory.GrothendieckGroup.BlockMatrix.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.DualNumbers

/-!
# Explicit Mixed Semisimple–Local Two-Block Witness (`k × DualNumber k`)

Building on `PaperLib.RepresentationTheory.GrothendieckGroup.BlockMatrix.Basic`, this module
establishes the concrete mixed semisimple–local two-block Cartan witness over `k × DualNumber k`
for any field `k`:

* The `1 × 1` Cartan matrix of a field `k` is `1` with determinant `1`, and `cartanMap k` is
  bijective.
* The Cartan map `cartanMap (DualNumber k)` is injective with cokernel canonically isomorphic to
  `ZMod 2`.
* Over `k × DualNumber k`, the block Cartan matrix is `Matrix.fromBlocks 1 0 0 2` of determinant
  `2`, `cartanMap (k × DualNumber k)` is injective but not surjective, and its cokernel is
  canonically isomorphic to `ZMod 2`.

## Main declarations

* `TauCeti.fieldFreeProj`, `TauCeti.fieldSimpleFG`,
  `TauCeti.isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj`,
  `TauCeti.isExhaustiveSimpleFamily_fieldSimpleFG`, `TauCeti.cartanMatrix_field`,
  `TauCeti.det_cartanMatrix_field`, `TauCeti.bijective_cartanMap_field`: Cartan matrix and
  bijectivity of the Cartan map over a field `k`.
* `TauCeti.injective_cartanMap_dualNumber`, `TauCeti.dualNumberCokerEquiv`,
  `TauCeti.dualNumberCokerEquiv_mk`, `TauCeti.dualNumberCokerEquiv_symm_apply`: injectivity and
  `ZMod 2` cokernel equivalence for `DualNumber k`.
* `TauCeti.cartanMatrix_fieldProdDualNumber`, `TauCeti.det_cartanMatrix_fieldProdDualNumber`,
  `TauCeti.injective_cartanMap_fieldProdDualNumber`,
  `TauCeti.not_surjective_cartanMap_fieldProdDualNumber`,
  `TauCeti.fieldProdDualNumberCokerEquiv`, `TauCeti.fieldProdDualNumberCokerEquiv_mk`,
  `TauCeti.fieldProdDualNumberCokerEquiv_symm_apply`: mixed semisimple–local two-block Cartan
  witness over `k × DualNumber k`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra Matrix

universe u

/-! ### Explicit Mixed Semisimple–Local Two-Block Witness (`k × DualNumber k`) -/

section FieldProdDualNumber

variable (k : Type u) [Field k]

/-- The rank-one free `k`-module, bundled in `(finiteProjectiveModules k).FullSubcategory`. -/
noncomputable abbrev fieldFreeProj : (finiteProjectiveModules k).FullSubcategory :=
  ⟨ModuleCat.of k k, finiteProjectiveModules_iff.mpr ⟨inferInstance, .of_free⟩⟩

/-- The one-dimensional simple `k`-module `k`, bundled in `FGModuleCat k`. -/
noncomputable abbrev fieldSimpleFG : FGModuleCat.{u} k :=
  FGModuleCat.of k k

/-- Over a field `k`, `fieldFreeProj k` is up to isomorphism the unique indecomposable finitely
generated projective `k`-module. -/
theorem isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj :
    IsExhaustiveIndecomposableProjectiveFamily fun _ : Unit ↦ fieldFreeProj k :=
  isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing _ (LinearEquiv.refl k k)

/-- Over a field `k`, `fieldSimpleFG k` is up to isomorphism the unique simple finitely generated
`k`-module. -/
theorem isExhaustiveSimpleFamily_fieldSimpleFG :
    IsExhaustiveSimpleFamily fun _ : Unit ↦ fieldSimpleFG k :=
  isExhaustiveSimpleFamily_of_isLocalRing _

/-- **The Cartan matrix of a field `k` is the `1 × 1` identity matrix `1`.** -/
@[simp, grind =]
theorem cartanMatrix_field :
    cartanMatrix (fun _ : Unit ↦ fieldFreeProj k) (fun _ : Unit ↦ fieldSimpleFG k)
      (fun _ ↦ isIndecomposableModule_self k) Subsingleton.pairwise
      (isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj k) Subsingleton.pairwise
      (isExhaustiveSimpleFamily_fieldSimpleFG k) = 1 := by
  ext i j
  simp only [cartanMatrix_apply, Matrix.one_apply, Subsingleton.elim i j, ↓reduceIte]
  exact_mod_cast jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv k
    (LinearEquiv.refl k k)

/-- The Cartan matrix of a field `k` has determinant `1`. -/
@[grind =]
theorem det_cartanMatrix_field :
    (cartanMatrix (fun _ : Unit ↦ fieldFreeProj k) (fun _ : Unit ↦ fieldSimpleFG k)
      (fun _ ↦ isIndecomposableModule_self k) Subsingleton.pairwise
      (isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj k) Subsingleton.pairwise
      (isExhaustiveSimpleFamily_fieldSimpleFG k)).det = 1 := by
  rw [cartanMatrix_field, Matrix.det_one]

/-- **The Cartan map `c_k : K₀(proj k) →+ G₀(mod k)` of a field `k` is bijective.** -/
theorem bijective_cartanMap_field : Function.Bijective (cartanMap k) :=
  cartanMap_bijective_of_isSemisimpleRing k

/-- **The Cartan map `c_{k[ε]} : K₀(proj k[ε]) →+ G₀(mod k[ε])` of the dual numbers is
injective**: `K₀(proj k[ε]) ≅ ℤ` on `[k[ε]]`, and `[k[ε]] ↦ 2 • [S]` is torsion-free. -/
theorem injective_cartanMap_dualNumber :
    Function.Injective (cartanMap (DualNumber k)) := by
  let b := indecomposableProjectiveClassBasis (fun _ : Unit ↦ dualNumberFreeProj k)
    (fun _ ↦ isIndecomposableModule_self (DualNumber k)) Subsingleton.pairwise
    (isExhaustiveIndecomposableProjectiveFamily_dualNumberFreeProj k)
  have hcoord : ((jordanHolderCoordinate (DualNumber k) (dualNumberResidue k)).comp
      (cartanMap (DualNumber k))).toIntLinearMap = (2 : ℤ) • b.coord () := by
    refine b.ext fun ⟨⟩ ↦ ?_
    rw [LinearMap.smul_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      indecomposableProjectiveClassBasis_apply, cartanMap_dualNumberFreeProj, map_nsmul,
      jordanHolderCoordinate_self]
    rfl
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : (2 : ℤ) * b.coord () x = 0 := by
    have hc := LinearMap.congr_fun hcoord x
    rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, hx, map_zero,
      LinearMap.smul_apply, smul_eq_mul] at hc
    exact hc.symm
  have hbx : b.coord () x = 0 := by omega
  have hrepr : b.repr x = 0 := Finsupp.ext fun ⟨⟩ ↦ hbx
  exact b.repr.injective (hrepr.trans (map_zero b.repr).symm)

/-- **The Cartan cokernel of `DualNumber k` is canonically isomorphic to `ZMod 2`** via the
Jordan–Hölder residue coordinate `G₀(mod k[ε]) ≃+ ℤ` sending `[k[ε]]` to `2`. -/
noncomputable def dualNumberCokerEquiv :
    (ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) ⧸
      (cartanMap (DualNumber k)).range) ≃+ ZMod 2 := by
  let bS := simpleClassBasis (fun _ : Unit ↦ dualNumberResidueFG k) Subsingleton.pairwise
    (isExhaustiveSimpleFamily_dualNumberResidueFG k)
  let coordHom : ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) →+ ℤ :=
    jordanHolderCoordinate (DualNumber k) (dualNumberResidue k)
  let toZMod : ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp coordHom
  have hker_le : (cartanMap (DualNumber k)).range ≤ toZMod.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    simp only [toZMod, coordHom, AddMonoidHom.comp_apply, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact two_dvd_jordanHolderCoordinate_cartanMap_dualNumber k x
  let fwd := QuotientAddGroup.lift (cartanMap (DualNumber k)).range toZMod hker_le
  let bwd : ZMod 2 →+
      ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) ⧸
        (cartanMap (DualNumber k)).range :=
    { toFun := fun z ↦ QuotientAddGroup.mk (z.val • ExactK0.of (dualNumberResidueFG k))
      map_zero' := by rw [ZMod.val_zero, zero_smul, QuotientAddGroup.mk_zero]
      map_add' := fun z₁ z₂ ↦ by
        rw [← QuotientAddGroup.mk_add, ← add_nsmul]
        apply QuotientAddGroup.eq.mpr
        have hmod := ZMod.val_add z₁ z₂
        have hdvd : 2 ∣ z₁.val + z₂.val - (z₁ + z₂).val := by
          have hm : (z₁ + z₂).val = (z₁.val + z₂.val) % 2 := hmod
          rw [hm]
          exact ⟨(z₁.val + z₂.val) / 2, by omega⟩
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ℤ) • ExactK0.of (dualNumberFreeProj k), ?_⟩
        rw [map_zsmul, cartanMap_dualNumberFreeProj]
        have hval : ((z₁ + z₂).val : ℤ) + (q : ℤ) * 2 = (z₁.val + z₂.val : ℕ) := by omega
        calc (q : ℤ) • (2 : ℕ) • ExactK0.of (dualNumberResidueFG k)
            = ((q : ℤ) * 2) • ExactK0.of (dualNumberResidueFG k) := by
              rw [two_nsmul, mul_smul, two_zsmul]
          _ = -((z₁ + z₂).val • ExactK0.of (dualNumberResidueFG k)) +
                (z₁.val + z₂.val) • ExactK0.of (dualNumberResidueFG k) := by
              rw [← natCast_zsmul, ← natCast_zsmul, ← hval, add_zsmul]
              abel }
  refine AddMonoidHom.toAddEquiv fwd bwd
    (AddMonoidHom.ext fun q ↦ ?_) (AddMonoidHom.ext fun z ↦ ?_)
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    change bwd (toZMod y) = QuotientAddGroup.mk y
    apply QuotientAddGroup.eq.mpr
    have hy : y = coordHom y • ExactK0.of (dualNumberResidueFG k) := by
      have hsum := (bS.sum_repr y).symm
      rw [Finset.univ_unique, Finset.sum_singleton, simpleClassBasis_repr_apply,
        simpleClassBasis_apply] at hsum
      exact hsum
    have hdiv : ((2 : ℕ) : ℤ) ∣ coordHom y - ((toZMod y).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      change toZMod y - toZMod y = 0
      exact sub_self _
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨m • ExactK0.of (dualNumberFreeProj k), ?_⟩
    rw [map_zsmul, cartanMap_dualNumberFreeProj]
    have hcy : coordHom y = ((toZMod y).val : ℤ) + m * 2 := by omega
    have hRHS : -((toZMod y).val • ExactK0.of (dualNumberResidueFG k)) + y =
        (m * 2) • ExactK0.of (dualNumberResidueFG k) := by
      have hy' : y = ((toZMod y).val : ℤ) • ExactK0.of (dualNumberResidueFG k) +
          (m * 2) • ExactK0.of (dualNumberResidueFG k) := by
        conv_lhs => rw [hy]
        rw [hcy, add_zsmul]
      rw [← natCast_zsmul]
      conv_lhs => rhs; rw [hy']
      abel
    rw [hRHS, two_nsmul, mul_smul, two_zsmul]
  · change toZMod (z.val • ExactK0.of (dualNumberResidueFG k)) = z
    change ((coordHom (z.val • ExactK0.of (dualNumberResidueFG k)) : ℤ) : ZMod 2) = z
    rw [map_nsmul, jordanHolderCoordinate_self, nsmul_eq_mul, mul_one, Int.cast_natCast,
      ZMod.natCast_zmod_val]

/-- Forward action of `TauCeti.dualNumberCokerEquiv` sends a coset `[y]` to the residue
multiplicity of `y` modulo `2`. -/
@[simp, grind =]
theorem dualNumberCokerEquiv_mk
    (y : ExactK0.{u} (finiteModulesExactStructure (DualNumber k))) :
    dualNumberCokerEquiv k (QuotientAddGroup.mk y) =
      (jordanHolderCoordinate (DualNumber k) (dualNumberResidue k) y : ZMod 2) := (rfl)

/-- Inverse action of `TauCeti.dualNumberCokerEquiv` on `z : ZMod 2`. -/
@[simp, grind =]
theorem dualNumberCokerEquiv_symm_apply (z : ZMod 2) :
    (dualNumberCokerEquiv k).symm z =
      QuotientAddGroup.mk (z.val • ExactK0.of (dualNumberResidueFG k)) := (rfl)

/-- **Explicit mixed semisimple–local two-block Cartan matrix**: for `A = k × DualNumber k`, the
block Cartan matrix over `Unit ⊕ Unit` is `Matrix.fromBlocks 1 0 0 2 = diag(1, 2)`. -/
@[grind =]
theorem cartanMatrix_fieldProdDualNumber :
    cartanMatrix
      (sumProjectiveFamily (fun _ : Unit ↦ fieldFreeProj k) (fun _ : Unit ↦ dualNumberFreeProj k))
      (sumSimpleFamily (fun _ : Unit ↦ fieldSimpleFG k) (fun _ : Unit ↦ dualNumberResidueFG k))
      (isIndecomposableModule_sumProjectiveFamily
        (fun _ ↦ isIndecomposableModule_self k)
        (fun _ ↦ isIndecomposableModule_self (DualNumber k)))
      (pairwise_noniso_sumProjectiveFamily (fun _ ↦ isIndecomposableModule_self k)
        Subsingleton.pairwise Subsingleton.pairwise)
      (isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily
        (isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj k)
        (isExhaustiveIndecomposableProjectiveFamily_dualNumberFreeProj k))
      (pairwise_noniso_sumSimpleFamily Subsingleton.pairwise Subsingleton.pairwise)
      (isExhaustiveSimpleFamily_sumSimpleFamily
        (isExhaustiveSimpleFamily_fieldSimpleFG k)
        (isExhaustiveSimpleFamily_dualNumberResidueFG k)) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 0 (2 : Matrix Unit Unit ℤ) := by
  rw [cartanMatrix_sum_eq_fromBlocks (fun _ : Unit ↦ fieldFreeProj k)
      (fun _ : Unit ↦ dualNumberFreeProj k) (fun _ : Unit ↦ fieldSimpleFG k)
      (fun _ : Unit ↦ dualNumberResidueFG k)
      (fun _ ↦ isIndecomposableModule_self k)
      (fun _ ↦ isIndecomposableModule_self (DualNumber k))
      Subsingleton.pairwise Subsingleton.pairwise
      (isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj k)
      (isExhaustiveIndecomposableProjectiveFamily_dualNumberFreeProj k)
      Subsingleton.pairwise Subsingleton.pairwise
      (isExhaustiveSimpleFamily_fieldSimpleFG k)
      (isExhaustiveSimpleFamily_dualNumberResidueFG k),
    cartanMatrix_field, cartanMatrix_dualNumber]

/-- **The mixed two-block Cartan matrix of `k × DualNumber k` has determinant `2`.** -/
@[grind =]
theorem det_cartanMatrix_fieldProdDualNumber :
    (cartanMatrix
      (sumProjectiveFamily (fun _ : Unit ↦ fieldFreeProj k) (fun _ : Unit ↦ dualNumberFreeProj k))
      (sumSimpleFamily (fun _ : Unit ↦ fieldSimpleFG k) (fun _ : Unit ↦ dualNumberResidueFG k))
      (isIndecomposableModule_sumProjectiveFamily
        (fun _ ↦ isIndecomposableModule_self k)
        (fun _ ↦ isIndecomposableModule_self (DualNumber k)))
      (pairwise_noniso_sumProjectiveFamily (fun _ ↦ isIndecomposableModule_self k)
        Subsingleton.pairwise Subsingleton.pairwise)
      (isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily
        (isExhaustiveIndecomposableProjectiveFamily_fieldFreeProj k)
        (isExhaustiveIndecomposableProjectiveFamily_dualNumberFreeProj k))
      (pairwise_noniso_sumSimpleFamily Subsingleton.pairwise Subsingleton.pairwise)
      (isExhaustiveSimpleFamily_sumSimpleFamily
        (isExhaustiveSimpleFamily_fieldSimpleFG k)
        (isExhaustiveSimpleFamily_dualNumberResidueFG k))).det = 2 := by
  rw [cartanMatrix_fieldProdDualNumber, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  simp [Matrix.ofNat_apply]

/-- **The Cartan map of `k × DualNumber k` is injective.** -/
theorem injective_cartanMap_fieldProdDualNumber :
    Function.Injective (cartanMap (k × DualNumber k)) :=
  (cartanMap_prod_injective_iff k (DualNumber k)).mpr
    ⟨(bijective_cartanMap_field k).1, injective_cartanMap_dualNumber k⟩

/-- **The Cartan map of `k × DualNumber k` is not surjective** (blocked by the non-semisimple
dual-number block). -/
theorem not_surjective_cartanMap_fieldProdDualNumber :
    ¬ Function.Surjective (cartanMap (k × DualNumber k)) := by
  rw [cartanMap_prod_surjective_iff]
  exact fun ⟨_, h₂⟩ ↦ not_surjective_cartanMap_dualNumber k h₂

/-- **The Cartan cokernel of `k × DualNumber k` is canonically isomorphic to `ZMod 2`.** -/
noncomputable def fieldProdDualNumberCokerEquiv :
    (ExactK0.{u} (finiteModulesExactStructure (k × DualNumber k)) ⧸
      (cartanMap (k × DualNumber k)).range) ≃+ ZMod 2 := by
  have hsub : Subsingleton (ExactK0.{u} (finiteModulesExactStructure k) ⧸ (cartanMap k).range) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨u, hu⟩ := (bijective_cartanMap_field k).2 (-x + y)
      exact QuotientAddGroup.eq.mpr ⟨u, hu⟩⟩
  let dropLeft :
      (ExactK0.{u} (finiteModulesExactStructure k) ⧸ (cartanMap k).range) ×
        (ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) ⧸
          (cartanMap (DualNumber k)).range) ≃+
      (ExactK0.{u} (finiteModulesExactStructure (DualNumber k)) ⧸
        (cartanMap (DualNumber k)).range) :=
    { toFun := Prod.snd
      invFun := fun q ↦ (0, q)
      left_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext (hsub.elim 0 q₁) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (cartanMapProdCokerEquiv k (DualNumber k)).trans
    (dropLeft.trans (dualNumberCokerEquiv k))

/-- Forward action of `TauCeti.fieldProdDualNumberCokerEquiv` on a coset `QuotientAddGroup.mk y`
computes the residue multiplicity of the `DualNumber k` component modulo `2`. -/
@[simp, grind =]
theorem fieldProdDualNumberCokerEquiv_mk
    (y : ExactK0.{u} (finiteModulesExactStructure (k × DualNumber k))) :
    fieldProdDualNumberCokerEquiv k (QuotientAddGroup.mk y) =
      (jordanHolderCoordinate (DualNumber k) (dualNumberResidue k)
        (finiteModulesK0ProdEquiv k (DualNumber k) y).2 : ZMod 2) := by
  simp only [fieldProdDualNumberCokerEquiv, AddEquiv.trans_apply, cartanMapProdCokerEquiv_mk]
  exact dualNumberCokerEquiv_mk k (finiteModulesK0ProdEquiv k (DualNumber k) y).2

/-- Inverse action of `TauCeti.fieldProdDualNumberCokerEquiv` on `z : ZMod 2`. -/
@[simp, grind =]
theorem fieldProdDualNumberCokerEquiv_symm_apply (z : ZMod 2) :
    (fieldProdDualNumberCokerEquiv k).symm z =
      QuotientAddGroup.mk
        ((finiteModulesK0ProdEquiv k (DualNumber k)).symm
          (0, z.val • ExactK0.of (dualNumberResidueFG k))) := by
  apply (fieldProdDualNumberCokerEquiv k).injective
  rw [AddEquiv.apply_symm_apply, fieldProdDualNumberCokerEquiv_mk, AddEquiv.apply_symm_apply,
    ← dualNumberCokerEquiv_mk, ← dualNumberCokerEquiv_symm_apply, AddEquiv.apply_symm_apply]

end FieldProdDualNumber

end TauCeti
