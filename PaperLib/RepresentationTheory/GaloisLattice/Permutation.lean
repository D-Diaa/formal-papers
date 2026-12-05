module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Augmentation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Basic
public import TauCeti.RepresentationTheory.PermutationForm
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.Rep.Ihom
import PaperLib.RepresentationTheory.GaloisLattice.PontryaginDuality
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Permutation, Invertible, Augmentation, and Chevalley Norm-Quotient Lattices

Integral, permutation, invertible, augmentation, and Chevalley norm-quotient lattices on `Rep ℤ G`.

## Main declarations
* `Rep.IsIntegralLattice`, `Rep.IsPermutationLattice`, `Rep.IsInvertibleLattice`,
  `Rep.isInvertibleLattice_iff_exists_biprod_isPermutationLattice`, `Rep.BalancedQuotient`,
  `Rep.indOfMulActionIso`, `Rep.ofMulActionSelfDualIso`, `Rep.shortExact_dual`
* `TauCeti.TateCohomology.H0LinearEquivPiQuotientStabilizerRes`,
  `TauCeti.TateCohomology.isZero_tateCohomology_one_res_ofMulAction`,
  `Rep.IsInvertibleLattice.isZero_tateCohomology_negOne_res`,
  `Rep.IsInvertibleLattice.isZero_tateCohomology_one_res`,
  `Rep.IsInvertibleLattice.isZero_groupCohomology_one_res`
* `Rep.chevalleyNormQuotient`, `Rep.chevalleyNormSES`,
  `Rep.chevalleyNormQuotientIsoAugmentationIdealDual`,
  `TauCeti.TateCohomology.chevalleyNormQuotientδIso`,
  `TauCeti.TateCohomology.groupCohomologyOneChevalleyNormQuotientLinearEquivZModCard`,
  `Rep.not_isInvertibleLattice_augmentationIdeal`,
  `Rep.not_isInvertibleLattice_chevalleyNormQuotient`
-/
public section
open CategoryTheory Limits MonoidalCategory TensorProduct
open scoped MonoidAlgebra

namespace Rep
section Algebraic
universe u v w
/-- Concrete binary product `Rep.of (M₁.ρ.prod M₂.ρ)` in `Rep.{w} k G`. -/
noncomputable abbrev prodObj {k : Type u} [Ring k] {G : Type v} [Monoid G] (M₁ M₂ : Rep.{w} k G) :
    Rep.{w} k G := Rep.of (M₁.ρ.prod M₂.ρ)

/-- Universe-polymorphic tensor product `Rep.of (M₁.ρ.tprod M₂.ρ)` in `Rep.{max u w} k G`. -/
noncomputable abbrev tprodObj {k : Type u} [CommRing k] {G : Type v} [Monoid G]
    (M₁ M₂ : Rep.{max u w} k G) : Rep.{max u w} k G := Rep.of (M₁.ρ.tprod M₂.ρ)

private noncomputable def tprodObjCongrIso {k : Type u} [CommRing k] {G : Type v} [Monoid G]
    {M₁ M₂ N₁ N₂ : Rep.{max u w} k G} (e₁ : M₁ ≅ N₁) (e₂ : M₂ ≅ N₂) :
    M₁.tprodObj M₂ ≅ N₁.tprodObj N₂ :=
  Rep.mkIso ((Representation.equivOfIso e₁).tprod (Representation.equivOfIso e₂))

private lemma retract_apply {k : Type u} [Ring k] {G : Type v} [Monoid G] {M N : Rep.{w} k G}
    {i : M ⟶ N} {r : N ⟶ M} (hir : i ≫ r = 𝟙 M) (m : M) : r.hom (i.hom m) = m :=
  (Rep.comp_apply i r m).symm.trans ((ConcreteCategory.congr_hom hir m).trans (Rep.id_apply M m))

private noncomputable def tprodMap {k : Type u} [CommRing k] {G : Type v} [Monoid G]
    {M₁ M₂ N₁ N₂ : Rep.{max u w} k G} (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) :
    M₁.tprodObj M₂ ⟶ N₁.tprodObj N₂ := Rep.ofHom (f₁.hom.tensor f₂.hom)

private lemma tprodMap_comp_eq_id {k : Type u} [CommRing k] {G : Type v} [Monoid G]
    {M₁ M₂ N₁ N₂ : Rep.{max u w} k G} {i₁ : M₁ ⟶ N₁} {r₁ : N₁ ⟶ M₁} {i₂ : M₂ ⟶ N₂}
    {r₂ : N₂ ⟶ M₂} (h₁ : i₁ ≫ r₁ = 𝟙 M₁) (h₂ : i₂ ≫ r₂ = 𝟙 M₂) :
    tprodMap i₁ i₂ ≫ tprodMap r₁ r₂ = 𝟙 (M₁.tprodObj M₂) := by
  apply Rep.hom_ext; refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun m₁ m₂ ↦ ?_)
  change r₁.hom (i₁.hom m₁) ⊗ₜ[k] r₂.hom (i₂.hom m₂) = m₁ ⊗ₜ[k] m₂
  rw [retract_apply h₁, retract_apply h₂]

private def repIsoOfAddEquiv {G : Type v} [Monoid G] (M₁ M₂ : Rep.{w} ℤ G) (e : M₁.V ≃+ M₂.V)
    (he : ∀ g x, e (M₁.ρ g x) = M₂.ρ g (e x)) : M₁ ≅ M₂ :=
  Rep.mkIso (.mk e.toIntLinearEquiv fun g ↦ LinearMap.ext (he g))
variable {G : Type v} [Group G] {M N P M₁ M₂ : Rep.{w} ℤ G}
/-- `M : Rep.{w} ℤ G` is an integral $G$-lattice if its $\mathbb{Z}$-module is finite and free. -/
def IsIntegralLattice (M : Rep.{w} ℤ G) : Prop := Module.Free ℤ M ∧ Module.Finite ℤ M

/-- Unfolded definitional equality for `Rep.IsIntegralLattice`. -/
theorem isIntegralLattice_def (M : Rep.{w} ℤ G) :
    M.IsIntegralLattice = (Module.Free ℤ M ∧ Module.Finite ℤ M) := by rw [IsIntegralLattice]

/-- Characterization of `Rep.IsIntegralLattice` as finite and free over `ℤ`. -/
@[simp, grind =] theorem isIntegralLattice_iff (M : Rep.{w} ℤ G) :
    M.IsIntegralLattice ↔ Module.Free ℤ M ∧ Module.Finite ℤ M := by rw [isIntegralLattice_def]

/-- An integral `G`-lattice is free over `ℤ`. -/
theorem IsIntegralLattice.moduleFree (h : M.IsIntegralLattice) : Module.Free ℤ M := h.1

/-- An integral `G`-lattice is finitely generated over `ℤ`. -/
theorem IsIntegralLattice.moduleFinite (h : M.IsIntegralLattice) : Module.Finite ℤ M := h.2

/-- An integral `G`-lattice is reflexive over `ℤ`. -/
theorem IsIntegralLattice.moduleIsReflexive (h : M.IsIntegralLattice) : Module.IsReflexive ℤ M :=
  have := h.1; have := h.2; inferInstance

/-- An integral `G`-lattice is projective over `ℤ`. -/
theorem IsIntegralLattice.moduleProjective (h : M.IsIntegralLattice) : Module.Projective ℤ M :=
  have := h.1; inferInstance

private lemma isIntegralLattice_of_injective_rep (M : Rep.{w} ℤ G) (hN : N.IsIntegralLattice)
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) : M.IsIntegralLattice :=
  have := hN.moduleProjective; have := hN.moduleFinite
  ⟨.of_injective_of_projective_of_isPrincipalIdealRing f hf, .of_injective f hf⟩

/-- `M : Rep.{w} ℤ G` is a permutation $G$-lattice if `M ≅ Rep.ofMulAction ℤ G X` for finite `X`. -/
def IsPermutationLattice (M : Rep.{w} ℤ G) : Prop :=
  ∃ (X : Type w) (_ : Fintype X) (_ : MulAction G X), Nonempty (M ≅ Rep.ofMulAction ℤ G X)

/-- Unfolded definitional equality for `Rep.IsPermutationLattice`. -/
theorem isPermutationLattice_def (M : Rep.{w} ℤ G) : M.IsPermutationLattice = ∃ (X : Type w)
    (_ : Fintype X) (_ : MulAction G X), Nonempty (M ≅ Rep.ofMulAction ℤ G X) := by
  rw [IsPermutationLattice]

/-- Characterization of `Rep.IsPermutationLattice`. -/
@[simp, grind =] theorem isPermutationLattice_iff (M : Rep.{w} ℤ G) : M.IsPermutationLattice ↔
    ∃ (X : Type w) (_ : Fintype X) (_ : MulAction G X), Nonempty (M ≅ Rep.ofMulAction ℤ G X) := by
  rw [isPermutationLattice_def]

/-- `M` is an invertible $G$-lattice if it is a retract of `Rep.ofMulAction ℤ G X` (finite `X`). -/
def IsInvertibleLattice (M : Rep.{w} ℤ G) : Prop := ∃ (X : Type w) (_ : Fintype X)
  (_ : MulAction G X) (i : M ⟶ Rep.ofMulAction ℤ G X) (r : Rep.ofMulAction ℤ G X ⟶ M), i ≫ r = 𝟙 M

/-- Unfolded definitional equality for `Rep.IsInvertibleLattice`. -/
theorem isInvertibleLattice_def (M : Rep.{w} ℤ G) : M.IsInvertibleLattice = ∃ (X : Type w)
    (_ : Fintype X) (_ : MulAction G X) (i : M ⟶ Rep.ofMulAction ℤ G X)
    (r : Rep.ofMulAction ℤ G X ⟶ M), i ≫ r = 𝟙 M := by rw [IsInvertibleLattice]

/-- Characterization of `Rep.IsInvertibleLattice`. -/
@[simp, grind =] theorem isInvertibleLattice_iff (M : Rep.{w} ℤ G) : M.IsInvertibleLattice ↔
    ∃ (X : Type w) (_ : Fintype X) (_ : MulAction G X) (i : M ⟶ Rep.ofMulAction ℤ G X)
      (r : Rep.ofMulAction ℤ G X ⟶ M), i ≫ r = 𝟙 M := by rw [isInvertibleLattice_def]

/-- Integral lattices are invariant under isomorphism in `Rep ℤ G`. -/
theorem IsIntegralLattice.of_iso (h : M.IsIntegralLattice) (e : M ≅ N) : N.IsIntegralLattice := by
  have := h.moduleFree; have := h.moduleFinite; let f := (Representation.equivOfIso e).toLinearEquiv
  exact ⟨.of_equiv f, .equiv f⟩

/-- Isomorphic representations are simultaneously integral `G`-lattices. -/
theorem isIntegralLattice_congr (e : M ≅ N) : M.IsIntegralLattice ↔ N.IsIntegralLattice :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Permutation lattices are invariant under isomorphism in `Rep ℤ G`. -/
theorem IsPermutationLattice.of_iso (h : M.IsPermutationLattice) (e : M ≅ N) :
    N.IsPermutationLattice := by obtain ⟨X, hX, hA, ⟨i⟩⟩ := h; exact ⟨X, hX, hA, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic representations are simultaneously permutation `G`-lattices. -/
theorem isPermutationLattice_congr (e : M ≅ N) : M.IsPermutationLattice ↔ N.IsPermutationLattice :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Invertible lattices are closed under retracts (equivariant direct summands). -/
theorem IsInvertibleLattice.of_retract (h : N.IsInvertibleLattice) (i : M ⟶ N) (r : N ⟶ M)
    (hir : i ≫ r = 𝟙 M) : M.IsInvertibleLattice :=
  let ⟨X, hX, hA, j, q, hjq⟩ := h
  ⟨X, hX, hA, i ≫ j, q ≫ r, by
    rw [Category.assoc, ← Category.assoc j q, hjq, Category.id_comp, hir]⟩

/-- Invertible lattices are invariant under isomorphism in `Rep ℤ G`. -/
theorem IsInvertibleLattice.of_iso (h : M.IsInvertibleLattice) (e : M ≅ N) :
    N.IsInvertibleLattice := h.of_retract e.inv e.hom e.inv_hom_id

/-- Isomorphic representations are simultaneously invertible `G`-lattices. -/
theorem isInvertibleLattice_congr (e : M ≅ N) : M.IsInvertibleLattice ↔ N.IsInvertibleLattice :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Any representation additively equivalent to a subrepresentation of an integral lattice is
integral. -/
theorem IsIntegralLattice.subrepresentation (hM : M.IsIntegralLattice) (S : Subrepresentation M.ρ)
    (e : N.V ≃+ S.toSubmodule) : N.IsIntegralLattice := by
  let _ : Module ℤ S.toSubmodule := S.toSubmodule.module
  exact isIntegralLattice_of_injective_rep N hM
    (S.toSubmodule.subtype.comp e.toIntLinearEquiv.toLinearMap)
    fun _ _ h ↦ e.injective (Subtype.ext h)

/-- Integral lattices are closed under retracts in `Rep ℤ G`. -/
theorem IsIntegralLattice.of_retract (hN : N.IsIntegralLattice) (i : M ⟶ N) (r : N ⟶ M)
    (hir : i ≫ r = 𝟙 M) : M.IsIntegralLattice := isIntegralLattice_of_injective_rep M hN
  i.hom.toLinearMap fun x y h ↦
    (retract_apply hir x).symm.trans ((congrArg r.hom h).trans (retract_apply hir y))

/-- For any finite `G`-set `X`, `Rep.ofMulAction ℤ G X` is a permutation `G`-lattice. -/
theorem isPermutationLattice_ofMulAction (X : Type w) [Finite X] [MulAction G X] :
    (Rep.ofMulAction ℤ G X).IsPermutationLattice := ⟨X, .ofFinite X, inferInstance, ⟨.refl _⟩⟩

/-- For any finite `G`-set `X`, `Rep.ofMulAction ℤ G X` is an integral `G`-lattice. -/
theorem isIntegralLattice_ofMulAction (X : Type w) [Finite X] [MulAction G X] :
    (Rep.ofMulAction ℤ G X).IsIntegralLattice := let _ := Fintype.ofFinite X
  ⟨.of_basis (MonoidAlgebra.basis X ℤ), .of_basis (MonoidAlgebra.basis X ℤ)⟩

/-- Every permutation $G$-lattice is an invertible $G$-lattice. -/
theorem IsPermutationLattice.isInvertibleLattice (h : M.IsPermutationLattice) :
    M.IsInvertibleLattice := let ⟨X, hX, hA, ⟨e⟩⟩ := h; ⟨X, hX, hA, e.hom, e.inv, e.hom_inv_id⟩

/-- Every invertible $G$-lattice is an integral $G$-lattice. -/
theorem IsInvertibleLattice.isIntegralLattice (h : M.IsInvertibleLattice) : M.IsIntegralLattice :=
  let ⟨X, _, _, i, r, hir⟩ := h; (isIntegralLattice_ofMulAction X).of_retract i r hir

/-- Every permutation `G`-lattice is an integral `G`-lattice. -/
theorem IsPermutationLattice.isIntegralLattice (h : M.IsPermutationLattice) : M.IsIntegralLattice :=
  h.isInvertibleLattice.isIntegralLattice

/-- Every finite free `ℤ`-module with trivial `G`-action is an integral `G`-lattice. -/
theorem isIntegralLattice_trivial (V : Type w) [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] : (Rep.trivial ℤ G V).IsIntegralLattice := ⟨‹_›, ‹_›⟩

/-- The zero representation `Rep.trivial ℤ G PUnit` is a permutation `G`-lattice. -/
theorem isPermutationLattice_trivial_punit :
    (Rep.trivial ℤ G PUnit.{w + 1}).IsPermutationLattice := ⟨PEmpty.{w + 1}, inferInstance,
  { smul := fun _ x ↦ x.elim, one_smul := fun x ↦ x.elim, mul_smul := fun _ _ x ↦ x.elim },
  ⟨repIsoOfAddEquiv _ _
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x ↦ x.elim)
      map_add' := fun _ _ ↦ by simp }
    fun _ _ ↦ MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x ↦ x.elim)⟩⟩

/-- The rank-`1` trivial representation `Rep.trivial ℤ G ℤ` is a permutation `G`-lattice. -/
theorem isPermutationLattice_trivial_int : (Rep.trivial ℤ G ℤ).IsPermutationLattice := by
  let act : MulAction G Unit := { smul _ _ := (), one_smul _ := rfl, mul_smul _ _ _ := rfl }
  exact ⟨Unit, inferInstance, act, ⟨(Rep.ofMulActionSubsingletonIsoTrivial ℤ G Unit).symm⟩⟩

/-- The rank-`1` trivial representation `Rep.trivial ℤ G ℤ` is an invertible `G`-lattice. -/
theorem isInvertibleLattice_trivial_int : (Rep.trivial ℤ G ℤ).IsInvertibleLattice :=
  isPermutationLattice_trivial_int.isInvertibleLattice

/-- `M` is invertible iff `M.prodObj N` is a permutation `G`-lattice for some integral lattice `N`.
-/
theorem isInvertibleLattice_iff_exists_prod_isPermutationLattice (M : Rep.{w} ℤ G) :
    M.IsInvertibleLattice ↔
      ∃ N : Rep.{w} ℤ G, N.IsIntegralLattice ∧ (M.prodObj N).IsPermutationLattice := by
  refine ⟨fun ⟨X, hX, hAct, i, r, hir⟩ ↦ ?_, fun ⟨N, _, X, hX, hAct, ⟨e⟩⟩ ↦
    ⟨X, hX, hAct, (Rep.binaryBicone M N).inl ≫ e.hom, e.inv ≫ (Rep.binaryBicone M N).fst, by
      rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp,
        (Rep.binaryBicone M N).inl_fst]⟩⟩
  let K : Subrepresentation (Representation.ofMulAction ℤ G X) := r.hom.ker
  let N : Rep.{w} ℤ G := Rep.of K.toRepresentation
  have hp (v : ℤ[X]) : v - i.hom (r.hom v) ∈ K := by
    change r.hom (v - i.hom (r.hom v)) = 0; rw [map_sub, retract_apply hir, sub_self]
  refine ⟨N, (isIntegralLattice_ofMulAction X).subrepresentation K (.refl _), X, hX, hAct,
    ⟨(repIsoOfAddEquiv (Rep.ofMulAction ℤ G X) (M.prodObj N)
      { toFun := fun v ↦ (r.hom v, ⟨v - i.hom (r.hom v), hp v⟩)
        invFun := fun mn ↦ i.hom mn.1 + mn.2.1, left_inv := fun _ ↦ by simp
        right_inv := fun ⟨m, n, hn⟩ ↦ by
          have hrn : r.hom n = 0 := hn
          have hrm : r.hom (i.hom m + n) = m := by rw [map_add, retract_apply hir, hrn, add_zero]
          exact Prod.ext hrm (Subtype.ext (by dsimp only; rw [hrm, add_sub_cancel_left]))
        map_add' := fun u v ↦ Prod.ext (map_add r.hom u v) <| Subtype.ext <| by
          change (u + v) - i.hom (r.hom (u + v)) = (u - i.hom (r.hom u)) + (v - i.hom (r.hom v))
          rw [map_add, map_add]; abel }
      fun g v ↦ Prod.ext (Rep.hom_comm_apply r g v) <| Subtype.ext <| by
        change _ - i.hom (r.hom _) = Representation.ofMulAction ℤ G X g (v - i.hom (r.hom v))
        rw [Rep.hom_comm_apply r, Rep.hom_comm_apply i, map_sub]).symm⟩⟩

/-- `M` is invertible iff `M ⊞ N` is a permutation $G$-lattice for some integral lattice `N`. -/
theorem isInvertibleLattice_iff_exists_biprod_isPermutationLattice (M : Rep.{w} ℤ G) :
    M.IsInvertibleLattice ↔
      ∃ N : Rep.{w} ℤ G, N.IsIntegralLattice ∧ (M ⊞ N).IsPermutationLattice :=
  (isInvertibleLattice_iff_exists_prod_isPermutationLattice M).trans <| exists_congr fun N ↦
    and_congr_right fun _ ↦ isPermutationLattice_congr
      (Limits.biprod.uniqueUpToIso M N (Rep.binaryBiconeIsBilimit M N))

/-- Concrete binary product of two integral `G`-lattices is an integral `G`-lattice. -/
theorem IsIntegralLattice.prod (h₁ : M₁.IsIntegralLattice) (h₂ : M₂.IsIntegralLattice) :
    (M₁.prodObj M₂).IsIntegralLattice :=
  have := h₁.1; have := h₁.2; have := h₂.1; have := h₂.2; ⟨inferInstance, inferInstance⟩

/-- Categorical binary biproduct of two integral `G`-lattices is an integral `G`-lattice. -/
theorem IsIntegralLattice.biprod (h₁ : M₁.IsIntegralLattice) (h₂ : M₂.IsIntegralLattice) :
    (M₁ ⊞ M₂).IsIntegralLattice :=
  (h₁.prod h₂).of_iso (Limits.biprod.uniqueUpToIso M₁ M₂ (Rep.binaryBiconeIsBilimit M₁ M₂))

/-- Concrete binary product of two permutation `G`-lattices is a permutation `G`-lattice. -/
theorem IsPermutationLattice.prod (h₁ : M₁.IsPermutationLattice) (h₂ : M₂.IsPermutationLattice) :
    (M₁.prodObj M₂).IsPermutationLattice := by
  rcases h₁ with ⟨X₁, hX₁, hAct₁, ⟨e₁⟩⟩; rcases h₂ with ⟨X₂, hX₂, hAct₂, ⟨e₂⟩⟩
  let sEquiv := TauCeti.ofMulActionSumEquiv ℤ (G := G) (X := X₁) (Y := X₂)
  refine ⟨X₁ ⊕ X₂, inferInstance, inferInstance, ⟨repIsoOfAddEquiv (M₁.prodObj M₂)
    (Rep.ofMulAction ℤ G (X₁ ⊕ X₂)) (((Representation.equivOfIso e₁).toLinearEquiv.toAddEquiv
      |>.prodCongr (Representation.equivOfIso e₂).toLinearEquiv.toAddEquiv).trans
      sEquiv.symm.toLinearEquiv.toAddEquiv) fun g p ↦ ?_⟩⟩
  change sEquiv.symm (e₁.hom.hom (M₁.ρ g p.1), e₂.hom.hom (M₂.ρ g p.2)) = _
  rw [Rep.hom_comm_apply e₁.hom, Rep.hom_comm_apply e₂.hom]
  exact LinearMap.congr_fun (sEquiv.symm.isIntertwining' g) (e₁.hom.hom p.1, e₂.hom.hom p.2)

/-- Categorical binary biproduct of two permutation $G$-lattices is a permutation $G$-lattice. -/
theorem IsPermutationLattice.biprod (h₁ : M₁.IsPermutationLattice) (h₂ : M₂.IsPermutationLattice) :
    (M₁ ⊞ M₂).IsPermutationLattice :=
  (h₁.prod h₂).of_iso (Limits.biprod.uniqueUpToIso M₁ M₂ (Rep.binaryBiconeIsBilimit M₁ M₂))

/-- Categorical binary biproduct of two invertible $G$-lattices is an invertible $G$-lattice. -/
theorem IsInvertibleLattice.biprod (h₁ : M₁.IsInvertibleLattice) (h₂ : M₂.IsInvertibleLattice) :
    (M₁ ⊞ M₂).IsInvertibleLattice := by
  rcases h₁ with ⟨X₁, hX₁, hAct₁, i₁, r₁, hir₁⟩; rcases h₂ with ⟨X₂, hX₂, hAct₂, i₂, r₂, hir₂⟩
  exact ((isPermutationLattice_ofMulAction X₁).biprod
    (isPermutationLattice_ofMulAction X₂)).isInvertibleLattice.of_retract
      (Limits.biprod.map i₁ i₂) (Limits.biprod.map r₁ r₂) <| by
        apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext <;>
          simp [reassoc_of% hir₁, reassoc_of% hir₂]

/-- Concrete binary product of two invertible `G`-lattices is an invertible `G`-lattice. -/
theorem IsInvertibleLattice.prod (h₁ : M₁.IsInvertibleLattice) (h₂ : M₂.IsInvertibleLattice) :
    (M₁.prodObj M₂).IsInvertibleLattice :=
  (h₁.biprod h₂).of_iso (Limits.biprod.uniqueUpToIso M₁ M₂ (Rep.binaryBiconeIsBilimit M₁ M₂)).symm

private noncomputable def ofMulActionProdTprodEquiv (k : Type*) [CommRing k] (X Y : Type w)
    [MulAction G X] [MulAction G Y] : (Representation.ofMulAction k G (X × Y)).Equiv
      ((Representation.ofMulAction k G X).tprod (Representation.ofMulAction k G Y)) :=
  .mk ((MonoidAlgebra.coeffLinearEquiv k).trans <| (finsuppTensorFinsupp' k X Y).symm.trans <|
    TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv k).symm
      (MonoidAlgebra.coeffLinearEquiv k).symm) fun _ ↦ MonoidAlgebra.lhom_ext' fun ⟨_, _⟩ ↦
    LinearMap.ext_ring <| by
      simp [Representation.ofMulAction_single, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- Universe-polymorphic tensor product of two integral `G`-lattices is an integral `G`-lattice. -/
theorem IsIntegralLattice.tprod (h₁ : M₁.IsIntegralLattice) (h₂ : M₂.IsIntegralLattice) :
    (M₁.tprodObj M₂).IsIntegralLattice := by classical
  have := h₁.1; have := h₁.2; have := h₂.1; have := h₂.2
  let b₁ := Module.Free.chooseBasis ℤ M₁; let b₂ := Module.Free.chooseBasis ℤ M₂
  have := Module.Finite.finite_basis b₁; have := Module.Finite.finite_basis b₂
  let _ : Module ℤ (↑M₁ ⊗[ℤ] ↑M₂) := (M₁.tprodObj M₂).hV2
  let _ : Module ℤ (M₁.tprodObj M₂) := (M₁.tprodObj M₂).hV2
  let e := (TensorProduct.congr b₁.repr b₂.repr).trans (finsuppTensorFinsupp' ℤ _ _)
  let b := Finsupp.basisSingleOne.map e.symm
  exact ⟨.of_basis b, .of_basis b⟩

/-- Universe-polymorphic tensor product of two permutation `G`-lattices is permutation. -/
theorem IsPermutationLattice.tprod (h₁ : M₁.IsPermutationLattice) (h₂ : M₂.IsPermutationLattice) :
    (M₁.tprodObj M₂).IsPermutationLattice :=
  let ⟨X₁, _, _, ⟨e₁⟩⟩ := h₁; let ⟨X₂, _, _, ⟨e₂⟩⟩ := h₂
  ⟨X₁ × X₂, inferInstance, inferInstance,
    ⟨tprodObjCongrIso e₁ e₂ ≪≫ (Rep.mkIso (ofMulActionProdTprodEquiv ℤ X₁ X₂)).symm⟩⟩

/-- Universe-polymorphic tensor product of two invertible `G`-lattices is invertible. -/
theorem IsInvertibleLattice.tprod (h₁ : M₁.IsInvertibleLattice) (h₂ : M₂.IsInvertibleLattice) :
    (M₁.tprodObj M₂).IsInvertibleLattice :=
  let ⟨X₁, _, _, i₁, r₁, hir₁⟩ := h₁; let ⟨X₂, _, _, i₂, r₂, hir₂⟩ := h₂
  ((isPermutationLattice_ofMulAction X₁).tprod (isPermutationLattice_ofMulAction X₂)
    |>.isInvertibleLattice).of_retract (tprodMap i₁ i₂) (tprodMap r₁ r₂)
      (tprodMap_comp_eq_id hir₁ hir₂)

/-- Restricting `Rep.ofMulAction k G X` along `H.subtype` yields `Rep.ofMulAction k H X`. -/
noncomputable def resOfMulActionSubgroupIso (k : Type*) [Ring k] (H : Subgroup G) (X : Type w)
    [MulAction G X] : Rep.res H.subtype (Rep.ofMulAction k G X) ≅ Rep.ofMulAction k H X :=
  Rep.mkIso (.mk (.refl k _) fun _ ↦ MonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
    simp [Representation.ofMulAction_single, Subgroup.smul_def])

/-- Forward evaluation of `Rep.resOfMulActionSubgroupIso`. -/
@[simp, grind =] theorem resOfMulActionSubgroupIso_hom_apply (k : Type*) [Ring k] (H : Subgroup G)
    {X : Type w} [MulAction G X] (v : k[X]) :
    (resOfMulActionSubgroupIso k H X).hom.hom v = v := by simp [resOfMulActionSubgroupIso]

/-- Restriction along any group homomorphism preserves integral lattices. -/
theorem IsIntegralLattice.res {K : Type*} [Group K] (φ : K →* G) (hM : M.IsIntegralLattice) :
    (Rep.res φ M).IsIntegralLattice := hM

/-- Restriction to any subgroup `H ≤ G` preserves permutation lattices. -/
theorem IsPermutationLattice.res (H : Subgroup G) (hM : M.IsPermutationLattice) :
    (Rep.res H.subtype M).IsPermutationLattice :=
  let ⟨X, hX, _, ⟨e⟩⟩ := hM
  ⟨X, hX, inferInstance, ⟨(Rep.resFunctor H.subtype).mapIso e ≪≫ resOfMulActionSubgroupIso ℤ H X⟩⟩

/-- Restriction to any subgroup `H ≤ G` preserves invertible lattices. -/
theorem IsInvertibleLattice.res (H : Subgroup G) (hM : M.IsInvertibleLattice) :
    (Rep.res H.subtype M).IsInvertibleLattice := by
  obtain ⟨X, hX, hAct, i, r, hir⟩ := hM
  refine ((isPermutationLattice_ofMulAction X).res H).isInvertibleLattice.of_retract
    (Rep.resMap H.subtype i) (Rep.resMap H.subtype r) ?_
  rw [← (Rep.resFunctor H.subtype).map_id, ← hir]; exact ((Rep.resFunctor H.subtype).map_comp
    i r).symm

variable (G) in
/-- Equivalence relation $(g h, y) \sim (g, h \cdot y)$ defining $G \times_H Y$. -/
def balancedRel (H : Subgroup G) (Y : Type w) [MulAction H Y] : Setoid (G × Y) where
  r p q := ∃ h : H, q.1 = p.1 * h ∧ p.2 = h • q.2
  iseqv := { refl _ := ⟨1, by simp, by simp⟩
             symm := fun ⟨h, h1, h2⟩ ↦ ⟨h⁻¹, by rw [h1, mul_assoc]; simp, by rw [h2]; simp⟩
             trans := fun ⟨h₁, h1, h2⟩ ⟨h₂, k1, k2⟩ ↦
               ⟨h₁ * h₂, by rw [k1, h1, mul_assoc]; rfl, by rw [h2, k2, mul_smul]⟩ }

variable (G) in
/-- The balanced quotient $G \times_H Y = (G \times Y) / {\sim}$ of a left $H$-set $Y$. -/
abbrev BalancedQuotient (H : Subgroup G) (Y : Type w) [MulAction H Y] : Type (max v w) :=
  Quotient (balancedRel G H Y)

/-- Canonical class $[g, y] \in G \times_H Y$ of $(g, y) \in G \times Y$. -/
def BalancedQuotient.mk (H : Subgroup G) {Y : Type w} [MulAction H Y] (g : G) (y : Y) :
    BalancedQuotient G H Y := Quotient.mk (balancedRel G H Y) (g, y)

/-- Unfolded definitional equality for `BalancedQuotient.mk`. -/
theorem BalancedQuotient.mk_def (H : Subgroup G) {Y : Type w} [MulAction H Y] (g : G) (y : Y) :
    BalancedQuotient.mk H g y = Quotient.mk (balancedRel G H Y) (g, y) := by rw [mk]

/-- Balancing relation `[g * h, y] = [g, h • y]` in `BalancedQuotient G H Y`. -/
theorem BalancedQuotient.mk_mul_eq (H : Subgroup G) {Y : Type w} [MulAction H Y] (g : G) (h : H)
    (y : Y) : BalancedQuotient.mk H (g * h) y = BalancedQuotient.mk H g (h • y) :=
  Quotient.sound ⟨h⁻¹, by simp [mul_assoc], by simp⟩

/-- Left $G$-action $g' \cdot [g, y] = [g' g, y]$ on $G \times_H Y$. -/
instance instMulActionBalancedQuotient {H : Subgroup G} {Y : Type w} [MulAction H Y] :
    MulAction G (BalancedQuotient G H Y) where
  smul g' := Quotient.map' (fun p : G × Y ↦ (g' * p.1, p.2)) <| by
    rintro p q ⟨h, h1, h2⟩; exact ⟨h, by rw [h1, mul_assoc], h2⟩
  one_smul q := Quotient.inductionOn' q fun ⟨_, _⟩ ↦ congrArg (Quotient.mk _) (by simp)
  mul_smul _ _ q := Quotient.inductionOn' q fun ⟨_, _⟩ ↦
    congrArg (Quotient.mk _) (by simp [mul_assoc])

/-- Left `G`-action on classes `[g, y]` in `BalancedQuotient G H Y`. -/
@[simp, grind =] theorem BalancedQuotient.smul_mk (H : Subgroup G) {Y : Type w} [MulAction H Y]
    (g' g : G) (y : Y) : g' • BalancedQuotient.mk H g y = BalancedQuotient.mk H (g' * g) y := by
  rw [mk_def, mk_def]; rfl

/-- Finiteness of $G \times_H Y$ when $[G : H] < \infty$ and $Y$ is finite. -/
noncomputable instance instFintypeBalancedQuotient (H : Subgroup G) [H.FiniteIndex] (Y : Type w)
    [MulAction H Y] [Fintype Y] : Fintype (BalancedQuotient G H Y) := by classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  refine Fintype.ofSurjective (fun qy : (G ⧸ H) × Y ↦ BalancedQuotient.mk H qy.1.out qy.2)
    fun q ↦ Quotient.inductionOn q fun ⟨g, y⟩ ↦ ?_; let c : G ⧸ H := QuotientGroup.mk g
  let h : H := ⟨c.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq' c)⟩; exact ⟨(c, h • y), by
    dsimp only; rw [← BalancedQuotient.mk_mul_eq, BalancedQuotient.mk_def]; congr 1; simp [h]⟩

/-- Isomorphism $\mathrm{Ind}_H^G(k[Y]) \cong k[G \times_H Y]$ on `[g ⊗ e_y] ↦ e_{[g⁻¹, y]}`. -/
noncomputable def indOfMulActionIso (k : Type*) [CommRing k] (H : Subgroup G) (Y : Type w)
    [MulAction H Y] :
    Rep.ind H.subtype (Rep.ofMulAction k H Y) ≅ Rep.ofMulAction k G (BalancedQuotient G H Y) := by
  let ρH := Representation.ofMulAction k H Y
  let lift0 : (k[G] ⊗[k] k[Y]) →ₗ[k] k[BalancedQuotient G H Y] := TensorProduct.lift <|
    Finsupp.linearCombination k (fun g : G ↦ MonoidAlgebra.mapDomainLinearMap k k
      (BalancedQuotient.mk H g⁻¹)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hlift0 (g : G) (r : k) (y : Y) (s : k) : lift0
      (MonoidAlgebra.single g r ⊗ₜ[k] MonoidAlgebra.single y s) =
      MonoidAlgebra.single (BalancedQuotient.mk H g⁻¹ y) (r * s) := by simp [lift0]
  let fwd := Representation.Coinvariants.lift
    (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρH) lift0 fun h ↦
      TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <|
        MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring <| by
          change lift0 (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρH h
              (MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single y 1)) =
            lift0 (MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single y 1)
          simp only [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp,
            Function.comp_apply, Subgroup.coe_subtype, Representation.ofMulAction_single,
            smul_eq_mul, hlift0, mul_inv_rev, ρH]
          exact congrArg (fun q ↦ MonoidAlgebra.single q (1 * 1 : k)) <| by
            simpa [Subgroup.coe_inv] using BalancedQuotient.mk_mul_eq H g⁻¹ h⁻¹ (h • y)
  let mkInd : BalancedQuotient G H Y → Representation.IndV H.subtype ρH := fun q ↦ Quotient.liftOn q
    (fun p : G × Y ↦ Representation.IndV.mk H.subtype ρH p.1⁻¹ (MonoidAlgebra.single p.2 1))
    fun p q ⟨h, h1, h2⟩ ↦ by
      have hp1 : p.1⁻¹ = (h : G) * q.1⁻¹ := by rw [h1, mul_inv_rev, mul_inv_cancel_left]
      change Representation.IndV.mk H.subtype ρH p.1⁻¹ (MonoidAlgebra.single p.2 1) = _
      rw [hp1, h2, ← Representation.ofMulAction_single (k := k) (G := H)]
      simpa only [Subgroup.coe_subtype, Representation.inv_self_apply] using
        (TauCeti.indV_mk_apply_inv H.subtype ρH h q.1⁻¹ (ρH h (MonoidAlgebra.single q.2 1))).symm
  let inv := Finsupp.linearCombination k mkInd ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  refine Rep.mkIso (.mk (LinearEquiv.ofLinearMap fwd inv ?_ ?_) fun g' ↦ ?_)
  · refine MonoidAlgebra.lhom_ext' fun q ↦ LinearMap.ext_ring <| Quotient.inductionOn q fun _ ↦ ?_
    change fwd (inv (MonoidAlgebra.single (BalancedQuotient.mk H _ _) 1)) = _
    simp [fwd, inv, mkInd, BalancedQuotient.mk_def, Representation.IndV.mk, hlift0]
  · refine Representation.IndV.hom_ext _ _ fun g ↦ MonoidAlgebra.lhom_ext' fun y ↦
      LinearMap.ext_ring (by change inv (fwd _) = _; simp [fwd, inv, mkInd, BalancedQuotient.mk_def,
        Representation.IndV.mk, hlift0, ρH])
  · refine Representation.IndV.hom_ext _ _ fun g ↦ MonoidAlgebra.lhom_ext' fun y ↦
      LinearMap.ext_ring ?_
    change fwd (Representation.ind H.subtype ρH g' (Representation.IndV.mk H.subtype ρH g _)) =
      Representation.ofMulAction k G _ g' (fwd (Representation.IndV.mk H.subtype ρH g _))
    simp [fwd, Representation.IndV.mk, hlift0, Representation.ofMulAction_single, mul_inv_rev]

/-- Forward evaluation of `Rep.indOfMulActionIso` on induced basis generators `IndV.mk`. -/
@[simp↓] theorem indOfMulActionIso_hom_apply_mk (k : Type*) [CommRing k] (H : Subgroup G)
    (Y : Type w) [MulAction H Y] (g : G) (y : Y) (r : k) :
    (indOfMulActionIso k H Y).hom.hom (Representation.IndV.mk H.subtype
      (Representation.ofMulAction k H Y) g (MonoidAlgebra.single y r)) =
      MonoidAlgebra.single (BalancedQuotient.mk H g⁻¹ y) r := by
  simp [indOfMulActionIso, Representation.IndV.mk]
section IndCoind
variable (H : Subgroup G) [H.FiniteIndex] {L : Rep.{max v w} ℤ H}
/-- Induction from a finite-index subgroup `H ≤ G` preserves permutation lattices. -/
theorem IsPermutationLattice.ind (hL : L.IsPermutationLattice) :
    (Rep.ind H.subtype L).IsPermutationLattice :=
  let ⟨Y, _, _, ⟨e⟩⟩ := hL; ⟨BalancedQuotient G H Y, inferInstance, inferInstance,
    ⟨(Rep.indFunctor ℤ H.subtype).mapIso e ≪≫ indOfMulActionIso ℤ H Y⟩⟩

/-- Coinduction from a finite-index subgroup `H ≤ G` preserves permutation lattices. -/
theorem IsPermutationLattice.coind (hL : L.IsPermutationLattice) :
    (Rep.coind H.subtype L).IsPermutationLattice := by
  classical exact (hL.ind H).of_iso (Rep.indCoindIso L)

/-- Induction from a finite-index subgroup `H ≤ G` preserves invertible lattices. -/
theorem IsInvertibleLattice.ind (hL : L.IsInvertibleLattice) :
    (Rep.ind H.subtype L).IsInvertibleLattice := by
  obtain ⟨Y, hY, hAct, i, r, hir⟩ := hL
  exact ((isPermutationLattice_ofMulAction Y).ind H).isInvertibleLattice.of_retract
    (Rep.indMap H.subtype i) (Rep.indMap H.subtype r) <| by
      change (Rep.indFunctor ℤ H.subtype).map i ≫ (Rep.indFunctor ℤ H.subtype).map r = 𝟙 _
      rw [← (Rep.indFunctor ℤ H.subtype).map_comp, hir, (Rep.indFunctor ℤ H.subtype).map_id]

/-- Coinduction from a finite-index subgroup `H ≤ G` preserves invertible lattices. -/
theorem IsInvertibleLattice.coind (hL : L.IsInvertibleLattice) :
    (Rep.coind H.subtype L).IsInvertibleLattice := by
  classical exact (hL.ind H).of_iso (Rep.indCoindIso L)

/-- Coinduction from a finite-index subgroup `H ≤ G` preserves integral lattices. -/
theorem IsIntegralLattice.coind (hL : L.IsIntegralLattice) :
    (Rep.coind H.subtype L).IsIntegralLattice := by
  have := hL.1; have := hL.2
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ : Fintype (Quotient (QuotientGroup.rightRel H)) := QuotientGroup.fintypeQuotientRightRel
  let _ : Module ℤ (Quotient (QuotientGroup.rightRel H) → L) := Pi.Function.module _ _ _
  let _ : Module ℤ (Rep.coind H.subtype L) := (Rep.coind H.subtype L).hV2
  let e := TauCeti.Rep.coindSubtypeEquivPi L
  exact ⟨.of_equiv e.symm, .equiv e.symm⟩

/-- Induction from a finite-index subgroup `H ≤ G` preserves integral lattices. -/
theorem IsIntegralLattice.ind (hL : L.IsIntegralLattice) :
    (Rep.ind H.subtype L).IsIntegralLattice := by
  classical exact (hL.coind H).of_iso (Rep.indCoindIso L).symm
end IndCoind
/-- Kronecker self-duality `Rep.ofMulAction k G X ≅ (Rep.ofMulAction k G X).dual` on finite `X`. -/
noncomputable def ofMulActionSelfDualIso (k : Type*) [CommRing k] (X : Type w) [MulAction G X]
    [Fintype X] : Rep.ofMulAction k G X ≅ (Rep.ofMulAction k G X).dual := by
  let inv : Module.Dual k k[X] →ₗ[k] k[X] :=
    ∑ x : X, MonoidAlgebra.lsingle x ∘ₗ LinearMap.applyₗ (MonoidAlgebra.single x (1 : k))
  refine Rep.mkIso (.mk (LinearEquiv.ofLinearMap (TauCeti.permutationForm k X) inv ?_ ?_)
    fun g ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
      TauCeti.permutationForm_ofMulAction_left g v w)
  · refine LinearMap.ext fun φ ↦ MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    classical simp [inv, TauCeti.permutationForm_single_right, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  · refine MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| MonoidAlgebra.coeff_inj.mp ?_
    classical exact Finsupp.ext fun _ ↦ by simp [inv, MonoidAlgebra.coeff_single]

/-- Evaluation of `Rep.ofMulActionSelfDualIso` via the Kronecker pairing `permutationForm`. -/
@[simp, grind =] theorem ofMulActionSelfDualIso_hom_apply_apply (k : Type*) [CommRing k]
    (X : Type w) [MulAction G X] [Fintype X] (v w : k[X]) :
    ((ofMulActionSelfDualIso k (G := G) X).hom.hom v) w = TauCeti.permutationForm k X v w := by
  simp [ofMulActionSelfDualIso]

/-- Contravariant isomorphism `B.dual ≅ A.dual` induced by `A ≅ B` in `Rep k G`. -/
def dualCongrIso {k : Type*} [CommRing k] {A B : Rep.{w} k G} (e : A ≅ B) : B.dual ≅ A.dual :=
  ⟨Rep.dualMap e.hom, Rep.dualMap e.inv, by rw [← Rep.dualMap_comp, e.inv_hom_id, Rep.dualMap_id],
    by rw [← Rep.dualMap_comp, e.hom_inv_id, Rep.dualMap_id]⟩

/-- The contragredient dual of an integral `G`-lattice is an integral `G`-lattice. -/
theorem IsIntegralLattice.dual (hM : M.IsIntegralLattice) : M.dual.IsIntegralLattice :=
  have := hM.1; have := hM.2; ⟨inferInstance, inferInstance⟩

/-- The contragredient dual of an integral `G`-lattice has the same `ℤ`-rank. -/
theorem IsIntegralLattice.finrank_dual (hM : M.IsIntegralLattice) :
    Module.finrank ℤ M.dual = Module.finrank ℤ M := by classical
  have := hM.moduleFree; have := hM.moduleFinite; let b := Module.Free.chooseBasis ℤ M
  have := Module.Free.ChooseBasisIndex.fintype ℤ M
  rw [Module.finrank_eq_card_basis b.dualBasis, Module.finrank_eq_card_basis b]

/-- Every permutation $G$-lattice is self-dual (`Nonempty (P ≅ P.dual)`). -/
theorem IsPermutationLattice.nonempty_iso_dual (hP : P.IsPermutationLattice) :
    Nonempty (P ≅ P.dual) := let ⟨X, _, _, ⟨e⟩⟩ := hP
  ⟨e ≪≫ ofMulActionSelfDualIso ℤ X ≪≫ dualCongrIso e⟩

/-- The contragredient dual of a permutation `G`-lattice is a permutation `G`-lattice. -/
theorem IsPermutationLattice.dual (hP : P.IsPermutationLattice) : P.dual.IsPermutationLattice :=
  let ⟨e⟩ := hP.nonempty_iso_dual; hP.of_iso e

/-- Contragredient dual of an invertible $G$-lattice is an invertible $G$-lattice. -/
theorem IsInvertibleLattice.dual (hM : M.IsInvertibleLattice) : M.dual.IsInvertibleLattice :=
  let ⟨X, _, _, i, r, hir⟩ := hM
  ((isPermutationLattice_ofMulAction X).dual).isInvertibleLattice.of_retract (Rep.dualMap r)
    (Rep.dualMap i) (by rw [← Rep.dualMap_comp, hir, Rep.dualMap_id])

/-- An integral `G`-lattice is invertible iff its contragredient dual is invertible. -/
theorem IsIntegralLattice.isInvertibleLattice_dual_iff (hM : M.IsIntegralLattice) :
    M.dual.IsInvertibleLattice ↔ M.IsInvertibleLattice :=
  ⟨fun h ↦ by have := hM.moduleIsReflexive; exact h.dual.of_iso (Rep.doubleDualIso M).symm,
    fun h ↦ h.dual⟩

/-- Contragredient duality sends the zero morphism in `Rep R G` to the zero morphism. -/
@[simp] theorem dualMap_zero {R : Type u} [CommRing R] {V W : Rep.{w} R G} :
    Rep.dualMap (0 : V ⟶ W) = 0 := by
  apply Rep.hom_ext; refine Representation.IntertwiningMap.ext (LinearMap.ext fun φ ↦
    LinearMap.ext fun v ↦ ?_)
  change (Rep.dualMap (0 : V ⟶ W)).hom φ v = 0; rw [Rep.dualMap_hom_apply]; simp

/-- Dualizing a short exact sequence in `Rep R G` with `R`-projective `X₃` stays short exact. -/
theorem shortExact_dual {R : Type u} [CommRing R] {S : ShortComplex (Rep.{w} R G)}
    (hS : S.ShortExact) [Module.Projective R S.X₃] :
    (ShortComplex.mk (Rep.dualMap S.g) (Rep.dualMap S.f)
      (by rw [← Rep.dualMap_comp, S.zero, dualMap_zero])).ShortExact := by
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property S.g.hom.toLinearMap LinearMap.id
    ((Rep.epi_iff_surjective S.g).1 hS.epi_g)
  have hs : Function.RightInverse sec S.g.hom := fun x ↦ LinearMap.congr_fun hsec x
  have : Mono S.f := hS.mono_f
  obtain ⟨ret, hret⟩ := Rep.exists_leftInverse_of_rightInverse hS.exact hs
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 fun φ ↦ ?_)
    ((Rep.mono_iff_injective _).2 fun φ₁ φ₂ h ↦ LinearMap.ext fun x ↦ by
      have hx : (Rep.dualMap S.g).hom φ₁ (sec x) = (Rep.dualMap S.g).hom φ₂ (sec x) := by rw [h]
      rw [Rep.dualMap_hom_apply, Rep.dualMap_hom_apply, hs x] at hx; exact hx)
    ((Rep.epi_iff_surjective _).2 fun ψ ↦
      ⟨ψ.comp ret, LinearMap.ext fun y ↦ by rw [Rep.dualMap_hom_apply]; exact congrArg ψ (hret y)⟩)
  change (Rep.dualMap S.f).hom φ = 0 ↔ ∃ α : S.X₃.dual, (Rep.dualMap S.g).hom α = φ
  refine ⟨fun hφ ↦ ⟨φ.comp sec, LinearMap.ext fun v ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := ((Rep.exact_iff_function_exact S).1 hS.exact _).mp
      (by rw [map_sub, hs (S.g.hom v), sub_self] : S.g.hom (v - sec (S.g.hom v)) = 0)
    have hy0 : (Rep.dualMap S.f).hom φ y = 0 := by rw [hφ]; rfl
    rw [Rep.dualMap_hom_apply, hy, map_sub] at hy0
    rw [Rep.dualMap_hom_apply, LinearMap.comp_apply, sub_eq_zero.mp hy0]
  · subst hα; exact LinearMap.ext fun y ↦ by rw [Rep.dualMap_hom_apply, Rep.dualMap_hom_apply,
      show S.g.hom (S.f.hom y) = 0 from (Rep.comp_apply S.f S.g y).symm.trans (by rw [S.zero]; rfl),
      map_zero, LinearMap.zero_apply]
end Algebraic
section MonoidalClosure
variable {G : Type} [Group G] {M₁ M₂ : Rep ℤ G}
/-- Monoidal tensor product of two integral `G`-lattices in `Rep ℤ G` is integral. -/
theorem IsIntegralLattice.tensor (h₁ : M₁.IsIntegralLattice) (h₂ : M₂.IsIntegralLattice) :
    (M₁ ⊗ M₂).IsIntegralLattice := h₁.tprod h₂

/-- Monoidal tensor product of two permutation $G$-lattices in `Rep ℤ G` is permutation. -/
theorem IsPermutationLattice.tensor (h₁ : M₁.IsPermutationLattice) (h₂ : M₂.IsPermutationLattice) :
    (M₁ ⊗ M₂).IsPermutationLattice := h₁.tprod h₂

/-- Monoidal tensor product of two invertible $G$-lattices in `Rep ℤ G` is invertible. -/
theorem IsInvertibleLattice.tensor (h₁ : M₁.IsInvertibleLattice) (h₂ : M₂.IsInvertibleLattice) :
    (M₁ ⊗ M₂).IsInvertibleLattice := h₁.tprod h₂
end MonoidalClosure
end Rep
namespace TauCeti.TateCohomology
section PermutationAcyclicity
variable {G : Type} [Group G]
/-- Degree-`-1` Tate cohomology of `Rep.ofMulAction ℤ G X` vanishes on every finite $H \le G$. -/
theorem isZero_tateCohomology_negOne_res_ofMulAction (X : Type) [MulAction G X] (H : Subgroup G)
    [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype (Rep.ofMulAction ℤ G X)) (-1)) :=
  (ModuleCat.isZero_of_subsingleton _).of_iso <|
    (tateCohomologyFunctor (-1)).mapIso (Rep.resOfMulActionSubgroupIso ℤ H X)

/-- Degree-`0` Tate cohomology of `Rep.ofMulAction ℤ G X` on `H ≤ G` is `∏_ω ℤ ⧸ (|H_ω| • ℤ)`. -/
noncomputable def H0LinearEquivPiQuotientStabilizerRes (X : Type) [Finite X] [MulAction G X]
    (H : Subgroup G) [Fintype H] : tateCohomology (Rep.res H.subtype (Rep.ofMulAction ℤ G X)) 0
      ≃ₗ[ℤ] ((ω : MulAction.orbitRel.Quotient H X) →
        ℤ ⧸ Ideal.span {(Nat.card (MulAction.stabilizer H ω.out) : ℤ)}) :=
  ((tateCohomologyFunctor 0).mapIso (Rep.resOfMulActionSubgroupIso ℤ H X)).toLinearEquiv ≪≫ₗ
    H0LinearEquivPiQuotientStabilizer ℤ H X

/-- Degree-`1` Tate cohomology of finite `Rep.ofMulAction ℤ G X` vanishes on finite $H \le G$. -/
theorem isZero_tateCohomology_one_res_ofMulAction (X : Type) [Finite X] [MulAction G X]
    (H : Subgroup G) [Fintype H] :
    IsZero (tateCohomology (Rep.res H.subtype (Rep.ofMulAction ℤ G X)) 1) := by
  cases nonempty_fintype X
  have : Module.Projective ℤ (Rep.ofMulAction ℤ G X) :=
    (Rep.isIntegralLattice_ofMulAction X).moduleProjective
  exact ((isZero_groupCohomology_one_res_dual_iff H (Rep.ofMulAction ℤ G X)).mpr
    (isZero_tateCohomology_negOne_res_ofMulAction X H)).of_iso <|
      ((_root_.TateCohomology.isoGroupCohomology 1).app _) ≪≫
        (groupCohomology.functor ℤ H 1).mapIso
          ((Rep.resFunctor H.subtype).mapIso (Rep.ofMulActionSelfDualIso ℤ X))

/-- Degree-`1` cohomology of finite `Rep.ofMulAction ℤ G X` vanishes on finite $H \le G$. -/
theorem isZero_groupCohomology_one_res_ofMulAction (X : Type) [Finite X] [MulAction G X]
    (H : Subgroup G) [Finite H] :
    IsZero (groupCohomology (Rep.res H.subtype (Rep.ofMulAction ℤ G X)) 1) := by
  cases nonempty_fintype H; exact (isZero_tateCohomology_one_res_ofMulAction X H).of_iso
    ((_root_.TateCohomology.isoGroupCohomology 1).app _).symm
end PermutationAcyclicity
end TauCeti.TateCohomology
namespace TauCeti
section AugmentationLattice
universe v w
variable {G : Type v} [Group G]
/-- For finite `X`, `TauCeti.augmentationSubrepresentation ℤ G X` is an integral $G$-lattice. -/
theorem isIntegralLattice_augmentationSubrepresentation (X : Type w) [Finite X] [MulAction G X] :
    (Rep.of (augmentationSubrepresentation ℤ G X).toRepresentation).IsIntegralLattice :=
  (Rep.isIntegralLattice_ofMulAction X).subrepresentation _ (.refl _)

/-- The $\mathbb{Z}$-rank of `TauCeti.augmentationSubrepresentation ℤ G X` is `|X| - 1`. -/
theorem finrank_augmentationSubrepresentation_int (X : Type w) [Fintype X] [MulAction G X] :
    Module.finrank ℤ (Rep.of (augmentationSubrepresentation ℤ G X).toRepresentation) =
      Fintype.card X - 1 := finrank_augmentationSubrepresentation

/-- Dualizing `TauCeti.permutationAugmentationSequence ℤ G X` on nonempty `X` stays short exact. -/
theorem permutationAugmentationSequence_dual_shortExact (X : Type) [MulAction G X] [Nonempty X] :
    (ShortComplex.mk (Rep.dualMap (permutationAugmentationSequence ℤ G X).g)
      (Rep.dualMap (permutationAugmentationSequence ℤ G X).f) (by
        rw [← Rep.dualMap_comp, (permutationAugmentationSequence ℤ G X).zero,
          Rep.dualMap_zero])).ShortExact :=
  have : Module.Projective ℤ (permutationAugmentationSequence ℤ G X).X₃ := by
    rw [permutationAugmentationSequence_X₃]; infer_instance
  Rep.shortExact_dual (permutationAugmentationSequence_shortExact ℤ G X)

/-- Applying `Rep.ihom A` to `TauCeti.permutationAugmentationSequence ℤ G X` stays short exact
for any integral `G`-lattice `A` and nonempty `X`. -/
theorem permutationAugmentationSequence_ihom_shortExact (A : Rep.{0} ℤ G) (hA : A.IsIntegralLattice)
    (X : Type) [MulAction G X] [Nonempty X] :
    ((permutationAugmentationSequence ℤ G X).map (Rep.ihom A)).ShortExact :=
  have := hA.moduleProjective; Rep.shortExact_map_ihom A (permutationAugmentationSequence_shortExact
    ℤ G X)
end AugmentationLattice
end TauCeti
namespace Rep
section AcyclicityAndChevalley
variable {G : Type} [Group G] {M P : Rep ℤ G}
private lemma isZero_tateCohomology_res_of_retract {N : Rep ℤ G} (i : M ⟶ N) (r : N ⟶ M)
    (hir : i ≫ r = 𝟙 M) (H : Subgroup G) [Fintype H] (n : ℤ)
    (hN : IsZero (tateCohomology (Rep.res H.subtype N) n)) :
    IsZero (tateCohomology (Rep.res H.subtype M) n) := by
  rw [IsZero.iff_id_eq_zero, ← (tateCohomologyFunctor n).map_id,
    ← (Rep.resFunctor H.subtype).map_id, ← hir, (Rep.resFunctor H.subtype).map_comp,
    Functor.map_comp, hN.eq_zero_of_tgt ((tateCohomologyFunctor n).map (Rep.resMap H.subtype i)),
    zero_comp]

/-- Every invertible $G$-lattice has vanishing $\widehat{H}^{-1}(H, M)$ on finite $H \le G$. -/
theorem IsInvertibleLattice.isZero_tateCohomology_negOne_res (hM : M.IsInvertibleLattice)
    (H : Subgroup G) [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype M) (-1)) :=
  let ⟨X, _, _, i, r, hir⟩ := hM; isZero_tateCohomology_res_of_retract i r hir H (-1)
    (TauCeti.TateCohomology.isZero_tateCohomology_negOne_res_ofMulAction X H)

/-- Every invertible $G$-lattice has vanishing $\widehat{H}^1(H, M)$ on finite $H \le G$. -/
theorem IsInvertibleLattice.isZero_tateCohomology_one_res (hM : M.IsInvertibleLattice)
    (H : Subgroup G) [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype M) 1) :=
  let ⟨X, _, _, i, r, hir⟩ := hM; isZero_tateCohomology_res_of_retract i r hir H 1
    (TauCeti.TateCohomology.isZero_tateCohomology_one_res_ofMulAction X H)

/-- Every invertible $G$-lattice has vanishing $H^1(H, M)$ on every finite subgroup $H \le G$. -/
theorem IsInvertibleLattice.isZero_groupCohomology_one_res (hM : M.IsInvertibleLattice)
    (H : Subgroup G) [Finite H] : IsZero (groupCohomology (Rep.res H.subtype M) 1) := by
  cases nonempty_fintype H; exact (hM.isZero_tateCohomology_one_res H).of_iso
    ((_root_.TateCohomology.isoGroupCohomology 1).app _).symm

/-- Every permutation `G`-lattice has vanishing `Ĥ⁻¹(H, P)` on every finite subgroup `H ≤ G`. -/
theorem IsPermutationLattice.isZero_tateCohomology_negOne_res (hP : P.IsPermutationLattice)
    (H : Subgroup G) [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype P) (-1)) :=
  hP.isInvertibleLattice.isZero_tateCohomology_negOne_res H

/-- Every permutation `G`-lattice has vanishing `Ĥ¹(H, P)` on every finite subgroup `H ≤ G`. -/
theorem IsPermutationLattice.isZero_tateCohomology_one_res (hP : P.IsPermutationLattice)
    (H : Subgroup G) [Fintype H] : IsZero (tateCohomology (Rep.res H.subtype P) 1) :=
  hP.isInvertibleLattice.isZero_tateCohomology_one_res H

/-- Every permutation `G`-lattice has vanishing `H¹(H, P)` on every finite subgroup `H ≤ G`. -/
theorem IsPermutationLattice.isZero_groupCohomology_one_res (hP : P.IsPermutationLattice)
    (H : Subgroup G) [Finite H] : IsZero (groupCohomology (Rep.res H.subtype P) 1) :=
  hP.isInvertibleLattice.isZero_groupCohomology_one_res H

private lemma nontrivial_of_isIntegralLattice_finrank_pos (hM : M.IsIntegralLattice)
    (hpos : 0 < Module.finrank ℤ M) : Nontrivial M :=
  have := hM.1; have := hM.2; Module.nontrivial_of_finrank_pos hpos
variable (G)
/-- On the left-regular `G`-set `G`, `TauCeti.permutationAugmentation` equals `Rep.augmentation`. -/
theorem permutationAugmentation_eq_augmentation :
    TauCeti.permutationAugmentation ℤ G G = Rep.augmentation ℤ G :=
  Rep.ofMulAction_hom_ext fun g ↦ by rw [TauCeti.permutationAugmentation_apply]; simp

/-- Isomorphism `TauCeti.augmentationSubrepresentation ℤ G G ≅ Rep.augmentationIdeal ℤ G`. -/
noncomputable def augmentationSubrepIsoAugmentationIdeal :
    Rep.of (TauCeti.augmentationSubrepresentation ℤ G G).toRepresentation ≅
      Rep.augmentationIdeal ℤ G := by
  let sub := TauCeti.augmentationSubrepresentation ℤ G G
  have hmem (v : ℤ[G]) : v ∈ sub ↔ (Rep.augmentation ℤ G).hom v = 0 := by
    rw [TauCeti.mem_augmentationSubrepresentation_iff,
      ← TauCeti.permutationAugmentation_apply ℤ G G, permutationAugmentation_eq_augmentation G]
  have hS := Rep.augmentationSES_shortExact ℤ G; rw [Rep.augmentationSES_def] at hS
  have hex := (Rep.exact_iff_function_exact _).1 hS.exact
  have hinj := (Rep.mono_iff_injective (Rep.augmentationι ℤ G)).1 inferInstance
  have himg (y : Rep.augmentationIdeal ℤ G) : (Rep.augmentationι ℤ G).hom y ∈ sub :=
    (hmem _).mpr <| by rw [← ConcreteCategory.comp_apply, Rep.augmentationι_comp_augmentation]; rfl
  let eL : Rep.augmentationIdeal ℤ G ≃ₗ[ℤ] sub.toSubmodule := .ofBijective
    ((Rep.augmentationι ℤ G).hom.toLinearMap.codRestrict sub.toSubmodule himg)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦
      ((hex v).mp ((hmem v).mp hv)).imp fun _ hy ↦ Subtype.ext hy⟩
  refine (Rep.mkIso (.mk eL fun g ↦ LinearMap.ext fun y ↦ Subtype.ext ?_)).symm
  exact Rep.hom_comm_apply (Rep.augmentationι ℤ G) g y

/-- For a finite group `G`, `Rep.augmentationIdeal ℤ G` is an integral $G$-lattice. -/
theorem augmentationIdeal_isIntegralLattice [Finite G] :
    (Rep.augmentationIdeal ℤ G).IsIntegralLattice :=
  (TauCeti.isIntegralLattice_augmentationSubrepresentation G).of_iso
    (augmentationSubrepIsoAugmentationIdeal G)
variable [Fintype G]
/-- The `ℤ`-rank of `Rep.augmentationIdeal ℤ G` is `Fintype.card G - 1`. -/
@[simp] theorem finrank_augmentationIdeal :
    Module.finrank ℤ (Rep.augmentationIdeal ℤ G) = Fintype.card G - 1 :=
  (Representation.equivOfIso (augmentationSubrepIsoAugmentationIdeal G)).toLinearEquiv.finrank_eq
    |>.symm.trans (TauCeti.finrank_augmentationSubrepresentation_int G)

/-- The Chevalley norm-quotient representation $Q_G = \mathbb{Z}[G] / \mathbb{Z} N_G$. -/
noncomputable abbrev chevalleyNormQuotient : Rep ℤ G :=
  Rep.quotient (Rep.leftRegular ℤ G) (TauCeti.invariantLine ℤ G G).toSubmodule
    fun g _ hv ↦ (TauCeti.invariantLine ℤ G G).apply_mem_toSubmodule g hv

/-- Inclusion $\nu_G : \mathbb{Z} \to \mathbb{Z}[G]$ sending $n \mapsto n N_G$ in `Rep ℤ G`. -/
noncomputable def chevalleyNormι : Rep.trivial ℤ G ℤ ⟶ Rep.leftRegular ℤ G :=
  Rep.ofHom ((TauCeti.invariantLine ℤ G G).subtype.comp
    (TauCeti.invariantLineEquivTrivial ℤ G G).symm.toIntertwiningMap)

/-- Evaluation of `chevalleyNormι G` sends `n : ℤ` to `n • TauCeti.permutationSum ℤ G`. -/
@[simp, grind =] theorem chevalleyNormι_hom_apply (n : ℤ) :
    (dsimp% only ((chevalleyNormι G).hom n)) = n • TauCeti.permutationSum ℤ G := by
  simp [chevalleyNormι]

/-- Quotient projection $\mathbb{Z}[G] \twoheadrightarrow Q_G$ onto `chevalleyNormQuotient G`. -/
noncomputable def chevalleyNormπ : Rep.leftRegular ℤ G ⟶ chevalleyNormQuotient G :=
  Rep.mkQ (Rep.leftRegular ℤ G) (TauCeti.invariantLine ℤ G G).toSubmodule
    fun g _ hv ↦ (TauCeti.invariantLine ℤ G G).apply_mem_toSubmodule g hv

/-- Evaluation of `chevalleyNormπ G` is the quotient projection modulo the invariant line. -/
@[simp, grind =] theorem chevalleyNormπ_hom_apply (v : ℤ[G]) :
    (dsimp% only ((chevalleyNormπ G).hom v)) =
      Submodule.Quotient.mk (p := (TauCeti.invariantLine ℤ G G).toSubmodule) v := by
  rw [chevalleyNormπ]; rfl

/-- The composition `chevalleyNormι G ≫ chevalleyNormπ G` vanishes. -/
@[reassoc (attr := simp)] theorem chevalleyNormι_comp_chevalleyNormπ :
    chevalleyNormι G ≫ chevalleyNormπ G = 0 := by
  apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; refine LinearMap.ext fun n ↦ ?_
  change (chevalleyNormπ G).hom ((chevalleyNormι G).hom n) = 0
  rw [chevalleyNormι_hom_apply, chevalleyNormπ_hom_apply, Submodule.Quotient.mk_eq_zero,
    TauCeti.toSubmodule_invariantLine]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Chevalley norm short exact sequence $0 \to \mathbb{Z} \to \mathbb{Z}[G] \to Q_G \to 0$. -/
@[expose] noncomputable def chevalleyNormSES : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (chevalleyNormι G) (chevalleyNormπ G) (chevalleyNormι_comp_chevalleyNormπ G)

/-- Unfolded definitional equality for `Rep.chevalleyNormSES`. -/
theorem chevalleyNormSES_def : chevalleyNormSES G = ShortComplex.mk (chevalleyNormι G)
    (chevalleyNormπ G) (chevalleyNormι_comp_chevalleyNormπ G) := rfl

/-- The left term `X₁` of `chevalleyNormSES G` is `Rep.trivial ℤ G ℤ`. -/
@[simp] theorem chevalleyNormSES_X₁ : (chevalleyNormSES G).X₁ = Rep.trivial ℤ G ℤ := rfl

/-- The middle term `X₂` of `chevalleyNormSES G` is `Rep.leftRegular ℤ G`. -/
@[simp] theorem chevalleyNormSES_X₂ : (chevalleyNormSES G).X₂ = Rep.leftRegular ℤ G := rfl

/-- The right term `X₃` of `chevalleyNormSES G` is `chevalleyNormQuotient G`. -/
@[simp] theorem chevalleyNormSES_X₃ : (chevalleyNormSES G).X₃ = chevalleyNormQuotient G := rfl

/-- The Chevalley sequence $0 \to \mathbb{Z} \to \mathbb{Z}[G] \to Q_G \to 0$ is short exact. -/
theorem chevalleyNormSES_shortExact : (chevalleyNormSES G).ShortExact := by
  rw [chevalleyNormSES_def]
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 fun v ↦ ?_)
    ((Rep.mono_iff_injective _).2 fun a b hab ↦ ?_) ((Rep.epi_iff_surjective _).2 fun q ↦ ?_)
  · change (chevalleyNormπ G).hom v = 0 ↔ ∃ n : ℤ, (chevalleyNormι G).hom n = v
    rw [chevalleyNormπ_hom_apply, Submodule.Quotient.mk_eq_zero, Subrepresentation.mem_toSubmodule,
      TauCeti.mem_invariantLine_iff]; exact exists_congr fun n ↦ by rw [chevalleyNormι_hom_apply]
  · have hab' : (chevalleyNormι G).hom a = (chevalleyNormι G).hom b := hab
    rw [chevalleyNormι_hom_apply, chevalleyNormι_hom_apply] at hab'
    simpa only [MonoidAlgebra.coeff_smul_apply, TauCeti.coeff_permutationSum, smul_eq_mul, mul_one]
      using congrArg (fun v : ℤ[G] ↦ v.coeff (1 : G)) hab'
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q; exact ⟨v, chevalleyNormπ_hom_apply G v⟩

/-- Restricting `chevalleyNormSES G` along any monoid homomorphism `f : H →* G` stays short exact.
-/
theorem chevalleyNormSES_res_shortExact {H : Type*} [Monoid H] (f : H →* G) :
    ((chevalleyNormSES G).map (Rep.resFunctor f)).ShortExact :=
  (Rep.shortExact_res f).2 (chevalleyNormSES_shortExact G)

/-- Canonical isomorphism `Rep.chevalleyNormQuotient G ≅ (Rep.augmentationIdeal ℤ G).dual`. -/
noncomputable def chevalleyNormQuotientIsoAugmentationIdealDual :
    chevalleyNormQuotient G ≅ (Rep.augmentationIdeal ℤ G).dual := by
  let ι := Rep.augmentationι ℤ G; let sub := TauCeti.augmentationSubrepresentation ℤ G G
  have hS : (ShortComplex.mk ι (Rep.augmentation ℤ G)
      (Rep.augmentationι_comp_augmentation ℤ G)).ShortExact := by
    simpa only [Rep.augmentationSES_def] using Rep.augmentationSES_shortExact ℤ G
  have : Module.Projective ℤ (Rep.trivial ℤ G ℤ) := inferInstanceAs (Module.Projective ℤ ℤ)
  have : Epi (Rep.dualMap ι) := (Rep.shortExact_dual hS).epi_g
  let ψ := ofMulActionSelfDualIso ℤ (G := G) G; let φ := ψ.hom ≫ Rep.dualMap ι
  have hφ (v : ℤ[G]) (y : Rep.augmentationIdeal ℤ G) :
      (φ.hom v) y = TauCeti.permutationForm ℤ G v (ι.hom y) := by
    change (Rep.dualMap ι).hom (ψ.hom.hom v) y = _
    rw [Rep.dualMap_hom_apply, ofMulActionSelfDualIso_hom_apply_apply]
  have hexact : Function.Exact ι.hom (Rep.augmentation ℤ G).hom :=
    (Rep.exact_iff_function_exact _).1 hS.exact
  have hker : LinearMap.ker φ.hom.toLinearMap = (TauCeti.invariantLine ℤ G G).toSubmodule := by
    ext v; rw [LinearMap.mem_ker, Subrepresentation.mem_toSubmodule, TauCeti.mem_invariantLine_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hv' : sub.toSubmodule.dualRestrict (ψ.hom.hom v) = 0 := LinearMap.ext fun u ↦ by
        obtain ⟨y, hy⟩ := (hexact u.1).mp <| by
          rw [← permutationAugmentation_eq_augmentation G, TauCeti.permutationAugmentation_apply]
          exact TauCeti.mem_augmentationSubrepresentation_iff.mp u.2
        change (ψ.hom.hom v) u.1 = 0
        rw [ofMulActionSelfDualIso_hom_apply_apply, ← hy, ← hφ v y]; exact LinearMap.congr_fun hv y
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (TauCeti.dualRestrict_augmentationSubrepresentation_eq_zero_iff.mp hv')
      refine ⟨c, (Representation.equivOfIso ψ).toLinearEquiv.injective
        (hc ▸ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)⟩
      change (ψ.hom.hom (c • TauCeti.permutationSum ℤ G)) (MonoidAlgebra.single g 1) =
        (c • (MonoidAlgebra.basis G ℤ).sumCoords) (MonoidAlgebra.single g 1)
      rw [ofMulActionSelfDualIso_hom_apply_apply, TauCeti.permutationForm_single_right, mul_one,
        MonoidAlgebra.coeff_smul_apply, TauCeti.coeff_permutationSum, zsmul_one]; simp
    · subst hc; ext y; change (φ.hom (c • TauCeti.permutationSum ℤ G)) y = 0
      have hsum : TauCeti.permutationForm ℤ G (TauCeti.permutationSum ℤ G) (ι.hom y) =
          (ι.hom y).coeff.sum fun _ a ↦ a := by
        rw [TauCeti.permutationForm_comm, TauCeti.permutationForm_apply]; simp
      rw [map_smul, LinearMap.smul_apply, hφ, hsum,
        TauCeti.AugmentationIdeal.sum_coeff_augmentationι, smul_zero]
  exact Rep.mkIso (.mk ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (φ.hom.toLinearMap.quotKerEquivOfSurjective ((Rep.epi_iff_surjective φ).1 inferInstance)))
    fun g ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ Rep.hom_comm_apply φ g v)

/-- Evaluation of `chevalleyNormQuotientIsoAugmentationIdealDual` on quotient classes. -/
@[simp, grind =] theorem chevalleyNormQuotientIsoAugmentationIdealDual_hom_mk (v : ℤ[G])
    (y : Rep.augmentationIdeal ℤ G) : ((chevalleyNormQuotientIsoAugmentationIdealDual G).hom.hom
      (Submodule.Quotient.mk (p := (TauCeti.invariantLine ℤ G G).toSubmodule) v)) y =
      TauCeti.permutationForm ℤ G v ((Rep.augmentationι ℤ G).hom y) := by
  rw [chevalleyNormQuotientIsoAugmentationIdealDual, Rep.mkIso_hom_hom_apply]
  change ((ofMulActionSelfDualIso ℤ (G := G) G).hom ≫ Rep.dualMap _).hom v y = _
  rw [Rep.comp_apply, Rep.dualMap_hom_apply, ofMulActionSelfDualIso_hom_apply_apply]

/-- `Rep.chevalleyNormQuotient G` is an integral $G$-lattice. -/
theorem chevalleyNormQuotient_isIntegralLattice : (chevalleyNormQuotient G).IsIntegralLattice :=
  (augmentationIdeal_isIntegralLattice G).dual.of_iso
    (chevalleyNormQuotientIsoAugmentationIdealDual G).symm

/-- Underlying `Module.Free ℤ` instance on `Rep.chevalleyNormQuotient G`. -/
instance instModuleFreeChevalleyNormQuotient : Module.Free ℤ (chevalleyNormQuotient G) :=
  (chevalleyNormQuotient_isIntegralLattice G).moduleFree

/-- Underlying `Module.Finite ℤ` instance on `Rep.chevalleyNormQuotient G`. -/
instance instModuleFiniteChevalleyNormQuotient : Module.Finite ℤ (chevalleyNormQuotient G) :=
  (chevalleyNormQuotient_isIntegralLattice G).moduleFinite

/-- The $\mathbb{Z}$-rank of `Rep.chevalleyNormQuotient G` is $\lvert G \rvert - 1$. -/
@[simp] theorem finrank_chevalleyNormQuotient :
    Module.finrank ℤ (chevalleyNormQuotient G) = Fintype.card G - 1 := by
  rw [(Representation.equivOfIso (chevalleyNormQuotientIsoAugmentationIdealDual G)
    |>.toLinearEquiv).finrank_eq, (augmentationIdeal_isIntegralLattice G).finrank_dual,
    finrank_augmentationIdeal]
end AcyclicityAndChevalley
end Rep

namespace TauCeti.TateCohomology
section DimensionShift
open _root_.Rep
variable {G : Type} [Group G]
/-- Vanishing $H^2(H, I_G) = 0$ on every finite subgroup $H \le G$. -/
theorem isZero_groupCohomology_two_res_augmentationIdeal (H : Subgroup G) [Finite H] :
    IsZero (groupCohomology (res H.subtype (augmentationIdeal ℤ G)) 2) :=
  TauCeti.groupCohomology.isZero_H2_augmentationIdeal_res H

private def resTrivialIntIso (H : Subgroup G) :
    res H.subtype (trivial ℤ G ℤ) ≅ trivial ℤ H ℤ := Iso.refl _

/-- Evaluation $\widehat{H}^{-1}(H, I_G) \simeq_+ H^{\mathrm{ab}}$ via shift at $-2$. -/
noncomputable def augmentationIdealHNegOneAddEquivAbelianization (H : Subgroup G) [Fintype H] :
    tateCohomology (res H.subtype (augmentationIdeal ℤ G)) (-1) ≃+ Additive (Group.Abelianization H)
      :=
  (eqToIso (congrArg (tateCohomology _) (by norm_num)) ≪≫ (augmentationδIso ℤ H (-2)).symm ≪≫
    (tateCohomologyFunctor (-2)).mapIso (resTrivialIntIso H)).toLinearEquiv.toAddEquiv.trans
    HNegTwoAddEquivAbelianization

/-- Evaluation $\widehat{H}^1(H, I_G) \simeq_{\mathbb{Z}} \mathbb{Z}/\lvert H \rvert\mathbb{Z}$. -/
noncomputable def augmentationIdealH1LinearEquivZModCard (H : Subgroup G) [Fintype H] :
    tateCohomology (res H.subtype (augmentationIdeal ℤ G)) 1 ≃ₗ[ℤ] ZMod (Nat.card H) :=
  (eqToIso (congrArg (tateCohomology _) (by norm_num)) ≪≫ (augmentationδIso ℤ H 0).symm ≪≫
    (tateCohomologyFunctor 0).mapIso (resTrivialIntIso H)).toLinearEquiv ≪≫ₗ
    H0LinearEquivTrivialIntZModCard H

/-- Evaluation $H^1(H, I_G) \simeq_{\mathbb{Z}} \mathbb{Z}/\lvert H \rvert\mathbb{Z}$. -/
noncomputable def groupCohomologyOneAugmentationIdealLinearEquivZModCard (H : Subgroup G)
    [Fintype H] : groupCohomology (res H.subtype (augmentationIdeal ℤ G)) 1 ≃ₗ[ℤ]
      ZMod (Nat.card H) :=
  ((_root_.TateCohomology.isoGroupCohomology 1).app _).symm.toLinearEquiv ≪≫ₗ
    augmentationIdealH1LinearEquivZModCard H

/-- Non-vanishing $H^1(\top, I_G) \neq 0$ for any nontrivial finite group $G$. -/
theorem not_isZero_groupCohomology_one_res_top_augmentationIdeal [Finite G] [Nontrivial G] :
    ¬ IsZero (groupCohomology (res (⊤ : Subgroup G).subtype (augmentationIdeal ℤ G)) 1) := by
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have : Fact (1 < Nat.card (⊤ : Subgroup G)) :=
    ⟨Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv ▸ Finite.one_lt_card⟩
  exact fun hz ↦ have := ModuleCat.subsingleton_of_isZero hz; not_subsingleton _
    (groupCohomologyOneAugmentationIdealLinearEquivZModCard (G := G) ⊤).symm.toEquiv.subsingleton

/-- Non-vanishing $H^1(G, I_G) \neq 0$ for any nontrivial finite group $G$. -/
theorem not_isZero_groupCohomology_one_augmentationIdeal [Finite G] [Nontrivial G] :
    ¬ IsZero (groupCohomology (augmentationIdeal ℤ G) 1) := fun hz ↦
  not_isZero_groupCohomology_one_res_top_augmentationIdeal (G := G) <| hz.of_iso
    (groupCohomology.mapIso Subgroup.topEquiv (.refl ℤ _) (fun _ ↦ rfl) 1)

/-- Non-vanishing $\widehat{H}^{-1}(C, I_G) \neq 0$ on any nontrivial finite cyclic $C \le G$. -/
theorem not_isZero_tateCohomology_negOne_res_augmentationIdeal_of_isCyclic (C : Subgroup G)
    [Fintype C] [IsCyclic C] [Nontrivial C] :
    ¬ IsZero (tateCohomology (res C.subtype (augmentationIdeal ℤ G)) (-1)) := fun hz ↦ by
  let _ : CommGroup C := IsCyclic.commGroup
  have : Nontrivial (Group.Abelianization C) := Group.Abelianization.equivOfComm.symm.nontrivial
  have := ModuleCat.subsingleton_of_isZero hz
  exact not_subsingleton (Additive (Group.Abelianization C))
    (augmentationIdealHNegOneAddEquivAbelianization C).symm.toEquiv.subsingleton
variable [Fintype G] (H : Subgroup G) [Fintype H]
/-- Chevalley dimension shift: $\widehat{H}^n(H, Q_G) \cong \widehat{H}^{n+1}(H, \mathbb{Z})$. -/
noncomputable def chevalleyNormQuotientδIso (n : ℤ) :
    tateCohomology (res H.subtype (chevalleyNormQuotient G)) n ≅
      tateCohomology (res H.subtype (trivial ℤ G ℤ)) (n + 1) :=
  (_root_.TateCohomology.map_tateComplexFunctor_shortExact (chevalleyNormSES_res_shortExact G
    H.subtype)).δIso n (n + 1) rfl (isZero_res_leftRegular H n) (isZero_res_leftRegular H (n + 1))

/-- The forward morphism of `chevalleyNormQuotientδIso H n` is the connecting homomorphism `δ`. -/
@[simp] theorem chevalleyNormQuotientδIso_hom (n : ℤ) : (chevalleyNormQuotientδIso H n).hom =
    _root_.TateCohomology.δ (chevalleyNormSES_res_shortExact G H.subtype) n := by
  rw [chevalleyNormQuotientδIso]; rfl

/-- Evaluation $\widehat{H}^{-1}(H, Q_G) \simeq_{\mathbb{Z}} \mathbb{Z}/|H|\mathbb{Z}$. -/
noncomputable def chevalleyNormQuotientHNegOneLinearEquivZModCard :
    tateCohomology (res H.subtype (chevalleyNormQuotient G)) (-1) ≃ₗ[ℤ] ZMod (Nat.card H) :=
  (chevalleyNormQuotientδIso H (-1) ≪≫ eqToIso (congrArg (tateCohomology _) (by norm_num)) ≪≫
    (tateCohomologyFunctor 0).mapIso (resTrivialIntIso H)).toLinearEquiv ≪≫ₗ
    H0LinearEquivTrivialIntZModCard H

/-- Vanishing $\widehat{H}^0(H, Q_G) = 0$ on every subgroup $H \le G$. -/
theorem isZero_tateCohomology_zero_res_chevalleyNormQuotient :
    IsZero (tateCohomology (res H.subtype (chevalleyNormQuotient G)) 0) :=
  have : (res H.subtype (trivial ℤ G ℤ)).IsTrivial := ⟨fun _ ↦ rfl⟩
  (TauCeti.groupCohomology.isZero_H1_of_isTrivial _).of_iso <| chevalleyNormQuotientδIso H 0 ≪≫
    (_root_.TateCohomology.isoGroupCohomology 1).app _

/-- Dimension-shift isomorphism $H^1(H, Q_G) \cong H^2(H, \mathbb{Z})$ on every $H \le G$. -/
noncomputable def groupCohomologyOneChevalleyNormQuotientIsoH2Trivial :
    groupCohomology (res H.subtype (chevalleyNormQuotient G)) 1 ≅
      groupCohomology (res H.subtype (trivial ℤ G ℤ)) 2 :=
  ((_root_.TateCohomology.isoGroupCohomology 1).app _).symm ≪≫ chevalleyNormQuotientδIso H 1 ≪≫
    (_root_.TateCohomology.isoGroupCohomology 2).app _

/-- Cyclic evaluation $H^1(H, Q_G) \simeq_{\mathbb{Z}} \mathbb{Z}/\lvert H \rvert\mathbb{Z}$. -/
noncomputable def groupCohomologyOneChevalleyNormQuotientLinearEquivZModCard [IsCyclic H] :
    groupCohomology (res H.subtype (chevalleyNormQuotient G)) 1 ≃ₗ[ℤ] ZMod (Nat.card H) :=
  ((_root_.TateCohomology.isoGroupCohomology 1).app _).symm.toLinearEquiv ≪≫ₗ
    (chevalleyNormQuotientδIso H 1 ≪≫ Rep.FiniteCyclicGroup.periodicIso _ 2 0 (by decide) ≪≫
      (tateCohomologyFunctor 0).mapIso (resTrivialIntIso H)).toLinearEquiv ≪≫ₗ
    H0LinearEquivTrivialIntZModCard H

/-- Non-vanishing $\widehat{H}^{-1}(G, Q_G) \neq 0$ for any nontrivial finite group $G$. -/
theorem not_isZero_tateCohomology_negOne_chevalleyNormQuotient [Nontrivial G] :
    ¬ IsZero (tateCohomology (chevalleyNormQuotient G) (-1)) := fun hz ↦ by
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have : Fact (1 < Nat.card (⊤ : Subgroup G)) :=
    ⟨Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv ▸ Finite.one_lt_card⟩
  have h0 : IsZero (tateCohomology (res (⊤ : Subgroup G).subtype (chevalleyNormQuotient G)) (-1)) :=
    hz.of_iso ((resIso (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) (-1)).app _)
  have := ModuleCat.subsingleton_of_isZero h0; exact not_subsingleton _
    (chevalleyNormQuotientHNegOneLinearEquivZModCard (G := G) ⊤).symm.toEquiv.subsingleton

/-- Non-vanishing $H^1(C, Q_G) \neq 0$ on any nontrivial cyclic subgroup $C \le G$. -/
theorem not_isZero_groupCohomology_one_res_chevalleyNormQuotient_of_isCyclic (C : Subgroup G)
    [IsCyclic C] [Nontrivial C] :
    ¬ IsZero (groupCohomology (res C.subtype (chevalleyNormQuotient G)) 1) := fun hz ↦ by
  let _ : Fintype C := .ofFinite C; have : Fact (1 < Nat.card C) := ⟨Finite.one_lt_card⟩
  have := ModuleCat.subsingleton_of_isZero hz; exact not_subsingleton (ZMod (Nat.card C))
    (groupCohomologyOneChevalleyNormQuotientLinearEquivZModCard C).symm.toEquiv.subsingleton
end DimensionShift
end TauCeti.TateCohomology
namespace Rep
section NonInvertible
/-- Over any nontrivial finite group $G$, `Rep.augmentationIdeal ℤ G` is not invertible. -/
theorem not_isInvertibleLattice_augmentationIdeal (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ¬ (Rep.augmentationIdeal ℤ G).IsInvertibleLattice := fun hinv ↦
  TauCeti.TateCohomology.not_isZero_groupCohomology_one_res_top_augmentationIdeal (G := G)
    (hinv.isZero_groupCohomology_one_res ⊤)

/-- Over any nontrivial finite group $G$, `Rep.chevalleyNormQuotient G` is not invertible. -/
theorem not_isInvertibleLattice_chevalleyNormQuotient (G : Type) [Group G] [Fintype G]
    [Nontrivial G] : ¬ (Rep.chevalleyNormQuotient G).IsInvertibleLattice := fun hinv ↦ by
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  exact TauCeti.TateCohomology.not_isZero_tateCohomology_negOne_chevalleyNormQuotient (G := G) <|
    (hinv.isZero_tateCohomology_negOne_res (⊤ : Subgroup G)).of_iso
      ((TauCeti.TateCohomology.resIso (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) (-1)).app _).symm

/-- Nontrivial permutation lattice `ℤ[C₂]` and non-invertible lattices `I_{C₂}` and `Q_{C₂}`. -/
theorem exists_nontrivial_isPermutationLattice_and_not_isInvertibleLattice :
    (∃ P : Rep.{0} ℤ (Multiplicative (ZMod 2)), Nontrivial P ∧ P.IsPermutationLattice) ∧
      (∃ M : Rep.{0} ℤ (Multiplicative (ZMod 2)), Nontrivial M ∧ M.IsIntegralLattice ∧
        ¬ M.IsInvertibleLattice) ∧ ∃ Q : Rep.{0} ℤ (Multiplicative (ZMod 2)),
        Nontrivial Q ∧ Q.IsIntegralLattice ∧ ¬ Q.IsInvertibleLattice := by
  let G₂ := Multiplicative (ZMod 2); have hP := isIntegralLattice_ofMulAction (G := G₂) G₂
  have hI := augmentationIdeal_isIntegralLattice G₂; have hQ :=
    chevalleyNormQuotient_isIntegralLattice G₂
  exact ⟨⟨_, nontrivial_of_isIntegralLattice_finrank_pos hP
      (by rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G₂ ℤ)]; decide),
      isPermutationLattice_ofMulAction G₂⟩,
    ⟨_, nontrivial_of_isIntegralLattice_finrank_pos hI (by rw [finrank_augmentationIdeal]; decide),
      hI, not_isInvertibleLattice_augmentationIdeal G₂⟩,
    ⟨_, nontrivial_of_isIntegralLattice_finrank_pos hQ (by
        rw [finrank_chevalleyNormQuotient]; decide),
      hQ, not_isInvertibleLattice_chevalleyNormQuotient G₂⟩⟩

/-- `[Nontrivial]` negative separation witnesses over `Multiplicative (ZMod 2)`: `ZMod 2` with
trivial action is nontrivial and not an integral lattice, `Rep.trivial ℤ G₂ ℤ` is nontrivial and
invertible, and `Rep.augmentationIdeal ℤ G₂` is nontrivial and not a permutation lattice. -/
theorem exists_nontrivial_not_isIntegralLattice_and_not_isPermutationLattice :
    (∃ T : Rep.{0} ℤ (Multiplicative (ZMod 2)), Nontrivial T ∧ ¬ T.IsIntegralLattice) ∧
      (∃ P : Rep.{0} ℤ (Multiplicative (ZMod 2)), Nontrivial P ∧ P.IsInvertibleLattice) ∧
      (∃ M : Rep.{0} ℤ (Multiplicative (ZMod 2)), Nontrivial M ∧ ¬ M.IsPermutationLattice) := by
  let G₂ := Multiplicative (ZMod 2)
  have hI := augmentationIdeal_isIntegralLattice G₂
  refine ⟨⟨Rep.trivial ℤ G₂ (ZMod 2), inferInstanceAs (Nontrivial (ZMod 2)), fun hInt ↦ ?_⟩,
    ⟨Rep.trivial ℤ G₂ ℤ, inferInstanceAs (Nontrivial ℤ), isInvertibleLattice_trivial_int⟩,
    ⟨Rep.augmentationIdeal ℤ G₂,
      nontrivial_of_isIntegralLattice_finrank_pos hI (by rw [finrank_augmentationIdeal]; decide),
      fun hP ↦ not_isInvertibleLattice_augmentationIdeal G₂ hP.isInvertibleLattice⟩⟩
  have htf : Module.IsTorsionFree ℤ (Rep.trivial ℤ G₂ (ZMod 2)) :=
    have := hInt.moduleFree; inferInstance
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by decide)
  exact one_ne_zero h10
end NonInvertible
end Rep
end
