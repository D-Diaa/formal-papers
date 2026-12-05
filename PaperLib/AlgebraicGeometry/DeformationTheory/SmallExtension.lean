module

public import PaperLib.AlgebraicGeometry.ArtinModuli.SmallExtension

/-!
# Annihilated Extensions, Small-Extension Shear Isomorphisms, and Surjection Factorizations

This module develops annihilated extensions (`IsAnnihilatedHom`), their canonical finite-dimensional
`k`-vector space kernels (`AnnihilatedKer` and `annihilatedKerMap`), one-dimensional kernel
identifications and fiber-product shear isomorphisms (`smallExtKerLinearEquiv` and
`smallExtShearIso`) for small extensions, inductive small-extension chains (`IsSmallExtensionChain`)
factorizing arbitrary surjections in `TauCeti.Deformation.ArtinLocalAlg W k`, and the canonical
small extension `cubeAlgToDualNumbers` (`k[X]/(X³) ⟶ k[ε]`).

## Main declarations

- `TauCeti.Deformation.ArtinLocalAlg.IsAnnihilatedHom`,
  `TauCeti.Deformation.ArtinLocalAlg.AnnihilatedKer`,
  `TauCeti.Deformation.ArtinLocalAlg.annihilatedKerMap`,
  `TauCeti.Deformation.ArtinLocalAlg.smallExtKerLinearEquiv`,
  `TauCeti.Deformation.ArtinLocalAlg.finrank_annihilatedKer_of_isSmallExtension`.
- `TauCeti.Deformation.ArtinLocalAlg.smallExtShearHom`,
  `TauCeti.Deformation.ArtinLocalAlg.smallExtShearInv`,
  `TauCeti.Deformation.ArtinLocalAlg.smallExtShearIso`.
- `TauCeti.Deformation.ArtinLocalAlg.IsSmallExtensionChain`,
  `TauCeti.Deformation.ArtinLocalAlg.isIso_of_bijective`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtensionChain_of_surjective`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtensionChain_iff_surjective`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtensionChain_toResidue`,
  `TauCeti.Deformation.ArtinLocalAlg.not_isSmallExtensionChain_fromResidueDualNumbers`.
- `TauCeti.Deformation.ArtinLocalAlg.cubeAlg_root_mul_self_ne_zero`,
  `TauCeti.Deformation.ArtinLocalAlg.cubeAlgToDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_cubeAlgToDualNumbers`.
-/

@[expose] public section
open CategoryTheory Limits IsLocalRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial DualNumber
universe u v w

namespace TauCeti.Deformation.ArtinLocalAlg
section AnnihilatedExtension
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Surjective morphism `f : A' ⟶ A` in `ArtinLocalAlg W k` with `𝔪_{A'} * ker(f) = ⊥`. -/
class IsAnnihilatedHom {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) : Prop where
  /-- Surjectivity of the underlying `W`-algebra homomorphism `A' → A`. -/
  surjective : Function.Surjective f.hom.left.hom
  /-- Annihilation `𝔪_{A'} * ker(f) = ⊥` of the kernel ideal by the maximal ideal of `A'`. -/
  maximalIdeal_mul_ker : maximalIdeal A'.obj.left * RingHom.ker f.hom.left.hom = ⊥

/-- Characterization of `IsAnnihilatedHom f` by surjectivity and maximal-ideal annihilation of
`ker(f)`. -/
@[grind =] theorem isAnnihilatedHom_iff {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) :
    IsAnnihilatedHom f ↔ Function.Surjective f.hom.left.hom ∧ maximalIdeal A'.obj.left *
    RingHom.ker f.hom.left.hom = ⊥ :=
  ⟨fun h ↦ ⟨h.surjective, h.maximalIdeal_mul_ker⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every small extension in `ArtinLocalAlg W k` is an annihilated extension. -/
theorem IsSmallExtension.isAnnihilatedHom {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (hf :
    IsSmallExtension f) : IsAnnihilatedHom f := ⟨hf.surjective, hf.maximalIdeal_mul_ker⟩
namespace IsAnnihilatedHom
/-- Every annihilated extension in `ArtinLocalAlg W k` is a square-zero extension. -/
instance instIsSquareZeroHom {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] : IsSquareZeroHom f where
  surjective := hf.surjective
  ker_sq_eq_bot := eq_bot_iff.mpr <| pow_two (RingHom.ker f.hom.left.hom) ▸
    (Ideal.mul_mono_left (ker_hom_le_maximalIdeal f)).trans_eq hf.maximalIdeal_mul_ker

/-- Method-style projection from `IsAnnihilatedHom` to `IsSquareZeroHom`. -/
theorem isSquareZeroHom {A' A : ArtinLocalAlg W k} {f : A' ⟶ A}
    (hf : IsAnnihilatedHom f) : IsSquareZeroHom f := let _ := hf; inferInstance
end IsAnnihilatedHom
/-- Identity morphisms in `ArtinLocalAlg W k` are trivial annihilated extensions. -/
instance instIsAnnihilatedHomId (A : ArtinLocalAlg W k) : IsAnnihilatedHom (𝟙 A) where
  surjective := Function.surjective_id
  maximalIdeal_mul_ker := by
    rw [show RingHom.ker (𝟙 A : A ⟶ A).hom.left.hom = ⊥ by ext; exact Iff.rfl, Ideal.mul_bot]

/-- The augmentation `toResidue (dualNumbers W k) : k[ε] ⟶ k` is an annihilated extension. -/
instance instIsAnnihilatedHomToResidueDualNumbers :
    IsAnnihilatedHom (toResidue (dualNumbers W k)) :=
  isSmallExtension_toResidue_dualNumbers.isAnnihilatedHom

/-- Negative `[Nontrivial]` witness: `toResidue (cubeAlg W k)` is not an annihilated extension. -/
theorem not_isAnnihilatedHom_toResidue_cubeAlg : ¬ IsAnnihilatedHom (toResidue (cubeAlg W k)) :=
  fun h ↦ not_isSquareZeroHom_toResidue_cubeAlg h.isSquareZeroHom

private theorem mul_eq_of_aug_eq {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom f]
    {a₁ a₂ : A'.obj.left} (ha : A'.augmentation a₁ = A'.augmentation a₂) {x : A'.obj.left} (hx : x
    ∈ RingHom.ker f.hom.left.hom) : a₁ * x = a₂ * x := by
  have hsub : a₁ - a₂ ∈ maximalIdeal A'.obj.left := by
    rw [← augmentation_eq_zero_iff, map_sub, ha, sub_self]
  have hzero : (a₁ - a₂) * x = 0 := by
    rw [← Ideal.mem_bot, ← hf.maximalIdeal_mul_ker]; exact Ideal.mul_mem_mul hsub hx
  rwa [sub_mul, sub_eq_zero] at hzero

/-- Kernel `ker(f)` of `f : A' ⟶ A`, carrying a `k`-module under `[IsAnnihilatedHom f]`. -/
@[ext] structure AnnihilatedKer {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) where
  /-- Underlying element of `A'.obj.left`. -/
  val : A'.obj.left
  /-- Proof that `val` lies in `RingHom.ker f.hom.left.hom`. -/
  property : val ∈ RingHom.ker f.hom.left.hom
namespace AnnihilatedKer
/-- Additive commutative group structure on `AnnihilatedKer f`. -/
instance instAddCommGroup {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) :
    AddCommGroup (AnnihilatedKer f) :=
  let _ : Zero (AnnihilatedKer f) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let _ : Neg (AnnihilatedKer f) := ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.2⟩⟩
  let _ : Add (AnnihilatedKer f) := ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.2 y.2⟩⟩
  let _ : Sub (AnnihilatedKer f) := ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.2 y.2⟩⟩
  let _ : SMul ℕ (AnnihilatedKer f) :=
    ⟨fun n x ↦ ⟨n • x.val, by rw [nsmul_eq_mul]; exact Ideal.mul_mem_left _ _ x.2⟩⟩
  let _ : SMul ℤ (AnnihilatedKer f) :=
    ⟨fun n x ↦ ⟨n • x.val, by rw [zsmul_eq_mul]; exact Ideal.mul_mem_left _ _ x.2⟩⟩
  Function.Injective.addCommGroup AnnihilatedKer.val (fun _ _ ↦ AnnihilatedKer.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The underlying element of `0 : AnnihilatedKer f` is `0`. -/
@[simp, grind =] theorem zero_val {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) : (0 :
    AnnihilatedKer f).val = 0 := rfl

/-- The underlying element of `x + y` in `AnnihilatedKer f` is `x.val + y.val`. -/
@[simp, grind =] theorem add_val {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (x y :
    AnnihilatedKer f) : (x + y).val = x.val + y.val := rfl

/-- The underlying element of `-x` in `AnnihilatedKer f` is `-x.val`. -/
@[simp, grind =] theorem neg_val {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (x :
    AnnihilatedKer f) : (-x).val = -x.val := rfl

/-- The underlying element of `x - y` in `AnnihilatedKer f` is `x.val - y.val`. -/
@[simp, grind =] theorem sub_val {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (x y :
    AnnihilatedKer f) : (x - y).val = x.val - y.val := rfl

/-- Canonical `k`-vector space structure on `AnnihilatedKer f` for `[IsAnnihilatedHom f]`. -/
noncomputable instance instModule {A' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    [IsAnnihilatedHom f] : Module k (AnnihilatedKer f) where
  smul c x := ⟨(A'.augmentation_surjective c).choose * x.val, Ideal.mul_mem_left _ _ x.property⟩
  one_smul x := AnnihilatedKer.ext <| by
    exact (mul_eq_of_aug_eq f ((A'.augmentation_surjective 1).choose_spec.trans (map_one
      A'.augmentation).symm) x.property).trans (one_mul x.val)
  mul_smul c₁ c₂ x := AnnihilatedKer.ext <| by
    have ha : A'.augmentation (A'.augmentation_surjective (c₁ * c₂)).choose = A'.augmentation
      ((A'.augmentation_surjective c₁).choose * (A'.augmentation_surjective c₂).choose) := by
      rw [(A'.augmentation_surjective (c₁ * c₂)).choose_spec, map_mul, (A'.augmentation_surjective
        c₁).choose_spec, (A'.augmentation_surjective c₂).choose_spec]
    exact (mul_eq_of_aug_eq f ha x.property).trans (mul_assoc _ _ x.val)
  smul_zero _ := AnnihilatedKer.ext (mul_zero _)
  smul_add _ x y := AnnihilatedKer.ext (mul_add _ x.val y.val)
  add_smul c₁ c₂ x := AnnihilatedKer.ext <| by
    have ha : A'.augmentation (A'.augmentation_surjective (c₁ + c₂)).choose = A'.augmentation
      ((A'.augmentation_surjective c₁).choose + (A'.augmentation_surjective c₂).choose) := by
      rw [(A'.augmentation_surjective (c₁ + c₂)).choose_spec, map_add, (A'.augmentation_surjective
        c₁).choose_spec, (A'.augmentation_surjective c₂).choose_spec]
    exact (mul_eq_of_aug_eq f ha x.property).trans (add_mul _ _ x.val)
  zero_smul x := AnnihilatedKer.ext <| by
    exact (mul_eq_of_aug_eq f ((A'.augmentation_surjective 0).choose_spec.trans (map_zero
      A'.augmentation).symm) x.property).trans (zero_mul x.val)

/-- Lift-independent formula `(c • x).val = a' * x.val` whenever `A'.augmentation a' = c`. -/
theorem smul_val_of_augmentation {A' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    [IsAnnihilatedHom f] {c : k} {a' : A'.obj.left} (ha' : A'.augmentation a' = c) (x :
    AnnihilatedKer f) : (c • x).val = a' * x.val :=
  mul_eq_of_aug_eq f ((A'.augmentation_surjective c).choose_spec.trans ha'.symm) x.property

/-- Every `AnnihilatedKer f` of an annihilated extension is finite-dimensional over `k`. -/
instance instModuleFinite {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [IsAnnihilatedHom
    f] : Module.Finite k (AnnihilatedKer f) := by
  let I : Submodule A'.obj.left A'.obj.left := RingHom.ker f.hom.left.hom
  obtain ⟨s, hs⟩ : I.FG := IsNoetherian.noetherian I
  have hmem : ∀ y ∈ Submodule.span A'.obj.left (s : Set A'.obj.left),
      y ∈ RingHom.ker f.hom.left.hom := fun y hy ↦ by have hyI : y ∈ I := hs ▸ hy; exact hyI
  refine ⟨⟨s.attach.map ⟨fun x ↦ ⟨x.1, hmem x.1 (Submodule.subset_span x.2)⟩, fun _ _ h ↦
    Subtype.ext (congrArg AnnihilatedKer.val h)⟩, ?_⟩⟩
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -
  have hx' : x ∈ Submodule.span A'.obj.left (s : Set A'.obj.left) := by
    have hxI : x ∈ I := hx; rwa [← hs] at hxI
  refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hmem y hy⟩ : AnnihilatedKer f) ∈
    Submodule.span k _)
    (fun y hy ↦ Submodule.subset_span <| by
      simp only [Finset.coe_map, Finset.coe_attach, Set.image_univ, Set.mem_range, Subtype.exists]
      exact ⟨y, hy, rfl⟩) (Submodule.zero_mem _)
    (fun _ _ _ _ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂) (fun a' y hy ih ↦ ?_) hx'
  have heq : (⟨a' • y, hmem (a' • y) (Submodule.smul_mem _ a' hy)⟩ : AnnihilatedKer f) =
    A'.augmentation a' • ⟨y, hmem y hy⟩ := AnnihilatedKer.ext
    (AnnihilatedKer.smul_val_of_augmentation f rfl ⟨y, hmem y hy⟩).symm
  rw [heq]; exact Submodule.smul_mem _ _ ih
end AnnihilatedKer
/-- Functorial `k`-linear map `AnnihilatedKer p →ₗ[k] AnnihilatedKer q` on `φ' ≫ q = p ≫ φ`. -/
noncomputable def annihilatedKerMap {A' A B' B : ArtinLocalAlg W k} (p : A' ⟶ A) (q : B' ⟶ B)
    [IsAnnihilatedHom p] [IsAnnihilatedHom q] (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫ q = p ≫ φ) :
    AnnihilatedKer p →ₗ[k] AnnihilatedKer q where
  toFun x := ⟨φ'.hom.left.hom x.val, by
    have h := congrArg (fun ψ ↦ ψ.hom.left.hom x.val) hcomm
    rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply] at h
    have hx0 : p.hom.left.hom x.val = 0 := x.property; rw [RingHom.mem_ker, h, hx0, map_zero]⟩
  map_add' x y := AnnihilatedKer.ext (map_add φ'.hom.left.hom x.val y.val)
  map_smul' c x := AnnihilatedKer.ext <| by
    obtain ⟨a', ha'⟩ := A'.augmentation_surjective c
    change φ'.hom.left.hom (c • x).val = (c • (⟨φ'.hom.left.hom x.val, _⟩ : AnnihilatedKer q)).val
    rw [AnnihilatedKer.smul_val_of_augmentation p ha' x, map_mul,
      AnnihilatedKer.smul_val_of_augmentation q ((augmentation_hom_apply φ' a').trans ha')]

/-- Underlying value of `annihilatedKerMap` applied to `x : AnnihilatedKer p`. -/
@[simp, grind =] theorem annihilatedKerMap_apply_val {A' A B' B : ArtinLocalAlg W k} (p : A' ⟶ A)
    (q : B' ⟶ B) [IsAnnihilatedHom p] [IsAnnihilatedHom q] (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫
    q = p ≫ φ) (x : AnnihilatedKer p) : (annihilatedKerMap p q φ' φ hcomm x).val = φ'.hom.left.hom
    x.val := rfl

/-- Identity square induces `LinearMap.id` on `AnnihilatedKer p`. -/
@[simp, grind =] theorem annihilatedKerMap_id {A' A : ArtinLocalAlg W k} (p : A' ⟶ A)
    [IsAnnihilatedHom p] : annihilatedKerMap p p (𝟙 A') (𝟙 A) ((Category.id_comp p).trans
    (Category.comp_id p).symm) = LinearMap.id := by ext; rfl

/-- Composition law for `annihilatedKerMap` along pasted commutative squares. -/
theorem annihilatedKerMap_comp {A' A B' B C' C : ArtinLocalAlg W k} (p : A' ⟶ A) (q : B' ⟶ B) (r :
    C' ⟶ C) [IsAnnihilatedHom p] [IsAnnihilatedHom q] [IsAnnihilatedHom r] (φ' : A' ⟶ B') (φ : A ⟶
    B) (hφ : φ' ≫ q = p ≫ φ) (ψ' : B' ⟶ C') (ψ : B ⟶ C) (hψ : ψ' ≫ r = q ≫ ψ) : annihilatedKerMap p
    r (φ' ≫ ψ') (φ ≫ ψ) (by rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]) =
    (annihilatedKerMap q r ψ' ψ hψ).comp (annihilatedKerMap p q φ' φ hφ) := by ext; rfl

/-- Canonical `k`-linear isomorphism `k ≃ₗ[k] AnnihilatedKer f` for nonzero generator `t`. -/
noncomputable def smallExtKerLinearEquiv {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [IsAnnihilatedHom
    f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom = Ideal.span {t}) : k
    ≃ₗ[k] AnnihilatedKer f where
  toFun c := c • ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  map_add' c₁ c₂ := add_smul c₁ c₂ _
  map_smul' c₁ c₂ := mul_smul c₁ c₂ _
  invFun x := A'.augmentation (Ideal.mem_span_singleton'.mp (hker ▸ x.property)).choose
  left_inv c := by
    let tKer : AnnihilatedKer f := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
    have ha' := (Ideal.mem_span_singleton'.mp (hker ▸ (c • tKer).property)).choose_spec
    let a' := (Ideal.mem_span_singleton'.mp (hker ▸ (c • tKer).property)).choose
    have hsub : (A'.augmentation a' - c) • tKer = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact AnnihilatedKer.ext ((AnnihilatedKer.smul_val_of_augmentation f rfl tKer).trans ha')
    by_contra hne
    have ht_eq : tKer = (A'.augmentation a' - c)⁻¹ • ((A'.augmentation a' - c) • tKer) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    rw [hsub, smul_zero] at ht_eq; exact ht0 (congrArg AnnihilatedKer.val ht_eq)
  right_inv x := AnnihilatedKer.ext <|
    (AnnihilatedKer.smul_val_of_augmentation f rfl
      ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩).trans
      (Ideal.mem_span_singleton'.mp (hker ▸ x.property)).choose_spec

/-- Definitional evaluation of `smallExtKerLinearEquiv f ht0 hker` at a scalar `c : k`. -/
theorem smallExtKerLinearEquiv_def {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [IsAnnihilatedHom f] {t
    : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom = Ideal.span {t}) (c : k) :
    smallExtKerLinearEquiv f ht0 hker c = c • ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩ :=
  rfl

/-- Underlying ring element of `smallExtKerLinearEquiv f ht0 hker c`. -/
@[simp, grind =] theorem smallExtKerLinearEquiv_apply_val {A' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    [IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) (c : k) : (smallExtKerLinearEquiv f ht0 hker c).val = (c • (⟨t, hker.symm ▸
    Ideal.mem_span_singleton_self t⟩ : AnnihilatedKer f)).val := rfl

/-- Scaling the generator `t` by `(smallExtKerLinearEquiv f ht0 hker).symm x` recovers `x.val`. -/
@[simp, grind =] theorem smallExtKerLinearEquiv_symm_smul_val {A' A : ArtinLocalAlg W k} (f : A' ⟶
    A) [IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) (x : AnnihilatedKer f) : ((smallExtKerLinearEquiv f ht0 hker).symm x • (⟨t,
    hker.symm ▸ Ideal.mem_span_singleton_self t⟩ : AnnihilatedKer f)).val = x.val :=
  congrArg AnnihilatedKer.val ((smallExtKerLinearEquiv f ht0 hker).apply_symm_apply x)

/-- For every small extension `f : A' ⟶ A`, `AnnihilatedKer f` has `k`-dimension `1`. -/
theorem finrank_annihilatedKer_of_isSmallExtension {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (hf :
    IsSmallExtension f) [IsAnnihilatedHom f] : Module.finrank k (AnnihilatedKer f) = 1 := by
  obtain ⟨_, t, ht0, hker, _⟩ := (isSmallExtension_iff f).mp hf
  exact (smallExtKerLinearEquiv f ht0 hker).symm.finrank_eq.trans (Module.finrank_self k)

end AnnihilatedExtension
section ShearIso
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

private theorem annihilatedKer_mul_eq_zero {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] (u v : AnnihilatedKer f) : u.val * v.val = 0 := by
  have hm := Ideal.mul_mem_mul (ker_hom_le_maximalIdeal f u.property) v.property
  rwa [hf.maximalIdeal_mul_ker, Ideal.mem_bot] at hm

/-- Forward shear morphism `(A' ×_k k[ε]) ⟶ (A' ×_A A')` sending `(a', π(a') + cε)` to
`(a', a' + (c • t).val)`. -/
noncomputable def smallExtShearHom {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom
    f] (t : AnnihilatedKer f) : ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective (dualNumbers W k)) ⟶ ArtinLocalAlg.pullback f f hf.surjective :=
  let sndAlg : (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective (dualNumbers W k))).obj.left →ₐ[W] A'.obj.left :=
    { toFun := fun z ↦ z.1.1 + (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val
      map_one' := by
        change (1 : A'.obj.left) + ((0 : k) • t).val = 1
        rw [zero_smul, AnnihilatedKer.zero_val, add_zero]
      map_mul' := fun x y ↦ by
        let a₁ : A'.obj.left := x.1.1; let a₂ : A'.obj.left := y.1.1
        let d₁ : k[ε] := x.1.2; let d₂ : k[ε] := y.1.2
        have hf1 : d₁.fst = A'.augmentation a₁ := (DFunLike.congr_fun augmentation_dualNumbers
          d₁).symm.trans (augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers W k)) x)
        have hf2 : d₂.fst = A'.augmentation a₂ := (DFunLike.congr_fun augmentation_dualNumbers
          d₂).symm.trans (augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers W k)) y)
        let v₁ : AnnihilatedKer f := d₁.snd • t; let v₂ : AnnihilatedKer f := d₂.snd • t
        have hmul_snd : (d₁ * d₂).snd = d₁.fst * d₂.snd + d₂.fst * d₁.snd := by
          simp [TrivSqZeroExt.snd_mul, mul_comm]
        have hlin : ((d₁ * d₂).snd • t).val = a₁ * v₂.val + v₁.val * a₂ := by
          rw [hmul_snd, add_smul, mul_smul, mul_smul, AnnihilatedKer.add_val,
            AnnihilatedKer.smul_val_of_augmentation f hf1.symm v₂,
            AnnihilatedKer.smul_val_of_augmentation f hf2.symm v₁, mul_comm v₁.val a₂]
        have hsq := annihilatedKer_mul_eq_zero f v₁ v₂
        change a₁ * a₂ + ((d₁ * d₂).snd • t).val = (a₁ + v₁.val) * (a₂ + v₂.val)
        rw [hlin]; linear_combination -hsq
      map_zero' := by
        change (0 : A'.obj.left) + ((0 : k) • t).val = 0
        rw [zero_smul, AnnihilatedKer.zero_val, add_zero]
      map_add' := fun x y ↦ by
        let d₁ : k[ε] := x.1.2; let d₂ : k[ε] := y.1.2
        change (x.1.1 + y.1.1) + (((d₁.snd + d₂.snd) • t).val) = (x.1.1 + (d₁.snd • t).val) +
          (y.1.1 + (d₂.snd • t).val)
        rw [add_smul, AnnihilatedKer.add_val]; abel
      commutes' := fun w ↦ by
        have hw : TrivSqZeroExt.snd (R := k) (M := k) (algebraMap W k[ε] w) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one]; simp
        change algebraMap W A'.obj.left w + (TrivSqZeroExt.snd (R := k) (M := k) (algebraMap W k[ε]
          w) • t).val = _
        rw [hw, zero_smul, AnnihilatedKer.zero_val, add_zero] }
  let sndHom : ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective (dualNumbers W k)) ⟶ A' := homMk' sndAlg <| AlgHom.ext fun z ↦ by
      rw [AlgHom.comp_apply, (DFunLike.congr_fun (augmentation_pullback _ _ _) z).trans
        (pullbackAugmentation_apply _ _ z)]
      change A'.augmentation (z.1.1 + (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val) = _
      rw [map_add, augmentation_eq_zero_iff.mpr (ker_hom_le_maximalIdeal f (TrivSqZeroExt.snd (R :=
        k) (M := k) z.1.2 • t).property), add_zero]
  (ArtinLocalAlg.isPullback f f hf.surjective).lift (pullbackFst _ _ _) sndHom <| by
    ext z; rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
      homMk'_hom_left_hom]
    change f.hom.left.hom z.1.1 = f.hom.left.hom (z.1.1 + (TrivSqZeroExt.snd (R := k) (M := k)
      z.1.2 • t).val)
    have h0 : f.hom.left.hom (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val = 0 :=
      (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).property
    rw [map_add, h0, add_zero]

/-- First projection of `smallExtShearHom f t` equals `pullbackFst`. -/
@[simp, grind =] theorem smallExtShearHom_fst {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] (t : AnnihilatedKer f) : smallExtShearHom f t ≫ pullbackFst f f
    hf.surjective = pullbackFst (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
    (dualNumbers W k)) := (ArtinLocalAlg.isPullback f f hf.surjective).lift_fst _ _ _

/-- Pointwise formula for the second projection of `smallExtShearHom f t`. -/
@[grind =] theorem smallExtShearHom_snd_apply {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] (t : AnnihilatedKer f) (z : (ArtinLocalAlg.pullback (toResidue A')
    (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k))).obj.left) :
    (smallExtShearHom f t ≫ pullbackSnd f f hf.surjective).hom.left.hom z = z.1.1 +
    (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val :=
  (congrArg (fun φ ↦ φ.hom.left.hom z) ((ArtinLocalAlg.isPullback f f hf.surjective).lift_snd _ _
    _ : smallExtShearHom f t ≫ pullbackSnd f f hf.surjective = _)).trans
    (DFunLike.congr_fun (homMk'_hom_left_hom _ _) z)

/-- Second component of `(smallExtShearHom f t).hom.left.hom z`. -/
@[simp, grind =] theorem smallExtShearHom_hom_left_hom_snd {A' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    [hf : IsAnnihilatedHom f] (t : AnnihilatedKer f) (z : (ArtinLocalAlg.pullback (toResidue A')
    (toResidue (dualNumbers W k)) (toResidue_surjective (dualNumbers W k))).obj.left) :
    ((smallExtShearHom f t).hom.left.hom z).1.2 = z.1.1 +
    (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val := by
  simpa using smallExtShearHom_snd_apply f t z

/-- Underlying pair formula for `(smallExtShearHom f t).hom.left.hom z`. -/
theorem smallExtShearHom_def {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom f] (t :
    AnnihilatedKer f) (z : (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective (dualNumbers W k))).obj.left) : ((smallExtShearHom f t).hom.left.hom z).1
    = (z.1.1, z.1.1 + (TrivSqZeroExt.snd (R := k) (M := k) z.1.2 • t).val) := by
  have h₁ := congrArg (fun φ ↦ φ.hom.left.hom z) (smallExtShearHom_fst f t)
  rw [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply]
    at h₁
  have h₂ := smallExtShearHom_snd_apply f t z
  rw [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at h₂; exact Prod.ext h₁ h₂

private theorem pullSub_mem_ker {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom f]
    (z : (ArtinLocalAlg.pullback f f hf.surjective).obj.left) : z.1.2 - z.1.1 ∈ RingHom.ker
    f.hom.left.hom := by
  have hz := congrArg (fun φ ↦ φ.hom.left.hom z) (pullback_condition f f hf.surjective)
  rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
    pullbackSnd_hom_left_hom_apply] at hz; rw [RingHom.mem_ker, map_sub, hz, sub_self]

/-- Inverse shear morphism `(A' ×_A A') ⟶ (A' ×_k k[ε])` for generator `t`. -/
noncomputable def smallExtShearInv {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom
    f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom = Ideal.span {t}) :
    ArtinLocalAlg.pullback f f hf.surjective ⟶ ArtinLocalAlg.pullback (toResidue A') (toResidue
    (dualNumbers W k)) (toResidue_surjective (dualNumbers W k)) :=
  let e := (smallExtKerLinearEquiv f ht0 hker).symm
  let subK : (ArtinLocalAlg.pullback f f hf.surjective).obj.left → AnnihilatedKer f :=
    fun z ↦ ⟨z.1.2 - z.1.1, by exact pullSub_mem_ker f z⟩
  let sndAlgK : (ArtinLocalAlg.pullback f f hf.surjective).obj.left →ₐ[W] k[ε] :=
    { toFun := fun z ↦ TrivSqZeroExt.inl (A'.augmentation z.1.1) + TrivSqZeroExt.inr (e (subK z))
      map_one' := by
        have h0 : subK 1 = 0 := AnnihilatedKer.ext (sub_self (1 : A'.obj.left))
        rw [h0, map_zero, TrivSqZeroExt.inr_zero, add_zero]
        exact TrivSqZeroExt.ext (map_one A'.augmentation) rfl
      map_mul' := fun x y ↦ by
        let a₁ : A'.obj.left := x.1.1; let b₁ : A'.obj.left := x.1.2
        let a₂ : A'.obj.left := y.1.1; let b₂ : A'.obj.left := y.1.2
        let u₁ : AnnihilatedKer f := subK x; let u₂ : AnnihilatedKer f := subK y
        have hprod : subK (x * y) = A'.augmentation a₁ • u₂ + A'.augmentation a₂ • u₁ := by
          apply AnnihilatedKer.ext
          rw [AnnihilatedKer.add_val, AnnihilatedKer.smul_val_of_augmentation f rfl u₂,
            AnnihilatedKer.smul_val_of_augmentation f rfl u₁]
          have hsq := annihilatedKer_mul_eq_zero f u₁ u₂
          change b₁ * b₂ - a₁ * a₂ = a₁ * (b₂ - a₂) + a₂ * (b₁ - a₁)
          change (b₁ - a₁) * (b₂ - a₂) = 0 at hsq; linear_combination hsq
        refine TrivSqZeroExt.ext
          (by change A'.augmentation (a₁ * a₂) + 0 = _; rw [map_mul, add_zero]; simp; rfl) ?_
        rw [hprod, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change 0 + (A'.augmentation a₁ * e u₂ + A'.augmentation a₂ * e u₁) = TrivSqZeroExt.snd
          ((TrivSqZeroExt.inl (A'.augmentation a₁) + TrivSqZeroExt.inr (e u₁)) * (TrivSqZeroExt.inl
          (A'.augmentation a₂) + TrivSqZeroExt.inr (e u₂)))
        rw [zero_add, TrivSqZeroExt.snd_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]; ring
      map_zero' := by
        have h0 : subK 0 = 0 := AnnihilatedKer.ext (sub_self (0 : A'.obj.left)); rw [h0, map_zero]
        exact TrivSqZeroExt.ext
          (by change A'.augmentation 0 + 0 = 0; rw [map_zero, add_zero]) (add_zero 0)
      map_add' := fun x y ↦ by
        have hsum : subK (x + y) = subK x + subK y := AnnihilatedKer.ext (by
          change (x.1.2 + y.1.2) - (x.1.1 + y.1.1) = (x.1.2 - x.1.1) + (y.1.2 - y.1.1); abel)
        exact TrivSqZeroExt.ext
          (by change A'.augmentation (x.1.1 + y.1.1) + 0 = _; rw [map_add]; simp)
          (by rw [hsum, map_add]; simp)
      commutes' := fun w ↦ by
        have h0 : subK (algebraMap W _ w) = 0 := AnnihilatedKer.ext (sub_self (algebraMap W
          A'.obj.left w))
        rw [h0, map_zero, TrivSqZeroExt.inr_zero, add_zero]
        change TrivSqZeroExt.inl (A'.augmentation (algebraMap W A'.obj.left w)) = algebraMap W k[ε]
          w
        rw [A'.augmentation.commutes w]; rfl }
  let sndAlg : (ArtinLocalAlg.pullback f f hf.surjective).obj.left →ₐ[W] (dualNumbers W k).obj.left
    := sndAlgK
  let sndHom : ArtinLocalAlg.pullback f f hf.surjective ⟶ dualNumbers W k := homMk' sndAlg <|
    AlgHom.ext fun z ↦ by
      rw [AlgHom.comp_apply, (DFunLike.congr_fun (augmentation_pullback _ _ _) z).trans
        (pullbackAugmentation_apply _ _ z)]
      exact (DFunLike.congr_fun augmentation_dualNumbers _).trans (add_zero _)
  (ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective _)).lift (pullbackFst f f hf.surjective) sndHom
    ((eq_toResidue _).trans (eq_toResidue _).symm)

/-- First projection of `smallExtShearInv f ht0 hker` equals `pullbackFst f f`. -/
@[simp, grind =] theorem smallExtShearInv_fst {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) : smallExtShearInv f ht0 hker ≫ pullbackFst (toResidue A') (toResidue
    (dualNumbers W k)) (toResidue_surjective (dualNumbers W k)) = pullbackFst f f hf.surjective :=
  (ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers W k))
    (toResidue_surjective _)).lift_fst _ _ _

private theorem smallExtShearInv_snd_apply {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) (z : (ArtinLocalAlg.pullback f f hf.surjective).obj.left) : ((smallExtShearInv
    f ht0 hker ≫ pullbackSnd (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
    (dualNumbers W k))).hom.left.hom z : k[ε]) = TrivSqZeroExt.inl (A'.augmentation z.1.1) +
    TrivSqZeroExt.inr ((smallExtKerLinearEquiv f ht0 hker).symm ⟨z.1.2 - z.1.1, pullSub_mem_ker f
    z⟩) :=
  congrArg (fun u : (dualNumbers W k).obj.left ↦ (u : k[ε])) <|
    (congrArg (fun φ ↦ φ.hom.left.hom z) ((ArtinLocalAlg.isPullback (toResidue A')
      (toResidue (dualNumbers W k)) (toResidue_surjective _)).lift_snd _ _ _ :
      smallExtShearInv f ht0 hker ≫ pullbackSnd _ _ _ = _)).trans
      (DFunLike.congr_fun (homMk'_hom_left_hom _ _) z)

/-- First component of `(smallExtShearInv f ht0 hker).hom.left.hom z`. -/
theorem smallExtShearInv_def {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom f] {t :
    A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom = Ideal.span {t}) (z :
    (ArtinLocalAlg.pullback f f hf.surjective).obj.left) : ((smallExtShearInv f ht0
    hker).hom.left.hom z).1.1 = z.1.1 := by
  have h := congrArg (fun φ ↦ φ.hom.left.hom z) (smallExtShearInv_fst f ht0 hker)
  rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply]
    at h

/-- Canonical small-extension shear isomorphism `(A' ×_k k[ε]) ≅ (A' ×_A A')`. -/
noncomputable def smallExtShearIso {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf : IsAnnihilatedHom
    f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom = Ideal.span {t}) :
    ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers W k)) (toResidue_surjective
    (dualNumbers W k)) ≅ ArtinLocalAlg.pullback f f hf.surjective where
  hom := smallExtShearHom f ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  inv := smallExtShearInv f ht0 hker
  hom_inv_id := by
    let tKer : AnnihilatedKer f := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
    apply (ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers W k))
      (toResidue_surjective _)).hom_ext
    · rw [Category.assoc, smallExtShearInv_fst, smallExtShearHom_fst, Category.id_comp]
    · rw [Category.id_comp]; ext z
      rw [Category.assoc, comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]
      refine (smallExtShearInv_snd_apply f ht0 hker ((smallExtShearHom f tKer).hom.left.hom
        z)).trans ?_
      let d : k[ε] := z.1.2; let w := (smallExtShearHom f tKer).hom.left.hom z
      have hpair := smallExtShearHom_def f tKer z
      have hw1 : w.1.1 = z.1.1 := congrArg Prod.fst hpair
      have hw2 : w.1.2 = z.1.1 + (d.snd • tKer).val := congrArg Prod.snd hpair
      have hfst : A'.augmentation w.1.1 = d.fst := by
        rw [hw1]
        exact (augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers W k)) z).symm.trans
          (DFunLike.congr_fun augmentation_dualNumbers d)
      let e := smallExtKerLinearEquiv f ht0 hker
      have harg : (⟨w.1.2 - w.1.1, pullSub_mem_ker f w⟩ : AnnihilatedKer f) = e d.snd :=
        AnnihilatedKer.ext <| by
          change w.1.2 - w.1.1 = (d.snd • tKer).val; rw [hw1, hw2, add_sub_cancel_left]
      exact TrivSqZeroExt.ext (by change A'.augmentation w.1.1 + 0 = d.fst; rw [add_zero, hfst])
        (by change 0 + e.symm _ = d.snd; rw [zero_add, harg, e.symm_apply_apply])
  inv_hom_id := by
    let tKer : AnnihilatedKer f := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
    apply (ArtinLocalAlg.isPullback f f hf.surjective).hom_ext
    · rw [Category.assoc, smallExtShearHom_fst, smallExtShearInv_fst, Category.id_comp]
    · rw [Category.id_comp]; ext z
      rw [Category.assoc, comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply,
        smallExtShearHom_snd_apply]
      let e := smallExtKerLinearEquiv f ht0 hker
      let u : AnnihilatedKer f := ⟨z.1.2 - z.1.1, pullSub_mem_ker f z⟩
      have hs1 := smallExtShearInv_snd_apply f ht0 hker z
      rw [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs1
      have hsnd : TrivSqZeroExt.snd (R := k) (M := k) ((smallExtShearInv f ht0 hker).hom.left.hom
        z).1.2 = e.symm u := (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hs1).trans (zero_add
        _)
      have happ : (e.symm u • tKer).val = z.1.2 - z.1.1 := congrArg AnnihilatedKer.val
        (e.apply_symm_apply u)
      rw [smallExtShearInv_def f ht0 hker z, hsnd, happ]; exact add_sub_cancel z.1.1 z.1.2

/-- Forward morphism of `smallExtShearIso f ht0 hker`. -/
@[simp, grind =] theorem smallExtShearIso_hom {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) : (smallExtShearIso f ht0 hker).hom = smallExtShearHom f ⟨t, hker.symm ▸
    Ideal.mem_span_singleton_self t⟩ := rfl

/-- Inverse morphism of `smallExtShearIso f ht0 hker`. -/
@[simp, grind =] theorem smallExtShearIso_inv {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [hf :
    IsAnnihilatedHom f] {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker f.hom.left.hom =
    Ideal.span {t}) : (smallExtShearIso f ht0 hker).inv = smallExtShearInv f ht0 hker := rfl

end ShearIso
section SmallExtensionChain
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Inductive closure of morphisms generated from isomorphisms and small extensions. -/
inductive IsSmallExtensionChain : ∀ {A' A : ArtinLocalAlg W k}, (A' ⟶ A) → Prop
  /-- Every isomorphism in `ArtinLocalAlg W k` is a small-extension chain. -/
  | of_isIso {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) [IsIso f] : IsSmallExtensionChain f
  /-- Every small extension in `ArtinLocalAlg W k` is a small-extension chain. -/
  | of_isSmallExtension {A' A : ArtinLocalAlg W k} {f : A' ⟶ A}
      (hf : IsSmallExtension f) : IsSmallExtensionChain f
  /-- Composition of two small-extension chains is a small-extension chain. -/
  | comp {A'' A' A : ArtinLocalAlg W k} {f : A'' ⟶ A'} {g : A' ⟶ A}
      (hf : IsSmallExtensionChain f) (hg : IsSmallExtensionChain g) : IsSmallExtensionChain (f ≫ g)

/-- Every small-extension chain in `ArtinLocalAlg W k` has surjective underlying algebra map. -/
theorem IsSmallExtensionChain.surjective {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (hf :
    IsSmallExtensionChain f) : Function.Surjective f.hom.left.hom := by
  induction hf with
  | @of_isIso B' B g _ => exact fun y ↦ ⟨(inv g).hom.left.hom y,
      congrArg (fun φ : B ⟶ B ↦ φ.hom.left.hom y) (IsIso.inv_hom_id g)⟩
  | of_isSmallExtension hf => exact hf.surjective
  | comp _ _ ihf ihg => exact ihg.comp ihf

/-- A morphism in `ArtinLocalAlg W k` with bijective underlying algebra map is an isomorphism. -/
theorem isIso_of_bijective {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) (hf : Function.Bijective
    f.hom.left.hom) : IsIso f := by
  let e : A'.obj.left ≃ₐ[W] A.obj.left := AlgEquiv.ofBijective f.hom.left.hom hf
  have haug : A'.augmentation.comp e.symm.toAlgHom = A.augmentation := AlgHom.ext fun x ↦ by
    have h1 := augmentation_hom_apply f (e.symm x)
    have h2 : f.hom.left.hom (e.symm x) = x := e.apply_symm_apply x; rw [h2] at h1; exact h1.symm
  let g : A ⟶ A' := homMk' e.symm.toAlgHom haug
  have hg : g.hom.left.hom = e.symm.toAlgHom := homMk'_hom_left_hom _ _
  exact ⟨⟨g, by ext x; rw [comp_hom_left_hom_apply, hg]; exact e.symm_apply_apply x,
    by ext x; rw [comp_hom_left_hom_apply, hg]; exact e.apply_symm_apply x⟩⟩

private theorem factor_smallExtension_step {A' A : ArtinLocalAlg W k} (f : A' ⟶ A) (hf :
    Function.Surjective f.hom.left.hom) (hker : RingHom.ker f.hom.left.hom ≠ ⊥) : ∃ (B :
    ArtinLocalAlg W k) (p : A' ⟶ B) (q : B ⟶ A), IsSmallExtension p ∧ Function.Surjective
    q.hom.left.hom ∧ p ≫ q = f ∧ Module.length B.obj.left (RingHom.ker q.hom.left.hom) <
    Module.length A'.obj.left (RingHom.ker f.hom.left.hom) := by
  let I : Ideal A'.obj.left := RingHom.ker f.hom.left.hom
  obtain ⟨J, ⟨hJ_ne, hJ_le⟩, hJ_min⟩ := IsArtinian.set_has_minimal {J : Ideal A'.obj.left | J ≠ ⊥ ∧
    J ≤ I} ⟨I, hker, le_rfl⟩
  have hJ_lt_top : J ≠ ⊤ := fun htop ↦ (maximalIdeal.isMaximal A'.obj.left).ne_top (top_unique
    (htop ▸ hJ_le.trans (ker_hom_le_maximalIdeal f)))
  obtain ⟨t, htJ, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
  have hspan_eq : Ideal.span {t} = J := by
    have hle : Ideal.span {t} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htJ)
    by_contra hne; exact hJ_min (Ideal.span {t})
      ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], hle.trans hJ_le⟩ (lt_of_le_of_ne hle hne)
  have hmul : maximalIdeal A'.obj.left * J = ⊥ := by
    by_contra hne_bot
    have hmul_eq : maximalIdeal A'.obj.left * J = J := by
      by_contra hne_J; exact hJ_min (maximalIdeal A'.obj.left * J)
        ⟨hne_bot, Ideal.mul_le_right.trans hJ_le⟩ (lt_of_le_of_ne Ideal.mul_le_right hne_J)
    obtain ⟨n, hn⟩ := A'.isNilpotent_maximalIdeal
    have hpow : ∀ m : ℕ, maximalIdeal A'.obj.left ^ m * J = J := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ', mul_assoc, ih, hmul_eq]
    exact hJ_ne (by rw [← hpow n, hn, Ideal.zero_eq_bot, Ideal.bot_mul])
  have : Nontrivial (A'.obj.left ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_lt_top
  have : IsLocalRing (A'.obj.left ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  let augB : (A'.obj.left ⧸ J) →ₐ[W] k := Ideal.Quotient.liftₐ J A'.augmentation fun x hx ↦
    augmentation_eq_zero_iff.mpr (hJ_le.trans (ker_hom_le_maximalIdeal f) hx)
  let B : ArtinLocalAlg W k := mk' (A'.obj.left ⧸ J) augB fun c ↦
    let ⟨a', ha'⟩ := A'.augmentation_surjective c; ⟨Ideal.Quotient.mk J a', ha'⟩
  have hB_aug : B.augmentation = augB := augmentation_mk' _ _ _
  let p : A' ⟶ B := homMk' (Ideal.Quotient.mkₐ W J) (by ext; rw [hB_aug]; rfl)
  have hp_hom : p.hom.left.hom = Ideal.Quotient.mkₐ W J := homMk'_hom_left_hom _ _
  let qAlg : (A'.obj.left ⧸ J) →ₐ[W] A.obj.left := Ideal.Quotient.liftₐ J f.hom.left.hom fun _ hx ↦
    hJ_le hx
  let q : B ⟶ A := homMk' qAlg
    (by rw [hB_aug]; exact AlgHom.ext (Quot.ind fun a' ↦ augmentation_hom_apply f a'))
  have hq_hom : q.hom.left.hom = qAlg := homMk'_hom_left_hom _ _
  have hp_ker : RingHom.ker p.hom.left.hom = J := by rw [hp_hom]; exact Ideal.mk_ker
  have hp_small : IsSmallExtension p :=
    { surjective := by rw [hp_hom]; exact Ideal.Quotient.mk_surjective
      ker_ne_bot := hp_ker.symm ▸ hJ_ne
      ker_isPrincipal := hp_ker.symm ▸ ⟨t, hspan_eq.symm⟩
      maximalIdeal_mul_ker := hp_ker.symm ▸ hmul }
  let Kq : Ideal (A'.obj.left ⧸ J) := RingHom.ker qAlg.toRingHom
  have hKq_eq : (RingHom.ker q.hom.left.hom : Ideal B.obj.left) = Kq := by rw [hq_hom]; rfl
  let inc : J →ₗ[A'.obj.left] I := Submodule.inclusion hJ_le
  let prj : I →ₗ[A'.obj.left] Kq := ⟨⟨fun x ↦ ⟨Ideal.Quotient.mk J x.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _
    _ ↦ rfl⟩
  have hadd := Module.length_eq_add_of_exact inc prj (Submodule.inclusion_injective hJ_le)
    (by rintro ⟨y, hy⟩; obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨⟨a', hy⟩, rfl⟩)
    (fun ⟨a', _⟩ ↦ by
      simp only [Set.mem_range, Subtype.ext_iff]
      change Ideal.Quotient.mk J a' = 0 ↔ ∃ z : J, z.1 = a'; rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun h ↦ ⟨⟨a', h⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩)
  have hKq_fin : Module.length A'.obj.left Kq ≠ ⊤ := fun htop ↦
    Module.length_ne_top (by rw [hadd, htop, add_top])
  have : Nontrivial J := ⟨⟨⟨t, htJ⟩, 0, Subtype.coe_ne_coe.mp ht0⟩⟩
  have hlt : Module.length A'.obj.left Kq < Module.length A'.obj.left I := by
    rw [hadd]; exact ENat.lt_add_left hKq_fin Module.length_pos
  rw [Module.length_eq_of_surjective (S := A'.obj.left) (R := A'.obj.left ⧸ J) (M := Kq)
    Ideal.Quotient.mk_surjective, ← hKq_eq] at hlt
  exact ⟨B, p, q, hp_small,
    by rw [hq_hom]; intro a; obtain ⟨a', ha'⟩ := hf a; exact ⟨Ideal.Quotient.mk J a', ha'⟩,
    by ext a'; rw [comp_hom_left_hom_apply, hp_hom, hq_hom]; rfl, hlt⟩

private theorem isSmallExtensionChain_of_length : ∀ (n : ℕ) {A' A : ArtinLocalAlg W k} (f : A' ⟶
    A), Function.Surjective f.hom.left.hom → Module.length A'.obj.left (RingHom.ker f.hom.left.hom)
    ≤ n → IsSmallExtensionChain f := by
  intro n; induction n with
  | zero =>
    intro A' A f hf hlen
    have : Subsingleton (RingHom.ker f.hom.left.hom) := Module.length_eq_zero_iff.mp
      (nonpos_iff_eq_zero.mp hlen)
    have : IsIso f := isIso_of_bijective f ⟨(RingHom.injective_iff_ker_eq_bot f.hom.left.hom).mpr
      Submodule.eq_bot_of_subsingleton, hf⟩
    exact .of_isIso f
  | succ n ih =>
    intro A' A f hf hlen
    by_cases hker : RingHom.ker f.hom.left.hom = ⊥
    · have : IsIso f := isIso_of_bijective f
        ⟨(RingHom.injective_iff_ker_eq_bot f.hom.left.hom).mpr hker, hf⟩
      exact .of_isIso f
    · obtain ⟨B, p, q, hp, hq, rfl, hlt⟩ := factor_smallExtension_step f hf hker
      exact .comp (.of_isSmallExtension hp) (ih q hq (Order.le_of_lt_add_one
        (lt_of_lt_of_le hlt (by simpa [Nat.cast_add, Nat.cast_one] using hlen))))

/-- Every surjective morphism in `ArtinLocalAlg W k` factors as a small-extension chain. -/
theorem isSmallExtensionChain_of_surjective {A' A : ArtinLocalAlg W k} {f : A' ⟶ A} (hf :
    Function.Surjective f.hom.left.hom) : IsSmallExtensionChain f := by
  have hfin : Module.length A'.obj.left (RingHom.ker f.hom.left.hom) ≠ ⊤ := Module.length_ne_top
  lift Module.length A'.obj.left (RingHom.ker f.hom.left.hom) to ℕ using hfin with n hn
  exact isSmallExtensionChain_of_length n f hf hn.symm.le

/-- A morphism in `ArtinLocalAlg W k` is a small-extension chain iff it is surjective. -/
@[simp, grind =] theorem isSmallExtensionChain_iff_surjective {A' A : ArtinLocalAlg W k} (f : A' ⟶
    A) : IsSmallExtensionChain f ↔ Function.Surjective f.hom.left.hom :=
  ⟨IsSmallExtensionChain.surjective, isSmallExtensionChain_of_surjective⟩

/-- For every `A : ArtinLocalAlg W k`, `toResidue A : A ⟶ k` is a small-extension chain. -/
theorem isSmallExtensionChain_toResidue (A : ArtinLocalAlg W k) : IsSmallExtensionChain (toResidue
    A) := isSmallExtensionChain_of_surjective A.toResidue_surjective

/-- Negative `[Nontrivial]` witness: `fromResidueDualNumbers W k : k ⟶ k[ε]` is not a
small-extension chain since `ε` is not in its image. -/
theorem not_isSmallExtensionChain_fromResidueDualNumbers :
    ¬ IsSmallExtensionChain (fromResidueDualNumbers W k) := fun h ↦ by
  obtain ⟨c, hc⟩ := h.surjective (DualNumber.eps : k[ε])
  rw [fromResidueDualNumbers_hom_left_hom_apply] at hc
  exact zero_ne_one (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hc)

end SmallExtensionChain
section CubeToDual
variable (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]

/-- The reduction `cubeAlgToDualNumbers W k` maps the root of `X^3` to `DualNumber.eps`. -/
@[simp, grind =] theorem cubeAlgToDualNumbers_hom_left_hom_root : ((cubeAlgToDualNumbers W
    k).hom.left.hom (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3) : (cubeAlg W k).obj.left) : k[ε])
    = DualNumber.eps := by
  let φk : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_succ, pow_two,
        DualNumber.eps_mul_eps, zero_mul])
  refine (DFunLike.congr_fun (cubeAlgToDualNumbers_def W k)
    (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3))).trans ?_
  change φk (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)) = DualNumber.eps
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The reduction `cubeAlgToDualNumbers W k` maps scalar `AdjoinRoot.of (X^3) c` to
`TrivSqZeroExt.inl c`. -/
@[simp, grind =] theorem cubeAlgToDualNumbers_hom_left_hom_of (c : k) : ((cubeAlgToDualNumbers W
    k).hom.left.hom (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c : (cubeAlg W k).obj.left) : k[ε])
    = TrivSqZeroExt.inl c := by
  let φk : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_succ, pow_two,
        DualNumber.eps_mul_eps, zero_mul])
  refine (DFunLike.congr_fun (cubeAlgToDualNumbers_def W k)
    (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c)).trans ?_
  change φk (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c) = TrivSqZeroExt.inl c
  rw [AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- In `cubeAlg W k`, the square of the nilpotent generator `AdjoinRoot.root (X ^ 3)` is nonzero. -/
theorem cubeAlg_root_mul_self_ne_zero :
    (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3) : (cubeAlg W k).obj.left) *
      (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3) : (cubeAlg W k).obj.left) ≠ 0 := by
  rw [← pow_two, ← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd; simpa using Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)

end CubeToDual
end TauCeti.Deformation.ArtinLocalAlg
