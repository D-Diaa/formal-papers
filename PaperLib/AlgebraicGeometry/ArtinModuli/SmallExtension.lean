module

public import PaperLib.AlgebraicGeometry.Deformation.SchlessingerFunctor
public import TauCeti.RingTheory.Length

import TauCeti.RingTheory.AdjoinRoot.Length

/-!
# Small Extensions, Self-Module Length, Shearing, and Finite Factorization in the Artinian Category

In `TauCeti.Deformation.ArtinLocalAlg Λ k` over a commutative base ring `Λ` and residue field `k`,
Artin's representability and algebraization criteria reduce deformation lifting over arbitrary
Artinian thickenings to finite chains of Schlessinger's small extensions. We develop:
self-module length (`artinLength`) and categorical isomorphism bijectivity (`isIso_iff_bijective`);
canonical `k`-module descent (`moduleResidueOfMaximalIdealMulEqBot`) and rank-one kernel
equivalence (`kerSmallExtensionLinearEquiv`, `isSmallExtension_iff_nonempty_ker_linearEquiv`);
the `List.TFAE` equivalence (`isSmallExtension_tfae_of_surjective`) of small extensions, simple
kernels, and unit length increments; pullback stability (`IsSmallExtension.pullbackFst`) and the
shearing isomorphism (`smallExtensionShearIso`, `smallExtensionShearIso_zeroSection_comp_hom`); and
finite small-extension factorizations (`SmallExtensionClosure`, `SmallExtensionFactorization`,
`smallExtensionClosure_iff_surjective`, `exists_smallExtensionFactorization_of_surjective`,
`of_surjective_of_isIso_of_isSmallExtension`) with `[Nontrivial]` witnesses on `dualNumbers` and
`cubeAlg` (`not_isSmallExtension_toResidue_cubeAlg`, `cubeAlgToDualNumbers`,
`cubeAlgFactorization`).

## Main declarations

- `TauCeti.Deformation.ArtinLocalAlg.artinLength`, `artinLength_ne_top`, `artinLength_pos`,
  `one_le_artinLength`, `artinLength_residue`, `artinLength_dualNumbers`, `artinLength_cubeAlg`,
  `isIso_iff_bijective`.
- `TauCeti.Deformation.ArtinLocalAlg.moduleResidueOfMaximalIdealMulEqBot`,
  `smul_moduleResidueOfMaximalIdealMulEqBot`, `submoduleOrderIsoOfAugmentationSMul`,
  `submoduleOrderIsoOfMaximalIdealMulEqBot`, `kerSmallExtensionLinearEquiv`,
  `isSmallExtension_iff_nonempty_ker_linearEquiv`.
- `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_tfae_of_surjective`,
  `isSmallExtension_iff_isSimpleModule_ker`, `isSmallExtension_iff_isAtom_ker`,
  `isSmallExtension_iff_artinLength_eq_add_one`, `IsSmallExtension.pullbackFst`,
  `smallExtensionShearSnd`, `smallExtensionShearIso`, `smallExtensionShearIso_hom_comp_fst`,
  `smallExtensionShearIso_zeroSection_comp_hom`.
- `TauCeti.Deformation.ArtinLocalAlg.exists_smallExtension_factorization_step`,
  `SmallExtensionClosure`, `SmallExtensionFactorization`, `smallExtensionClosure_iff_surjective`,
  `exists_smallExtensionFactorization_of_surjective`, `of_surjective_of_isIso_of_isSmallExtension`,
  `not_isSmallExtension_toResidue_cubeAlg`, `cubeAlgToDualNumbers`,
  `isSmallExtension_cubeAlgToDualNumbers`, `cubeAlgFactorization`.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing Polynomial DualNumber TrivSqZeroExt

universe u v

namespace TauCeti.Deformation.ArtinLocalAlg

section ArtinLengthAndIso
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Self-module composition length `ℓ_A(A)` of `A : ArtinLocalAlg Λ k`, valued in `ℕ∞`. -/
noncomputable def artinLength (A : ArtinLocalAlg Λ k) : ℕ∞ := Module.length A.obj.left A.obj.left

/-- Definitional unfolding of `artinLength`. -/
theorem artinLength_def (A : ArtinLocalAlg Λ k) :
    artinLength A = Module.length A.obj.left A.obj.left := rfl

/-- Every object `A` of `ArtinLocalAlg Λ k` is Artinian and Noetherian, so `artinLength A ≠ ⊤`. -/
theorem artinLength_ne_top (A : ArtinLocalAlg Λ k) : artinLength A ≠ ⊤ := Module.length_ne_top

/-- Every object `A` of `ArtinLocalAlg Λ k` satisfies `artinLength A < ⊤`. -/
theorem artinLength_lt_top (A : ArtinLocalAlg Λ k) : artinLength A < ⊤ :=
  (artinLength_ne_top A).lt_top

/-- Every object `A` of `ArtinLocalAlg Λ k` is nontrivial, so `0 < artinLength A`. -/
theorem artinLength_pos (A : ArtinLocalAlg Λ k) : 0 < artinLength A := Module.length_pos

/-- Every object `A` of `ArtinLocalAlg Λ k` has self-module length at least `1`. -/
theorem one_le_artinLength (A : ArtinLocalAlg Λ k) : 1 ≤ artinLength A :=
  Order.one_le_iff_pos.mpr (artinLength_pos A)

variable (Λ k) in
/-- The residue field object `residue Λ k` has self-module length `1`. -/
@[simp, grind =] theorem artinLength_residue : artinLength (residue Λ k) = 1 := by
  rw [artinLength_def]; change Module.length k k = 1; simp

variable (Λ k) in
/-- The truncated cubic algebra `cubeAlg Λ k` (`k[X] ⧸ (X ^ 3)`) has self-module length `3`. -/
@[simp, grind =] theorem artinLength_cubeAlg : artinLength (cubeAlg Λ k) = 3 := by
  rw [artinLength_def, cubeAlg_def]
  exact AdjoinRoot.length_pow (Polynomial.irreducible_X (R := k)) 3

/-- Along any surjective `f : A' ⟶ A`, `artinLength A'` equals `ℓ_{A'}(ker f) + artinLength A`. -/
theorem artinLength_eq_add_ker_of_surjective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    artinLength A' = Module.length A'.obj.left (RingHom.ker f.hom.left.hom) + artinLength A := by
  let R := A'.obj.left; let S := A.obj.left
  let _ : Algebra R S := f.hom.left.hom.toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap R S) := hf
  let φlin : R →ₗ[R] S := Algebra.linearMap R S
  have hex := Module.length_eq_add_of_exact (LinearMap.ker φlin).subtype φlin
    (Submodule.subtype_injective _) hf (LinearMap.exact_subtype_ker_map φlin)
  have hS : Module.length R S = Module.length S S := Module.length_eq_of_surjective hsurj
  have hker : LinearMap.ker φlin = RingHom.ker f.hom.left.hom := rfl
  rw [artinLength_def, artinLength_def, ← hS, ← hker]; exact hex

/-- Surjective morphisms in `ArtinLocalAlg Λ k` are non-increasing on `artinLength`. -/
theorem artinLength_le_of_surjective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) : artinLength A ≤ artinLength A' := by
  rw [artinLength_eq_add_ker_of_surjective hf]; exact le_add_self

/-- A morphism `f : A' ⟶ A` in `ArtinLocalAlg Λ k` is a categorical isomorphism if and only if its
underlying `Λ`-algebra homomorphism `f.hom.left.hom` is bijective. -/
theorem isIso_iff_bijective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} :
    IsIso f ↔ Function.Bijective f.hom.left.hom := by
  refine ⟨fun _ ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(inv f).hom.left.hom y,
      congrArg (fun φ : A ⟶ A ↦ φ.hom.left.hom y) (IsIso.inv_hom_id f)⟩⟩, fun hbij ↦ ?_⟩
  · have h1 : (inv f).hom.left.hom (f.hom.left.hom x) = x :=
      congrArg (fun φ : A' ⟶ A' ↦ φ.hom.left.hom x) (IsIso.hom_inv_id f)
    have h2 : (inv f).hom.left.hom (f.hom.left.hom y) = y :=
      congrArg (fun φ : A' ⟶ A' ↦ φ.hom.left.hom y) (IsIso.hom_inv_id f)
    exact h1.symm.trans ((congrArg (inv f).hom.left.hom hxy).trans h2)
  · let e : A'.obj.left ≃ₐ[Λ] A.obj.left := AlgEquiv.ofBijective f.hom.left.hom hbij
    have hcomp : A'.augmentation.comp e.symm.toAlgHom = A.augmentation :=
      AlgHom.ext fun y ↦ (augmentation_hom_apply f (e.symm y)).symm.trans
        (congrArg A.augmentation (e.apply_symm_apply y))
    refine ⟨⟨homMk' e.symm.toAlgHom hcomp, hom_ext (AlgHom.ext fun x ↦ ?_),
      hom_ext (AlgHom.ext fun y ↦ ?_)⟩⟩
    · exact (comp_hom_left_hom_apply _ _ x).trans
        ((DFunLike.congr_fun (homMk'_hom_left_hom e.symm.toAlgHom hcomp) _).trans
          (e.symm_apply_apply x))
    · exact (comp_hom_left_hom_apply _ _ y).trans
        ((congrArg f.hom.left.hom (DFunLike.congr_fun (homMk'_hom_left_hom e.symm.toAlgHom hcomp)
          y)).trans (e.apply_symm_apply y))

/-- Categorical isomorphisms in `ArtinLocalAlg Λ k` preserve `artinLength`. -/
theorem artinLength_eq_of_isIso {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) [IsIso f] :
    artinLength A' = artinLength A := by
  have hbij := isIso_iff_bijective.mp ‹IsIso f›
  rw [artinLength_eq_add_ker_of_surjective hbij.2,
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1, Module.length_bot, zero_add]

/-- A surjective morphism `f : A' ⟶ A` between objects of equal `artinLength` is an isomorphism. -/
theorem isIso_of_surjective_of_artinLength_eq {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) (hlen : artinLength A' = artinLength A) :
    IsIso f := by
  have h1 := artinLength_eq_add_ker_of_surjective hf; rw [hlen, add_comm] at h1
  have hker_len : Module.length A'.obj.left (RingHom.ker f.hom.left.hom) = 0 :=
    WithTop.add_left_cancel (artinLength_ne_top A) (h1.symm.trans (add_zero _).symm)
  have : Subsingleton (RingHom.ker f.hom.left.hom) := Module.length_eq_zero_iff.mp hker_len
  exact isIso_iff_bijective.mpr
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Submodule.eq_bot_of_subsingleton, hf⟩

end ArtinLengthAndIso

section SocleResidueModule
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Whenever `maximalIdeal A'.obj.left * I = ⊥`, `maximalIdeal A'.obj.left` annihilates `I`. -/
theorem maximalIdeal_le_annihilator_of_mul_eq_bot {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) (hI : maximalIdeal A'.obj.left * I = ⊥) :
    maximalIdeal A'.obj.left ≤ Module.annihilator A'.obj.left I := by
  intro m hm; rw [Module.mem_annihilator]; rintro ⟨x, hx⟩
  ext; change m * x = 0; rw [← Ideal.mem_bot, ← hI]; exact Ideal.mul_mem_mul hm hx

/-- Canonical `k`-vector space structure on an ideal `I : Ideal A'.obj.left` annihilated by
`maximalIdeal A'.obj.left`, descended along `A'.augmentation : A' → k`. -/
@[instance_reducible] noncomputable def moduleResidueOfMaximalIdealMulEqBot
    {A' : ArtinLocalAlg Λ k} (I : Ideal A'.obj.left)
    (hI : maximalIdeal A'.obj.left * I = ⊥) : Module k I :=
  let _ : Module (A'.obj.left ⧸ Module.annihilator A'.obj.left I) I := Module.quotientAnnihilator
  Module.compHom I ((Ideal.Quotient.factor (maximalIdeal_le_annihilator_of_mul_eq_bot I hI)).comp
    A'.residueFieldAlgEquiv.symm.toRingHom)

/-- Compatibility of `moduleResidueOfMaximalIdealMulEqBot` with `A'`-scalar multiplication. -/
theorem smul_moduleResidueOfMaximalIdealMulEqBot {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) (hI : maximalIdeal A'.obj.left * I = ⊥) (a : A'.obj.left) (x : I) :
    @SMul.smul k I (moduleResidueOfMaximalIdealMulEqBot I hI).toSMul (A'.augmentation a) x =
      a • x := by
  let _ : Module (A'.obj.left ⧸ Module.annihilator A'.obj.left I) I := Module.quotientAnnihilator
  change (Ideal.Quotient.factor (maximalIdeal_le_annihilator_of_mul_eq_bot I hI)
    (A'.residueFieldAlgEquiv.symm (A'.augmentation a))) • x = a • x
  rw [residueFieldAlgEquiv_symm_augmentation]; rfl

/-- Uniqueness of the compatible `k`-vector space structure on `I`. -/
theorem eq_moduleResidueOfMaximalIdealMulEqBot {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) (hI : maximalIdeal A'.obj.left * I = ⊥) (M : Module k I)
    (hM : ∀ (a : A'.obj.left) (x : I),
      @SMul.smul k I M.toSMul (A'.augmentation a) x = a • x) :
    M = moduleResidueOfMaximalIdealMulEqBot I hI :=
  Module.ext' M _ fun c x ↦ let ⟨a, ha⟩ := A'.augmentation_surjective c
    ha ▸ (hM a x).trans (smul_moduleResidueOfMaximalIdealMulEqBot I hI a x).symm

/-- Order isomorphism identifying `A'`-submodules of an ideal `I` with `k`-linear subspaces of `I`
whenever the `k`-action on `I` satisfies `A'.augmentation a • x = a • x`. -/
def submoduleOrderIsoOfAugmentationSMul {A' : ArtinLocalAlg Λ k} (I : Ideal A'.obj.left)
    [Module k I] (hsmul : ∀ (a : A'.obj.left) (x : I), A'.augmentation a • x = a • x) :
    Submodule A'.obj.left I ≃o Submodule k I where
  toFun N := { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem, smul_mem' :=
    fun c x hx ↦ let ⟨a, ha⟩ := A'.augmentation_surjective c; ha ▸ hsmul a x ▸ N.smul_mem a hx }
  invFun V := { carrier := V, add_mem' := V.add_mem, zero_mem' := V.zero_mem, smul_mem' :=
    fun a x hx ↦ hsmul a x ▸ V.smul_mem (A'.augmentation a) hx }
  left_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  right_inv _ := Submodule.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Membership in the image of an `A'`-submodule under `submoduleOrderIsoOfAugmentationSMul`
coincides with membership in the original submodule. -/
@[simp, grind =] theorem mem_submoduleOrderIsoOfAugmentationSMul_iff {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) [Module k I]
    (hsmul : ∀ (a : A'.obj.left) (x : I), A'.augmentation a • x = a • x)
    (N : Submodule A'.obj.left I) (x : I) :
    x ∈ submoduleOrderIsoOfAugmentationSMul I hsmul N ↔ x ∈ N := Iff.rfl

/-- Membership in the preimage of a `k`-subspace under `submoduleOrderIsoOfAugmentationSMul`
coincides with membership in the subspace. -/
@[simp, grind =] theorem mem_submoduleOrderIsoOfAugmentationSMul_symm_iff {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) [Module k I]
    (hsmul : ∀ (a : A'.obj.left) (x : I), A'.augmentation a • x = a • x)
    (V : Submodule k I) (x : I) :
    x ∈ (submoduleOrderIsoOfAugmentationSMul I hsmul).symm V ↔ x ∈ V := Iff.rfl

/-- Canonical order isomorphism between `A'`-submodules and `k`-linear subspaces of an ideal `I`
annihilated by `maximalIdeal A'.obj.left`. -/
noncomputable def submoduleOrderIsoOfMaximalIdealMulEqBot {A' : ArtinLocalAlg Λ k}
    (I : Ideal A'.obj.left) (hI : maximalIdeal A'.obj.left * I = ⊥) :
    @OrderIso (Submodule A'.obj.left I)
      (@Submodule k I _ _ (moduleResidueOfMaximalIdealMulEqBot I hI)) _ _ :=
  @submoduleOrderIsoOfAugmentationSMul Λ _ k _ _ A' I (moduleResidueOfMaximalIdealMulEqBot I hI)
    (smul_moduleResidueOfMaximalIdealMulEqBot I hI)

/-- Explicit `k`-linear isomorphism `RingHom.ker f.hom.left.hom ≃ₗ[k] k` associated to a chosen
nonzero generator `t` of `ker f` when `maximalIdeal A'.obj.left * ker f = ⊥`. -/
noncomputable def kerSmallExtensionLinearEquiv {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hI : maximalIdeal A'.obj.left * RingHom.ker f.hom.left.hom = ⊥)
    {t : A'.obj.left} (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t}) :
    let _ := moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
    RingHom.ker f.hom.left.hom ≃ₗ[k] k :=
  let _ : Module k (RingHom.ker f.hom.left.hom) :=
    moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
  have hsmul := smul_moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
  let tI : RingHom.ker f.hom.left.hom := ⟨t, htker.symm ▸ Ideal.mem_span_singleton_self t⟩
  have htI_ne : tI ≠ 0 := fun h ↦ ht0 (congrArg Subtype.val h)
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (RingHom.ker f.hom.left.hom) tI)
    ⟨fun c₁ c₂ hc ↦ by
      by_contra hne
      have hsub : (c₁ - c₂) • tI = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hc
      have hinv := inv_smul_smul₀ (sub_ne_zero.mpr hne) tI
      rw [hsub, smul_zero] at hinv; exact htI_ne hinv.symm,
     fun y ↦ by
      have hy : y.1 ∈ Ideal.span {t} := htker ▸ y.2
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨A'.augmentation a, (hsmul a tI).trans (Subtype.ext ha)⟩⟩).symm

/-- Inverse evaluation formula for `kerSmallExtensionLinearEquiv`: `c : k` maps to `c • ⟨t, _⟩`. -/
theorem kerSmallExtensionLinearEquiv_def {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hI : maximalIdeal A'.obj.left * RingHom.ker f.hom.left.hom = ⊥)
    {t : A'.obj.left} (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t}) (c : k) :
    (kerSmallExtensionLinearEquiv hI ht0 htker).symm c =
      @SMul.smul k (RingHom.ker f.hom.left.hom)
        (moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI).toSMul c
        ⟨t, htker.symm ▸ Ideal.mem_span_singleton_self t⟩ := rfl

/-- The inverse of `kerSmallExtensionLinearEquiv` sends `A'.augmentation a` to `a * t` in `A'`. -/
@[simp, grind =] theorem kerSmallExtensionLinearEquiv_symm_apply_coe {A' A : ArtinLocalAlg Λ k}
    {f : A' ⟶ A} (hI : maximalIdeal A'.obj.left * RingHom.ker f.hom.left.hom = ⊥)
    {t : A'.obj.left} (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (a : A'.obj.left) :
    ((kerSmallExtensionLinearEquiv hI ht0 htker).symm (A'.augmentation a) : A'.obj.left) =
      a * t :=
  congrArg Subtype.val ((kerSmallExtensionLinearEquiv_def hI ht0 htker (A'.augmentation a)).trans
    (smul_moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI a
      ⟨t, htker.symm ▸ Ideal.mem_span_singleton_self t⟩))

/-- When `f : A' ⟶ A` is surjective and `maximalIdeal A'.obj.left * ker f = ⊥`, `f` is a small
extension iff `ker f` is one-dimensional over `k`. -/
theorem isSmallExtension_iff_nonempty_ker_linearEquiv {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom)
    (hI : maximalIdeal A'.obj.left * RingHom.ker f.hom.left.hom = ⊥) :
    let _ := moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
    IsSmallExtension f ↔ Nonempty (RingHom.ker f.hom.left.hom ≃ₗ[k] k) := by
  let _ : Module k (RingHom.ker f.hom.left.hom) :=
    moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
  have hsmul := smul_moduleResidueOfMaximalIdealMulEqBot (RingHom.ker f.hom.left.hom) hI
  refine ⟨fun hsmall ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨_, t, ht0, htker, _⟩ := (isSmallExtension_iff f).mp hsmall
    exact ⟨kerSmallExtensionLinearEquiv hI ht0 htker⟩
  · let tI : RingHom.ker f.hom.left.hom := e.symm 1
    have ht0 : tI.1 ≠ 0 := fun h0 ↦ one_ne_zero <| (e.apply_symm_apply 1).symm.trans
      ((congrArg e (Subtype.ext h0 : tI = 0)).trans (map_zero e))
    refine (isSmallExtension_iff f).mpr ⟨hf, tI.1, ht0, le_antisymm (fun x hx ↦ ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr tI.2),
      fun m hm ↦ Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul hm tI.2)⟩
    let xI : RingHom.ker f.hom.left.hom := ⟨x, hx⟩
    obtain ⟨a, ha⟩ := A'.augmentation_surjective (e xI)
    have hx_eq : xI = a • tI := by
      rw [← hsmul a tI, ha]
      calc xI = e.symm (e xI • (1 : k)) := by rw [smul_eq_mul, mul_one, e.symm_apply_apply]
        _ = e xI • tI := map_smul e.symm (e xI) 1
    exact Ideal.mem_span_singleton'.mpr ⟨a, (congrArg Subtype.val hx_eq).symm⟩

end SocleResidueModule

section SmallExtensionTFAE
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- For a surjective morphism `f : A' ⟶ A` in `ArtinLocalAlg Λ k`, `f` is a small extension if and
only if `RingHom.ker f.hom.left.hom` is a simple `A'`-module. -/
theorem isSmallExtension_iff_isSimpleModule_ker {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    IsSmallExtension f ↔ IsSimpleModule A'.obj.left (RingHom.ker f.hom.left.hom) := by
  refine ⟨fun hsmall ↦ ?_, fun hsimple ↦ ?_⟩
  · let I := RingHom.ker f.hom.left.hom
    let _ : Module k I := moduleResidueOfMaximalIdealMulEqBot I hsmall.maximalIdeal_mul_ker
    have hsmul := smul_moduleResidueOfMaximalIdealMulEqBot I hsmall.maximalIdeal_mul_ker
    obtain ⟨e⟩ := (isSmallExtension_iff_nonempty_ker_linearEquiv hf hsmall.maximalIdeal_mul_ker).mp
      hsmall
    have : IsSimpleModule k I := Module.length_eq_one_iff.mp (by rw [e.length_eq]; simp)
    let oiso := submoduleOrderIsoOfAugmentationSMul I hsmul
    have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hsmall.ker_ne_bot
    rw [isSimpleModule_iff]
    exact ⟨fun N ↦ (IsSimpleOrder.eq_bot_or_eq_top (oiso N)).imp
      (fun h ↦ oiso.injective (h.trans oiso.map_bot.symm))
      (fun h ↦ oiso.injective (h.trans oiso.map_top.symm))⟩
  · let I : Ideal A'.obj.left := RingHom.ker f.hom.left.hom
    have hatom : IsAtom I := isSimpleModule_iff_isAtom.mp hsimple
    obtain ⟨t, ht_mem, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hatom.1
    have htker : I = Ideal.span {t} :=
      ((hatom.le_iff.mp ((Ideal.span_singleton_le_iff_mem I).mpr ht_mem)).resolve_left
        (Ideal.span_singleton_eq_bot.not.mpr ht0)).symm
    have hmul_le : maximalIdeal A'.obj.left * I ≤ I :=
      Ideal.mul_le.mpr fun m _ _ hx ↦ I.mul_mem_left m hx
    refine ⟨hf, hatom.1, ⟨t, htker⟩,
      (hatom.le_iff.mp hmul_le).resolve_right fun hmul_eq ↦ hatom.1 ?_⟩
    obtain ⟨n, hn⟩ := A'.isNilpotent_maximalIdeal
    have hpow : ∀ m : ℕ, maximalIdeal A'.obj.left ^ m * I = I := fun m ↦ by
      induction m with
      | zero => rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul]
      | succ m ih => rw [pow_succ, mul_assoc, hmul_eq, ih]
    have hbot := hpow n; rwa [hn, Ideal.zero_eq_bot, Ideal.bot_mul, eq_comm] at hbot

/-- For a surjective morphism `f : A' ⟶ A`, `IsSmallExtension f ↔ IsAtom (ker f)`. -/
theorem isSmallExtension_iff_isAtom_ker {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    IsSmallExtension f ↔ IsAtom (RingHom.ker f.hom.left.hom) :=
  (isSmallExtension_iff_isSimpleModule_ker hf).trans isSimpleModule_iff_isAtom

/-- For a surjective `f : A' ⟶ A`, `IsSmallExtension f ↔ artinLength A' = artinLength A + 1`. -/
theorem isSmallExtension_iff_artinLength_eq_add_one {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    IsSmallExtension f ↔ artinLength A' = artinLength A + 1 := by
  rw [isSmallExtension_iff_isSimpleModule_ker hf, ← Module.length_eq_one_iff,
    artinLength_eq_add_ker_of_surjective hf, add_comm]
  exact ⟨fun h ↦ by rw [h], fun h ↦ WithTop.add_left_cancel (artinLength_ne_top A) h⟩

/-- Three-way `List.TFAE` characterization of small extensions among surjective morphisms
`f : A' ⟶ A` in `ArtinLocalAlg Λ k`: `IsSmallExtension f`, simplicity of `ker f`, and
`artinLength A' = artinLength A + 1`. -/
theorem isSmallExtension_tfae_of_surjective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    List.TFAE [IsSmallExtension f, IsSimpleModule A'.obj.left (RingHom.ker f.hom.left.hom),
      artinLength A' = artinLength A + 1] := by
  tfae_have 1 ↔ 2 := isSmallExtension_iff_isSimpleModule_ker hf
  tfae_have 1 ↔ 3 := isSmallExtension_iff_artinLength_eq_add_one hf
  tfae_finish

/-- The kernel of any small extension `f : A' ⟶ A` is a simple `A'`-module. -/
theorem IsSmallExtension.isSimpleModule_ker {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : IsSmallExtension f) : IsSimpleModule A'.obj.left (RingHom.ker f.hom.left.hom) :=
  (isSmallExtension_iff_isSimpleModule_ker hf.surjective).mp hf

/-- The kernel of any small extension `f : A' ⟶ A` is an atom in `Ideal A'.obj.left`. -/
theorem IsSmallExtension.isAtom_ker {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : IsSmallExtension f) : IsAtom (RingHom.ker f.hom.left.hom) :=
  (isSmallExtension_iff_isAtom_ker hf.surjective).mp hf

/-- Every small extension `f : A' ⟶ A` increments `artinLength` by `1`. -/
theorem IsSmallExtension.artinLength_eq_add_one {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : IsSmallExtension f) : artinLength A' = artinLength A + 1 :=
  (isSmallExtension_iff_artinLength_eq_add_one hf.surjective).mp hf

variable (Λ k) in
/-- The dual numbers object `dualNumbers Λ k` (`k[ε]`) has self-module length `2`. -/
@[simp, grind =] theorem artinLength_dualNumbers : artinLength (dualNumbers Λ k) = 2 := by
  rw [(isSmallExtension_toResidue_dualNumbers (Λ := Λ) (k := k)).artinLength_eq_add_one,
    artinLength_residue]; rfl

/-- Precomposing a small extension with a categorical isomorphism yields a small extension. -/
theorem IsSmallExtension.of_isIso_comp {A'' A' A : ArtinLocalAlg Λ k}
    (e : A'' ⟶ A') [IsIso e] {q : A' ⟶ A} (hq : IsSmallExtension q) :
    IsSmallExtension (e ≫ q) := by
  have hsurj : Function.Surjective (e ≫ q).hom.left.hom :=
    hq.surjective.comp (isIso_iff_bijective.mp ‹IsIso e›).2
  rw [isSmallExtension_iff_artinLength_eq_add_one hsurj, artinLength_eq_of_isIso e]
  exact hq.artinLength_eq_add_one

end SmallExtensionTFAE

section PullbackAndShearing
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Small extensions in `ArtinLocalAlg Λ k` are stable under pullback: for any `u : B ⟶ A` and any
small extension `g : A' ⟶ A`, `pullbackFst u g hg.surjective : B ×_A A' ⟶ B` is a small
extension. -/
theorem IsSmallExtension.pullbackFst {B A' A : ArtinLocalAlg Λ k}
    (u : B ⟶ A) {g : A' ⟶ A} (hg : IsSmallExtension g) :
    IsSmallExtension (ArtinLocalAlg.pullbackFst u g hg.surjective) := by
  obtain ⟨hsurj, t, ht0, htker, htmul⟩ := (isSmallExtension_iff g).mp hg
  let P := ArtinLocalAlg.pullback u g hg.surjective
  let p₁ := ArtinLocalAlg.pullbackFst u g hg.surjective
  have hp₁_surj : Function.Surjective p₁.hom.left.hom := fun b ↦
    let ⟨x, hx⟩ := AlgHom.surjective_pullbackFst_of_surjective u.hom.left.hom g.hom.left.hom hsurj b
    ⟨x, (pullbackFst_hom_left_hom_apply u g hg.surjective x).trans hx⟩
  have ht_ker : g.hom.left.hom t = 0 :=
    show t ∈ RingHom.ker g.hom.left.hom from htker.symm ▸ Ideal.mem_span_singleton_self t
  have hmem0t : ((0 : B.obj.left), t) ∈ AlgHom.pullback u.hom.left.hom g.hom.left.hom := by
    change u.hom.left.hom 0 = g.hom.left.hom t; rw [map_zero, ht_ker]
  let tP : P.obj.left := ⟨(0, t), hmem0t⟩
  have htP_ne : tP ≠ 0 := fun h ↦ ht0 (congrArg (fun z : P.obj.left ↦ z.1.2) h)
  have htP_mul : ∀ x ∈ maximalIdeal P.obj.left, x * tP = 0 := fun x hx ↦ by
    have hP_aug := (DFunLike.congr_fun (augmentation_pullback u g hg.surjective) x).trans
      (pullbackAugmentation_apply u g x)
    have hx2_aug := (augmentation_snd_pullback u g x).trans
      (hP_aug.symm.trans (augmentation_eq_zero_iff.mpr hx))
    exact Subtype.ext (Prod.ext (mul_zero x.1.1)
      (htmul x.1.2 (augmentation_eq_zero_iff.mp hx2_aug)))
  refine (isSmallExtension_iff p₁).mpr ⟨hp₁_surj, tP, htP_ne, le_antisymm (fun x hx ↦ ?_) ?_,
    htP_mul⟩
  · have hx1 : x.1.1 = 0 := (pullbackFst_hom_left_hom_apply u g hg.surjective x).symm.trans hx
    have hx2_ker : x.1.2 ∈ RingHom.ker g.hom.left.hom := by
      rw [RingHom.mem_ker]; have hsq : u.hom.left.hom x.1.1 = g.hom.left.hom x.1.2 := x.2
      rw [hx1, map_zero] at hsq; exact hsq.symm
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp (htker ▸ hx2_ker)
    obtain ⟨b, hb⟩ := B.augmentation_surjective (A'.augmentation a')
    obtain ⟨a'', ha''⟩ := hsurj (u.hom.left.hom b)
    have ha''_aug : A'.augmentation a'' = A'.augmentation a' := by
      rw [← augmentation_hom_apply g a'', ha'', augmentation_hom_apply u b, hb]
    have hkill : a'' * t = a' * t := sub_eq_zero.mp <| by
      rw [← sub_mul]
      exact htmul (a'' - a') (augmentation_eq_zero_iff.mp <| by rw [map_sub, ha''_aug, sub_self])
    exact Ideal.mem_span_singleton'.mpr ⟨⟨(b, a''), ha''.symm⟩, Subtype.ext <| Prod.ext
      (by change b * 0 = x.1.1; rw [mul_zero, hx1]) (hkill.trans ha')⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, pullbackFst_hom_left_hom_apply]

private theorem dualSnd_algebraMap (r : Λ) :
    TrivSqZeroExt.snd (R := k) (M := k) (algebraMap Λ (dualNumbers Λ k).obj.left r) = 0 := by
  change (algebraMap Λ k[ε] r).snd = 0
  rw [IsScalarTower.algebraMap_apply Λ k k[ε], TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_inl]

private theorem dualSnd_mul (x y : (dualNumbers Λ k).obj.left) :
    TrivSqZeroExt.snd (R := k) (M := k) (x * y) =
      (dualNumbers Λ k).augmentation x * TrivSqZeroExt.snd (R := k) (M := k) y +
        TrivSqZeroExt.snd (R := k) (M := k) x * (dualNumbers Λ k).augmentation y := by
  let x' : k[ε] := x; let y' : k[ε] := y
  rw [DFunLike.congr_fun augmentation_dualNumbers x, DFunLike.congr_fun augmentation_dualNumbers y]
  change x'.fst • y'.snd + MulOpposite.op y'.fst • x'.snd = x'.fst * y'.snd + x'.snd * y'.fst
  rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

/-- Sheared second-projection morphism `(A' ×_k k[ε]) ⟶ A'` sending `(a', π(a') + c ε)` to
`a' + lift(c) * t`, independent of the chosen augmentation lift `lift(c)` because `𝔪_{A'} t = 0`. -/
noncomputable def smallExtensionShearSnd {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) {t : A'.obj.left} (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k)) ⟶ A' :=
  let liftK : k → A'.obj.left := Function.surjInv A'.augmentation_surjective
  have hlift_aug : ∀ c : k, A'.augmentation (liftK c) = c :=
    Function.surjInv_eq A'.augmentation_surjective
  have hlift_mul : ∀ (a : A'.obj.left) (c : k), A'.augmentation a = c → liftK c * t = a * t :=
    fun a c hac ↦ sub_eq_zero.mp <| by
      rw [← sub_mul]
      exact htmul _ (augmentation_eq_zero_iff.mp <| by rw [map_sub, hlift_aug, hac, sub_self])
  have ht_ker : f.hom.left.hom t = 0 :=
    show t ∈ RingHom.ker f.hom.left.hom from htker.symm ▸ Ideal.mem_span_singleton_self t
  have ht_aug : A'.augmentation t = 0 := by rw [← augmentation_hom_apply f t, ht_ker, map_zero]
  have ht_sq : t * t = 0 := htmul t (augmentation_eq_zero_iff.mp ht_aug)
  let p₁ := (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
    (toResidue_surjective (dualNumbers Λ k))).hom.left.hom
  let p₂ := (pullbackSnd (toResidue A') (toResidue (dualNumbers Λ k))
    (toResidue_surjective (dualNumbers Λ k))).hom.left.hom
  homMk'
    { toFun := fun x ↦ p₁ x + liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ x)) * t
      map_one' := by
        rw [map_one, map_one, show TrivSqZeroExt.snd (R := k) (M := k)
          (1 : (dualNumbers Λ k).obj.left) = 0 from rfl, hlift_mul 0 0 (map_zero _), zero_mul,
          add_zero]
      map_mul' := fun x y ↦ by
        rw [map_mul, map_mul, dualSnd_mul]
        have hx_aug : (dualNumbers Λ k).augmentation (p₂ x) = A'.augmentation (p₁ x) := by
          rw [pullbackFst_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]
          exact augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers Λ k)) x
        have hy_aug : (dualNumbers Λ k).augmentation (p₂ y) = A'.augmentation (p₁ y) := by
          rw [pullbackFst_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]
          exact augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers Λ k)) y
        rw [hx_aug, hy_aug, hlift_mul (p₁ x * liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ y)) +
          liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ x)) * p₁ y) _
          (by rw [map_add, map_mul, map_mul, hlift_aug, hlift_aug])]
        linear_combination -(liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ x)) *
          liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ y))) * ht_sq
      map_zero' := by
        rw [map_zero, map_zero, show TrivSqZeroExt.snd (R := k) (M := k)
          (0 : (dualNumbers Λ k).obj.left) = 0 from rfl, hlift_mul 0 0 (map_zero _), zero_mul,
          add_zero]
      map_add' := fun x y ↦ by
        rw [map_add, map_add, show TrivSqZeroExt.snd (R := k) (M := k) (p₂ x + p₂ y) =
          TrivSqZeroExt.snd (R := k) (M := k) (p₂ x) +
            TrivSqZeroExt.snd (R := k) (M := k) (p₂ y) from rfl]
        have hlin := hlift_mul (liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ x)) +
          liftK (TrivSqZeroExt.snd (R := k) (M := k) (p₂ y))) _
          (by rw [map_add, hlift_aug, hlift_aug])
        rw [hlin, add_mul]; abel
      commutes' := fun r ↦ by
        rw [p₁.commutes, p₂.commutes, dualSnd_algebraMap, hlift_mul 0 0 (map_zero _), zero_mul,
          add_zero] }
    (AlgHom.ext fun x ↦ by
      change A'.augmentation (p₁ x + _ * t) = _
      rw [map_add, map_mul, ht_aug, mul_zero, add_zero, pullbackFst_hom_left_hom_apply]
      exact ((DFunLike.congr_fun (augmentation_pullback (toResidue A')
        (toResidue (dualNumbers Λ k)) (toResidue_surjective _)) x).trans
        (pullbackAugmentation_apply _ _ x)).symm)

/-- Explicit evaluation of `smallExtensionShearSnd`. -/
theorem smallExtensionShearSnd_def {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) {t : A'.obj.left} (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0)
    (x : (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k))).obj.left) :
    (smallExtensionShearSnd f htker htmul).hom.left.hom x =
      x.1.1 + Function.surjInv A'.augmentation_surjective
        (TrivSqZeroExt.snd (R := k) (M := k) x.1.2) * t := by
  refine (DFunLike.congr_fun (homMk'_hom_left_hom _ _) x).trans ?_
  change (pullbackFst _ _ _).hom.left.hom x + Function.surjInv A'.augmentation_surjective
    (TrivSqZeroExt.snd (R := k) (M := k) ((pullbackSnd _ _ _).hom.left.hom x)) * t = _
  rw [pullbackFst_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]

/-- Evaluating `smallExtensionShearSnd` with any explicit lift `A'.augmentation a = c` yields
`x.1.1 + a * t`. -/
theorem smallExtensionShearSnd_apply_of_augmentation_eq {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) {t : A'.obj.left} (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0)
    (x : (ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k))).obj.left)
    {a : A'.obj.left} (ha : A'.augmentation a = TrivSqZeroExt.snd (R := k) (M := k) x.1.2) :
    (smallExtensionShearSnd f htker htmul).hom.left.hom x = x.1.1 + a * t := by
  rw [smallExtensionShearSnd_def]
  have hdiff : Function.surjInv A'.augmentation_surjective
      (TrivSqZeroExt.snd (R := k) (M := k) x.1.2) - a ∈ maximalIdeal A'.obj.left :=
    augmentation_eq_zero_iff.mp <| by
      rw [map_sub, Function.surjInv_eq A'.augmentation_surjective, ha, sub_self]
  have h0 := htmul _ hdiff; rw [sub_mul, sub_eq_zero] at h0; rw [h0]

/-- Commutativity of `smallExtensionShearSnd` with `f : A' ⟶ A`. -/
theorem smallExtensionShearSnd_comp {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) {t : A'.obj.left} (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)) ≫ f =
      smallExtensionShearSnd f htker htmul ≫ f := by
  have ht_ker : f.hom.left.hom t = 0 :=
    show t ∈ RingHom.ker f.hom.left.hom from htker.symm ▸ Ideal.mem_span_singleton_self t
  ext x
  rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
    smallExtensionShearSnd_def, map_add, map_mul, ht_ker, mul_zero, add_zero]

private theorem isIso_shear_lift {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    IsIso ((ArtinLocalAlg.isPullback f f hf.surjective).lift
      (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)))
      (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul)) := by
  rw [isIso_iff_bijective]
  let P₁ := ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
    (toResidue_surjective (dualNumbers Λ k))
  let P₂ := ArtinLocalAlg.pullback f f hf.surjective
  let σ := (ArtinLocalAlg.isPullback f f hf.surjective).lift
    (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k)) _)
    (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul)
  have hσ1 : ∀ x : P₁.obj.left, (σ.hom.left.hom x).1.1 = x.1.1 := fun x ↦ by
    have h := congrArg (fun φ ↦ φ.hom.left.hom x)
      ((ArtinLocalAlg.isPullback f f hf.surjective).lift_fst
        (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k)) _)
        (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul))
    rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
      pullbackFst_hom_left_hom_apply] at h
  have hσ2 : ∀ x : P₁.obj.left, (σ.hom.left.hom x).1.2 =
      x.1.1 + Function.surjInv A'.augmentation_surjective
        (TrivSqZeroExt.snd (R := k) (M := k) x.1.2) * t := fun x ↦ by
    have h := congrArg (fun φ ↦ φ.hom.left.hom x)
      ((ArtinLocalAlg.isPullback f f hf.surjective).lift_snd
        (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k)) _)
        (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul))
    rwa [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply, smallExtensionShearSnd_def] at h
  have hlift_aug := Function.surjInv_eq A'.augmentation_surjective
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have h1 := (hσ1 x).symm.trans ((congrArg (fun u : P₂.obj.left ↦ u.1.1) hxy).trans (hσ1 y))
    have h2 := (hσ2 x).symm.trans ((congrArg (fun u : P₂.obj.left ↦ u.1.2) hxy).trans (hσ2 y))
    rw [h1, add_right_inj] at h2
    have hsub : t * (Function.surjInv A'.augmentation_surjective
          (TrivSqZeroExt.snd (R := k) (M := k) x.1.2) -
        Function.surjInv A'.augmentation_surjective
          (TrivSqZeroExt.snd (R := k) (M := k) y.1.2)) = 0 := by
      rw [mul_comm, sub_mul]; exact sub_eq_zero.mpr h2
    have hsnd_eq : TrivSqZeroExt.snd (R := k) (M := k) x.1.2 =
        TrivSqZeroExt.snd (R := k) (M := k) y.1.2 := by
      by_contra hne
      have hu : IsUnit (Function.surjInv A'.augmentation_surjective
            (TrivSqZeroExt.snd (R := k) (M := k) x.1.2) -
          Function.surjInv A'.augmentation_surjective
            (TrivSqZeroExt.snd (R := k) (M := k) y.1.2)) :=
        isUnit_iff_augmentation_ne_zero.mpr <| by
          rw [map_sub, hlift_aug, hlift_aug]; exact sub_ne_zero.mpr hne
      exact ht0 (hu.mul_left_eq_zero.mp hsub)
    have hfst_eq : (dualNumbers Λ k).augmentation x.1.2 = (dualNumbers Λ k).augmentation y.1.2 := by
      rw [augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers Λ k)) x,
        augmentation_snd_pullback (toResidue A') (toResidue (dualNumbers Λ k)) y, h1]
    exact Subtype.ext <| Prod.ext h1 <| TrivSqZeroExt.ext
      ((DFunLike.congr_fun augmentation_dualNumbers x.1.2).symm.trans
        (hfst_eq.trans (DFunLike.congr_fun augmentation_dualNumbers y.1.2))) hsnd_eq
  · have hz_ker : z.1.2 - z.1.1 ∈ RingHom.ker f.hom.left.hom := by
      rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr z.2.symm
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (htker ▸ hz_ker)
    let w₂ : (dualNumbers Λ k).obj.left :=
      (TrivSqZeroExt.inl (A'.augmentation z.1.1) + TrivSqZeroExt.inr (A'.augmentation a) : k[ε])
    have hw_mem : (z.1.1, w₂) ∈ AlgHom.pullback (toResidue A').hom.left.hom
        (toResidue (dualNumbers Λ k)).hom.left.hom := by
      change (toResidue A').hom.left.hom z.1.1 = (toResidue (dualNumbers Λ k)).hom.left.hom w₂
      rw [toResidue_hom_left_hom, toResidue_hom_left_hom]
      refine ((DFunLike.congr_fun augmentation_dualNumbers w₂).trans ?_).symm
      change (TrivSqZeroExt.inl (A'.augmentation z.1.1) +
        TrivSqZeroExt.inr (A'.augmentation a) : k[ε]).fst = A'.augmentation z.1.1; simp
    let w : P₁.obj.left := ⟨(z.1.1, w₂), hw_mem⟩
    refine ⟨w, Subtype.ext (Prod.ext (hσ1 w) ?_)⟩
    have hw_snd : TrivSqZeroExt.snd (R := k) (M := k) w₂ = A'.augmentation a := by
      change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : k[ε]).snd = _; simp
    have hmul_eq : Function.surjInv A'.augmentation_surjective (A'.augmentation a) * t = a * t :=
      sub_eq_zero.mp <| by
        rw [← sub_mul]
        exact htmul (Function.surjInv A'.augmentation_surjective (A'.augmentation a) - a)
          (augmentation_eq_zero_iff.mp <| by rw [map_sub, hlift_aug, sub_self])
    rw [hσ2 w]
    change z.1.1 + Function.surjInv A'.augmentation_surjective _ * t = z.1.2
    rw [hw_snd, hmul_eq, ha, add_sub_cancel]

/-- Canonical shearing isomorphism `(A' ×_k k[ε]) ≅ (A' ×_A A')` in `ArtinLocalAlg Λ k` attached to
a small extension `f : A' ⟶ A` and chosen generator `t` of `ker f`, sending `(a', π(a') + c ε)` to
`(a', a' + lift(c) * t)`. -/
noncomputable def smallExtensionShearIso {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    ArtinLocalAlg.pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k)) ≅ ArtinLocalAlg.pullback f f hf.surjective :=
  have : IsIso ((ArtinLocalAlg.isPullback f f hf.surjective).lift
      (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)))
      (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul)) :=
    by exact isIso_shear_lift f hf ht0 htker htmul
  asIso ((ArtinLocalAlg.isPullback f f hf.surjective).lift
    (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k)))
    (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul))

/-- Explicit forward morphism of `smallExtensionShearIso`. -/
theorem smallExtensionShearIso_def {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    (smallExtensionShearIso f hf ht0 htker htmul).hom =
      (ArtinLocalAlg.isPullback f f hf.surjective).lift
        (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
          (toResidue_surjective (dualNumbers Λ k)))
        (smallExtensionShearSnd f htker htmul) (smallExtensionShearSnd_comp f htker htmul) := rfl

/-- The shearing isomorphism intertwines the first projections onto `A'`. -/
@[reassoc (attr := simp), grind =] theorem smallExtensionShearIso_hom_comp_fst
    {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left}
    (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    (smallExtensionShearIso f hf ht0 htker htmul).hom ≫ pullbackFst f f hf.surjective =
      pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)) :=
  (ArtinLocalAlg.isPullback f f hf.surjective).lift_fst _ _ _

/-- Second projection of `smallExtensionShearIso.hom`. -/
@[reassoc (attr := simp), grind =] theorem smallExtensionShearIso_hom_comp_snd
    {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left}
    (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    (smallExtensionShearIso f hf ht0 htker htmul).hom ≫ pullbackSnd f f hf.surjective =
      smallExtensionShearSnd f htker htmul :=
  (ArtinLocalAlg.isPullback f f hf.surjective).lift_snd _ _ _

/-- Inverse first-projection compatibility of `smallExtensionShearIso`. -/
@[reassoc (attr := simp), grind =] theorem smallExtensionShearIso_inv_comp_fst
    {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left}
    (ht0 : t ≠ 0) (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0) :
    (smallExtensionShearIso f hf ht0 htker htmul).inv ≫
      pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)) = pullbackFst f f hf.surjective := by
  rw [Iso.inv_comp_eq, smallExtensionShearIso_hom_comp_fst]

/-- The shearing isomorphism sends the dual-number zero-section lift
`(𝟙 A', toResidue A' ≫ fromResidueDualNumbers Λ k)` into `A' ×_k k[ε]` to the diagonal lift
`(𝟙 A', 𝟙 A')` into `A' ×_A A'`. -/
theorem smallExtensionShearIso_zeroSection_comp_hom {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (hf : IsSmallExtension f) {t : A'.obj.left} (ht0 : t ≠ 0)
    (htker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (htmul : ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0)
    (hcomm : 𝟙 A' ≫ toResidue A' =
      (toResidue A' ≫ fromResidueDualNumbers Λ k) ≫ toResidue (dualNumbers Λ k) := by
        rw [Category.id_comp, Category.assoc, fromResidueDualNumbers_comp_toResidue,
          Category.comp_id]) :
    (ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective (dualNumbers Λ k))).lift
      (𝟙 A') (toResidue A' ≫ fromResidueDualNumbers Λ k) hcomm ≫
      (smallExtensionShearIso f hf ht0 htker htmul).hom =
      (ArtinLocalAlg.isPullback f f hf.surjective).lift (𝟙 A') (𝟙 A') rfl := by
  let P_dual := ArtinLocalAlg.isPullback (toResidue A') (toResidue (dualNumbers Λ k))
    (toResidue_surjective (dualNumbers Λ k))
  let P_self := ArtinLocalAlg.isPullback f f hf.surjective
  refine P_self.hom_ext
    (by rw [Category.assoc, smallExtensionShearIso_hom_comp_fst, P_dual.lift_fst, P_self.lift_fst])
    ?_
  rw [Category.assoc, smallExtensionShearIso_hom_comp_snd, P_self.lift_snd]; ext a'
  rw [comp_hom_left_hom_apply, smallExtensionShearSnd_def]
  have h1 := congrArg (fun φ ↦ φ.hom.left.hom a')
    (P_dual.lift_fst (𝟙 A') (toResidue A' ≫ fromResidueDualNumbers Λ k) hcomm)
  have h2 := congrArg (fun φ ↦ φ.hom.left.hom a')
    (P_dual.lift_snd (𝟙 A') (toResidue A' ≫ fromResidueDualNumbers Λ k) hcomm)
  rw [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at h1
  rw [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at h2
  have hsnd0 : TrivSqZeroExt.snd (R := k) (M := k)
      ((toResidue A' ≫ fromResidueDualNumbers Λ k).hom.left.hom a') = 0 := by
    rw [comp_hom_left_hom_apply, fromResidueDualNumbers_hom_left_hom_apply]; rfl
  have h0 : Function.surjInv A'.augmentation_surjective 0 * t = 0 :=
    htmul _ (augmentation_eq_zero_iff.mp (Function.surjInv_eq A'.augmentation_surjective 0))
  rw [h1, h2, hsnd0, h0, add_zero]

end PullbackAndShearing

section Factorization
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Single-step small-extension factorization: every
surjective morphism `f : A' ⟶ A` in `ArtinLocalAlg Λ k` with `RingHom.ker f.hom.left.hom ≠ ⊥`
factors as `f = q ≫ h` where `q : A' ⟶ B` is a small extension, `h : B ⟶ A` is surjective, and
`artinLength A' = artinLength B + 1`. -/
theorem exists_smallExtension_factorization_step {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) (hker : RingHom.ker f.hom.left.hom ≠ ⊥) :
    ∃ (B : ArtinLocalAlg Λ k) (q : A' ⟶ B) (h : B ⟶ A),
      IsSmallExtension q ∧ Function.Surjective h.hom.left.hom ∧
        q ≫ h = f ∧ artinLength A' = artinLength B + 1 := by
  obtain ⟨J, hJ_atom, hJ_le⟩ :=
    (eq_bot_or_exists_atom_le (RingHom.ker f.hom.left.hom)).resolve_left hker
  have hJ_max : J ≤ maximalIdeal A'.obj.left := hJ_le.trans (ker_hom_le_maximalIdeal f)
  have hJ_ne : J ≠ ⊤ := fun htop ↦
    (maximalIdeal.isMaximal A'.obj.left).ne_top (top_unique (htop ▸ hJ_max))
  have : Nontrivial (A'.obj.left ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
  have : IsLocalRing (A'.obj.left ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let B : ArtinLocalAlg Λ k := mk' (A'.obj.left ⧸ J)
    (Ideal.Quotient.liftₐ J A'.augmentation fun _ ha ↦ augmentation_eq_zero_iff.mpr (hJ_max ha))
    fun c ↦ let ⟨a, ha⟩ := A'.augmentation_surjective c; ⟨Ideal.Quotient.mk J a, ha⟩
  have hB_aug : ∀ a : A'.obj.left, B.augmentation (Ideal.Quotient.mk J a) = A'.augmentation a :=
    fun a ↦ DFunLike.congr_fun (augmentation_mk' (A'.obj.left ⧸ J) _ _) (Ideal.Quotient.mk J a)
  let q : A' ⟶ B := homMk' (A := A') (B := B) (Ideal.Quotient.mkₐ Λ J) (AlgHom.ext hB_aug)
  have hq_eq : q.hom.left.hom = Ideal.Quotient.mkₐ Λ J := homMk'_hom_left_hom _ _
  have hq_surj : Function.Surjective q.hom.left.hom := by
    rw [hq_eq]; exact Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker q.hom.left.hom = J := by rw [hq_eq]; exact Ideal.mk_ker
  have hq_small : IsSmallExtension q :=
    (isSmallExtension_iff_isAtom_ker hq_surj).mpr (hq_ker ▸ hJ_atom)
  let h_alg : B.obj.left →ₐ[Λ] A.obj.left :=
    Ideal.Quotient.liftₐ J f.hom.left.hom fun _ ha ↦ hJ_le ha
  let h : B ⟶ A := homMk' (A := B) (B := A) h_alg <| AlgHom.ext <| Quot.ind fun a ↦
    (augmentation_hom_apply f a).trans (hB_aug a).symm
  have hh_eq : h.hom.left.hom = h_alg := homMk'_hom_left_hom _ _
  refine ⟨B, q, h, hq_small, fun y ↦ ?_, ?_, hq_small.artinLength_eq_add_one⟩
  · obtain ⟨a, rfl⟩ := hf y; refine ⟨Ideal.Quotient.mk J a, ?_⟩; rw [hh_eq]; rfl
  · ext a; rw [comp_hom_left_hom_apply, hq_eq, hh_eq]; rfl

/-- The *small-extension closure* on `ArtinLocalAlg Λ k`: the smallest class of morphisms
containing all categorical isomorphisms, containing all small extensions, and closed under
composition. -/
inductive SmallExtensionClosure : MorphismProperty (ArtinLocalAlg Λ k)
  /-- Every categorical isomorphism belongs to `SmallExtensionClosure`. -/
  | of_isIso {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) [IsIso f] : SmallExtensionClosure f
  /-- Every small extension belongs to `SmallExtensionClosure`. -/
  | of_isSmallExtension {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} (hf : IsSmallExtension f) :
      SmallExtensionClosure f
  /-- `SmallExtensionClosure` is closed under composition. -/
  | comp {A'' A' A : ArtinLocalAlg Λ k} {f : A'' ⟶ A'} {g : A' ⟶ A}
      (hf : SmallExtensionClosure f) (hg : SmallExtensionClosure g) :
      SmallExtensionClosure (f ≫ g)

/-- `SmallExtensionClosure` contains all identity morphisms. -/
instance instContainsIdentitiesSmallExtensionClosure :
    (SmallExtensionClosure (Λ := Λ) (k := k)).ContainsIdentities := ⟨fun A ↦ .of_isIso (𝟙 A)⟩

/-- `SmallExtensionClosure` is closed under categorical composition. -/
instance instIsStableUnderCompositionSmallExtensionClosure :
    (SmallExtensionClosure (Λ := Λ) (k := k)).IsStableUnderComposition := ⟨fun _ _ ↦ .comp⟩

/-- `SmallExtensionClosure` is multiplicative. -/
instance instIsMultiplicativeSmallExtensionClosure :
    (SmallExtensionClosure (Λ := Λ) (k := k)).IsMultiplicative where

/-- Explicit `n`-step small-extension factorization of a morphism `f : A' ⟶ A` in
`ArtinLocalAlg Λ k`, consisting either of an initial isomorphism `e : A' ≅ A` (`n = 0`) or of a
small extension `q : A' ⟶ B` followed by an `n`-step factorization of `h : B ⟶ A`
(`n + 1` steps). -/
inductive SmallExtensionFactorization :
    ∀ {A' A : ArtinLocalAlg Λ k}, (A' ⟶ A) → ℕ → Type (max u (v + 1))
  /-- A `0`-step factorization given by a categorical isomorphism `e : A' ≅ A`. -/
  | ofIso {A' A : ArtinLocalAlg Λ k} (e : A' ≅ A) : SmallExtensionFactorization e.hom 0
  /-- An `(n + 1)`-step factorization starting with a small extension `q : A' ⟶ B`. -/
  | step {A' B A : ArtinLocalAlg Λ k} {q : A' ⟶ B} {h : B ⟶ A} {n : ℕ}
      (hq : IsSmallExtension q) (tail : SmallExtensionFactorization h n) :
      SmallExtensionFactorization (q ≫ h) (n + 1)

/-- Precomposing an `n`-step `SmallExtensionFactorization` with an isomorphism `e : A'' ≅ A'`. -/
def SmallExtensionFactorization.precompIso :
    ∀ {A'' A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} {n : ℕ} (e : A'' ≅ A'),
      SmallExtensionFactorization f n → SmallExtensionFactorization (e.hom ≫ f) n
  | _, _, _, _, 0, e, .ofIso e' => .ofIso (e ≪≫ e')
  | _, _, _, _, _ + 1, e, .step (q := q) (h := h) hq tail =>
      (Category.assoc e.hom q h) ▸ .step (IsSmallExtension.of_isIso_comp e.hom hq) tail

/-- Every `SmallExtensionFactorization f n` witnesses `SmallExtensionClosure f`. -/
theorem SmallExtensionFactorization.toClosure :
    ∀ {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} {n : ℕ},
      SmallExtensionFactorization f n → SmallExtensionClosure f
  | _, _, _, 0, .ofIso e => .of_isIso e.hom
  | _, _, _, _ + 1, .step hq tail => .comp (.of_isSmallExtension hq) tail.toClosure

/-- Any `SmallExtensionFactorization f n` gives `(n : ℕ∞) + artinLength A = artinLength A'`. -/
theorem SmallExtensionFactorization.add_artinLength :
    ∀ {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} {n : ℕ},
      SmallExtensionFactorization f n → (n : ℕ∞) + artinLength A = artinLength A'
  | _, _, _, 0, .ofIso e => by rw [Nat.cast_zero, zero_add, artinLength_eq_of_isIso e.hom]
  | _, _, _, n + 1, .step hq tail => by
      rw [hq.artinLength_eq_add_one, ← tail.add_artinLength, Nat.cast_add, Nat.cast_one]; abel

/-- Every morphism in `SmallExtensionClosure` has a surjective underlying homomorphism. -/
theorem SmallExtensionClosure.surjective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : SmallExtensionClosure f) : Function.Surjective f.hom.left.hom := by
  induction hf with
  | of_isIso g => exact (isIso_iff_bijective.mp ‹IsIso g›).2
  | of_isSmallExtension hg => exact hg.surjective
  | comp _ _ ih₁ ih₂ => exact ih₂.comp ih₁

private theorem exists_factorization_of_artinLength_eq :
    ∀ (n : ℕ) {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}, Function.Surjective f.hom.left.hom →
      (n : ℕ∞) + artinLength A = artinLength A' → Nonempty (SmallExtensionFactorization f n)
  | 0, _, _, f, hf, hlen => by
      rw [Nat.cast_zero, zero_add] at hlen
      have : IsIso f := isIso_of_surjective_of_artinLength_eq hf hlen.symm
      exact ⟨.ofIso (asIso f)⟩
  | n + 1, A', A, f, hf, hlen => by
      have hker_ne : RingHom.ker f.hom.left.hom ≠ ⊥ := fun hbot ↦ by
        have h1 := artinLength_eq_add_ker_of_surjective hf
        rw [hbot, Module.length_bot, zero_add] at h1; rw [h1, add_comm] at hlen
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          (WithTop.add_left_cancel (artinLength_ne_top A) (hlen.trans (add_zero _).symm))
      obtain ⟨B, q, h, hq, hh, rfl, hlenB⟩ := exists_smallExtension_factorization_step hf hker_ne
      have hlen_h : (n : ℕ∞) + artinLength A = artinLength B := by
        refine WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤) ?_
        calc (n : ℕ∞) + artinLength A + 1 = ((n + 1 : ℕ) : ℕ∞) + artinLength A := by
              rw [Nat.cast_add, Nat.cast_one]; abel
          _ = artinLength A' := hlen
          _ = artinLength B + 1 := hlenB
      obtain ⟨facB⟩ := exists_factorization_of_artinLength_eq n hh hlen_h
      exact ⟨.step hq facB⟩

/-- Finite small-extension factorization theorem:
every surjective morphism `f : A' ⟶ A` in `ArtinLocalAlg Λ k` admits an `n`-step
`SmallExtensionFactorization` with `(n : ℕ∞) + artinLength A = artinLength A'`. -/
theorem exists_smallExtensionFactorization_of_surjective {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    ∃ n : ℕ, (n : ℕ∞) + artinLength A = artinLength A' ∧
      Nonempty (SmallExtensionFactorization f n) := by
  obtain ⟨mA', hmA'⟩ := ENat.ne_top_iff_exists.mp (artinLength_ne_top A')
  obtain ⟨mA, hmA⟩ := ENat.ne_top_iff_exists.mp (artinLength_ne_top A)
  have hle : mA ≤ mA' := by
    have h := artinLength_le_of_surjective hf; rwa [← hmA, ← hmA', Nat.cast_le] at h
  have hlen : ((mA' - mA : ℕ) : ℕ∞) + artinLength A = artinLength A' := by
    rw [← hmA, ← hmA', ← Nat.cast_add, Nat.sub_add_cancel hle]
  exact ⟨mA' - mA, hlen, exists_factorization_of_artinLength_eq (mA' - mA) hf hlen⟩

/-- Equivalence between `SmallExtensionClosure f` and existence of a finite
`SmallExtensionFactorization f n`. -/
theorem smallExtensionClosure_iff_nonempty_factorization {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) :
    SmallExtensionClosure f ↔ ∃ n : ℕ, Nonempty (SmallExtensionFactorization f n) :=
  ⟨fun hf ↦ let ⟨n, _, hfac⟩ := exists_smallExtensionFactorization_of_surjective hf.surjective
    ⟨n, hfac⟩, fun ⟨_, ⟨fac⟩⟩ ↦ fac.toClosure⟩

/-- Characterization of `SmallExtensionClosure`: a
morphism `f : A' ⟶ A` belongs to `SmallExtensionClosure` iff its underlying map is surjective. -/
@[simp, grind =] theorem smallExtensionClosure_iff_surjective {A' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) : SmallExtensionClosure f ↔ Function.Surjective f.hom.left.hom :=
  ⟨SmallExtensionClosure.surjective,
   fun hf ↦ let ⟨_, _, ⟨fac⟩⟩ := exists_smallExtensionFactorization_of_surjective hf; fac.toClosure⟩

/-- Induction principle for surjective morphisms in `ArtinLocalAlg Λ k`: any property of morphisms
containing all isomorphisms and all small extensions and closed under composition holds for every
surjective morphism. -/
theorem of_surjective_of_isIso_of_isSmallExtension
    (P : ∀ {X Y : ArtinLocalAlg Λ k}, (X ⟶ Y) → Prop)
    (hIso : ∀ {X Y : ArtinLocalAlg Λ k} (e : X ⟶ Y) [IsIso e], P e)
    (hSmall : ∀ {X Y : ArtinLocalAlg Λ k} {q : X ⟶ Y}, IsSmallExtension q → P q)
    (hComp : ∀ {X Y Z : ArtinLocalAlg Λ k} {f : X ⟶ Y} {g : Y ⟶ Z}, P f → P g → P (f ≫ g))
    {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} (hf : Function.Surjective f.hom.left.hom) : P f := by
  have hclos : SmallExtensionClosure f := (smallExtensionClosure_iff_surjective f).mpr hf
  clear hf
  induction hclos with
  | of_isIso e => exact hIso e
  | of_isSmallExtension hq => exact hSmall hq
  | comp _ _ ih₁ ih₂ => exact hComp ih₁ ih₂

/-- `MorphismProperty` form of small-extension induction on surjective morphisms. -/
theorem morphismProperty_le_of_surjective (W : MorphismProperty (ArtinLocalAlg Λ k))
    [W.IsStableUnderComposition]
    (hIso : ∀ {X Y : ArtinLocalAlg Λ k} (e : X ⟶ Y) [IsIso e], W e)
    (hSmall : ∀ {X Y : ArtinLocalAlg Λ k} {q : X ⟶ Y}, IsSmallExtension q → W q)
    {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A} (hf : Function.Surjective f.hom.left.hom) : W f :=
  of_surjective_of_isIso_of_isSmallExtension (fun g ↦ W g) hIso hSmall
    (fun hf₁ hf₂ ↦ W.comp_mem _ _ hf₁ hf₂) hf

end Factorization

section Witnesses
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Positive `[Nontrivial]` witness: `toResidue (dualNumbers Λ k)` belongs to
`SmallExtensionClosure` and is a single small extension (`artinLength = 2`). -/
theorem smallExtensionClosure_toResidue_dualNumbers :
    SmallExtensionClosure (toResidue (dualNumbers Λ k)) :=
  SmallExtensionClosure.of_isSmallExtension isSmallExtension_toResidue_dualNumbers

/-- Negative `[Nontrivial]` witness: the surjective
augmentation `toResidue (cubeAlg Λ k) : k[X] ⧸ (X ^ 3) ⟶ k` is NOT a single small extension. -/
theorem not_isSmallExtension_toResidue_cubeAlg :
    ¬ IsSmallExtension (toResidue (cubeAlg Λ k)) := by
  rw [isSmallExtension_iff_artinLength_eq_add_one (toResidue_surjective (cubeAlg Λ k)),
    artinLength_cubeAlg, artinLength_residue]; decide

/-- Active `[Nontrivial]` witness separating `SmallExtensionClosure` from `IsSmallExtension`:
`toResidue (cubeAlg Λ k)` belongs to `SmallExtensionClosure` yet is not a small extension. -/
theorem smallExtensionClosure_toResidue_cubeAlg :
    SmallExtensionClosure (toResidue (cubeAlg Λ k)) :=
  (smallExtensionClosure_iff_surjective _).mpr (toResidue_surjective (cubeAlg Λ k))

variable (Λ k) in
/-- Canonical quotient morphism `cubeAlg Λ k ⟶ dualNumbers Λ k` (`k[X] ⧸ (X ^ 3) ⟶ k[ε]`). -/
noncomputable def cubeAlgToDualNumbers : cubeAlg Λ k ⟶ dualNumbers Λ k :=
  let φk : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])
  homMk' (A := cubeAlg Λ k) (B := dualNumbers Λ k) (φk.restrictScalars Λ) <| AlgHom.ext fun x ↦ by
    let ψ₁ : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →+* k :=
      (fstHom k k k).toRingHom.comp φk.toRingHom
    let ψ₂ : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →+* k := (cubeAlg Λ k).augmentation.toRingHom
    have heq : ψ₁ = ψ₂ := by
      apply AdjoinRoot.ringHom_ext
      · ext c
        change fst (φk (AdjoinRoot.of _ c)) =
          (cubeAlg Λ k).augmentation (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c)
        rw [AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl,
          fst_inl, augmentation_cubeAlg_of]
      · change fst (φk (AdjoinRoot.root _)) =
          (cubeAlg Λ k).augmentation (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3))
        rw [AdjoinRoot.liftAlgHom_root, fst_eps, augmentation_cubeAlg_root]
    exact (DFunLike.congr_fun augmentation_dualNumbers (φk x)).trans (DFunLike.congr_fun heq x)

variable (Λ k) in
/-- Explicit definition of `cubeAlgToDualNumbers`. -/
theorem cubeAlgToDualNumbers_def :
    (cubeAlgToDualNumbers Λ k).hom.left.hom =
      (AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
        (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps,
          zero_mul])).restrictScalars Λ :=
  homMk'_hom_left_hom (A := cubeAlg Λ k) (B := dualNumbers Λ k) _ _

/-- Surjectivity of `cubeAlgToDualNumbers Λ k`. -/
theorem cubeAlgToDualNumbers_surjective :
    Function.Surjective (cubeAlgToDualNumbers Λ k).hom.left.hom := fun z ↦ by
  let z' : k[ε] := z
  let x : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) :=
    AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) z'.fst +
      AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) z'.snd *
        AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  let φk : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])
  refine ⟨(x : (cubeAlg Λ k).obj.left),
    (DFunLike.congr_fun (cubeAlgToDualNumbers_def Λ k) x).trans ?_⟩
  change φk (AdjoinRoot.of _ z'.fst + AdjoinRoot.of _ z'.snd * AdjoinRoot.root _) = z'
  rw [map_add, map_mul, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_of,
    AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply, Algebra.ofId_apply,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_eq_smul, ← DualNumber.inr_eq_smul_eps,
    TrivSqZeroExt.inl_fst_add_inr_snd_eq]

/-- `cubeAlgToDualNumbers Λ k : k[X] ⧸ (X ^ 3) ⟶ k[ε]` is a small extension in
`ArtinLocalAlg Λ k`. -/
theorem isSmallExtension_cubeAlgToDualNumbers :
    IsSmallExtension (cubeAlgToDualNumbers Λ k) := by
  rw [isSmallExtension_iff_artinLength_eq_add_one cubeAlgToDualNumbers_surjective,
    artinLength_cubeAlg, artinLength_dualNumbers]; rfl

/-- Composing `cubeAlgToDualNumbers Λ k` with `toResidue (dualNumbers Λ k)` recovers
`toResidue (cubeAlg Λ k)`. -/
@[simp, grind =] theorem cubeAlgToDualNumbers_comp_toResidue :
    cubeAlgToDualNumbers Λ k ≫ toResidue (dualNumbers Λ k) = toResidue (cubeAlg Λ k) :=
  eq_toResidue _

variable (Λ k) in
/-- Explicit `2`-step `SmallExtensionFactorization` of `toResidue (cubeAlg Λ k)` into
`cubeAlg Λ k ⟶ dualNumbers Λ k ⟶ residue Λ k`. -/
noncomputable def cubeAlgFactorization : SmallExtensionFactorization (toResidue (cubeAlg Λ k)) 2 :=
  (show cubeAlgToDualNumbers Λ k ≫ toResidue (dualNumbers Λ k) ≫ (Iso.refl (residue Λ k)).hom =
      toResidue (cubeAlg Λ k) by
    rw [Iso.refl_hom, Category.comp_id, cubeAlgToDualNumbers_comp_toResidue]) ▸
    .step isSmallExtension_cubeAlgToDualNumbers
      (.step isSmallExtension_toResidue_dualNumbers (.ofIso (Iso.refl (residue Λ k))))

end Witnesses

end TauCeti.Deformation.ArtinLocalAlg
