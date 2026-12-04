module

public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.AffineEquivalence
public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.CoherentMonoidal
public import TauCeti.Examples.AlgebraicGeometry.AdicThickeningSystem

/-!
# Scalar Multiplication and Failure of Levelwise Kernels on `Spf A`

For any adic ring `A` and coherent formal module `M` on `Spf A`, each `a : A.carrier` induces a
natural endomorphism `smulHom M a : M ⟶ M` acting at level `n` by
`Scheme.Modules.globalSectionsSmul` through `A → A ⧸ A.ideal ^ (n + 1)`. When `A.carrier` is
Noetherian, `formalizationSelfIsoUnit A` identifies the formalization of the rank-one free
`A`-module `A` with `𝟙_ (CoherentFormalModule (Spf A))`, intertwining `LinearMap.lsmul` with
`smulUnitHom A ϖ`.

Consequently, for any nonzerodivisor `ϖ ∈ A.ideal` with nontrivial `A ⧸ A.ideal`, `smulUnitHom A ϖ`
is a monomorphism in `CoherentFormalModule (Spf A)` with zero categorical kernel, whereas its
level-`0` component vanishes with nonzero sheaf kernel isomorphic to
`(𝟙_ (CoherentFormalModule (Spf A))).obj 0`; when `A.ideal = Ideal.span {ϖ}` is principal, the
levelwise sheaf kernel is nonzero at every level `n : ℕ`. Multiplication by `p` on `Spf ℤ_[p]`
provides a concrete witness.

## Main declarations
- `AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule`:
  - `smulHom`, `smulHom_app`, `smulHom_app_eq_quotient`, `smulHom_zero`, `smulHom_one`,
    `smulHom_add`, `smulHom_mul`, `smulHom_naturality`, `smulUnitHom`, `smulUnitHom_def`,
    `smulUnitHom_app`;
  - `formalizationSelfIsoUnit`, `formalizationSelfIsoUnit_hom_app`,
    `formalizationSelfIsoUnit_inv_app`, `formalizationFunctor_map_lsmul`,
    `formalizationFunctor_map_lsmul_comp_formalizationSelfIsoUnit`;
  - `mono_smulUnitHom`, `isZero_kernel_smulUnitHom`;
  - `smulUnitHom_app_zero`, `kernelSmulUnitHomAppZeroIso`, `kernelSmulUnitHomAppZeroIso_hom`,
    `not_isZero_kernel_smulUnitHom_app_zero`, `not_isZero_kernel_smulUnitHom_app`;
  - `mono_smulUnitHom_padicInt`, `isZero_kernel_smulUnitHom_padicInt`,
    `not_isZero_kernel_smulUnitHom_padicInt_app`.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem
open TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

universe u

namespace AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

local notation:max f "^*" => Scheme.Modules.pullback f

private lemma presheaf_map_top_leTop {X : Scheme.{u}} (c : Γ(X, ⊤)) :
    X.presheaf.map (⊤ : X.Opens).leTop.op c = c := by
  have hid : (⊤ : X.Opens).leTop = 𝟙 ⊤ := rfl
  rw [hid, op_id, CategoryTheory.Functor.map_id]; rfl

private noncomputable abbrev toSpecApp (A : AdicRing.{u}) (n : ℕ) :
    (Spf A).X n ⟶ Spec (CommRingCat.of A.carrier) := (Spf.toSpec A).app n

/-! ### Part 1: Scalar multiplication on coherent formal modules on `Spf A` -/

section ScalarMultiplication

variable {A : AdicRing.{u}}

/-- Scalar multiplication by `a : A.carrier` on a coherent formal module `M` on `Spf A`, acting at
each level `n` by `Scheme.Modules.globalSectionsSmul` through `Spf.toSpec A`. -/
noncomputable def smulHom (M : CoherentFormalModule (Spf A)) (a : A.carrier) : M ⟶ M where
  app n := Scheme.Modules.globalSectionsSmul (M.obj n)
    (((Spf.toSpec A).app n).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv a))
  naturality n := by
    have hcomp : (Spf A).ι n ≫ toSpecApp A (n + 1) = toSpecApp A n :=
      ((Spf.toSpec A).naturality n).trans (Category.comp_id _)
    let r : Γ(Spec (CommRingCat.of A.carrier), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv a
    have htop : ((Spf A).ι n).appTop ((toSpecApp A (n + 1)).appTop r) = (toSpecApp A n).appTop r :=
      by rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hcomp]
    change ((Spf A).ι n)^*.map
        (Scheme.Modules.globalSectionsSmul (M.obj (n + 1)) ((toSpecApp A (n + 1)).appTop r)) ≫
        (M.transitionIso n).hom =
      (M.transitionIso n).hom ≫
        Scheme.Modules.globalSectionsSmul (M.obj n) ((toSpecApp A n).appTop r)
    rw [Scheme.Modules.pullback_map_globalSectionsSmul, htop,
      Scheme.Modules.globalSectionsSmul_naturality]

/-- Explicit levelwise formula for `smulHom`. -/
@[simp, grind =] theorem smulHom_app (M : CoherentFormalModule (Spf A)) (a : A.carrier) (n : ℕ) :
    (smulHom M a).app n = Scheme.Modules.globalSectionsSmul (M.obj n)
      (((Spf.toSpec A).app n).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv a)) := by
  rw [smulHom]

private lemma smulHom_app_toSpecApp (M : CoherentFormalModule (Spf A)) (a : A.carrier) (n : ℕ) :
    (smulHom M a).app n = Scheme.Modules.globalSectionsSmul (M.obj n)
      ((toSpecApp A n).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv a)) :=
  smulHom_app M a n

/-- At level `n`, `smulHom M a` acts by the image of `a` in `A.carrier ⧸ A.ideal ^ (n + 1)` via
`Scheme.ΓSpecIso`. -/
theorem smulHom_app_eq_quotient (M : CoherentFormalModule (Spf A)) (a : A.carrier) (n : ℕ) :
    (smulHom M a).app n = Scheme.Modules.globalSectionsSmul (M.obj n)
      ((Scheme.ΓSpecIso (CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).inv
        (Ideal.Quotient.mk (A.ideal ^ (n + 1)) a)) := by
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk (A.ideal ^ (n + 1))))) a
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply] at h
  rw [smulHom_app, Spf.toSpec_app, h]; rfl

@[simp] theorem smulHom_zero (M : CoherentFormalModule (Spf A)) :
    smulHom M (0 : A.carrier) = 0 := hom_ext fun n ↦ by
  simp only [smulHom_app_toSpecApp, zero_app, map_zero, Scheme.Modules.globalSectionsSmul_zero]

@[simp] theorem smulHom_one (M : CoherentFormalModule (Spf A)) :
    smulHom M (1 : A.carrier) = 𝟙 M := hom_ext fun n ↦ by
  simp only [smulHom_app_toSpecApp, CoherentFormalModule.id_app, map_one,
    Scheme.Modules.globalSectionsSmul_one]

@[simp] theorem smulHom_add (M : CoherentFormalModule (Spf A)) (a b : A.carrier) :
    smulHom M (a + b) = smulHom M a + smulHom M b := hom_ext fun n ↦ by
  simp only [smulHom_app_toSpecApp, add_app, map_add, Scheme.Modules.globalSectionsSmul_add]

@[simp] theorem smulHom_mul (M : CoherentFormalModule (Spf A)) (a b : A.carrier) :
    smulHom M (a * b) = smulHom M b ≫ smulHom M a := hom_ext fun n ↦ by
  simp only [smulHom_app_toSpecApp, CoherentFormalModule.comp_app, map_mul,
    Scheme.Modules.globalSectionsSmul_mul]

/-- Scalar multiplication on coherent formal modules on `Spf A` is natural in the module. -/
@[reassoc] theorem smulHom_naturality {M N : CoherentFormalModule (Spf A)} (f : M ⟶ N)
    (a : A.carrier) : smulHom M a ≫ f = f ≫ smulHom N a := hom_ext fun n ↦ by
  simp only [CoherentFormalModule.comp_app, smulHom_app]
  exact Scheme.Modules.globalSectionsSmul_naturality (f.app n) _

end ScalarMultiplication

section SmulUnit

variable (A : AdicRing.{u})

/-- Scalar multiplication by `ϖ : A.carrier` on the structure formal module
`𝟙_ (CoherentFormalModule (Spf A))`. -/
noncomputable def smulUnitHom (ϖ : A.carrier) :
    𝟙_ (CoherentFormalModule (Spf A)) ⟶ 𝟙_ (CoherentFormalModule (Spf A)) :=
  smulHom (𝟙_ (CoherentFormalModule (Spf A))) ϖ

/-- Explicit unfolding of `smulUnitHom`. -/
theorem smulUnitHom_def (ϖ : A.carrier) :
    smulUnitHom A ϖ = smulHom (𝟙_ (CoherentFormalModule (Spf A))) ϖ := by rw [smulUnitHom]

@[simp, grind =] theorem smulUnitHom_app (ϖ : A.carrier) (n : ℕ) :
    (smulUnitHom A ϖ).app n = Scheme.Modules.globalSectionsSmul (𝟙_ ((Spf A).X n).Modules)
      (((Spf.toSpec A).app n).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv ϖ)) := by
  rw [smulUnitHom_def, smulHom_app]; rfl

end SmulUnit

/-! ### Part 2: Identification of the formalization of `A` with the monoidal unit -/

section FormalizationSelf

private lemma tilde_map_lsmul {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (r : R) :
    tilde.map (ModuleCat.ofHom (X := M) (Y := M) (LinearMap.lsmul R M r)) =
      Scheme.Modules.globalSectionsSmul (tilde M) ((Scheme.ΓSpecIso R).inv r) := by
  refine tilde_hom_ext fun m ↦ ?_
  have hmap := tilde_map_val_app_toOpen
    (ModuleCat.ofHom (X := M) (Y := M) (LinearMap.lsmul R M r)) ⊤ m
  have hlin : tilde.toOpen M ⊤ (r • m) = r • tilde.toOpen M ⊤ m :=
    (tilde.toOpen M ⊤).hom.map_smul r m
  let s : (tilde M).val.obj (.op ⊤) := tilde.toOpen M ⊤ m
  let c : (Spec R).ringCatSheaf.obj.obj (.op ⊤) := (Scheme.ΓSpecIso R).inv r
  have hact : r • tilde.toOpen M ⊤ m = c • s := by
    have hmap' : ((Spec R).ringCatSheaf.obj.map
        ((initialOpOfTerminal isTerminalTop).to (.op ⊤))).hom = RingHom.id _ := by
      rw [IsInitial.to_self, CategoryTheory.Functor.map_id]; rfl
    exact congrArg (fun f : _ →+* _ ↦ f ((Scheme.ΓSpecIso R).inv.hom r) • s) hmap'
  have hR : (Scheme.Modules.globalSectionsSmul (tilde M) ((Scheme.ΓSpecIso R).inv r)).app ⊤ s =
      c • s := by
    rw [Scheme.Modules.globalSectionsSmul_app, presheaf_map_top_leTop]; rfl
  exact hmap.trans (hlin.trans (hact.trans hR.symm))

variable (A : AdicRing.{u}) [IsNoetherianRing A.carrier]

private noncomputable def ofSchemeTildeSelfIsoUnit :
    (ofSchemeFunctor (Spec (CommRingCat.of A.carrier))).obj
        ((FinitelyPresentedSheaf.tildeFunctor (CommRingCat.of A.carrier)).obj
          (FGModuleCat.of A.carrier A.carrier)) ≅
      𝟙_ (CoherentFormalModule
        (AdicThickeningSystem.ofScheme.obj (Spec (CommRingCat.of A.carrier)))) :=
  isoMk (fun _ ↦ (AlgebraicGeometry.tildeSelf (R := CommRingCat.of A.carrier) : _ ≅ _)) fun _ ↦ by
    change (𝟙 (Spec (CommRingCat.of A.carrier)))^*.map
        (AlgebraicGeometry.tildeSelf (R := CommRingCat.of A.carrier)).hom ≫
        (Scheme.Modules.pullbackObjUnitIso (𝟙 (Spec (CommRingCat.of A.carrier)))).hom =
      (Scheme.Modules.pullbackId (Spec (CommRingCat.of A.carrier))).hom.app _ ≫
        (AlgebraicGeometry.tildeSelf (R := CommRingCat.of A.carrier)).hom
    rw [Scheme.Modules.pullbackObjUnitIso_id]
    exact (Scheme.Modules.pullbackId (Spec (CommRingCat.of A.carrier))).hom.naturality _

/-- Canonical isomorphism identifying the formalization of the rank-one free `A`-module `A` with
the monoidal unit `𝟙_ (CoherentFormalModule (Spf A))` for a Noetherian adic ring `A`. -/
noncomputable def formalizationSelfIsoUnit :
    (formalizationFunctor A).obj (FGModuleCat.of A.carrier A.carrier) ≅
      𝟙_ (CoherentFormalModule (Spf A)) :=
  (CoherentFormalModule.pullback (Spf.toSpec A)).mapIso (ofSchemeTildeSelfIsoUnit A) ≪≫
    pullbackUnitIso (Spf.toSpec A)

/-- Explicit levelwise formula for `formalizationSelfIsoUnit`. -/
@[simp, grind =] theorem formalizationSelfIsoUnit_hom_app (n : ℕ) :
    (formalizationSelfIsoUnit A).hom.app n =
      ((Spf.toSpec A).app n)^*.map
          (AlgebraicGeometry.tildeSelf (R := CommRingCat.of A.carrier)).hom ≫
        (Scheme.Modules.pullbackObjUnitIso ((Spf.toSpec A).app n)).hom := by
  change ((CoherentFormalModule.pullback (Spf.toSpec A)).map
        (ofSchemeTildeSelfIsoUnit A).hom).app n ≫
      (pullbackUnitIso (Spf.toSpec A)).hom.app n = _
  rw [pullback_map_app, pullbackUnitIso_hom_app]
  exact congrArg (fun f ↦ ((Spf.toSpec A).app n)^*.map f ≫
      (Scheme.Modules.pullbackObjUnitIso ((Spf.toSpec A).app n)).hom)
    (isoMk_hom_app _ _ n)

@[simp, grind =] theorem formalizationSelfIsoUnit_inv_app (n : ℕ) :
    (formalizationSelfIsoUnit A).inv.app n =
      (Scheme.Modules.pullbackObjUnitIso ((Spf.toSpec A).app n)).inv ≫
        ((Spf.toSpec A).app n)^*.map
          (AlgebraicGeometry.tildeSelf (R := CommRingCat.of A.carrier)).inv := by
  change (pullbackUnitIso (Spf.toSpec A)).inv.app n ≫
      ((CoherentFormalModule.pullback (Spf.toSpec A)).map
        (ofSchemeTildeSelfIsoUnit A).inv).app n = _
  rw [pullbackUnitIso_inv_app, pullback_map_app]
  exact congrArg (fun f ↦ (Scheme.Modules.pullbackObjUnitIso ((Spf.toSpec A).app n)).inv ≫
      ((Spf.toSpec A).app n)^*.map f)
    (isoMk_inv_app _ _ n)

/-- For any finite module `N` over a Noetherian adic ring `A`, `formalizationFunctor A` sends
scalar multiplication by `a` on `N` to `smulHom ((formalizationFunctor A).obj N) a`. -/
theorem formalizationFunctor_map_lsmul (N : FGModuleCat.{u} A.carrier) (a : A.carrier) :
    (formalizationFunctor A).map
        (FGModuleCat.ofHom (V := N) (W := N) (LinearMap.lsmul A.carrier N a)) =
      smulHom ((formalizationFunctor A).obj N) a := hom_ext fun n ↦ by
  let N' : ModuleCat.{u} (CommRingCat.of A.carrier) := N.obj
  change (toSpecApp A n)^*.map
      (tilde.map (R := CommRingCat.of A.carrier)
        (ModuleCat.ofHom (X := N') (Y := N') (LinearMap.lsmul A.carrier N a))) =
    Scheme.Modules.globalSectionsSmul ((toSpecApp A n)^*.obj (tilde N'))
      ((toSpecApp A n).appTop ((Scheme.ΓSpecIso (CommRingCat.of A.carrier)).inv a))
  rw [tilde_map_lsmul N' a, Scheme.Modules.pullback_map_globalSectionsSmul]

/-- The isomorphism `formalizationSelfIsoUnit A` intertwines scalar multiplication by `ϖ` on the
rank-one free `A`-module `A` with `smulUnitHom A ϖ`. -/
theorem formalizationFunctor_map_lsmul_comp_formalizationSelfIsoUnit (ϖ : A.carrier) :
    (formalizationFunctor A).map (FGModuleCat.ofHom (LinearMap.lsmul A.carrier A.carrier ϖ)) ≫
        (formalizationSelfIsoUnit A).hom =
      (formalizationSelfIsoUnit A).hom ≫ smulUnitHom A ϖ := by
  rw [formalizationFunctor_map_lsmul A (FGModuleCat.of A.carrier A.carrier) ϖ,
    smulHom_naturality, smulUnitHom_def]

end FormalizationSelf

/-! ### Part 3: Categorical monomorphism and zero kernel in `CoherentFormalModule (Spf A)` -/

section CategoricalKernel

variable (A : AdicRing.{u}) [IsNoetherianRing A.carrier]

/-- For a Noetherian adic ring `A` and any nonzerodivisor `ϖ : A.carrier`, scalar multiplication
`smulUnitHom A ϖ` is a monomorphism in `CoherentFormalModule (Spf A)`. -/
theorem mono_smulUnitHom {ϖ : A.carrier} (hϖ : ϖ ∈ nonZeroDivisors A.carrier) :
    Mono (smulUnitHom A ϖ) := by
  let φ : FGModuleCat.of A.carrier A.carrier ⟶ FGModuleCat.of A.carrier A.carrier :=
    FGModuleCat.ofHom (LinearMap.lsmul A.carrier A.carrier ϖ)
  have hφ_inj : Function.Injective φ.hom := fun x y hxy ↦
    sub_eq_zero.mp <| (mul_right_mem_nonZeroDivisors_eq_zero_iff hϖ).mp <| by
      rw [sub_mul, mul_comm x, mul_comm y, sub_eq_zero]; exact hxy
  have : Mono φ := ⟨fun {Z} f g hfg ↦ FGModuleCat.hom_ext <| LinearMap.ext fun z ↦
    hφ_inj (congrArg (fun ψ ↦ ψ.hom z) hfg)⟩
  have : Mono ((formalizationFunctor A).map φ) := by
    rw [← affineEquivalence_functor A]; infer_instance
  have hconj : smulUnitHom A ϖ = (formalizationSelfIsoUnit A).inv ≫
      (formalizationFunctor A).map φ ≫ (formalizationSelfIsoUnit A).hom := by
    rw [formalizationFunctor_map_lsmul_comp_formalizationSelfIsoUnit A ϖ, Iso.inv_hom_id_assoc]
  rw [hconj]; exact mono_comp _ _

/-- For a Noetherian adic ring `A` and any nonzerodivisor `ϖ : A.carrier`, the categorical kernel
of `smulUnitHom A ϖ` in the abelian category `CoherentFormalModule (Spf A)` is zero. -/
theorem isZero_kernel_smulUnitHom {ϖ : A.carrier} (hϖ : ϖ ∈ nonZeroDivisors A.carrier) :
    IsZero (Limits.kernel (smulUnitHom A ϖ)) :=
  have := mono_smulUnitHom A hϖ
  Limits.isZero_kernel_of_mono (smulUnitHom A ϖ)

end CategoricalKernel

/-! ### Part 4: Nonzero levelwise sheaf kernels -/

section LevelwiseKernels

private lemma globalSectionsSmul_unit_ne_zero {R : Type u} [CommRing R] {r : R} (hr : r ≠ 0) :
    Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (CommRingCat.of R)).Modules)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) ≠ 0 := by
  intro h; let S := Spec (CommRingCat.of R)
  have happ := congrArg (fun f : 𝟙_ S.Modules ⟶ 𝟙_ S.Modules ↦
    (Scheme.Modules.Hom.app f (⊤ : S.Opens)) (1 : Γ(S, ⊤))) h
  have hL : (Scheme.Modules.globalSectionsSmul (𝟙_ S.Modules)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).app ⊤ (1 : Γ(S, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv r := by
    rw [Scheme.Modules.globalSectionsSmul_app]
    change S.presheaf.map (⊤ : S.Opens).leTop.op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) * (1 : Γ(S, ⊤)) = _
    rw [presheaf_map_top_leTop, mul_one]
  have hzero : (Scheme.ΓSpecIso (CommRingCat.of R)).inv r =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (0 : R) := by rw [map_zero, ← hL, happ]; rfl
  exact hr ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1 hzero)

variable (A : AdicRing.{u})

/-- For any adic ring `A` and any element `ϖ ∈ A.ideal`, the level-`0` component of
`smulUnitHom A ϖ` is the zero morphism. -/
theorem smulUnitHom_app_zero {ϖ : A.carrier} (hϖ : ϖ ∈ A.ideal) : (smulUnitHom A ϖ).app 0 = 0 := by
  rw [smulUnitHom_def, smulHom_app_eq_quotient]
  have hmem : ϖ ∈ A.ideal ^ (0 + 1) := by simpa only [zero_add, pow_one] using hϖ
  let M0 : (Spec (CommRingCat.of (A.carrier ⧸ A.ideal ^ (0 + 1)))).Modules := 𝟙_ _
  change Scheme.Modules.globalSectionsSmul M0
    ((Scheme.ΓSpecIso (CommRingCat.of (A.carrier ⧸ A.ideal ^ (0 + 1)))).inv
      (Ideal.Quotient.mk (A.ideal ^ (0 + 1)) ϖ)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, Scheme.Modules.globalSectionsSmul_zero]

/-- For any adic ring `A` and `ϖ ∈ A.ideal`, the level-`0` sheaf kernel of `smulUnitHom A ϖ` is
canonically isomorphic to `(𝟙_ (CoherentFormalModule (Spf A))).obj 0`. -/
noncomputable def kernelSmulUnitHomAppZeroIso {ϖ : A.carrier} (hϖ : ϖ ∈ A.ideal) :
    Limits.kernel ((smulUnitHom A ϖ).app 0) ≅ (𝟙_ (CoherentFormalModule (Spf A))).obj 0 :=
  Limits.kernel.mapIso ((smulUnitHom A ϖ).app 0)
      (0 : (𝟙_ (CoherentFormalModule (Spf A))).obj 0 ⟶ _) (Iso.refl _) (Iso.refl _)
      (by rw [smulUnitHom_app_zero A hϖ, Iso.refl_hom, Category.id_comp, Category.comp_id]) ≪≫
    Limits.kernelZeroIsoSource

/-- Explicit characterization of `kernelSmulUnitHomAppZeroIso`: its forward morphism is the kernel
inclusion `Limits.kernel.ι ((smulUnitHom A ϖ).app 0)`. -/
@[simp, grind =] theorem kernelSmulUnitHomAppZeroIso_hom {ϖ : A.carrier} (hϖ : ϖ ∈ A.ideal) :
    (kernelSmulUnitHomAppZeroIso A hϖ).hom = Limits.kernel.ι ((smulUnitHom A ϖ).app 0) := by
  rw [kernelSmulUnitHomAppZeroIso, Iso.trans_hom, Limits.kernel.mapIso_hom,
    Limits.kernelZeroIsoSource_hom, Limits.kernel.lift_ι, Iso.refl_hom, Category.comp_id]

/-- For any adic ring `A` with nontrivial quotient `A.carrier ⧸ A.ideal` and any `ϖ ∈ A.ideal`,
the level-`0` sheaf kernel of `smulUnitHom A ϖ` is nonzero. -/
theorem not_isZero_kernel_smulUnitHom_app_zero [Nontrivial (A.carrier ⧸ A.ideal)] {ϖ : A.carrier}
    (hϖ : ϖ ∈ A.ideal) : ¬ IsZero (Limits.kernel ((smulUnitHom A ϖ).app 0)) := by
  intro hz
  have hunit : IsZero (𝟙_ (Spec (CommRingCat.of (A.carrier ⧸ A.ideal ^ (0 + 1)))).Modules) :=
    hz.of_iso (kernelSmulUnitHomAppZeroIso A hϖ).symm
  have : Nontrivial (A.carrier ⧸ A.ideal ^ (0 + 1)) :=
    (Ideal.quotEquivOfEq (by rw [zero_add, pow_one])).symm.injective.nontrivial
  exact globalSectionsSmul_unit_ne_zero (R := A.carrier ⧸ A.ideal ^ (0 + 1)) one_ne_zero
    (hunit.eq_of_src _ _)

/-- For any adic ring `A` with nontrivial quotient `A.carrier ⧸ A.ideal` whose ideal of definition
is generated by a nonzerodivisor `ϖ`, the level-`n` sheaf kernel of `smulUnitHom A ϖ` is nonzero
for every `n : ℕ`. -/
theorem not_isZero_kernel_smulUnitHom_app [Nontrivial (A.carrier ⧸ A.ideal)] {ϖ : A.carrier}
    (hI : A.ideal = Ideal.span {ϖ}) (hϖ : ϖ ∈ nonZeroDivisors A.carrier) (n : ℕ) :
    ¬ IsZero (Limits.kernel ((smulUnitHom A ϖ).app n)) := by
  let q := Ideal.Quotient.mk (A.ideal ^ (n + 1))
  have hr : q (ϖ ^ n) ≠ 0 := by
    intro hq0
    have hmem : ϖ ^ n ∈ Ideal.span {ϖ ^ (n + 1)} := by
      have hm := Ideal.Quotient.eq_zero_iff_mem.mp hq0; rwa [hI, Ideal.span_singleton_pow] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hsub : (1 - c * ϖ) * ϖ ^ n = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← pow_succ', mul_comm c, sub_eq_zero]; exact hc
    have h1 : 1 = c * ϖ := sub_eq_zero.mp
      ((mul_right_mem_nonZeroDivisors_eq_zero_iff (Submonoid.pow_mem _ hϖ n)).mp hsub)
    have htop : A.ideal = ⊤ := (Ideal.eq_top_iff_one A.ideal).mpr <| by
      rw [h1, hI]; exact Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self ϖ)
    exact Ideal.Quotient.nontrivial_iff.mp ‹Nontrivial (A.carrier ⧸ A.ideal)› htop
  let Mn : (Spec (CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).Modules := 𝟙_ _
  let g : (𝟙_ (CoherentFormalModule (Spf A))).obj n ⟶
      (𝟙_ (CoherentFormalModule (Spf A))).obj n :=
    Scheme.Modules.globalSectionsSmul Mn
      ((Scheme.ΓSpecIso (CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).inv (q (ϖ ^ n)))
  have hcomp : g ≫ (smulUnitHom A ϖ).app n = 0 := by
    rw [smulUnitHom_def, smulHom_app_eq_quotient]
    change Scheme.Modules.globalSectionsSmul Mn
          ((Scheme.ΓSpecIso (CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).inv (q (ϖ ^ n))) ≫
        Scheme.Modules.globalSectionsSmul Mn
          ((Scheme.ΓSpecIso (CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)))).inv (q ϖ)) = 0
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, ← map_mul, ← pow_succ']
    have hmem : ϖ ^ (n + 1) ∈ A.ideal ^ (n + 1) :=
      Ideal.pow_mem_pow (hI ▸ Ideal.mem_span_singleton_self ϖ) (n + 1)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, Scheme.Modules.globalSectionsSmul_zero]
  intro hz
  have hg0 : g = 0 := by
    rw [← Limits.kernel.lift_ι ((smulUnitHom A ϖ).app n) g hcomp,
      hz.eq_of_src (Limits.kernel.ι ((smulUnitHom A ϖ).app n)) 0, Limits.comp_zero]
  exact globalSectionsSmul_unit_ne_zero hr hg0

end LevelwiseKernels

/-! ### Part 5: Concrete `p`-adic integer witness -/

section PadicIntExample

variable (p : ℕ) [Fact p.Prime]

private lemma padicInt_p_mem_nonZeroDivisors : (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] :=
  mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- For every prime `p`, scalar multiplication by `p` on the structure formal module of `Spf ℤ_[p]`
is a monomorphism in `CoherentFormalModule (Spf (AdicRing.padicInt p))`. -/
theorem mono_smulUnitHom_padicInt : Mono (smulUnitHom (AdicRing.padicInt p) (p : ℤ_[p])) :=
  mono_smulUnitHom (AdicRing.padicInt p) (padicInt_p_mem_nonZeroDivisors p)

/-- For every prime `p`, the categorical kernel of scalar multiplication by `p` on the structure
formal module of `Spf ℤ_[p]` is zero. -/
theorem isZero_kernel_smulUnitHom_padicInt :
    IsZero (Limits.kernel (smulUnitHom (AdicRing.padicInt p) (p : ℤ_[p]))) :=
  isZero_kernel_smulUnitHom (AdicRing.padicInt p) (padicInt_p_mem_nonZeroDivisors p)

/-- For every prime `p` and every level `n : ℕ`, the level-`n` sheaf kernel of scalar
multiplication by `p` on the structure formal module of `Spf ℤ_[p]` is nonzero. -/
theorem not_isZero_kernel_smulUnitHom_padicInt_app (n : ℕ) :
    ¬ IsZero (Limits.kernel ((smulUnitHom (AdicRing.padicInt p) (p : ℤ_[p])).app n)) :=
  not_isZero_kernel_smulUnitHom_app (AdicRing.padicInt p)
    (PadicInt.maximalIdeal_eq_span_p (p := p)) (padicInt_p_mem_nonZeroDivisors p) n

end PadicIntExample

end AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

end
