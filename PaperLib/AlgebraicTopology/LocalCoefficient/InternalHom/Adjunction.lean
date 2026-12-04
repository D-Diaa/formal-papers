module

public import PaperLib.AlgebraicTopology.LocalCoefficient.GlobalSection.CohomologyZero
public import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Basic

/-!
# Tensor-Hom Adjunction, Parallel Hom Sections, and Bidual Reflexivity

This module develops the closed monoidal and section-theoretic properties of the internal Hom
local coefficient system `TauCeti.LocalCoefficientSystem.homSystem` and the contragredient linear
dual `TauCeti.LocalCoefficientSystem.linearDual`:

1. Pointwise evaluation `homSystemEval` and the $R$-linear tensor-Hom currying equivalence
   `tensorHomEquiv` $(M \otimes_R L \longrightarrow K) \simeq_R
   (M \longrightarrow \mathcal{H}\mathrm{om}_R(L, K))$, natural in all three local system arguments.
2. Identification `parallelSectionsHomSystemEquiv` of parallel global sections
   $\Gamma(X, \mathcal{H}\mathrm{om}_R(L, K))$ with morphisms $L \to K$, and the induced zeroth
   direct singular cohomology isomorphism `cohomologyZeroHomSystemIso`
   $H^0(X; \mathcal{H}\mathrm{om}_R(L, K)) \cong \mathrm{Hom}_{\mathsf{Loc}_R(X)}(L, K)$.
3. Natural pointwise bidual evaluation `doubleDualHom` $L \to (L^\vee)^\vee$ and the reflexive
   bidual isomorphism `doubleDualIso` when every fibre of $L$ is a reflexive $R$-module, together
   with the active `[Nontrivial]` witness `nonempty_doubleDualIso_constant_int`.

## Main declarations

- `LocalCoefficientSystem.homSystemEval`,
  `LocalCoefficientSystem.tensorHomEquiv`: pointwise evaluation morphism and tri-natural
  $R$-linear tensor-Hom currying equivalence.
- `LocalCoefficientSystem.parallelSectionsHomSystemEquiv`,
  `LocalCoefficientSystem.cohomologyZeroHomSystemIso`: parallel-section and zeroth
  direct-cohomology descriptions of morphisms between local coefficient systems.
- `LocalCoefficientSystem.doubleDualHom`,
  `LocalCoefficientSystem.doubleDualIso`,
  `LocalCoefficientSystem.isIso_doubleDualHom`,
  `LocalCoefficientSystem.nonempty_doubleDualIso_constant_int`: natural bidual evaluation,
  reflexive bidual isomorphism, and active witness over `ℤ`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti (LocalCoefficientSystem)
open TauCeti.LocalCoefficientSystem
open scoped TensorProduct

universe u v w

namespace LocalCoefficientSystem

/-! ### Tensor-Hom adjunction, parallel Hom sections, and bidual reflexivity -/

section TensorHom

variable {R : Type w} [CommRing R] {X : TopCat.{v}}

/-- The canonical pointwise evaluation morphism $\mathrm{ev}_{L, K} :
\mathcal{H}\mathrm{om}_R(L, K) \otimes_R L \to K$ sending $\varphi \otimes a \mapsto \varphi(a)$. -/
def homSystemEval (L K : LocalCoefficientSystem.{w, v, w} R X) :
    homSystem L K ⊗ L ⟶ K where
  app x := ModuleCat.ofHom
    (TensorProduct.lift
      (LinearMap.id : (L.obj x →ₗ[R] K.obj x) →ₗ[R] (L.obj x →ₗ[R] K.obj x)))
  naturality {x y} γ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ a
    change (((homSystem L K).map γ).hom φ) (L.map γ a) = K.map γ (φ a)
    exact homSystem_map_apply_map L K γ φ a

/-- On pure tensors `φ ⊗ₜ[R] a` over `x`, `homSystemEval L K` evaluates `φ` at `a`. -/
@[simp, grind =]
theorem homSystemEval_app_tmul (L K : LocalCoefficientSystem.{w, v, w} R X)
    (x : FundamentalGroupoid X) (φ : (homSystem L K).obj x) (a : L.obj x) :
    ModuleCat.Hom.hom (A := (homSystem L K).obj x ⊗ L.obj x) ((homSystemEval L K).app x)
      (φ ⊗ₜ[R] a) = φ a := by rfl

/-- Naturality of `homSystemEval` with respect to a morphism in the target local system. -/
@[reassoc]
theorem homSystemEval_naturality_right (L : LocalCoefficientSystem.{w, v, w} R X)
    {K K' : LocalCoefficientSystem.{w, v, w} R X} (β : K ⟶ K') :
    homSystemMap (𝟙 L) β ▷ L ≫ homSystemEval L K' = homSystemEval L K ≫ β := by
  ext x : 2
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ a
  change (((homSystemMap (𝟙 L) β).app x).hom φ) a = β.app x (φ a)
  simp

/-- Dinaturality of `homSystemEval` in the source local system `L`. -/
@[reassoc]
theorem homSystemEval_dinaturality_left {L L' : LocalCoefficientSystem.{w, v, w} R X}
    (α : L' ⟶ L) (K : LocalCoefficientSystem.{w, v, w} R X) :
    homSystem L K ◁ α ≫ homSystemEval L K =
      homSystemMap α (𝟙 K) ▷ L' ≫ homSystemEval L' K := by
  ext x : 2
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ a
  change φ (α.app x a) = (((homSystemMap α (𝟙 K)).app x).hom φ) a
  simp

/-- The $R$-linear tensor-Hom currying equivalence
$(M \otimes_R L \longrightarrow K) \simeq_R (M \longrightarrow \mathcal{H}\mathrm{om}_R(L, K))$
on `LocalCoefficientSystem R X`. -/
def tensorHomEquiv (M L K : LocalCoefficientSystem.{w, v, w} R X) :
    (M ⊗ L ⟶ K) ≃ₗ[R] (M ⟶ homSystem L K) where
  toFun η :=
    { app x := ModuleCat.ofHom
        (LinearMap.compr₂ (TensorProduct.mk R (M.obj x) (L.obj x)) (η.app x).hom)
      naturality {x y} γ := by
        ext m a
        change (η.app y).hom ((M.map γ m) ⊗ₜ[R] a) =
          K.map γ ((η.app x).hom (m ⊗ₜ[R] L.map (inv γ) a))
        have hnat := congrArg (fun f : (M ⊗ L).obj x ⟶ K.obj y ↦
            f.hom (m ⊗ₜ[R] (L.map (inv γ) a))) (η.naturality γ)
        change (η.app y).hom ((M.map γ m) ⊗ₜ[R] (L.map γ (L.map (inv γ) a))) =
          K.map γ ((η.app x).hom (m ⊗ₜ[R] (L.map (inv γ) a))) at hnat
        simpa using hnat }
  invFun ψ := ψ ▷ L ≫ homSystemEval L K
  left_inv η := by
    ext x : 2
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m a
    rfl
  right_inv ψ := by ext x m a; rfl
  map_add' η₁ η₂ := by ext x m a; rfl
  map_smul' r η := by ext x m a; rfl

/-- Pointwise evaluation of currying `tensorHomEquiv M L K η` on `m` and `a`. -/
@[simp, grind =]
theorem tensorHomEquiv_apply_app_apply (M L K : LocalCoefficientSystem.{w, v, w} R X)
    (η : M ⊗ L ⟶ K) (x : FundamentalGroupoid X) (m : M.obj x) (a : L.obj x) :
    (((tensorHomEquiv M L K η).app x).hom m) a = (η.app x).hom (m ⊗ₜ[R] a) := by rfl

/-- Uncurrying via `tensorHomEquiv.symm` whiskers on the right with `L` and composes with
`homSystemEval L K`. -/
theorem tensorHomEquiv_symm_apply (M L K : LocalCoefficientSystem.{w, v, w} R X)
    (ψ : M ⟶ homSystem L K) :
    (tensorHomEquiv M L K).symm ψ = ψ ▷ L ≫ homSystemEval L K := by rfl

/-- On pure tensors `m ⊗ₜ[R] a`, uncurrying `(tensorHomEquiv M L K).symm ψ` evaluates
`((ψ.app x).hom m) a`. -/
@[simp, grind =]
theorem tensorHomEquiv_symm_apply_app_tmul (M L K : LocalCoefficientSystem.{w, v, w} R X)
    (ψ : M ⟶ homSystem L K) (x : FundamentalGroupoid X) (m : M.obj x) (a : L.obj x) :
    ModuleCat.Hom.hom (A := M.obj x ⊗ L.obj x) (((tensorHomEquiv M L K).symm ψ).app x)
      (m ⊗ₜ[R] a) = ((ψ.app x).hom m) a := by rfl

/-- Joint naturality of `tensorHomEquiv` in all three local system arguments `(M, L, K)`. -/
theorem tensorHomEquiv_naturality {M M' L L' K K' : LocalCoefficientSystem.{w, v, w} R X}
    (μ : M' ⟶ M) (α : L' ⟶ L) (β : K ⟶ K') (η : M ⊗ L ⟶ K) :
    tensorHomEquiv M' L' K' ((μ ⊗ₘ α) ≫ η ≫ β) =
      μ ≫ tensorHomEquiv M L K η ≫ homSystemMap α β := by
  ext x m a
  simp only [tensorHomEquiv_apply_app_apply, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, homSystemMap_app_apply]
  rfl

/-- Naturality of `tensorHomEquiv` in the left tensor factor `M`. -/
theorem tensorHomEquiv_naturality_left {M M' : LocalCoefficientSystem.{w, v, w} R X}
    (L K : LocalCoefficientSystem.{w, v, w} R X) (μ : M' ⟶ M) (η : M ⊗ L ⟶ K) :
    tensorHomEquiv M' L K (μ ▷ L ≫ η) = μ ≫ tensorHomEquiv M L K η := by
  simpa [tensorHom_id] using tensorHomEquiv_naturality μ (𝟙 L) (𝟙 K) η

/-- Naturality of `tensorHomEquiv` in the right tensor factor `L`. -/
theorem tensorHomEquiv_naturality_mid (M : LocalCoefficientSystem.{w, v, w} R X)
    {L L' : LocalCoefficientSystem.{w, v, w} R X} (K : LocalCoefficientSystem.{w, v, w} R X)
    (α : L' ⟶ L) (η : M ⊗ L ⟶ K) :
    tensorHomEquiv M L' K (M ◁ α ≫ η) =
      tensorHomEquiv M L K η ≫ homSystemMap α (𝟙 K) := by
  simpa [id_tensorHom] using tensorHomEquiv_naturality (𝟙 M) α (𝟙 K) η

/-- Naturality of `tensorHomEquiv` in the target local system `K`. -/
theorem tensorHomEquiv_naturality_right (M L : LocalCoefficientSystem.{w, v, w} R X)
    {K K' : LocalCoefficientSystem.{w, v, w} R X} (β : K ⟶ K') (η : M ⊗ L ⟶ K) :
    tensorHomEquiv M L K' (η ≫ β) = tensorHomEquiv M L K η ≫ homSystemMap (𝟙 L) β := by
  simpa using tensorHomEquiv_naturality (𝟙 M) (𝟙 L) β η

/-- Joint naturality of `(tensorHomEquiv M L K).symm` in `(M, L, K)`. -/
theorem tensorHomEquiv_symm_naturality {M M' L L' K K' : LocalCoefficientSystem.{w, v, w} R X}
    (μ : M' ⟶ M) (α : L' ⟶ L) (β : K ⟶ K') (ψ : M ⟶ homSystem L K) :
    (tensorHomEquiv M' L' K').symm (μ ≫ ψ ≫ homSystemMap α β) =
      (μ ⊗ₘ α) ≫ (tensorHomEquiv M L K).symm ψ ≫ β := by
  apply (tensorHomEquiv M' L' K').injective
  rw [LinearEquiv.apply_symm_apply, tensorHomEquiv_naturality, LinearEquiv.apply_symm_apply]

end TensorHom

section ParallelHomAndBidual

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- Canonical $R$-linear isomorphism
$\Gamma(X, \mathcal{H}\mathrm{om}_R(L, K)) \simeq_R \mathrm{Hom}_{\mathsf{Loc}_R(X)}(L, K)$
identifying parallel global sections of `homSystem L K` with morphisms $L \to K$. -/
def parallelSectionsHomSystemEquiv (L K : LocalCoefficientSystem.{u, v, w} R X) :
    parallelSections (homSystem L K) ≃ₗ[R] (L ⟶ K) where
  toFun φ :=
    { app x := ModuleCat.ofHom (φ.1 x.as)
      naturality {x y} γ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro b
        let φx : (homSystem L K).obj x := φ.1 x.as
        have h : (((homSystem L K).map γ).hom φx) (L.map γ b) = (φ.1 y.as) (L.map γ b) :=
          congrArg (fun f : (homSystem L K).obj y ↦ f (L.map γ b))
            (map_parallelSectionsEval (homSystem L K) γ φ)
        exact ((homSystem_map_apply_map L K γ φx b).symm.trans h).symm }
  invFun η :=
    let s : ∀ x : X, (homSystem L K).obj (FundamentalGroupoid.mk x) :=
      fun x ↦ (η.app (FundamentalGroupoid.mk x)).hom
    ⟨s, (mem_parallelSections_iff (L := homSystem L K) (s := s)).2 fun {x y} γ ↦ by
      apply homSystem_obj_ext
      intro a
      rw [transport_apply]
      change K.map γ (η.app (FundamentalGroupoid.mk x) (L.map (inv γ) a)) =
        η.app (FundamentalGroupoid.mk y) a
      rw [← η.naturality_apply γ]
      simp⟩
  left_inv φ := by
    apply parallelSections_ext
    intro x
    rfl
  right_inv η := by ext x b; rfl
  map_add' φ₁ φ₂ := by ext x b; rfl
  map_smul' r φ := by ext x b; rfl

/-- The `x`-component of `parallelSectionsHomSystemEquiv L K φ` is `ModuleCat.ofHom (φ.1 x.as)`. -/
@[simp, grind =]
theorem parallelSectionsHomSystemEquiv_apply_app
    (L K : LocalCoefficientSystem.{u, v, w} R X)
    (φ : parallelSections (homSystem L K)) (x : FundamentalGroupoid X) :
    (parallelSectionsHomSystemEquiv L K φ).app x = ModuleCat.ofHom (φ.1 x.as) := by rfl

/-- The `x`-component of `(parallelSectionsHomSystemEquiv L K).symm η` is
`(η.app (FundamentalGroupoid.mk x)).hom`. -/
@[simp, grind =]
theorem parallelSectionsHomSystemEquiv_symm_apply_coe
    (L K : LocalCoefficientSystem.{u, v, w} R X) (η : L ⟶ K) (x : X) :
    ((parallelSectionsHomSystemEquiv L K).symm η).1 x =
      (η.app (FundamentalGroupoid.mk x)).hom := by rfl

/-- Bifunctorial naturality of `parallelSectionsHomSystemEquiv` with respect to `homSystemMap` and
`parallelSectionsMap`. -/
theorem parallelSectionsHomSystemEquiv_naturality
    {L L' K K' : LocalCoefficientSystem.{u, v, w} R X}
    (α : L' ⟶ L) (β : K ⟶ K') (φ : parallelSections (homSystem L K)) :
    parallelSectionsHomSystemEquiv L' K' (parallelSectionsMap (homSystemMap α β) φ) =
      α ≫ parallelSectionsHomSystemEquiv L K φ ≫ β := by
  ext x a
  have hx := congrArg (fun f : (homSystem L' K').obj x ↦ f a)
    (parallelSectionsMap_apply (homSystemMap α β) φ x.as)
  exact hx.trans (homSystemMap_app_apply α β x (φ.1 x.as) a)

/-- Canonical isomorphism
$H^0(X; \mathcal{H}\mathrm{om}_R(L, K)) \xrightarrow{\sim} \mathrm{Hom}_{\mathsf{Loc}_R(X)}(L, K)$
in $\mathsf{Mod}_R$ identifying zeroth direct singular cohomology of `homSystem L K` with morphisms
$L \to K$. -/
def cohomologyZeroHomSystemIso (L K : LocalCoefficientSystem.{u, v, max v w} R X) :
    cohomology (homSystem L K) 0 ≅ ModuleCat.of R (L ⟶ K) :=
  cohomologyZeroIsoParallelSections (homSystem L K) ≪≫
    (parallelSectionsHomSystemEquiv L K).toModuleIso

/-- Defining equation for `cohomologyZeroHomSystemIso`. -/
theorem cohomologyZeroHomSystemIso_def (L K : LocalCoefficientSystem.{u, v, max v w} R X) :
    cohomologyZeroHomSystemIso L K =
      cohomologyZeroIsoParallelSections (homSystem L K) ≪≫
        (parallelSectionsHomSystemEquiv L K).toModuleIso := by rfl

/-- The `x`-component of `(cohomologyZeroHomSystemIso L K).hom u` equals
`ModuleCat.ofHom (cohomologyZeroEval (homSystem L K) x.as u)`. -/
@[simp]
theorem cohomologyZeroHomSystemIso_hom_apply_app
    (L K : LocalCoefficientSystem.{u, v, max v w} R X)
    (u : cohomology (homSystem L K) 0) (x : FundamentalGroupoid X) :
    (((cohomologyZeroHomSystemIso L K).hom u : L ⟶ K).app x) =
      ModuleCat.ofHom (cohomologyZeroEval (homSystem L K) x.as u) := by
  change (parallelSectionsHomSystemEquiv L K
    ((cohomologyZeroIsoParallelSections (homSystem L K)).hom u)).app x = _
  rw [parallelSectionsHomSystemEquiv_apply_app]
  exact congrArg ModuleCat.ofHom
    (cohomologyZeroIsoParallelSections_hom_apply (homSystem L K) u x.as)

/-- Evaluating `(cohomologyZeroHomSystemIso L K).inv η` at `x` recovers
`(η.app (FundamentalGroupoid.mk x)).hom`. -/
@[simp]
theorem cohomologyZeroEval_cohomologyZeroHomSystemIso_inv
    (L K : LocalCoefficientSystem.{u, v, max v w} R X) (η : L ⟶ K) (x : X) :
    cohomologyZeroEval (homSystem L K) x ((cohomologyZeroHomSystemIso L K).inv η) =
      (η.app (FundamentalGroupoid.mk x)).hom := by
  change cohomologyZeroEval (homSystem L K) x
    ((cohomologyZeroIsoParallelSections (homSystem L K)).inv
      ((parallelSectionsHomSystemEquiv L K).symm η)) = _
  rw [cohomologyZeroEval_cohomologyZeroIsoParallelSections_inv,
    parallelSectionsHomSystemEquiv_symm_apply_coe]

/-- Bifunctorial naturality of `cohomologyZeroHomSystemIso` with respect to morphisms
`α : L' ⟶ L` and `β : K ⟶ K'`. -/
theorem cohomologyZeroHomSystemIso_hom_naturality_apply
    {L L' K K' : LocalCoefficientSystem.{u, v, max v w} R X}
    (α : L' ⟶ L) (β : K ⟶ K') (u : cohomology (homSystem L K) 0) :
    ((cohomologyZeroHomSystemIso L' K').hom
        (cohomologyCoefficientMap (homSystemMap α β) 0 u) : L' ⟶ K') =
      α ≫ ((cohomologyZeroHomSystemIso L K).hom u : L ⟶ K) ≫ β := by
  have h := congrArg (fun f ↦ parallelSectionsHomSystemEquiv L' K' (f u))
    (cohomologyZeroIsoParallelSections_hom_naturality (homSystemMap α β))
  exact h.trans (parallelSectionsHomSystemEquiv_naturality α β _)

/-- The canonical pointwise bidual evaluation morphism $\iota_L : L \to (L^\vee)^\vee$ sending
$a \in L(x)$ to $(\psi \mapsto \psi(a))$. -/
def doubleDualHom (L : LocalCoefficientSystem.{u, v, max u w} R X) :
    L ⟶ linearDual (linearDual L) where
  app x := ModuleCat.ofHom (Module.Dual.eval R (L.obj x))
  naturality {x y} γ := by
    ext a ψ
    change ψ (L.map γ a) = ψ (L.map (inv (inv γ)) a)
    rw [IsIso.inv_inv]

/-- Pointwise evaluation of `doubleDualHom L` at `x`, `a`, and `ψ` returns `ψ a`. -/
@[simp, grind =]
theorem doubleDualHom_app_apply (L : LocalCoefficientSystem.{u, v, max u w} R X)
    (x : FundamentalGroupoid X) (a : L.obj x) (ψ : (linearDual L).obj x) :
    (((doubleDualHom L).app x).hom a) ψ = ψ a := by rfl

/-- Naturality of the bidual evaluation morphism `doubleDualHom` with respect to morphisms of local
systems. -/
@[reassoc]
theorem doubleDualHom_naturality {L K : LocalCoefficientSystem.{u, v, max u w} R X}
    (η : L ⟶ K) :
    η ≫ doubleDualHom K = doubleDualHom L ≫ linearDualMap (linearDualMap η) := by
  ext x a ψ; simp

/-- When every fibre of `L` is a reflexive $R$-module, `doubleDualHom L` is an isomorphism of local
coefficient systems. -/
def doubleDualIso (L : LocalCoefficientSystem.{u, v, max u w} R X)
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)] :
    L ≅ linearDual (linearDual L) :=
  NatIso.ofComponents (fun x ↦ (Module.evalEquiv R (L.obj x)).toModuleIso)
    fun γ ↦ (doubleDualHom L).naturality γ

/-- The forward morphism of `doubleDualIso L` is `doubleDualHom L`. -/
@[simp]
theorem doubleDualIso_hom (L : LocalCoefficientSystem.{u, v, max u w} R X)
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)] :
    (doubleDualIso L).hom = doubleDualHom L := by rfl

/-- Evaluating a linear functional `φ` on `(doubleDualIso L).inv` applied to `Φ` recovers `Φ φ`. -/
@[simp]
theorem doubleDualIso_inv_app_apply (L : LocalCoefficientSystem.{u, v, max u w} R X)
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)]
    (x : FundamentalGroupoid X) (φ : (linearDual L).obj x)
    (Φ : (linearDual (linearDual L)).obj x) :
    φ (((doubleDualIso L).inv.app x).hom Φ) = Φ φ :=
  Module.apply_evalEquiv_symm_apply R (L.obj x) φ Φ

/-- When every fibre of `L` is reflexive, `doubleDualHom L` is a categorical isomorphism. -/
instance isIso_doubleDualHom (L : LocalCoefficientSystem.{u, v, max u w} R X)
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)] :
    IsIso (doubleDualHom L) := by rw [← doubleDualIso_hom]; infer_instance

/-- Naturality of `(doubleDualIso _).hom` in `L`. -/
@[reassoc]
theorem doubleDualIso_hom_naturality {L K : LocalCoefficientSystem.{u, v, max u w} R X}
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)]
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (K.obj x)] (η : L ⟶ K) :
    η ≫ (doubleDualIso K).hom = (doubleDualIso L).hom ≫ linearDualMap (linearDualMap η) :=
  doubleDualHom_naturality η

/-- Naturality of `(doubleDualIso _).inv` in `L`. -/
@[reassoc]
theorem doubleDualIso_inv_naturality {L K : LocalCoefficientSystem.{u, v, max u w} R X}
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (L.obj x)]
    [∀ x : FundamentalGroupoid X, Module.IsReflexive R (K.obj x)] (η : L ⟶ K) :
    linearDualMap (linearDualMap η) ≫ (doubleDualIso K).inv = (doubleDualIso L).inv ≫ η := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, doubleDualIso_hom_naturality]

/-- Active `[Nontrivial]` witness for `doubleDualIso`: the constant `ℤ`-module local system on the
infinite discrete space `TopCat.discrete.obj ℤ` has reflexive fibres and hence is canonically
isomorphic to its double linear dual. -/
theorem nonempty_doubleDualIso_constant_int :
    Nonempty (((constantFunctor (TopCat.discrete.obj ℤ)).obj (ModuleCat.of ℤ ℤ)) ≅
      linearDual (linearDual
        ((constantFunctor (TopCat.discrete.obj ℤ)).obj (ModuleCat.of ℤ ℤ)))) := by
  have : ∀ x, Module.IsReflexive ℤ
      (((constantFunctor (TopCat.discrete.obj ℤ)).obj (ModuleCat.of ℤ ℤ)).obj x) :=
    fun _ ↦ (inferInstance : Module.IsReflexive ℤ ℤ)
  exact ⟨doubleDualIso ((constantFunctor (TopCat.discrete.obj ℤ)).obj (ModuleCat.of ℤ ℤ))⟩

end ParallelHomAndBidual

end LocalCoefficientSystem
