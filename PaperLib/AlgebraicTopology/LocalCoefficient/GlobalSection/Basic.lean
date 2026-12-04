module

public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# Parallel Global Sections, Constant-System Adjunction, and Groupoid Limits

For a ring $R$, a topological space $X$, and a local coefficient system
$L : \Pi_1(X) \to \mathsf{Mod}_R$ (`TauCeti.LocalCoefficientSystem R X`), this module develops the
submodule $\Gamma(X, L)$ of parallel (flat) global sections, its functorial pushforward and
pullback calculus, homotopy transport invariance, right-adjointness of $\Gamma(X, -)$ to the
constant local system functor, and the limiting-cone identification
$\Gamma(X, L) \cong \lim_{\Pi_1(X)} L$.

## Main declarations

- `TauCeti.LocalCoefficientSystem.fundamentalGroup_inv_asHom`: categorical inversion of a loop in
  $\pi_1(X, x)$ matches group inversion.
- `TauCeti.LocalCoefficientSystem.parallelSections`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsEval`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsMap`,
  `TauCeti.LocalCoefficientSystem.globalSectionsFunctor`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsPullback`: submodule $\Gamma(X, L)$ of parallel
  global sections, pointwise evaluation, covariant pushforward, global-sections functor, and
  contravariant pullback along continuous maps.
- `TauCeti.LocalCoefficientSystem.constantHomEquivParallelSections`,
  `TauCeti.LocalCoefficientSystem.constantHomAddEquivParallelSections`,
  `TauCeti.LocalCoefficientSystem.constantHomLinearEquivParallelSections`,
  `TauCeti.LocalCoefficientSystem.constantGlobalSectionsAdjunction`,
  `TauCeti.LocalCoefficientSystem.constantRingHomAddEquivParallelSections`,
  `TauCeti.LocalCoefficientSystem.constantRingHomLinearEquivParallelSections`: natural Hom
  identifications and right-adjointness of $\Gamma(X, -)$ to `constantFunctor X`.
- `TauCeti.LocalCoefficientSystem.parallelSectionsMap_pullbackHomotopyIso_hom_apply`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsCone`,
  `TauCeti.LocalCoefficientSystem.isLimitParallelSectionsCone`,
  `TauCeti.LocalCoefficientSystem.parallelSectionsIsoLimit`: homotopy transport invariance of
  section pullback and limiting-cone identification $\Gamma(X, L) \cong \lim_{\Pi_1(X)} L$.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w v₁ v₂ v₃

namespace TauCeti.LocalCoefficientSystem

/-- Categorical inversion of an element of the fundamental group $\pi_1(X, x)$ viewed as an
endomorphism in $\Pi_1(X)$ agrees with the group inverse in $\pi_1(X, x)$. -/
@[simp] theorem fundamentalGroup_inv_asHom {X : TopCat.{v}} {x : X} (g : FundamentalGroup X x) :
    CategoryTheory.inv g.asHom = (g⁻¹).asHom :=
  (Groupoid.inv_eq_inv g.asHom).symm

/-! ### Parallel global sections and functorial calculus -/

section ParallelSections

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- The $R$-submodule $\Gamma(X, L) \subseteq \prod_{x \in X} L(x)$ of parallel (flat) global
sections of a local coefficient system $L$, consisting of families $s = (s_x)_{x \in X}$ preserved
by parallel transport along every path homotopy class. -/
def parallelSections (L : LocalCoefficientSystem.{u, v, w} R X) :
    Submodule R (∀ x : X, L.obj (FundamentalGroupoid.mk x)) where
  carrier := Set.ofPred fun s ↦
    ∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), transport L p (s x) = s y
  zero_mem' _ _ p := map_zero (transport L p)
  add_mem' {s t} hs ht x _ p := (map_add (transport L p) (s x) (t x)).trans
    (congrArg₂ (· + ·) (hs p) (ht p))
  smul_mem' r {s} hs x _ p := (map_smul (transport L p) r (s x)).trans
    (congrArg (r • ·) (hs p))

/-- Defining carrier equation for `parallelSections`. -/
theorem parallelSections_def (L : LocalCoefficientSystem.{u, v, w} R X) :
    (parallelSections L : Set (∀ x : X, L.obj (FundamentalGroupoid.mk x))) =
      {s | ∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), transport L p (s x) = s y} := by rfl

/-- Membership characterization for `parallelSections L`: a section is parallel iff it is
preserved by parallel transport along every path homotopy class. -/
@[simp, grind =] theorem mem_parallelSections_iff {L : LocalCoefficientSystem.{u, v, w} R X}
    {s : ∀ x : X, L.obj (FundamentalGroupoid.mk x)} :
    s ∈ parallelSections L ↔
      ∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), transport L p (s x) = s y := by rfl

/-- Two parallel global sections of `L` are equal iff they agree pointwise at every `x : X`. -/
@[ext] theorem parallelSections_ext {L : LocalCoefficientSystem.{u, v, w} R X}
    {s t : parallelSections L} (h : ∀ x : X, s.1 x = t.1 x) : s = t :=
  Subtype.ext (funext h)

/-- Pointwise evaluation $\mathrm{ev}_x : \Gamma(X, L) \to L(x)$ of a parallel global section at
$x \in X$ as an $R$-linear map. -/
def parallelSectionsEval (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    parallelSections L →ₗ[R] L.obj (FundamentalGroupoid.mk x) :=
  (LinearMap.proj x).comp (parallelSections L).subtype

/-- Defining composition of `parallelSectionsEval`. -/
theorem parallelSectionsEval_def (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    parallelSectionsEval L x = (LinearMap.proj x).comp (parallelSections L).subtype := by rfl

/-- Evaluating `parallelSectionsEval L x` on a parallel section `s` returns `s.1 x`. -/
@[simp, grind =]
theorem parallelSectionsEval_apply (L : LocalCoefficientSystem.{u, v, w} R X) (x : X)
    (s : parallelSections L) :
    parallelSectionsEval L x s = s.1 x := by rfl

/-- Parallel transport along $p : x \to y$ carries $\mathrm{ev}_x(s)$ to $\mathrm{ev}_y(s)$. -/
theorem transport_parallelSectionsEval (L : LocalCoefficientSystem.{u, v, w} R X)
    {x y : X} (p : Path.Homotopic.Quotient x y) (s : parallelSections L) :
    transport L p (parallelSectionsEval L x s) = parallelSectionsEval L y s :=
  s.2 p

/-- Action of a fundamental-groupoid morphism $p : x \to y$ on the components of a parallel global
section $s \in \Gamma(X, L)$. -/
theorem map_parallelSectionsEval (L : LocalCoefficientSystem.{u, v, w} R X)
    {x y : FundamentalGroupoid X} (p : x ⟶ y) (s : parallelSections L) :
    L.map p (s.1 x.as) = s.1 y.as :=
  (transport_apply L p (s.1 x.as)).symm.trans (s.2 p)

/-- Covariant $R$-linear pushforward $\eta_* : \Gamma(X, L) \to \Gamma(X, K)$ of parallel global
sections along a morphism $\eta : L \to K$ of local coefficient systems. -/
def parallelSectionsMap {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) :
    parallelSections L →ₗ[R] parallelSections K where
  toFun s := ⟨fun x ↦ η.app (FundamentalGroupoid.mk x) (s.1 x), fun {_ _} p ↦ by
    dsimp only
    rw [← transport_naturality, s.2 p]⟩
  map_add' s t := by
    ext x
    exact map_add (η.app (FundamentalGroupoid.mk x)).hom (s.1 x) (t.1 x)
  map_smul' r s := by
    ext x
    exact map_smul (η.app (FundamentalGroupoid.mk x)).hom r (s.1 x)

/-- The `x`-component of `parallelSectionsMap η s` is `η.app (FundamentalGroupoid.mk x) (s.1 x)`.
-/
@[simp, grind =]
theorem parallelSectionsMap_apply {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K)
    (s : parallelSections L) (x : X) :
    (parallelSectionsMap η s).1 x = η.app (FundamentalGroupoid.mk x) (s.1 x) := by rfl

/-- Evaluation at `x` intertwines `parallelSectionsMap η` with `η.app (FundamentalGroupoid.mk x)`.
-/
@[simp] theorem parallelSectionsEval_comp_parallelSectionsMap
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (x : X) :
    (parallelSectionsEval K x).comp (parallelSectionsMap η) =
      (η.app (FundamentalGroupoid.mk x)).hom.comp (parallelSectionsEval L x) := by rfl

/-- `parallelSectionsMap` sends the identity morphism to the identity linear map. -/
@[simp] theorem parallelSectionsMap_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    parallelSectionsMap (𝟙 L) = LinearMap.id := by
  ext s x
  simp

/-- `parallelSectionsMap` preserves composition of morphisms of local coefficient systems. -/
@[simp] theorem parallelSectionsMap_comp {L K N : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) (θ : K ⟶ N) :
    parallelSectionsMap (η ≫ θ) = (parallelSectionsMap θ).comp (parallelSectionsMap η) := by
  ext s x
  simp

/-- `parallelSectionsMap` sends the zero morphism to the zero linear map. -/
@[simp] theorem parallelSectionsMap_zero (L K : LocalCoefficientSystem.{u, v, w} R X) :
    parallelSectionsMap (0 : L ⟶ K) = 0 := by
  ext s x
  simp

/-- `parallelSectionsMap` preserves addition of morphisms of local coefficient systems. -/
@[simp] theorem parallelSectionsMap_add {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η θ : L ⟶ K) :
    parallelSectionsMap (η + θ) = parallelSectionsMap η + parallelSectionsMap θ := by
  ext s x
  simp

/-- Contravariant $R$-linear pullback $f^* : \Gamma(Y, L) \to \Gamma(X, f^*L)$ of parallel global
sections along a continuous map $f : C(X, Y)$. -/
def parallelSectionsPullback {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    parallelSections L →ₗ[R] parallelSections ((pullback f).obj L) where
  toFun s := ⟨fun x ↦ s.1 (f x), fun {_ _} p ↦ by
    dsimp only
    rw [pullback_transport]
    exact s.2 (p.map f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating the pullback of a parallel section `s` along `f` at `x` returns `s.1 (f x)`. -/
@[simp↓, grind =]
theorem parallelSectionsPullback_apply {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (s : parallelSections L) (x : X) :
    (parallelSectionsPullback f L s).1 x = s.1 (f x) := by rfl

/-- Pulling back parallel sections along the identity continuous map agrees with the canonical
identity-pullback comparison `pullbackIdIso`. -/
@[simp] theorem parallelSectionsPullback_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    parallelSectionsPullback (.id X) L =
      parallelSectionsMap ((pullbackIdIso (R := R) X).inv.app L) := by
  apply LinearMap.ext
  intro s
  apply parallelSections_ext
  intro x
  rw [parallelSectionsPullback_apply, parallelSectionsMap_apply, pullbackIdIso_inv_app_app]
  rfl

/-- Pulling back parallel sections along a composite continuous map `g.comp f` agrees with
iterated pullback along `g` and `f` via `pullbackCompIso`. -/
theorem parallelSectionsPullback_comp {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L : LocalCoefficientSystem.{u, v₃, w} R Z) :
    (parallelSectionsMap ((pullbackCompIso (R := R) f g).hom.app L)).comp
        (parallelSectionsPullback (g.comp f) L) =
      (parallelSectionsPullback f ((pullback g).obj L)).comp (parallelSectionsPullback g L) := by
  apply LinearMap.ext
  intro s
  apply parallelSections_ext
  intro x
  simp only [LinearMap.comp_apply, parallelSectionsMap_apply, parallelSectionsPullback_apply,
    pullbackCompIso_hom_app_app]
  rfl

/-- Contravariant section pullback commutes with covariant coefficient pushforward. -/
theorem parallelSectionsPullback_naturality {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L K : LocalCoefficientSystem.{u, v₂, w} R Y} (η : L ⟶ K) :
    (parallelSectionsPullback f K).comp (parallelSectionsMap η) =
      (parallelSectionsMap ((pullback f).map η)).comp (parallelSectionsPullback f L) := by
  ext s x
  rfl

/-- Elementwise naturality of `parallelSectionsPullback` with respect to `parallelSectionsMap`. -/
@[simp↓]
theorem parallelSectionsPullback_parallelSectionsMap {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (f : C(X, Y)) {L K : LocalCoefficientSystem.{u, v₂, w} R Y} (η : L ⟶ K)
    (s : parallelSections L) :
    parallelSectionsPullback f K (parallelSectionsMap η s) =
      parallelSectionsMap ((pullback f).map η) (parallelSectionsPullback f L s) := by
  ext x
  rfl

end ParallelSections

section GlobalSectionsFunctor

/-- The global-sections functor $\Gamma(X, -) : \mathsf{Loc}_R(X) \to \mathsf{Mod}_R$ sending each
local coefficient system $L$ to its $R$-module of parallel global sections. -/
@[expose] def globalSectionsFunctor (R : Type u) [Ring R] (X : TopCat.{v}) :
    LocalCoefficientSystem.{u, v, max v w} R X ⥤ ModuleCat.{max v w} R where
  obj L := ModuleCat.of R (parallelSections L)
  map η := ModuleCat.ofHom (parallelSectionsMap η)
  map_id L := by
    apply ModuleCat.hom_ext
    simp
  map_comp η θ := by
    apply ModuleCat.hom_ext
    simp

/-- Object evaluation of `globalSectionsFunctor R X` at `L` is
`ModuleCat.of R (parallelSections L)`. -/
@[simp] theorem globalSectionsFunctor_obj {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    (globalSectionsFunctor.{u, v, w} R X).obj L = ModuleCat.of R (parallelSections L) := by rfl

/-- Morphism evaluation of `globalSectionsFunctor R X` at `η` is
`ModuleCat.ofHom (parallelSectionsMap η)`. -/
@[simp] theorem globalSectionsFunctor_map {R : Type u} [Ring R] {X : TopCat.{v}}
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    (globalSectionsFunctor.{u, v, w} R X).map η = ModuleCat.ofHom (parallelSectionsMap η) := by
  rfl

/-- `globalSectionsFunctor` is an additive functor. -/
instance instAdditiveGlobalSectionsFunctor {R : Type u} [Ring R] {X : TopCat.{v}} :
    (globalSectionsFunctor.{u, v, w} R X).Additive where
  map_add {_ _} η θ := by
    simp only [globalSectionsFunctor_map]
    apply ModuleCat.hom_ext
    rw [parallelSectionsMap_add]
    rfl

/-- Over a commutative ring $R$, `globalSectionsFunctor` is $R$-linear. -/
instance instLinearGlobalSectionsFunctor {R : Type u} [CommRing R] {X : TopCat.{v}} :
    (globalSectionsFunctor.{u, v, w} R X).Linear R where
  map_smul {_ _} η r := by
    simp only [globalSectionsFunctor_map]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply parallelSections_ext
    intro x
    rfl

end GlobalSectionsFunctor

/-! ### Constant-system adjunction, homotopy compatibility, and groupoid limit -/

section AdjunctionAndLimit

variable {R : Type u} [Ring R] {X : TopCat.{v}}

/-- Natural bijection $\mathrm{Hom}_{\mathsf{Loc}_R(X)}(\underline{M}, L) \simeq
\mathrm{Hom}_R(M, \Gamma(X, L))$ between morphisms out of a constant local system and $R$-linear
maps into parallel global sections. -/
def constantHomEquivParallelSections (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    ((constantFunctor X).obj M ⟶ L) ≃ (M →ₗ[R] parallelSections L) where
  toFun η :=
    { toFun m := ⟨fun x ↦ η.app (FundamentalGroupoid.mk x) m, fun {_ _} p ↦ by
        dsimp only
        rw [transport_apply]
        refine (η.naturality_apply p m).symm.trans ?_
        rw [constantFunctor_obj_map]
        rfl⟩
      map_add' m₁ m₂ := by
        ext x
        exact map_add (η.app (FundamentalGroupoid.mk x)).hom m₁ m₂
      map_smul' r m := by
        ext x
        exact map_smul (η.app (FundamentalGroupoid.mk x)).hom r m }
  invFun ψ :=
    { app x := ModuleCat.ofHom ((parallelSectionsEval L x.as).comp ψ)
      naturality {x y} p := by
        ext m
        rw [constantFunctor_obj_map]
        exact (map_parallelSectionsEval L p (ψ m)).symm }
  left_inv η := by
    ext x m
    rfl
  right_inv ψ := by
    ext m x
    rfl

/-- Forward evaluation of `constantHomEquivParallelSections` at `η`, `m`, and `x`. -/
@[simp, grind =] theorem constantHomEquivParallelSections_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (η : (constantFunctor X).obj M ⟶ L)
    (m : M) (x : X) :
    (constantHomEquivParallelSections M L η m).1 x = η.app (FundamentalGroupoid.mk x) m := by rfl

/-- Inverse evaluation of `constantHomEquivParallelSections` at `ψ`, `x`, and `m`. -/
@[simp↓, grind =] theorem constantHomEquivParallelSections_symm_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (ψ : M →ₗ[R] parallelSections L)
    (x : FundamentalGroupoid X) (m : M) :
    ((constantHomEquivParallelSections M L).symm ψ).app x m = (ψ m).1 x.as := by rfl

/-- Naturality of `constantHomEquivParallelSections` in the source $R$-module $M$. -/
theorem constantHomEquivParallelSections_comp_left {N M : ModuleCat.{w} R} (φ : N ⟶ M)
    (L : LocalCoefficientSystem.{u, v, w} R X) (η : (constantFunctor X).obj M ⟶ L) :
    constantHomEquivParallelSections N L ((constantFunctor X).map φ ≫ η) =
      (constantHomEquivParallelSections M L η).comp φ.hom := by
  ext n x
  rfl

/-- Naturality of `constantHomEquivParallelSections` in the target local system $L$. -/
theorem constantHomEquivParallelSections_comp_right (M : ModuleCat.{w} R)
    {L K : LocalCoefficientSystem.{u, v, w} R X} (θ : L ⟶ K)
    (η : (constantFunctor X).obj M ⟶ L) :
    constantHomEquivParallelSections M K (η ≫ θ) =
      (parallelSectionsMap θ).comp (constantHomEquivParallelSections M L η) := by
  ext m x
  rfl

/-- Additive equivalence $\mathrm{Hom}_{\mathsf{Loc}_R(X)}(\underline{M}, L) \simeq_+
\mathrm{Hom}_R(M, \Gamma(X, L))$ upgrading `constantHomEquivParallelSections`. -/
def constantHomAddEquivParallelSections (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    ((constantFunctor X).obj M ⟶ L) ≃+ (M →ₗ[R] parallelSections L) where
  __ := constantHomEquivParallelSections M L
  map_add' _ _ := by
    apply LinearMap.ext
    intro m
    ext x
    rfl

/-- Forgetting addition on `constantHomAddEquivParallelSections` recovers
`constantHomEquivParallelSections`. -/
@[simp] theorem constantHomAddEquivParallelSections_toEquiv (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    (constantHomAddEquivParallelSections M L :
      ((constantFunctor X).obj M ⟶ L) ≃ (M →ₗ[R] parallelSections L)) =
        constantHomEquivParallelSections M L := by
  rfl

/-- Forward evaluation of `constantHomAddEquivParallelSections` at `η`, `m`, and `x`. -/
@[simp] theorem constantHomAddEquivParallelSections_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (η : (constantFunctor X).obj M ⟶ L)
    (m : M) (x : X) :
    (constantHomAddEquivParallelSections M L η m).1 x =
      η.app (FundamentalGroupoid.mk x) m := by rfl

/-- Inverse evaluation of `constantHomAddEquivParallelSections` at `ψ`, `x`, and `m`. -/
@[simp↓] theorem constantHomAddEquivParallelSections_symm_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (ψ : M →ₗ[R] parallelSections L)
    (x : FundamentalGroupoid X) (m : M) :
    ((constantHomAddEquivParallelSections M L).symm ψ).app x m = (ψ m).1 x.as := by rfl

/-- Evaluation at $1_R \in R$ identifies morphisms $\underline{R} \to L$ with parallel global
sections $\Gamma(X, L)$ as additive groups. -/
def constantRingHomAddEquivParallelSections (L : LocalCoefficientSystem.{u, v, u} R X) :
    ((constantFunctor X).obj (ModuleCat.of R R) ⟶ L) ≃+ parallelSections L :=
  (constantHomAddEquivParallelSections (ModuleCat.of R R) L).trans
    (LinearMap.ringLmapEquivSelf R ℕ (parallelSections L)).toAddEquiv

/-- Evaluating `constantRingHomAddEquivParallelSections` at `η` and `x` returns
`η.app (FundamentalGroupoid.mk x) (1 : R)`. -/
@[simp] theorem constantRingHomAddEquivParallelSections_apply
    (L : LocalCoefficientSystem.{u, v, u} R X)
    (η : (constantFunctor X).obj (ModuleCat.of R R) ⟶ L) (x : X) :
    (constantRingHomAddEquivParallelSections L η).1 x =
      η.app (FundamentalGroupoid.mk x) (1 : R) := by rfl

/-- The inverse of `constantRingHomAddEquivParallelSections` sends `s` to scalar multiplication
by `s.1 x.as`. -/
@[simp↓] theorem constantRingHomAddEquivParallelSections_symm_apply
    (L : LocalCoefficientSystem.{u, v, u} R X) (s : parallelSections L)
    (x : FundamentalGroupoid X) (r : R) :
    ((constantRingHomAddEquivParallelSections L).symm s).app x r = r • s.1 x.as := by rfl

/-- Naturality of `constantRingHomAddEquivParallelSections` in $L$. -/
theorem constantRingHomAddEquivParallelSections_naturality
    {L K : LocalCoefficientSystem.{u, v, u} R X} (θ : L ⟶ K)
    (η : (constantFunctor X).obj (ModuleCat.of R R) ⟶ L) :
    constantRingHomAddEquivParallelSections K (η ≫ θ) =
      parallelSectionsMap θ (constantRingHomAddEquivParallelSections L η) := by rfl

/-- Homotopy compatibility of parallel global section pullback: for a homotopy $H : f \simeq g$
between continuous maps $f, g : C(X, Y)$, the homotopy transport morphism $(H_*)_L : f^*L \to g^*L$
carries $f^*(s)$ to $g^*(s)$ for every $s \in \Gamma(Y, L)$. -/
@[simp↓] theorem parallelSectionsMap_pullbackHomotopyIso_hom_apply
    {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {f g : C(X, Y)} (H : f.Homotopy g)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (s : parallelSections L) :
    parallelSectionsMap ((pullbackHomotopyIso H).hom.app L) (parallelSectionsPullback f L s) =
      parallelSectionsPullback g L s := by
  ext x
  rw [parallelSectionsMap_apply, pullbackHomotopyIso_hom_app_app, parallelSectionsPullback_apply,
    parallelSectionsPullback_apply]
  exact (transport_apply L ⟦H.evalAt x⟧ (s.1 (f x))).symm.trans (s.2 ⟦H.evalAt x⟧)

/-- Linear-map form of homotopy compatibility for `parallelSectionsPullback`. -/
theorem parallelSectionsMap_pullbackHomotopyIso_hom_comp
    {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {f g : C(X, Y)} (H : f.Homotopy g)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    (parallelSectionsMap ((pullbackHomotopyIso H).hom.app L)).comp
        (parallelSectionsPullback f L) =
      parallelSectionsPullback g L := by
  ext s x
  exact congrArg (fun t ↦ t.1 x) (parallelSectionsMap_pullbackHomotopyIso_hom_apply H L s)

/-- Inverse homotopy transport carries $g^*(s)$ back to $f^*(s)$ for every $s \in \Gamma(Y, L)$. -/
@[simp↓] theorem parallelSectionsMap_pullbackHomotopyIso_inv_apply
    {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {f g : C(X, Y)} (H : f.Homotopy g)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (s : parallelSections L) :
    parallelSectionsMap ((pullbackHomotopyIso H).inv.app L) (parallelSectionsPullback g L s) =
      parallelSectionsPullback f L s := by
  rw [← parallelSectionsMap_pullbackHomotopyIso_hom_apply H L s, ← LinearMap.comp_apply,
    ← parallelSectionsMap_comp, Iso.hom_inv_id_app, parallelSectionsMap_id, LinearMap.id_apply]

/-- The canonical cone over $L : \Pi_1(X) \to \mathsf{Mod}_R$ with apex $\Gamma(X, L)$ and
projections $\mathrm{ev}_x : \Gamma(X, L) \to L(x)$. -/
@[expose, simps pt π_app]
def parallelSectionsCone (L : LocalCoefficientSystem.{u, v, max v w} R X) : Limits.Cone L where
  pt := ModuleCat.of R (parallelSections L)
  π :=
    { app x := ModuleCat.ofHom (parallelSectionsEval L x.as)
      naturality {_ _} p := by
        ext s
        rw [Functor.const_obj_map]
        exact (map_parallelSectionsEval L p s).symm }

/-- `parallelSectionsCone L` exhibits $\Gamma(X, L)$ as a categorical limit of
$L : \Pi_1(X) \to \mathsf{Mod}_R$. -/
def isLimitParallelSectionsCone (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    Limits.IsLimit (parallelSectionsCone L) where
  lift c := ModuleCat.ofHom
    { toFun w := ⟨fun x ↦ c.π.app (FundamentalGroupoid.mk x) w, fun {_ _} p ↦ by
        dsimp only
        rw [transport_apply]
        exact c.w_apply p w⟩
      map_add' u v := by
        ext x
        exact map_add (c.π.app (FundamentalGroupoid.mk x)).hom u v
      map_smul' r u := by
        ext x
        exact map_smul (c.π.app (FundamentalGroupoid.mk x)).hom r u }
  fac _ _ := by
    ext w
    rfl
  uniq c m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply parallelSections_ext
    intro x
    exact congrArg (fun f ↦ f.hom w) (hm (FundamentalGroupoid.mk x))

/-- Canonical isomorphism $\Gamma(X, L) \xrightarrow{\sim} \lim_{\Pi_1(X)} L$ in $\mathsf{Mod}_R$
identifying parallel global sections with the groupoid limit of $L$. -/
def parallelSectionsIsoLimit (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    ModuleCat.of R (parallelSections L) ≅ Limits.limit L :=
  (isLimitParallelSectionsCone L).conePointUniqueUpToIso (Limits.limit.isLimit L)

/-- Composing `(parallelSectionsIsoLimit L).hom` with the limit projection `Limits.limit.π L x`
recovers section evaluation at `x.as`. -/
@[reassoc (attr := simp)]
theorem parallelSectionsIsoLimit_hom_π (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (x : FundamentalGroupoid X) :
    (parallelSectionsIsoLimit L).hom ≫ Limits.limit.π L x =
      ModuleCat.ofHom (parallelSectionsEval L x.as) :=
  (isLimitParallelSectionsCone L).conePointUniqueUpToIso_hom_comp (Limits.limit.isLimit L) x

/-- Composing `(parallelSectionsIsoLimit L).inv` with section evaluation at `x.as` recovers the
limit projection `Limits.limit.π L x`. -/
@[reassoc (attr := simp)]
theorem parallelSectionsIsoLimit_inv_eval (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (x : FundamentalGroupoid X) :
    (parallelSectionsIsoLimit L).inv ≫ ModuleCat.ofHom (parallelSectionsEval L x.as) =
      Limits.limit.π L x :=
  (isLimitParallelSectionsCone L).conePointUniqueUpToIso_inv_comp (Limits.limit.isLimit L) x

/-- Naturality of `parallelSectionsIsoLimit` with respect to morphisms of local systems. -/
@[reassoc] theorem parallelSectionsIsoLimit_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    (globalSectionsFunctor.{u, v, w} R X).map η ≫ (parallelSectionsIsoLimit K).hom =
      (parallelSectionsIsoLimit L).hom ≫ Limits.limMap η := by
  change ModuleCat.ofHom (parallelSectionsMap η) ≫ (parallelSectionsIsoLimit K).hom = _
  apply Limits.limit.hom_ext
  intro x
  rw [Category.assoc, parallelSectionsIsoLimit_hom_π, Category.assoc, Limits.limMap_π,
    parallelSectionsIsoLimit_hom_π_assoc]
  rfl

/-- Inverse naturality of `parallelSectionsIsoLimit` with respect to morphisms of local
coefficient systems. -/
@[reassoc] theorem parallelSectionsIsoLimit_inv_naturality
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    Limits.limMap η ≫ (parallelSectionsIsoLimit K).inv =
      (parallelSectionsIsoLimit L).inv ≫ (globalSectionsFunctor.{u, v, w} R X).map η := by
  change Limits.limMap η ≫ (parallelSectionsIsoLimit K).inv =
    (parallelSectionsIsoLimit L).inv ≫ ModuleCat.ofHom (parallelSectionsMap η)
  have hnat : ModuleCat.ofHom (parallelSectionsMap η) ≫ (parallelSectionsIsoLimit K).hom =
      (parallelSectionsIsoLimit L).hom ≫ Limits.limMap η :=
    parallelSectionsIsoLimit_hom_naturality η
  rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]

end AdjunctionAndLimit

section CategoricalAdjunction

/-- Right-adjointness $\underline{(-)} \dashv \Gamma(X, -)$ between the constant local system
functor and the global-sections functor. -/
def constantGlobalSectionsAdjunction (R : Type u) [Ring R] (X : TopCat.{v}) :
    constantFunctor.{u, v, max v w} (R := R) X ⊣ globalSectionsFunctor.{u, v, w} R X :=
  Adjunction.mkOfHomEquiv
    { homEquiv M L :=
        (constantHomEquivParallelSections M L).trans
          { toFun ψ := ModuleCat.ofHom ψ
            invFun f := f.hom
            left_inv _ := rfl
            right_inv _ := rfl }
      homEquiv_naturality_left_symm {N M L} φ g := by
        ext x n
        rfl
      homEquiv_naturality_right {M L K} η θ := by
        rw [globalSectionsFunctor_map]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply parallelSections_ext
        intro x
        rfl }

/-- Forward hom-set bijection of `constantGlobalSectionsAdjunction` agrees with
`constantHomEquivParallelSections`. -/
@[simp]
theorem constantGlobalSectionsAdjunction_homEquiv_apply {R : Type u} [Ring R] {X : TopCat.{v}}
    (M : ModuleCat.{max v w} R) (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (η : (constantFunctor X).obj M ⟶ L) :
    (constantGlobalSectionsAdjunction.{u, v, w} R X).homEquiv M L η =
      ModuleCat.ofHom (constantHomEquivParallelSections M L η) := by rfl

/-- Inverse hom-set bijection of `constantGlobalSectionsAdjunction` agrees with
`(constantHomEquivParallelSections M L).symm`. -/
@[simp] theorem constantGlobalSectionsAdjunction_homEquiv_symm_apply {R : Type u} [Ring R]
    {X : TopCat.{v}} (M : ModuleCat.{max v w} R)
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (f : M ⟶ (globalSectionsFunctor.{u, v, w} R X).obj L) :
    ((constantGlobalSectionsAdjunction.{u, v, w} R X).homEquiv M L).symm f =
      (constantHomEquivParallelSections M L).symm f.hom := by rfl

/-- The unit of `constantGlobalSectionsAdjunction` at `M` embeds `m` as the constant parallel
section. -/
@[simp↓] theorem constantGlobalSectionsAdjunction_unit_app {R : Type u} [Ring R] {X : TopCat.{v}}
    (M : ModuleCat.{max v w} R) (m : M) (x : X) :
    ((constantGlobalSectionsAdjunction.{u, v, w} R X).unit.app M m).1 x = m := by rfl

/-- The counit of `constantGlobalSectionsAdjunction` at `L` evaluates parallel sections at `x.as`.
-/
@[simp↓]
theorem constantGlobalSectionsAdjunction_counit_app_app {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : FundamentalGroupoid X)
    (s : parallelSections L) :
    ((constantGlobalSectionsAdjunction.{u, v, w} R X).counit.app L).app x s = s.1 x.as := by rfl

/-- `globalSectionsFunctor` is a right adjoint, hence preserves all limits. -/
instance instIsRightAdjointGlobalSectionsFunctor {R : Type u} [Ring R] {X : TopCat.{v}} :
    (globalSectionsFunctor.{u, v, w} R X).IsRightAdjoint :=
  (constantGlobalSectionsAdjunction.{u, v, w} R X).isRightAdjoint

/-- `constantFunctor` is a left adjoint, hence preserves all colimits. -/
instance instIsLeftAdjointConstantFunctor {R : Type u} [Ring R] {X : TopCat.{v}} :
    (constantFunctor.{u, v, max v w} (R := R) X).IsLeftAdjoint :=
  (constantGlobalSectionsAdjunction.{u, v, w} R X).isLeftAdjoint

end CategoricalAdjunction

section AdjunctionCommRing

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- Over a commutative ring $R$, morphisms $\underline{M} \to L$ are $R$-linearly isomorphic to
$\mathrm{Hom}_R(M, \Gamma(X, L))$. -/
def constantHomLinearEquivParallelSections (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    ((constantFunctor X).obj M ⟶ L) ≃ₗ[R] (M →ₗ[R] parallelSections L) where
  __ := constantHomAddEquivParallelSections M L
  map_smul' _ _ := by
    apply LinearMap.ext
    intro m
    ext x
    rfl

/-- Forgetting scalar multiplication on `constantHomLinearEquivParallelSections` recovers
`constantHomAddEquivParallelSections`. -/
@[simp] theorem constantHomLinearEquivParallelSections_toAddEquiv (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    (constantHomLinearEquivParallelSections M L).toAddEquiv =
      constantHomAddEquivParallelSections M L := by rfl

/-- Forward evaluation of `constantHomLinearEquivParallelSections` at `η`, `m`, and `x`. -/
@[simp] theorem constantHomLinearEquivParallelSections_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (η : (constantFunctor X).obj M ⟶ L)
    (m : M) (x : X) :
    (constantHomLinearEquivParallelSections M L η m).1 x =
      η.app (FundamentalGroupoid.mk x) m := by rfl

/-- Inverse evaluation of `constantHomLinearEquivParallelSections` at `ψ`, `x`, and `m`. -/
@[simp↓] theorem constantHomLinearEquivParallelSections_symm_apply (M : ModuleCat.{w} R)
    (L : LocalCoefficientSystem.{u, v, w} R X) (ψ : M →ₗ[R] parallelSections L)
    (x : FundamentalGroupoid X) (m : M) :
    ((constantHomLinearEquivParallelSections M L).symm ψ).app x m = (ψ m).1 x.as := by rfl

/-- Over a commutative ring $R$, evaluation at $1_R \in R$ gives an $R$-linear isomorphism
$\mathrm{Hom}_{\mathsf{Loc}_R(X)}(\underline{R}, L) \simeq_R \Gamma(X, L)$. -/
def constantRingHomLinearEquivParallelSections (L : LocalCoefficientSystem.{u, v, u} R X) :
    ((constantFunctor X).obj (ModuleCat.of R R) ⟶ L) ≃ₗ[R] parallelSections L :=
  (constantHomLinearEquivParallelSections (ModuleCat.of R R) L).trans
    (LinearMap.ringLmapEquivSelf R R (parallelSections L))

/-- Evaluating `constantRingHomLinearEquivParallelSections` at `η` and `x` returns
`η.app (FundamentalGroupoid.mk x) (1 : R)`. -/
@[simp] theorem constantRingHomLinearEquivParallelSections_apply
    (L : LocalCoefficientSystem.{u, v, u} R X)
    (η : (constantFunctor X).obj (ModuleCat.of R R) ⟶ L) (x : X) :
    (constantRingHomLinearEquivParallelSections L η).1 x =
      η.app (FundamentalGroupoid.mk x) (1 : R) := by rfl

/-- The inverse of `constantRingHomLinearEquivParallelSections` sends `s` to scalar multiplication
by `s.1 x.as`. -/
@[simp↓] theorem constantRingHomLinearEquivParallelSections_symm_apply
    (L : LocalCoefficientSystem.{u, v, u} R X) (s : parallelSections L)
    (x : FundamentalGroupoid X) (r : R) :
    ((constantRingHomLinearEquivParallelSections L).symm s).app x r = r • s.1 x.as := by rfl

end AdjunctionCommRing

end TauCeti.LocalCoefficientSystem
