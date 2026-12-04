module

public import PaperLib.AlgebraicTopology.LocalCoefficient.GlobalSection.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

import TauCeti.AlgebraicTopology.Singular.Twisted.Zero

/-!
# Zeroth Direct Singular Cohomology and Parallel Global Sections

For a ring $R$, a topological space $X$, and a local coefficient system
$L : \Pi_1(X) \to \mathsf{Mod}_R$, this module identifies the $0$-cocycles $\ker(d^0)$ and zeroth
direct singular cohomology $H^0(X; L)$ with the $R$-module of parallel global sections
$\Gamma(X, L)$ and with the categorical groupoid limit $\lim_{\Pi_1(X)} L$, naturally in
coefficient morphisms and compatibly with continuous pullback.

## Main declarations

- `TauCeti.LocalCoefficientSystem.cochainZeroPointEval`,
  `TauCeti.LocalCoefficientSystem.cochainZeroKerEquivParallelSections`: pointwise evaluation of
  $0$-cochains and canonical $R$-linear isomorphism $\ker(d^0) \simeq_R \Gamma(X, L)$.
- `TauCeti.LocalCoefficientSystem.cohomologyZeroEval`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoParallelSections`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoParallelSections_hom_naturality`,
  `TauCeti.LocalCoefficientSystem.cohomologyPullback_zero_comp_hom`: canonical isomorphism
  $H^0(X; L) \cong \Gamma(X, L)$, natural in $L$ and compatible with continuous pullback.
- `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoLimit`,
  `TauCeti.LocalCoefficientSystem.cohomologyZeroIsoLimit_hom_naturality`: canonical groupoid-limit
  identification $H^0(X; L) \cong \lim_{\Pi_1(X)} L$.
-/

public section

noncomputable section

open CategoryTheory Limits SimplexCategory Simplicial Convexity
open TauCeti.TopCat

universe u v w

namespace TauCeti.LocalCoefficientSystem

/-! ### Zeroth direct singular cohomology -/

section ZerothCohomology

variable {R : Type u} [Ring R] {X : TopCat.{v}}

private lemma initialVertex_toSSetObj₀Equiv_symm (x : X) :
    initialVertex (TopCat.toSSetObj₀Equiv.symm x) = FundamentalGroupoid.mk x := by
  simp

/-- Pointwise evaluation of a direct singular $0$-cochain at the constant $0$-simplex of $x \in X$,
landing in the fibre $L(x)$. -/
def cochainZeroPointEval (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    (cochainComplex L).X 0 →ₗ[R] L.obj (FundamentalGroupoid.mk x) :=
  (L.map (eqToHom (initialVertex_toSSetObj₀Equiv_symm x))).hom.comp
    (cochainComplexEval L 0 (TopCat.toSSetObj₀Equiv.symm x))

/-- Defining equation for `cochainZeroPointEval`. -/
theorem cochainZeroPointEval_def (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    cochainZeroPointEval L x =
      (L.map (eqToHom (by simp))).hom.comp
        (cochainComplexEval L 0 (TopCat.toSSetObj₀Equiv.symm x)) := by rfl

private lemma eqToHom_cochainComplexEval_zero (L : LocalCoefficientSystem.{u, v, w} R X)
    (c : (cochainComplex L).X 0) (σ : (TopCat.toSSet.obj X) _⦋0⦌) {x : X}
    (h : TopCat.toSSetObj₀Equiv σ = x) :
    L.map (eqToHom ((initialVertex_zero σ).trans (congrArg FundamentalGroupoid.mk h)))
        (cochainComplexEval L 0 σ c) = cochainZeroPointEval L x c := by
  obtain rfl : σ = TopCat.toSSetObj₀Equiv.symm x := (Equiv.eq_symm_apply _).2 h
  rfl

private lemma cochainComplex_zero_ext_point (L : LocalCoefficientSystem.{u, v, w} R X)
    {c d : (cochainComplex L).X 0}
    (h : ∀ x : X, cochainZeroPointEval L x c = cochainZeroPointEval L x d) : c = d := by
  apply cochainComplex_ext
  intro σ
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective σ
  apply (ModuleCat.mono_iff_injective
    (L.map (eqToHom (initialVertex_toSSetObj₀Equiv_symm x)))).1 inferInstance
  exact h x

private def zeroCochainOfFamily (L : LocalCoefficientSystem.{u, v, w} R X) :
    (∀ x : X, L.obj (FundamentalGroupoid.mk x)) →ₗ[R] (cochainComplex L).X 0 :=
  (cochainComplexXIso L 0).inv.hom.comp
    (LinearMap.pi fun σ ↦
      (L.map (eqToHom (initialVertex_zero σ).symm)).hom.comp
        (LinearMap.proj (TopCat.toSSetObj₀Equiv σ)))

private lemma cochainZeroPointEval_zeroCochainOfFamily (L : LocalCoefficientSystem.{u, v, w} R X)
    (s : ∀ x : X, L.obj (FundamentalGroupoid.mk x)) (x : X) :
    cochainZeroPointEval L x (zeroCochainOfFamily L s) = s x := by
  change L.map (eqToHom (initialVertex_toSSetObj₀Equiv_symm x))
      (cochainComplexEval L 0 (TopCat.toSSetObj₀Equiv.symm x)
        ((cochainComplexXIso L 0).inv (fun σ ↦
          L.map (eqToHom (initialVertex_zero σ).symm) (s (TopCat.toSSetObj₀Equiv σ))))) = s x
  rw [cochainComplexXIso_inv_eval, ← L.map_comp_apply, eqToHom_trans]
  have hx : TopCat.toSSetObj₀Equiv (TopCat.toSSetObj₀Equiv.symm x) = x :=
    TopCat.toSSetObj₀Equiv.apply_symm_apply x
  have hcast : ∀ {y : X} (hy : y = x),
      L.map (eqToHom (congrArg FundamentalGroupoid.mk hy)) (s y) = s x := by
    rintro y rfl
    simp
  exact hcast hx

private def simplexEdgePath : Path (toTopInitialVertex ⦋1⦌)
    (toTop.{v}.map (δ (0 : Fin 2)) (toTopInitialVertex ⦋0⦌)) where
  toFun t := ULift.up (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by apply ULift.ext; simp
  target' := by
    apply ULift.ext
    rw [toTop_map_toTopInitialVertex_down]
    simp
    rfl

private lemma cochainComplex_d_zero_simplex₁ (L : LocalCoefficientSystem.{u, v, w} R X)
    (c : (cochainComplex L).X 0) {x y : X} (γ : Path x y) :
    L.map (eqToHom (initialVertex_simplex₁ γ))
        (cochainComplexEval L 1 (simplex₁ γ.toContinuousMap)
          ((cochainComplex L).d 0 1 c)) =
      L.map (inv (Path.Homotopic.Quotient.mk γ)) (cochainZeroPointEval L y c) -
        cochainZeroPointEval L x c := by
  have hs := (source₁_simplex₁ γ.toContinuousMap).trans γ.source
  have ht := (target₁_simplex₁ γ.toContinuousMap).trans γ.target
  have h₀ : TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj X).map (δ (0 : Fin 2)).op (simplex₁ γ.toContinuousMap)) = y :=
    (toSSetObj₀Equiv_δ_zero _).trans ht
  have h₁ : TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj X).map (δ (1 : Fin 2)).op (simplex₁ γ.toContinuousMap)) = x :=
    (toSSetObj₀Equiv_δ_one _).trans hs
  have ht_map : TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj X).map (δ (0 : Fin 2)).op (simplex₁ γ.toContinuousMap)) =
      TopCat.simplexMap (simplex₁ γ.toContinuousMap)
        (toTop.map (δ (0 : Fin 2)) (toTopInitialVertex ⦋0⦌)) := by
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact congrArg (X.toSSetObjEquiv _ _) (Subsingleton.elim _ _)
  have hstart :
      TopCat.simplexMap (simplex₁ γ.toContinuousMap) (toTopInitialVertex ⦋1⦌) = x :=
    congrArg FundamentalGroupoid.as (initialVertex_simplex₁ γ)
  have hend : TopCat.simplexMap (simplex₁ γ.toContinuousMap)
      (toTop.map (δ (0 : Fin 2)) (toTopInitialVertex ⦋0⦌)) = y :=
    ht_map.symm.trans h₀
  have hp : (simplexEdgePath.map (TopCat.simplexMap
      (simplex₁ γ.toContinuousMap)).continuous).cast hstart.symm hend.symm = γ := by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact (path₁_apply (simplex₁ γ.toContinuousMap) t).symm.trans
      (path₁_simplex₁_apply γ.toContinuousMap t)
  have he₀ : eqToHom (initialVertex_simplex₁ γ).symm ≫
      vertexTransport (δ (0 : Fin 2)).op (simplex₁ γ.toContinuousMap) ≫
        eqToHom ((initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk h₀)) =
      Path.Homotopic.Quotient.mk γ := by
    rw [vertexTransport_eq_mk (δ (0 : Fin 2)).op _ simplexEdgePath]
    exact (FundamentalGroupoid.conj_eqToHom
      (p := Path.Homotopic.Quotient.mk (simplexEdgePath.map
        (TopCat.simplexMap (simplex₁ γ.toContinuousMap)).continuous))
      hstart.symm hend.symm).trans
      ((Path.Homotopic.Quotient.mk_cast _ _ _).symm.trans
        (congrArg Path.Homotopic.Quotient.mk hp))
  have hinve₀ : inv (vertexTransport (δ (0 : Fin 2)).op (simplex₁ γ.toContinuousMap)) ≫
      eqToHom (initialVertex_simplex₁ γ) =
      eqToHom ((initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk h₀)) ≫
        inv (Path.Homotopic.Quotient.mk γ) := by
    apply (IsIso.inv_comp_eq _).2
    have hmul : vertexTransport (δ (0 : Fin 2)).op (simplex₁ γ.toContinuousMap) ≫
        eqToHom ((initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk h₀)) =
        eqToHom (initialVertex_simplex₁ γ) ≫ Path.Homotopic.Quotient.mk γ := by
      rw [← he₀]
      simp
    rw [← Category.assoc, hmul, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hinve₁ : inv (vertexTransport (δ (1 : Fin 2)).op (simplex₁ γ.toContinuousMap)) ≫
      eqToHom (initialVertex_simplex₁ γ) =
      eqToHom ((initialVertex_zero _).trans (congrArg FundamentalGroupoid.mk h₁)) := by
    rw [vertexTransport_eq_eqToHom (δ (1 : Fin 2)).op _ (δ_toOrderHom_zero (by decide))]
    simp
  rw [cochainComplex_d_eval, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg, map_sub]
  rw [← L.map_comp_apply, ← L.map_comp_apply, hinve₀, hinve₁, L.map_comp_apply,
    eqToHom_cochainComplexEval_zero L c _ h₀, eqToHom_cochainComplexEval_zero L c _ h₁]

private lemma parallel_of_d_zero_eq_zero (L : LocalCoefficientSystem.{u, v, w} R X)
    (c : (cochainComplex L).X 0) (hc : (cochainComplex L).d 0 1 c = 0) :
    (fun x ↦ cochainZeroPointEval L x c) ∈ parallelSections L := by
  rw [mem_parallelSections_iff]
  intro x y p
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have hd := cochainComplex_d_zero_simplex₁ L c γ
    rw [hc, map_zero, (L.map _).hom.map_zero] at hd
    have heq : L.map (inv (Path.Homotopic.Quotient.mk γ)) (cochainZeroPointEval L y c) =
        cochainZeroPointEval L x c := sub_eq_zero.1 hd.symm
    rw [transport_apply, ← heq, ← L.map_comp_apply, IsIso.inv_hom_id, L.map_id_apply]

private lemma d_zero_zeroCochainOfFamily_eq_zero (L : LocalCoefficientSystem.{u, v, w} R X)
    (s : parallelSections L) :
    (cochainComplex L).d 0 1 (zeroCochainOfFamily L s.1) = 0 := by
  apply cochainComplex_ext
  intro τ
  rw [← simplex₁_path₁ τ]
  apply (ModuleCat.mono_iff_injective
    (L.map (eqToHom (initialVertex_simplex₁ (path₁ τ))))).1 inferInstance
  rw [map_zero, (L.map _).hom.map_zero, cochainComplex_d_zero_simplex₁,
    cochainZeroPointEval_zeroCochainOfFamily, cochainZeroPointEval_zeroCochainOfFamily,
    sub_eq_zero]
  rw [← mem_parallelSections_iff.1 s.2 (Path.Homotopic.Quotient.mk (path₁ τ)), transport_apply,
    ← L.map_comp_apply, IsIso.hom_inv_id, L.map_id_apply]

/-- Canonical $R$-linear isomorphism $\ker(d^0 : C^0(X; L) \to C^1(X; L)) \simeq_R \Gamma(X, L)$
identifying $0$-cocycles of the direct singular cochain complex with parallel global sections. -/
def cochainZeroKerEquivParallelSections (L : LocalCoefficientSystem.{u, v, w} R X) :
    LinearMap.ker ((cochainComplex L).d 0 1).hom ≃ₗ[R] parallelSections L where
  toFun c := ⟨fun x ↦ cochainZeroPointEval L x c.1, parallel_of_d_zero_eq_zero L c.1 c.2⟩
  invFun s := ⟨zeroCochainOfFamily L s.1, d_zero_zeroCochainOfFamily_eq_zero L s⟩
  left_inv c := by
    apply Subtype.ext
    apply cochainComplex_zero_ext_point L
    intro x
    exact cochainZeroPointEval_zeroCochainOfFamily L _ x
  right_inv s := by
    ext x
    exact cochainZeroPointEval_zeroCochainOfFamily L s.1 x
  map_add' c₁ c₂ := by
    ext x
    exact map_add (cochainZeroPointEval L x) c₁.1 c₂.1
  map_smul' r c := by
    ext x
    exact map_smul (cochainZeroPointEval L x) r c.1

/-- Forward evaluation of `cochainZeroKerEquivParallelSections L` at a $0$-cocycle `c` and
point `x`. -/
@[simp] theorem cochainZeroKerEquivParallelSections_apply (L : LocalCoefficientSystem.{u, v, w} R X)
    (c : LinearMap.ker ((cochainComplex L).d 0 1).hom) (x : X) :
    (cochainZeroKerEquivParallelSections L c).1 x = cochainZeroPointEval L x c.1 := by rfl

/-- Evaluating the $0$-cocycle corresponding to a parallel section `s` at `x` recovers `s.1 x`.
-/
@[simp] theorem cochainZeroPointEval_cochainZeroKerEquivParallelSections_symm
    (L : LocalCoefficientSystem.{u, v, w} R X) (s : parallelSections L) (x : X) :
    cochainZeroPointEval L x ((cochainZeroKerEquivParallelSections L).symm s).1 = s.1 x :=
  cochainZeroPointEval_zeroCochainOfFamily L s.1 x

/-- $R$-linear evaluation of zeroth direct singular cohomology $H^0(X; L)$ on the fibre $L(x)$ at
$x \in X$. -/
def cohomologyZeroEval (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    cohomology L 0 →ₗ[R] L.obj (FundamentalGroupoid.mk x) :=
  (cochainZeroPointEval L x).comp
    (((cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0).hom)

/-- Defining equation for `cohomologyZeroEval`. -/
theorem cohomologyZeroEval_def (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    cohomologyZeroEval L x =
      (cochainZeroPointEval L x).comp
        (((cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0).hom) := by rfl

private def zeroCochainInclusion (L : LocalCoefficientSystem.{u, v, w} R X) :
    ModuleCat.of R (parallelSections L) ⟶ (cochainComplex L).X 0 :=
  ModuleCat.ofHom ((zeroCochainOfFamily L).comp (parallelSections L).subtype)

private lemma zeroCochainInclusion_d (L : LocalCoefficientSystem.{u, v, w} R X) :
    zeroCochainInclusion L ≫ (cochainComplex L).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact d_zero_zeroCochainOfFamily_eq_zero L s

private def cohomologyZeroToParallelSections (L : LocalCoefficientSystem.{u, v, w} R X) :
    cohomology L 0 →ₗ[R] parallelSections L where
  toFun u := ⟨fun x ↦ cohomologyZeroEval L x u,
    parallel_of_d_zero_eq_zero L
      (((cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0) u) (by
        rw [← ModuleCat.comp_apply, Category.assoc, HomologicalComplex.iCycles_d,
          Limits.comp_zero]
        rfl)⟩
  map_add' u v := by
    ext x
    exact map_add (cohomologyZeroEval L x) u v
  map_smul' r u := by
    ext x
    exact map_smul (cohomologyZeroEval L x) r u

/-- Canonical isomorphism $H^0(X; L) \xrightarrow{\sim} \Gamma(X, L)$ in $\mathsf{Mod}_R$
between zeroth direct singular cohomology and the $R$-module of parallel global sections. -/
def cohomologyZeroIsoParallelSections (L : LocalCoefficientSystem.{u, v, w} R X) :
    cohomology L 0 ≅ ModuleCat.of R (parallelSections L) where
  hom := ModuleCat.ofHom (cohomologyZeroToParallelSections L)
  inv := (cochainComplex L).liftCycles (zeroCochainInclusion L) 1 (by simp)
      (zeroCochainInclusion_d L) ≫ (cochainComplex L).isoHomologyπ₀.hom
  hom_inv_id := by
    apply (cancel_mono (cochainComplex L).isoHomologyπ₀.inv).1
    apply (cancel_mono ((cochainComplex L).iCycles 0)).1
    have hlift : ((cochainComplex L).liftCycles (zeroCochainInclusion L) 1 (by simp)
        (zeroCochainInclusion_d L) ≫ (cochainComplex L).isoHomologyπ₀.hom) ≫
        (cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0 =
        zeroCochainInclusion L := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.liftCycles_i]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    apply cochainComplex_zero_ext_point L
    intro x
    have hu := congrArg (fun f ↦ cochainZeroPointEval L x
      (f (cohomologyZeroToParallelSections L u))) hlift
    refine (?_ : _ = cochainZeroPointEval L x
        ((((cochainComplex L).liftCycles (zeroCochainInclusion L) 1 (by simp)
          (zeroCochainInclusion_d L) ≫ (cochainComplex L).isoHomologyπ₀.hom) ≫
          (cochainComplex L).isoHomologyπ₀.inv ≫ (cochainComplex L).iCycles 0)
          (cohomologyZeroToParallelSections L u))).trans
      (hu.trans (cochainZeroPointEval_zeroCochainOfFamily L
        (cohomologyZeroToParallelSections L u).1 x))
    rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext s x
    change cohomologyZeroEval L x (((cochainComplex L).liftCycles (zeroCochainInclusion L) 1
      (by simp) (zeroCochainInclusion_d L) ≫ (cochainComplex L).isoHomologyπ₀.hom) s) = s.1 x
    rw [cohomologyZeroEval_def, LinearMap.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc,
      Category.assoc _ _ (cochainComplex L).isoHomologyπ₀.inv, Iso.hom_inv_id, Category.comp_id,
      HomologicalComplex.liftCycles_i]
    exact cochainZeroPointEval_zeroCochainOfFamily L s.1 x

/-- At `x`, the section `(cohomologyZeroIsoParallelSections L).hom u` evaluates to
`cohomologyZeroEval L x u`. -/
@[simp]
theorem cohomologyZeroIsoParallelSections_hom_apply (L : LocalCoefficientSystem.{u, v, w} R X)
    (u : cohomology L 0) (x : X) :
    ((cohomologyZeroIsoParallelSections L).hom u).1 x = cohomologyZeroEval L x u := by rfl

/-- Evaluating `(cohomologyZeroIsoParallelSections L).hom` at `x` recovers
`cohomologyZeroEval L x`. -/
@[simp] theorem parallelSectionsEval_comp_cohomologyZeroIsoParallelSections_hom
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    (parallelSectionsEval L x).comp (cohomologyZeroIsoParallelSections L).hom.hom =
      cohomologyZeroEval L x := by
  ext u
  rw [LinearMap.comp_apply, parallelSectionsEval_apply]
  rfl

/-- Evaluating `(cohomologyZeroIsoParallelSections L).inv s` at `x` returns `s.1 x`. -/
@[simp] theorem cohomologyZeroEval_cohomologyZeroIsoParallelSections_inv
    (L : LocalCoefficientSystem.{u, v, w} R X) (s : parallelSections L) (x : X) :
    cohomologyZeroEval L x ((cohomologyZeroIsoParallelSections L).inv s) = s.1 x := by
  rw [← cohomologyZeroIsoParallelSections_hom_apply, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

/-- Naturality of `cohomologyZeroIsoParallelSections` with respect to morphisms of local
coefficient systems. -/
@[reassoc] theorem cohomologyZeroIsoParallelSections_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) :
    cohomologyCoefficientMap η 0 ≫ (cohomologyZeroIsoParallelSections K).hom =
      (cohomologyZeroIsoParallelSections L).hom ≫ ModuleCat.ofHom (parallelSectionsMap η) := by
  apply ModuleCat.hom_ext
  ext u x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    parallelSectionsMap_apply]
  change cohomologyZeroEval K x (cohomologyCoefficientMap η 0 u) =
    η.app (FundamentalGroupoid.mk x) (cohomologyZeroEval L x u)
  rw [cohomologyZeroEval_def, cohomologyZeroEval_def, LinearMap.comp_apply, LinearMap.comp_apply,
    cohomologyCoefficientMap_eq, ← ModuleCat.comp_apply, ← Category.assoc,
    CochainComplex.isoHomologyπ₀_inv_naturality, Category.assoc,
    HomologicalComplex.cyclesMap_i]
  simp only [ModuleCat.comp_apply, cochainZeroPointEval_def, LinearMap.comp_apply,
    cochainComplexCoefficientMap_eval]
  exact (η.naturality_apply (eqToHom (initialVertex_toSSetObj₀Equiv_symm x)) _).symm

/-- Inverse naturality of `cohomologyZeroIsoParallelSections` with respect to morphisms of local
coefficient systems. -/
@[reassoc] theorem cohomologyZeroIsoParallelSections_inv_naturality
    {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) :
    ModuleCat.ofHom (parallelSectionsMap η) ≫ (cohomologyZeroIsoParallelSections K).inv =
      (cohomologyZeroIsoParallelSections L).inv ≫ cohomologyCoefficientMap η 0 := by
  rw [Iso.comp_inv_eq, Category.assoc, cohomologyZeroIsoParallelSections_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- Compatibility of `cohomologyZeroIsoParallelSections` with contravariant pullback along a
continuous map $f : Y \to X$. -/
@[reassoc] theorem cohomologyPullback_zero_comp_hom {Y : TopCat.{v}} (f : Y ⟶ X)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    cohomologyPullback f L 0 ≫
        (cohomologyZeroIsoParallelSections ((pullback f.hom).obj L)).hom =
      (cohomologyZeroIsoParallelSections L).hom ≫
        ModuleCat.ofHom (parallelSectionsPullback f.hom L) := by
  apply ModuleCat.hom_ext
  ext u y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    parallelSectionsPullback_apply]
  change cohomologyZeroEval ((pullback f.hom).obj L) y (cohomologyPullback f L 0 u) =
    cohomologyZeroEval L (f y) u
  rw [cohomologyZeroEval_def, cohomologyZeroEval_def, LinearMap.comp_apply, LinearMap.comp_apply,
    cohomologyPullback_eq, ← ModuleCat.comp_apply, ← Category.assoc,
    CochainComplex.isoHomologyπ₀_inv_naturality, Category.assoc,
    HomologicalComplex.cyclesMap_i]
  simp only [ModuleCat.comp_apply, cochainZeroPointEval_def, LinearMap.comp_apply,
    cochainComplexPullback_eval, pullback_obj_map]
  have hmap : (FundamentalGroupoid.map f.hom).map
      (eqToHom (initialVertex_toSSetObj₀Equiv_symm y)) =
      eqToHom (initialVertex_toSSetObj₀Equiv_symm (f y)) := by
    rw [eqToHom_map]
    rfl
  rw [hmap]
  rfl

/-- Compatibility of `(cohomologyZeroIsoParallelSections _).inv` with contravariant pullback
along a continuous map $f : Y \to X$. -/
@[reassoc]
theorem cohomologyZeroIsoParallelSections_inv_comp_pullback {Y : TopCat.{v}} (f : Y ⟶ X)
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    ModuleCat.ofHom (parallelSectionsPullback f.hom L) ≫
        (cohomologyZeroIsoParallelSections ((pullback f.hom).obj L)).inv =
      (cohomologyZeroIsoParallelSections L).inv ≫ cohomologyPullback f L 0 := by
  rw [Iso.comp_inv_eq, Category.assoc, cohomologyPullback_zero_comp_hom, Iso.inv_hom_id_assoc]

/-- Canonical isomorphism $H^0(X; L) \xrightarrow{\sim} \lim_{\Pi_1(X)} L$ identifying zeroth
direct singular cohomology with the categorical limit of $L$ over the fundamental groupoid. -/
def cohomologyZeroIsoLimit (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    cohomology L 0 ≅ Limits.limit L :=
  cohomologyZeroIsoParallelSections L ≪≫ parallelSectionsIsoLimit L

/-- Composing `(cohomologyZeroIsoLimit L).hom` with the limit projection `Limits.limit.π L x`
recovers zeroth cohomology evaluation at `x.as`. -/
@[reassoc (attr := simp)]
theorem cohomologyZeroIsoLimit_hom_π (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (x : FundamentalGroupoid X) :
    (cohomologyZeroIsoLimit L).hom ≫ Limits.limit.π L x =
      ModuleCat.ofHom (cohomologyZeroEval L x.as) := by
  simp only [cohomologyZeroIsoLimit, Iso.trans_hom, Category.assoc, parallelSectionsIsoLimit_hom_π]
  apply ModuleCat.hom_ext
  exact parallelSectionsEval_comp_cohomologyZeroIsoParallelSections_hom L x.as

/-- Composing `(cohomologyZeroIsoLimit L).inv` with zeroth cohomology evaluation at `x.as` recovers
the limit projection `Limits.limit.π L x`. -/
@[simp, reassoc]
theorem cohomologyZeroIsoLimit_inv_eval (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (x : FundamentalGroupoid X) :
    (cohomologyZeroIsoLimit L).inv ≫ ModuleCat.ofHom (cohomologyZeroEval L x.as) =
      Limits.limit.π L x :=
  (Iso.inv_comp_eq (cohomologyZeroIsoLimit L)).2 (cohomologyZeroIsoLimit_hom_π L x).symm

/-- Naturality of `cohomologyZeroIsoLimit` with respect to morphisms of local systems. -/
@[reassoc] theorem cohomologyZeroIsoLimit_hom_naturality
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    cohomologyCoefficientMap η 0 ≫ (cohomologyZeroIsoLimit K).hom =
      (cohomologyZeroIsoLimit L).hom ≫ Limits.limMap η := by
  have hnat : ModuleCat.ofHom (parallelSectionsMap η) ≫ (parallelSectionsIsoLimit K).hom =
      (parallelSectionsIsoLimit L).hom ≫ Limits.limMap η :=
    parallelSectionsIsoLimit_hom_naturality η
  simp only [cohomologyZeroIsoLimit, Iso.trans_hom,
    cohomologyZeroIsoParallelSections_hom_naturality_assoc, Category.assoc, hnat]

end ZerothCohomology

end TauCeti.LocalCoefficientSystem
