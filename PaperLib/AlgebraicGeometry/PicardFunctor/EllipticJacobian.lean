module

public import PaperLib.AlgebraicGeometry.PicardFunctor.Splitting
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange

import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PointSeparation

/-!
# Field-Point Evaluation of $\mathrm{Pic}^0$ and Elliptic Curve Self-Duality

Over a base field $K$, the degree-zero relative Picard functor $\mathrm{Pic}^0_{X/K}$ of a smooth
proper geometrically connected curve $f \colon X \to \mathrm{Spec}\,K$ evaluates at field
extensions $L / K$ to the classical degree-zero Picard group $\mathrm{Pic}^0(X_L)$ of the
base-changed curve $X_L = \mathrm{Spec}\,L \times_{\mathrm{Spec}\,K} X$. When $X = E$ is the
projective Weierstrass model of an elliptic curve $W$ over $K$, the Mordell–Weil group $W_L(L)$
identifies canonically as an abelian group with $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,L)$, the
pointed Abel–Jacobi map separates $L$-rational points for every field extension $L / K$, and the
congruent-number curve $y^2 = x^3 - x$ over $\mathbb{Q}$ exhibits three distinct non-identity
rational two-torsion classes in $\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$.

## Main declarations

- `TauCeti.AlgebraicGeometry.LineBundleClass.picZeroOfHom`: the degree-zero Picard subgroup
  $\mathrm{Pic}^0(X)$ of a smooth proper geometrically connected curve $f \colon X \to
  \mathrm{Spec}\,K$.
- `TauCeti.AlgebraicGeometry.pullback_snd_mem_relativePicardDegreeZeroSubfunctor_iff`,
  `TauCeti.AlgebraicGeometry.pullback_snd_mem_relativePicardDegreeZeroSubgroup_iff`: pullback
  along $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$ lands in
  $\mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,K)$ if and only if $\deg_K = 0$.
- `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroSpecAddEquiv`,
  `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroExtensionAddEquiv`: canonical abelian-group
  isomorphisms $\mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,K) \simeq \mathrm{Pic}^0(X)$ and
  $\mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,L) \simeq \mathrm{Pic}^0(X_L)$ for field extensions $L / K$.
- `TauCeti.AlgebraicGeometry.abelJacobiMapToPicZero_app_injective_of_genus_pos`: point separation
  for the degree-zero Abel–Jacobi map on field extensions of positive-genus curves.
- `WeierstrassCurve.genus_projModel`,
  `WeierstrassCurve.pointAddEquivRelativePicardDegreeZero`,
  `WeierstrassCurve.pointExtensionAddEquivRelativePicardDegreeZero`,
  `WeierstrassCurve.projModelPointsMulEquivRelativePicardDegreeZero`: genus $1$ of the projective
  model $E$ of an elliptic curve $W$ over $K$ and self-duality group isomorphisms
  $W_L(L) \simeq \mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,L)$ and
  $\mathrm{Hom}_K(\mathrm{Spec}\,K, E) \simeq \mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,K)$.
- `WeierstrassCurve.abelJacobiMap_projModelOver_app_injective`,
  `WeierstrassCurve.abelJacobiMapToPicZero_projModelOver_app_injective`: injectivity of the pointed
  Abel–Jacobi map of an elliptic curve on every field extension $L / K$.
- `WeierstrassCurve.congruentEllipticCurveRat`, `WeierstrassCurve.congruentPicZeroClassZero`,
  `WeierstrassCurve.congruentPicZeroClassOne`, `WeierstrassCurve.congruentPicZeroClassNegOne`,
  `WeierstrassCurve.instNontrivialCongruentRelativePicardDegreeZero`,
  `WeierstrassCurve.exists_three_two_torsion_congruentEllipticCurveRat`: arithmetic witness
  $W_0 \colon y^2 = x^3 - x$ over $\mathbb{Q}$ ($\Delta = 64$) exhibiting nontriviality and three
  distinct non-identity two-torsion classes in
  $\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order MonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

/-! ### Curve hypotheses and field-point evaluation of $\mathrm{Pic}^0_{X/K}$ -/

section CurvePicZeroHelpers

/-- A scheme $X$ over $\mathrm{Spec}\,K$ that is smooth of relative dimension one with
geometrically connected fibers is an integral scheme. -/
lemma isIntegral_of_smoothCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] : IsIntegral X := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  exact GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))

/-- For a scheme $X$ over $\mathrm{Spec}\,K$ that is smooth of relative dimension one with
geometrically connected fibers, the stalk at every codimension-one point is a discrete valuation
ring. -/
lemma isDiscreteValuationRing_stalk_of_smoothCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] :
    have := isIntegral_of_smoothCurve K X
    ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) := by
  have := isIntegral_of_smoothCurve K X
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  exact isDiscreteValuationRing_stalk_of_smooth (X := X) K

/-- Every point of a scheme $X$ over $\mathrm{Spec}\,K$ that is smooth of relative dimension one
with geometrically connected fibers has codimension at most one. -/
lemma fact_coheight_le_one_of_smoothCurve (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] : Fact (∀ y : X, coheight y ≤ 1) := by
  have := isIntegral_of_smoothCurve K X
  have hdim : topologicalKrullDim X = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K))
  exact ⟨fun y ↦ by exact_mod_cast (coheight_le_topologicalKrullDim y).trans hdim.le⟩

/-- For a proper scheme $X$ over $\mathrm{Spec}\,K$ that is smooth of relative dimension one with
geometrically connected fibers, $H^1(X, \mathcal{O}_X)$ is finite-dimensional over $K$. -/
lemma finiteDimensional_cohomology_one_of_smoothCurve (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] :
    FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of K))
  exact finiteDimensional_cohomology_one_trivial_of_smooth K X

/-- The degree-zero Picard subgroup $\mathrm{Pic}^0(X) = \ker(\deg_K \colon \mathrm{Pic}(X) \to
\mathbb{Z})$ (`LineBundleClass.picZero K X`) of a smooth proper geometrically connected curve
$f \colon X \to \mathrm{Spec}\,K$. When $X$ already carries `[X.Over (Spec (.of K))]` with structure
morphism $f = (X \searrow \mathrm{Spec}\,K)$, this coincides definitionally with
`LineBundleClass.picZero K X`. -/
@[expose]
def LineBundleClass.picZeroOfHom {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] : AddSubgroup (Additive (LineBundleClass X)) :=
  @LineBundleClass.picZero K _ X (@isIntegral_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›)
    (@isDiscreteValuationRing_stalk_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›)
    (@fact_coheight_le_one_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›) ⟨f⟩ ‹_›
    (@finiteDimensional_cohomology_one_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_› ‹_›)

/-- Definitional agreement between `LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))` and
`LineBundleClass.picZero K X` whenever the curve instances on $X$ are in scope. -/
theorem LineBundleClass.picZeroOfHom_over_eq {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] [IsIntegral X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [Fact (∀ y : X, coheight y ≤ 1)]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) = LineBundleClass.picZero K X :=
  rfl

/-- Membership in `LineBundleClass.picZeroOfHom f` holds if and only if the Euler-characteristic
degree over $K$ vanishes. -/
@[simp]
theorem LineBundleClass.mem_picZeroOfHom_iff {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] {a : Additive (LineBundleClass X)} :
    a ∈ LineBundleClass.picZeroOfHom f ↔
      @LineBundleClass.eulerDegree K _ X ⟨f⟩ a.toMul = 0 :=
  @LineBundleClass.mem_picZero_iff K _ X (@isIntegral_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›)
    (@isDiscreteValuationRing_stalk_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›)
    (@fact_coheight_le_one_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_›) ⟨f⟩ ‹_›
    (@finiteDimensional_cohomology_one_of_smoothCurve K _ X ⟨f⟩ ‹_› ‹_› ‹_›) a

end CurvePicZeroHelpers

section SpecEval

private lemma pullback_snd_mem_subfunctor_ofHom_iff {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] (b : LineBundleClass X) :
    (QuotientGroup.mk (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) f) b) :
        (relativePicardPresheaf f).obj (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ∈
      (relativePicardDegreeZeroSubfunctor f).obj (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) ↔
      @LineBundleClass.eulerDegree K _ X ⟨f⟩ b = 0 := by
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  let T₀ : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk (𝟙 (Spec (.of K))))
  let c : (relativePicardPresheaf f).obj T₀ :=
    QuotientGroup.mk (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) f) b)
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsSeparated (terminal.from X) := by rw [← terminal.comp_from f]; infer_instance
  change c ∈ (relativePicardDegreeZeroSubfunctor f).obj T₀ ↔ _
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff]
  have hdeg : ∀ (Ω : Type u) [Field Ω] (ξ : Spec (.of Ω) ⟶ T₀.unop.left),
      relativePicardFiberDegree f ξ c = LineBundleClass.eulerDegree K b := fun Ω _ ξ ↦ by
    change relativePicardFiberDegree f (T := T₀) ξ
      (QuotientGroup.mk (LineBundleClass.pullback (pullback.snd T₀.unop.hom f) b)) = _
    rw [relativePicardFiberDegree_mk, LineBundleClass.pullback_comp]
    let _ : (pullback (ξ ≫ T₀.unop.hom) f).Over (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
    obtain ⟨φ, hφ⟩ := Spec.map_surjective ξ
    let _ : Algebra K Ω := φ.hom.toAlgebra
    have h1 : ξ ≫ T₀.unop.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      simpa [T₀, RingHom.algebraMap_toAlgebra] using hφ.symm
    have hpb : IsPullback (pullback.snd (ξ ≫ T₀.unop.hom) f)
        (pullback (ξ ≫ T₀.unop.hom) f ↘ Spec (.of Ω))
        (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
      (IsPullback.of_hasPullback (ξ ≫ T₀.unop.hom) f).flip.of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp; rfl) (by simp; rfl) (by simp [h1])
    have hcomp : pullback.map (ξ ≫ T₀.unop.hom) f T₀.unop.hom f ξ (𝟙 X)
        (𝟙 (Spec (.of K))) (by simp) (by simp) ≫ pullback.snd T₀.unop.hom f =
        pullback.snd (ξ ≫ T₀.unop.hom) f := by simp
    rw [hcomp]
    have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    exact LineBundleClass.eulerDegree_pullback hpb b
  refine ⟨fun h ↦ ?_, fun hb Ω _ _ ξ ↦ by rw [hdeg Ω ξ, hb]⟩
  rw [← hdeg (AlgebraicClosure K) (Spec.map (CommRingCat.ofHom (algebraMap K _)))]
  exact h (AlgebraicClosure K) _

private def relativePicardDegreeZeroSpecAddEquivOfHom {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] :
    Additive ((relativePicardDegreeZeroFunctor f).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ≃+
      LineBundleClass.picZeroOfHom f :=
  let T₀ : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk (𝟙 (Spec (.of K))))
  let e := relativePicardSpecFieldMulEquiv f
  have hmem : ∀ b : LineBundleClass X,
      e b ∈ (relativePicardDegreeZeroSubfunctor f).obj T₀ ↔
        Additive.ofMul b ∈ LineBundleClass.picZeroOfHom f := fun b ↦
    (iff_of_eq <| congrArg (· ∈ (relativePicardDegreeZeroSubfunctor f).obj T₀)
      (relativePicardSpecFieldMulEquiv_apply f b)).trans <|
    (pullback_snd_mem_subfunctor_ofHom_iff f b).trans <| by
      rw [LineBundleClass.mem_picZeroOfHom_iff, toMul_ofMul]
  { toFun := fun c ↦
      ⟨Additive.ofMul (e.symm ((relativePicardDegreeZeroFunctorι f).app T₀ (Additive.toMul c))), by
        rw [← hmem, e.apply_symm_apply]
        exact relativePicardDegreeZeroFunctorι_app_mem f (Additive.toMul c)⟩
    invFun := fun b ↦
      Additive.ofMul (relativePicardDegreeZeroFunctor.mk f (e (Additive.toMul b.1))
        ((hmem (Additive.toMul b.1)).mpr b.2))
    left_inv := fun c ↦ Additive.toMul.injective <|
      relativePicardDegreeZeroFunctorι_app_injective f T₀ <|
        (relativePicardDegreeZeroFunctorι_app_mk f _ _).trans (e.apply_symm_apply _)
    right_inv := fun b ↦ Subtype.ext <| Additive.toMul.injective <| by
      rw [toMul_ofMul]
      exact (congrArg e.symm (relativePicardDegreeZeroFunctorι_app_mk f _ _)).trans
        (e.symm_apply_apply _)
    map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
      change Additive.ofMul (e.symm ((relativePicardDegreeZeroFunctorι f).app T₀
          (Additive.toMul c₁ * Additive.toMul c₂))) = _
      rw [map_mul, map_mul, ofMul_mul]; rfl }

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- For a proper scheme $X$ over $\mathrm{Spec}\,K$, the pullback of $b \in \mathrm{Pic}(X)$ along
the second projection $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$ defines a section of the
degree-zero subfunctor $\mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,K)$ if and only if the
Euler-characteristic degree $\deg_K(b)$ vanishes. -/
theorem pullback_snd_mem_relativePicardDegreeZeroSubfunctor_iff [IsProper (X ↘ Spec (.of K))]
    (b : LineBundleClass X) :
    (QuotientGroup.mk
        (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) b) :
        (relativePicardPresheaf (X ↘ Spec (.of K))).obj
          (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ∈
      (relativePicardDegreeZeroSubfunctor (X ↘ Spec (.of K))).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) ↔
      LineBundleClass.eulerDegree K b = 0 :=
  pullback_snd_mem_subfunctor_ofHom_iff (X ↘ Spec (.of K)) b

section SmoothCurve

variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]

/-- For a smooth proper geometrically connected curve $X$ over $\mathrm{Spec}\,K$, the pullback of
$b \in \mathrm{Pic}(X)$ along $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$ lies in the
degree-zero subfunctor $\mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,K)$ if and only if $b$ belongs to
$\mathrm{Pic}^0(X)$. -/
theorem pullback_snd_mem_relativePicardDegreeZero_iff_mem_picZero (b : LineBundleClass X) :
    (QuotientGroup.mk
        (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) b) :
        (relativePicardPresheaf (X ↘ Spec (.of K))).obj
          (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ∈
      (relativePicardDegreeZeroSubfunctor (X ↘ Spec (.of K))).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) ↔
      Additive.ofMul b ∈ LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) := by
  rw [LineBundleClass.mem_picZeroOfHom_iff, toMul_ofMul]
  exact pullback_snd_mem_relativePicardDegreeZeroSubfunctor_iff b

/-- For a smooth proper geometrically connected curve $X$ over $\mathrm{Spec}\,K$, the pullback of
$b \in \mathrm{Pic}(X)$ along $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$ lies in the
degree-zero subgroup of $\mathcal{P}\mathrm{ic}_{X/K}(\mathrm{Spec}\,K)$ if and only if $b$ belongs
to $\mathrm{Pic}^0(X)$. -/
theorem pullback_snd_mem_relativePicardDegreeZeroSubgroup_iff (b : LineBundleClass X) :
    (QuotientGroup.mk
        (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) b) :
        (relativePicardPresheaf (X ↘ Spec (.of K))).obj
          (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ∈
      relativePicardDegreeZeroSubgroup (X ↘ Spec (.of K))
        (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) ↔
      Additive.ofMul b ∈ LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) :=
  (mem_relativePicardDegreeZeroSubgroup_iff (f := X ↘ Spec (.of K))).trans
    (pullback_snd_mem_relativePicardDegreeZero_iff_mem_picZero b)

/-- For a smooth proper geometrically connected curve $X \to \mathrm{Spec}\,K$, evaluating the
degree-zero relative Picard functor $\mathrm{Pic}^0_{X/K}$ at the identity test scheme
$\mathrm{id}_{\mathrm{Spec}\,K}$ gives an abelian-group isomorphism onto the degree-zero Picard
group $\mathrm{Pic}^0(X) = \ker(\deg_K \colon \mathrm{Pic}(X) \to \mathbb{Z})$. -/
def relativePicardDegreeZeroSpecAddEquiv :
    Additive ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ≃+
      LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) :=
  relativePicardDegreeZeroSpecAddEquivOfHom (X ↘ Spec (.of K))

/-- Definitional formula for `relativePicardDegreeZeroSpecAddEquiv`: the underlying class in
$\mathrm{Pic}(X)$ of the image of $c \in \mathrm{Pic}^0_{X/K}(\mathrm{Spec}\,K)$ is the inverse
image under `relativePicardSpecFieldMulEquiv` of the inclusion of $c$ into the ambient relative
Picard presheaf. -/
theorem relativePicardDegreeZeroSpecAddEquiv_def
    (c : Additive ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K))))))) :
    ((relativePicardDegreeZeroSpecAddEquiv c :
        LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))) :
      Additive (LineBundleClass X)) =
      Additive.ofMul ((relativePicardSpecFieldMulEquiv (X ↘ Spec (.of K))).symm
        ((relativePicardDegreeZeroFunctorι (X ↘ Spec (.of K))).app
          (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) (Additive.toMul c))) := by
  rfl

/-- Forward evaluation of `relativePicardDegreeZeroSpecAddEquiv` on a section represented by a
line-bundle class $a$ on $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X$ pulls $a$ back along the
canonical isomorphism $X \to \mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X$. -/
@[simp]
lemma coe_relativePicardDegreeZeroSpecAddEquiv_mk
    (a : LineBundleClass (pullback (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))))
    (ha : (QuotientGroup.mk a :
        LineBundleClass (pullback (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) ⧸
          (LineBundleClass.pullbackHom
            (pullback.fst (𝟙 (Spec (.of K))) (X ↘ Spec (.of K)))).range) ∈
      (relativePicardDegreeZeroSubfunctor (X ↘ Spec (.of K))).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) :
    ((relativePicardDegreeZeroSpecAddEquiv
        (Additive.ofMul (relativePicardDegreeZeroFunctor.mk (X ↘ Spec (.of K))
          (QuotientGroup.mk a :
            LineBundleClass (pullback (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) ⧸
              (LineBundleClass.pullbackHom
                (pullback.fst (𝟙 (Spec (.of K))) (X ↘ Spec (.of K)))).range) ha)) :
        LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))) :
      Additive (LineBundleClass X)) =
      Additive.ofMul
        (LineBundleClass.pullback (pullback.lift (X ↘ Spec (.of K)) (𝟙 X) (by simp)) a) := by
  let c : (relativePicardPresheaf (X ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) := QuotientGroup.mk a
  change Additive.ofMul ((relativePicardSpecFieldMulEquiv (X ↘ Spec (.of K))).symm
      ((relativePicardDegreeZeroFunctorι (X ↘ Spec (.of K))).app
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))
        (relativePicardDegreeZeroFunctor.mk (X ↘ Spec (.of K)) c ha))) = _
  rw [relativePicardDegreeZeroFunctorι_app_mk]
  exact congrArg Additive.ofMul (relativePicardSpecFieldMulEquiv_symm_mk (X ↘ Spec (.of K)) a)

/-- The inverse of `relativePicardDegreeZeroSpecAddEquiv` acts on an element of $\mathrm{Pic}^0(X)$
by pulling its underlying line-bundle class back along the second projection
$\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$. -/
@[simp]
lemma toMul_relativePicardDegreeZeroSpecAddEquiv_symm_apply
    (b : LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))) :
    Additive.toMul (relativePicardDegreeZeroSpecAddEquiv.symm b) =
      relativePicardDegreeZeroFunctor.mk (X ↘ Spec (.of K))
        (QuotientGroup.mk
          (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K)))
            (Additive.toMul b.1)) :
          (relativePicardPresheaf (X ↘ Spec (.of K))).obj
            (Opposite.op (Over.mk (𝟙 (Spec (.of K))))))
        ((pullback_snd_mem_relativePicardDegreeZero_iff_mem_picZero (Additive.toMul b.1)).mpr
          b.2) := by
  apply relativePicardDegreeZeroFunctorι_app_injective (X ↘ Spec (.of K))
  exact (relativePicardDegreeZeroFunctorι_app_mk (X ↘ Spec (.of K)) _ _).trans <|
    (relativePicardSpecFieldMulEquiv_apply (X ↘ Spec (.of K)) (Additive.toMul b.1)).trans
      (relativePicardDegreeZeroFunctorι_app_mk (X ↘ Spec (.of K)) _ _).symm

/-- Explicit action of `relativePicardDegreeZeroSpecAddEquiv.symm` on `⟨Additive.ofMul b, hb⟩` in
$\mathrm{Pic}^0(X)$, pulling $b \in \mathrm{Pic}(X)$ back along
$\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$. -/
lemma toMul_relativePicardDegreeZeroSpecAddEquiv_symm_mk (b : LineBundleClass X)
    (hb : Additive.ofMul b ∈ LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))) :
    Additive.toMul (relativePicardDegreeZeroSpecAddEquiv.symm ⟨Additive.ofMul b, hb⟩) =
      relativePicardDegreeZeroFunctor.mk (X ↘ Spec (.of K))
        (QuotientGroup.mk
          (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K))) b) :
          (relativePicardPresheaf (X ↘ Spec (.of K))).obj
            (Opposite.op (Over.mk (𝟙 (Spec (.of K))))))
        ((pullback_snd_mem_relativePicardDegreeZero_iff_mem_picZero b).mpr hb) :=
  toMul_relativePicardDegreeZeroSpecAddEquiv_symm_apply ⟨Additive.ofMul b, hb⟩

/-- In the ambient relative Picard presheaf $\mathcal{P}\mathrm{ic}_{X/K}(\mathrm{Spec}\,K)$, the
inverse of `relativePicardDegreeZeroSpecAddEquiv` sends $b \in \mathrm{Pic}^0(X)$ to the
quotient class of the pullback of $b$ along $\mathrm{Spec}\,K \times_{\mathrm{Spec}\,K} X \to X$. -/
lemma relativePicardDegreeZeroFunctorι_toMul_relativePicardDegreeZeroSpecAddEquiv_symm
    (b : LineBundleClass.picZeroOfHom (X ↘ Spec (.of K))) :
    (relativePicardDegreeZeroFunctorι (X ↘ Spec (.of K))).app
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))
        (Additive.toMul (relativePicardDegreeZeroSpecAddEquiv.symm b)) =
      (QuotientGroup.mk
        (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) (X ↘ Spec (.of K)))
          (Additive.toMul b.1)) :
        (relativePicardPresheaf (X ↘ Spec (.of K))).obj
          (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) := by
  rw [toMul_relativePicardDegreeZeroSpecAddEquiv_symm_apply]
  exact relativePicardDegreeZeroFunctorι_app_mk (X ↘ Spec (.of K)) _ _

/-- For a smooth proper geometrically connected curve $X \to \mathrm{Spec}\,K$ and any field
extension $L / K$, evaluating $\mathrm{Pic}^0_{X/K}$ at $\mathrm{Spec}\,L \to \mathrm{Spec}\,K$
gives a canonical abelian-group isomorphism onto $\mathrm{Pic}^0(X_L)$ on the base-changed curve
$X_L = \mathrm{Spec}\,L \times_{\mathrm{Spec}\,K} X$, obtained by composing the inverse of the
base-change isomorphism `relativePicardDegreeZeroFunctorBaseChangeIso` with
`relativePicardDegreeZeroSpecAddEquiv` over $L$. -/
def relativePicardDegreeZeroExtensionAddEquiv (L : Type u) [Field L] [Algebra K L] :
    Additive ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) ≃+
      LineBundleClass.picZeroOfHom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K L))) (X ↘ Spec (.of K))) :=
  let f := X ↘ Spec (.of K)
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let eOver : (Over.map g).obj (Over.mk (𝟙 (Spec (.of L)))) ≅ Over.mk g :=
    Over.isoMk (Iso.refl _) (by simp)
  let e1 := Iso.commGroupIsoToMulEquiv ((relativePicardDegreeZeroFunctor f).mapIso eOver.op)
  let e2 := (Iso.commGroupIsoToMulEquiv
    ((relativePicardDegreeZeroFunctorBaseChangeIso f g).app
      (Opposite.op (Over.mk (𝟙 (Spec (.of L))))))).symm
  (MulEquiv.toAdditive (e1.trans e2)).trans
    (relativePicardDegreeZeroSpecAddEquivOfHom (pullback.fst g f))

/-- Definitional expansion of `relativePicardDegreeZeroExtensionAddEquiv` as the composite of the
inverse base-change isomorphism of $\mathrm{Pic}^0$ with `relativePicardDegreeZeroSpecAddEquiv` on
the base-changed $L$-curve $\mathrm{Spec}\,L \times_{\mathrm{Spec}\,K} X$. -/
theorem relativePicardDegreeZeroExtensionAddEquiv_def (L : Type u) [Field L] [Algebra K L] :
    let f := X ↘ Spec (.of K)
    let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let _ : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
    have : IsProper (pullback g f ↘ Spec (.of L)) := IsProper.instFstScheme g f
    have : SmoothOfRelativeDimension 1 (pullback g f ↘ Spec (.of L)) :=
      instSmoothOfRelativeDimensionFstScheme 1 g f
    have : GeometricallyConnected (pullback g f ↘ Spec (.of L)) :=
      instGeometricallyConnectedFstScheme g f
    relativePicardDegreeZeroExtensionAddEquiv (K := K) (X := X) L =
      (MulEquiv.toAdditive
        ((Iso.commGroupIsoToMulEquiv
            ((relativePicardDegreeZeroFunctor f).mapIso
              (Over.isoMk (Iso.refl (Spec (.of L))) (by simp) :
                (Over.map g).obj (Over.mk (𝟙 (Spec (.of L)))) ≅ Over.mk g).op)).trans
          (Iso.commGroupIsoToMulEquiv
            ((relativePicardDegreeZeroFunctorBaseChangeIso f g).app
              (Opposite.op (Over.mk (𝟙 (Spec (.of L))))))).symm)).trans
        (relativePicardDegreeZeroSpecAddEquiv (K := L) (X := pullback g f)) := by
  rfl

/-- For a smooth proper geometrically connected curve $X \to \mathrm{Spec}\,K$ of positive genus
with a $K$-rational point $x_0$, the degree-zero Abel–Jacobi map into $\mathrm{Pic}^0_{X/K}$ is
injective on $L$-valued points for every field extension $L / K$. -/
theorem abelJacobiMapToPicZero_app_injective_of_genus_pos
    {x₀ : Spec (.of K) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hg : have := GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of K))
      have := finiteDimensional_cohomology_one_trivial_of_smooth K X
      0 < X.genus K)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Injective ((abelJacobiMapToPicZero (X ↘ Spec (.of K)) hx₀).app
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) := fun p q hpq ↦
  abelJacobiMap_app_injective_of_genus_pos hx₀ hg L <|
    (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) hx₀ p).symm.trans <|
      (congrArg Subtype.val hpq).trans
        (abelJacobiMapToPicZero_app_apply_val (X ↘ Spec (.of K)) hx₀ q)

end SmoothCurve

end SpecEval

end

end TauCeti.AlgebraicGeometry

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry

/-! ### Self-duality and point separation for elliptic Weierstrass curves -/

section Genus

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- The projective model $E$ of an elliptic Weierstrass curve $W$ over a field $K$ has genus $1$. -/
theorem genus_projModel : W.projModel.genus K = 1 := by
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of K)) := by
    rw [over_projModel]; infer_instance
  rw [W.projModel.genus_eq_genus_functionField_of_smooth]
  exact (genus_eq_of_ringEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
    (projModelFunctionFieldEquiv_algebraMap W)).symm.trans W.toAffine.genus_functionField

end Genus

section SelfDuality

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The canonical structure morphism `W.projModel ↘ Spec (.of K)` of the projective model of an
elliptic Weierstrass curve over $K$ has geometrically connected fibers. -/
instance instGeometricallyConnectedOverProjModel :
    GeometricallyConnected (W.projModel ↘ Spec (.of K)) := by
  rw [over_projModel]; infer_instance

/-- Self-duality of an elliptic Weierstrass curve $W$ over $K$ on $K$-rational points: the
Mordell–Weil group $W(K)$ under the chord-and-tangent addition law is canonically isomorphic as an
abelian group to the additive presentation of $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,K)$ on the
projective model $E$ of $W$. -/
noncomputable def pointAddEquivRelativePicardDegreeZero [DecidableEq K] :
    W.toAffine.Point ≃+
      Additive ((relativePicardDegreeZeroFunctor W.projModelOver).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) :=
  (pointAddEquivPicZero W).trans
    (relativePicardDegreeZeroSpecAddEquiv (K := K) (X := W.projModel)).symm

/-- Definitional formula for `pointAddEquivRelativePicardDegreeZero` as the composite of
`pointAddEquivPicZero` with `relativePicardDegreeZeroSpecAddEquiv.symm`. -/
theorem pointAddEquivRelativePicardDegreeZero_def [DecidableEq K] :
    pointAddEquivRelativePicardDegreeZero W =
      (pointAddEquivPicZero W).trans
        (relativePicardDegreeZeroSpecAddEquiv (K := K) (X := W.projModel)).symm := by
  rfl

/-- `pointAddEquivRelativePicardDegreeZero` sends the identity point $O$ of $W(K)$ to the zero
element of $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,K)$. -/
theorem pointAddEquivRelativePicardDegreeZero_zero [DecidableEq K] :
    (pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _) 0 = 0 :=
  (pointAddEquivRelativePicardDegreeZero W).map_zero

/-- `pointAddEquivRelativePicardDegreeZero` preserves negation of $K$-rational points. -/
theorem pointAddEquivRelativePicardDegreeZero_neg [DecidableEq K] (P : W.toAffine.Point) :
    (pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _) (-P) =
      -(pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _) P :=
  (pointAddEquivRelativePicardDegreeZero W).map_neg P

/-- The underlying map of `pointAddEquivRelativePicardDegreeZero` is injective. -/
theorem pointAddEquivRelativePicardDegreeZero_injective [DecidableEq K] :
    Function.Injective (pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _) :=
  (pointAddEquivRelativePicardDegreeZero W).toEquiv.injective

/-- Evaluating `relativePicardDegreeZeroSpecAddEquiv` on the image of a $K$-rational point $P$
under `pointAddEquivRelativePicardDegreeZero` recovers `pointAddEquivPicZero W P`. -/
@[simp]
theorem relativePicardDegreeZeroSpecAddEquiv_pointAddEquiv [DecidableEq K]
    (P : W.toAffine.Point) :
    relativePicardDegreeZeroSpecAddEquiv (K := K) (X := W.projModel)
      (pointAddEquivRelativePicardDegreeZero W P) = pointAddEquivPicZero W P :=
  (relativePicardDegreeZeroSpecAddEquiv (K := K) (X := W.projModel)).apply_symm_apply
    (pointAddEquivPicZero W P)

/-- Evaluating `pointAddEquivRelativePicardDegreeZero` at a nonsingular affine point $P = (x, y)$
and passing to $\mathrm{Pic}^0(E)$ via `relativePicardDegreeZeroSpecAddEquiv` recovers the divisor
line-bundle class $[\mathcal{O}_E([P] - [O])]$. -/
theorem coe_relativePicardDegreeZeroSpecAddEquiv_pointAddEquiv_some [DecidableEq K]
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    ((relativePicardDegreeZeroSpecAddEquiv (K := K) (X := W.projModel)
        ((pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _) (.some x y h)) :
        LineBundleClass.picZero K W.projModel) :
      Additive (LineBundleClass W.projModel)) =
      Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
        (AlgebraicGeometry.WeilDivisor.ofPoint ((projModelCodimensionOnePointEquivPlace W).symm
            (Place.ofPrime K W.toAffine.FunctionField
              (Affine.CoordinateRing.pointPlace h.left))) -
          AlgebraicGeometry.WeilDivisor.ofPoint
            ((projModelCodimensionOnePointEquivPlace W).symm (Place.infinity W.toAffine)))) := by
  rw [relativePicardDegreeZeroSpecAddEquiv_pointAddEquiv, coe_pointAddEquivPicZero_some]

private noncomputable def picZeroOfHomIsoAddEquiv {L : Type u} [Field L] {Y₁ Y₂ : Scheme.{u}}
    (f₁ : Y₁ ⟶ Spec (.of L)) (f₂ : Y₂ ⟶ Spec (.of L))
    [IsProper f₁] [SmoothOfRelativeDimension 1 f₁] [GeometricallyConnected f₁]
    [IsProper f₂] [SmoothOfRelativeDimension 1 f₂] [GeometricallyConnected f₂]
    (iso : Y₁ ≅ Y₂) (hiso : iso.hom ≫ f₂ = f₁) :
    LineBundleClass.picZeroOfHom f₁ ≃+ LineBundleClass.picZeroOfHom f₂ := by
  let _ : Y₁.Over (Spec (.of L)) := ⟨f₁⟩
  let _ : Y₂.Over (Spec (.of L)) := ⟨f₂⟩
  have hinv : iso.inv ≫ f₁ = f₂ := by rw [Iso.inv_comp_eq]; exact hiso.symm
  have : CompactSpace Y₁ := (quasiCompact_iff_compactSpace f₁).mp inferInstance
  have : QuasiSeparatedSpace Y₁ := quasiSeparatedSpace_of_quasiSeparated f₁
  have : CompactSpace Y₂ := (quasiCompact_iff_compactSpace f₂).mp inferInstance
  have : QuasiSeparatedSpace Y₂ := quasiSeparatedSpace_of_quasiSeparated f₂
  exact
    { toFun := fun b ↦ ⟨Additive.ofMul (LineBundleClass.pullback iso.inv (Additive.toMul b.1)), by
        rw [LineBundleClass.mem_picZeroOfHom_iff, toMul_ofMul,
          LineBundleClass.eulerDegree_pullback_of_isIso (k := L) iso.inv hinv]
        exact (LineBundleClass.mem_picZeroOfHom_iff f₁).mp b.2⟩
      invFun := fun b ↦ ⟨Additive.ofMul (LineBundleClass.pullback iso.hom (Additive.toMul b.1)), by
        rw [LineBundleClass.mem_picZeroOfHom_iff, toMul_ofMul,
          LineBundleClass.eulerDegree_pullback_of_isIso (k := L) iso.hom hiso]
        exact (LineBundleClass.mem_picZeroOfHom_iff f₂).mp b.2⟩
      left_inv := fun b ↦ Subtype.ext <| Additive.toMul.injective <| by
        rw [toMul_ofMul, toMul_ofMul, LineBundleClass.pullback_comp, Iso.hom_inv_id,
          LineBundleClass.pullback_id]
      right_inv := fun b ↦ Subtype.ext <| Additive.toMul.injective <| by
        rw [toMul_ofMul, toMul_ofMul, LineBundleClass.pullback_comp, Iso.inv_hom_id,
          LineBundleClass.pullback_id]
      map_add' := fun b₁ b₂ ↦ Subtype.ext <| by
        change Additive.ofMul (LineBundleClass.pullback iso.inv
          (Additive.toMul b₁.1 * Additive.toMul b₂.1)) = _
        rw [LineBundleClass.pullback_mul, ofMul_mul]; rfl }

/-- Self-duality of an elliptic Weierstrass curve $W$ over $K$ across any field extension $L / K$:
the Mordell–Weil group $W_L(L)$ of the base-changed Weierstrass curve $W_L$ under the
chord-and-tangent addition law is canonically isomorphic as an abelian group to the additive
presentation of $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,L)$. -/
noncomputable def pointExtensionAddEquivRelativePicardDegreeZero
    (L : Type u) [Field L] [DecidableEq L] [Algebra K L] :
    (W.map (algebraMap K L)).toAffine.Point ≃+
      Additive ((relativePicardDegreeZeroFunctor W.projModelOver).obj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) :=
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let iso : (W.map (algebraMap K L)).projModel ≅ pullback g (W.projModel ↘ Spec (.of K)) :=
    ((Over.forget _).mapIso (W.projModelOverBaseChangeIso (algebraMap K L))).trans
      (pullbackSymmetry W.projModelOver g)
  have hiso : iso.hom ≫ pullback.fst g (W.projModel ↘ Spec (.of K)) =
      (W.map (algebraMap K L)).projModelOver := by
    change ((W.projModelOverBaseChangeIso (algebraMap K L)).hom.left ≫
        (pullbackSymmetry W.projModelOver g).hom) ≫ pullback.fst g W.projModelOver =
      (W.map (algebraMap K L)).projModelOver
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst, projModelOverBaseChangeIso_hom_left_snd]
  ((pointAddEquivPicZero (W.map (algebraMap K L))).trans
    (picZeroOfHomIsoAddEquiv ((W.map (algebraMap K L)).projModelOver)
      (pullback.fst g (W.projModel ↘ Spec (.of K))) iso hiso)).trans
      (relativePicardDegreeZeroExtensionAddEquiv (K := K) (X := W.projModel) L).symm

/-- Definitional formula for `pointExtensionAddEquivRelativePicardDegreeZero`: applying
`relativePicardDegreeZeroExtensionAddEquiv` to the image of $P \in W_L(L)$ yields the pullback
along the inverse base-change isomorphism $E_L \cong \mathrm{Spec}\,L \times_{\mathrm{Spec}\,K} E$
of `pointAddEquivPicZero (W.map (algebraMap K L)) P`. -/
theorem pointExtensionAddEquivRelativePicardDegreeZero_def
    (L : Type u) [Field L] [DecidableEq L] [Algebra K L]
    (P : (W.map (algebraMap K L)).toAffine.Point) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let iso : (W.map (algebraMap K L)).projModel ≅ pullback g (W.projModel ↘ Spec (.of K)) :=
      ((Over.forget _).mapIso (W.projModelOverBaseChangeIso (algebraMap K L))).trans
        (pullbackSymmetry W.projModelOver g)
    ((relativePicardDegreeZeroExtensionAddEquiv (K := K) (X := W.projModel) L
        (pointExtensionAddEquivRelativePicardDegreeZero W L P) :
        LineBundleClass.picZeroOfHom (pullback.fst g (W.projModel ↘ Spec (.of K)))) :
      Additive (LineBundleClass (pullback g (W.projModel ↘ Spec (.of K))))) =
      Additive.ofMul (LineBundleClass.pullback iso.inv
        (Additive.toMul (pointAddEquivPicZero (W.map (algebraMap K L)) P).1)) := by
  intro g iso
  exact congrArg Subtype.val
    ((relativePicardDegreeZeroExtensionAddEquiv (K := K) (X := W.projModel) L).apply_symm_apply _)

/-- `pointExtensionAddEquivRelativePicardDegreeZero` sends the identity point $O$ of $W_L(L)$ to
the zero element of $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,L)$. -/
theorem pointExtensionAddEquivRelativePicardDegreeZero_zero
    (L : Type u) [Field L] [DecidableEq L] [Algebra K L] :
    (pointExtensionAddEquivRelativePicardDegreeZero W L :
        (W.map (algebraMap K L)).toAffine.Point → _) 0 = 0 :=
  (pointExtensionAddEquivRelativePicardDegreeZero W L).map_zero

/-- `pointExtensionAddEquivRelativePicardDegreeZero` preserves negation of $L$-rational
points. -/
theorem pointExtensionAddEquivRelativePicardDegreeZero_neg
    (L : Type u) [Field L] [DecidableEq L] [Algebra K L]
    (P : (W.map (algebraMap K L)).toAffine.Point) :
    (pointExtensionAddEquivRelativePicardDegreeZero W L :
        (W.map (algebraMap K L)).toAffine.Point → _) (-P) =
      -(pointExtensionAddEquivRelativePicardDegreeZero W L :
          (W.map (algebraMap K L)).toAffine.Point → _) P :=
  (pointExtensionAddEquivRelativePicardDegreeZero W L).map_neg P

/-- Self-duality on group-scheme $K$-points: equipping the $K$-rational sections
$\mathrm{Hom}_K(\mathrm{Spec}\,K, E)$ of the projective model $E$ with the commutative group law of
`grpObjProjModel`, there is a canonical group isomorphism onto
$\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,K)$. -/
noncomputable def projModelPointsMulEquivRelativePicardDegreeZero :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver) ≃*
      (relativePicardDegreeZeroFunctor W.projModelOver).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) :=
  let _ := Classical.decEq K
  W.projModelPointsMulEquiv.trans
    (AddEquiv.toMultiplicativeLeft (pointAddEquivRelativePicardDegreeZero W))

/-- Definitional formula for `projModelPointsMulEquivRelativePicardDegreeZero` as the composite of
`projModelPointsMulEquiv` with the multiplicative transport of
`pointAddEquivRelativePicardDegreeZero`. -/
theorem projModelPointsMulEquivRelativePicardDegreeZero_def [DecidableEq K] :
    projModelPointsMulEquivRelativePicardDegreeZero W =
      W.projModelPointsMulEquiv.trans
        (AddEquiv.toMultiplicativeLeft (pointAddEquivRelativePicardDegreeZero W)) := by
  have hd : Classical.decEq K = ‹DecidableEq K› := Subsingleton.elim _ _
  unfold projModelPointsMulEquivRelativePicardDegreeZero
  cases hd
  rfl

/-- Under `Additive.ofMul`, evaluating `projModelPointsMulEquivRelativePicardDegreeZero` on a
$K$-rational section $x \colon \mathrm{Spec}\,K \to E$ agrees with
`pointAddEquivRelativePicardDegreeZero` applied to the corresponding Weierstrass point. -/
theorem ofMul_projModelPointsMulEquivRelativePicardDegreeZero [DecidableEq K]
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver) :
    Additive.ofMul (projModelPointsMulEquivRelativePicardDegreeZero W x) =
      (pointAddEquivRelativePicardDegreeZero W : W.toAffine.Point → _)
        (W.projModelPointsEquiv ⟨x.left, by simpa using x.w⟩) := by
  simp [projModelPointsMulEquivRelativePicardDegreeZero_def]

/-- The underlying scheme morphism of the inverse of
`projModelPointsMulEquivRelativePicardDegreeZero` on a class $c$ is the $K$-rational section
corresponding to `(pointAddEquivRelativePicardDegreeZero W).symm (Additive.ofMul c)`. -/
theorem projModelPointsMulEquivRelativePicardDegreeZero_symm_left [DecidableEq K]
    (c : (relativePicardDegreeZeroFunctor W.projModelOver).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) :
    ((projModelPointsMulEquivRelativePicardDegreeZero W).symm c).left =
      (W.projModelPointsEquiv.symm
        ((pointAddEquivRelativePicardDegreeZero W).symm (Additive.ofMul c))).1 := by
  simp [projModelPointsMulEquivRelativePicardDegreeZero_def]

end SelfDuality

section AbelJacobi

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- For an elliptic Weierstrass curve $W$ over $K$ with projective model $E$ and zero section
$O_W$, the pointed Abel–Jacobi map into $\mathcal{P}\mathrm{ic}_{E/K}(\mathrm{Spec}\,L)$ is
injective on $L$-rational points for every field extension $L / K$. -/
theorem abelJacobiMap_projModelOver_app_injective (L : Type u) [Field L] [Algebra K L] :
    Function.Injective
      ((abelJacobiMap W.projModelOver W.projModelZero_projModelOver).app
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) := by
  have hg : 0 < W.projModel.genus K := by rw [genus_projModel]; exact zero_lt_one
  exact abelJacobiMap_app_injective_of_genus_pos (X := W.projModel) W.projModelZero_projModelOver
    hg L

/-- For an elliptic Weierstrass curve $W$ over $K$ with projective model $E$ and zero section
$O_W$, the pointed Abel–Jacobi map into the degree-zero subfunctor
$\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,L)$ is injective on $L$-rational points for every field
extension $L / K$. -/
theorem abelJacobiMapToPicZero_projModelOver_app_injective (L : Type u) [Field L] [Algebra K L] :
    Function.Injective
      ((abelJacobiMapToPicZero W.projModelOver W.projModelZero_projModelOver).app
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) := by
  have hg : 0 < W.projModel.genus K := by rw [genus_projModel]; exact zero_lt_one
  exact abelJacobiMapToPicZero_app_injective_of_genus_pos (X := W.projModel)
    W.projModelZero_projModelOver hg L

/-- Over the base field $K$, the pointed Abel–Jacobi map of $W$ at $\mathrm{id}_{\mathrm{Spec}\,K}$
into $\mathcal{P}\mathrm{ic}_{E/K}(\mathrm{Spec}\,K)$ is injective on $K$-rational sections. -/
theorem abelJacobiMap_projModelOver_spec_injective :
    Function.Injective
      ((abelJacobiMap W.projModelOver W.projModelZero_projModelOver).app
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have h := abelJacobiMap_projModelOver_app_injective W K
  rwa [hid] at h

/-- Over the base field $K$, the pointed Abel–Jacobi map of $W$ at $\mathrm{id}_{\mathrm{Spec}\,K}$
into $\mathrm{Pic}^0_{E/K}(\mathrm{Spec}\,K)$ is injective on $K$-rational sections. -/
theorem abelJacobiMapToPicZero_projModelOver_spec_injective :
    Function.Injective
      ((abelJacobiMapToPicZero W.projModelOver W.projModelZero_projModelOver).app
        (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have h := abelJacobiMapToPicZero_projModelOver_app_injective W K
  rwa [hid] at h

end AbelJacobi

/-! ### Arithmetic two-torsion witness on $y^2 = x^3 - x$ over $\mathbb{Q}$ -/

section CongruentEllipticCurveRat

/-- The congruent-number Weierstrass curve $W_0 \colon y^2 = x^3 - x$ over $\mathbb{Q}$, with
Weierstrass coefficients $(0, 0, 0, -1, 0)$. -/
def congruentEllipticCurveRat : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- Definitional coefficient tuple for `congruentEllipticCurveRat`. -/
theorem congruentEllipticCurveRat_def :
    congruentEllipticCurveRat = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by rfl

/-- The discriminant of $W_0 \colon y^2 = x^3 - x$ over $\mathbb{Q}$ is $64$. -/
@[simp]
theorem Δ_congruentEllipticCurveRat : congruentEllipticCurveRat.Δ = 64 := by
  simp [congruentEllipticCurveRat, Δ, b₂, b₄, b₆, b₈]; ring

/-- Since $\Delta(W_0) = 64 \neq 0$ in $\mathbb{Q}$, $W_0 \colon y^2 = x^3 - x$ is an elliptic
curve over $\mathbb{Q}$. -/
scoped instance instIsEllipticCongruentEllipticCurveRat : congruentEllipticCurveRat.IsElliptic := by
  rw [isElliptic_iff, Δ_congruentEllipticCurveRat]; norm_num

/-- The rational nonsingular affine two-torsion point $(0, 0)$ on $y^2 = x^3 - x$ over
$\mathbb{Q}$. -/
def congruentPointZero : congruentEllipticCurveRat.toAffine.Point :=
  .some 0 0 (by rw [Affine.nonsingular_iff, Affine.equation_iff]; simp [congruentEllipticCurveRat])

/-- The rational nonsingular affine two-torsion point $(1, 0)$ on $y^2 = x^3 - x$ over
$\mathbb{Q}$. -/
def congruentPointOne : congruentEllipticCurveRat.toAffine.Point :=
  .some 1 0 (by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; simp [congruentEllipticCurveRat]; norm_num)

/-- The rational nonsingular affine two-torsion point $(-1, 0)$ on $y^2 = x^3 - x$ over
$\mathbb{Q}$. -/
def congruentPointNegOne : congruentEllipticCurveRat.toAffine.Point :=
  .some (-1) 0 (by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; simp [congruentEllipticCurveRat]; norm_num)

/-- The affine point $(0, 0)$ on $y^2 = x^3 - x$ is distinct from the point at infinity. -/
theorem congruentPointZero_ne_zero : congruentPointZero ≠ 0 := Affine.Point.some_ne_zero _

/-- The affine point $(1, 0)$ on $y^2 = x^3 - x$ is distinct from the point at infinity. -/
theorem congruentPointOne_ne_zero : congruentPointOne ≠ 0 := Affine.Point.some_ne_zero _

/-- The affine point $(-1, 0)$ on $y^2 = x^3 - x$ is distinct from the point at infinity. -/
theorem congruentPointNegOne_ne_zero : congruentPointNegOne ≠ 0 :=
  Affine.Point.some_ne_zero _

/-- The affine points $(0, 0)$ and $(1, 0)$ on $y^2 = x^3 - x$ are distinct. -/
theorem congruentPointZero_ne_congruentPointOne : congruentPointZero ≠ congruentPointOne :=
  by simp [congruentPointZero, congruentPointOne]

/-- The affine points $(0, 0)$ and $(-1, 0)$ on $y^2 = x^3 - x$ are distinct. -/
theorem congruentPointZero_ne_congruentPointNegOne :
    congruentPointZero ≠ congruentPointNegOne := by
  simp [congruentPointZero, congruentPointNegOne]

/-- The affine points $(1, 0)$ and $(-1, 0)$ on $y^2 = x^3 - x$ are distinct. -/
theorem congruentPointOne_ne_congruentPointNegOne :
    congruentPointOne ≠ congruentPointNegOne := by
  simp only [congruentPointOne, congruentPointNegOne, ne_eq, Affine.Point.some.injEq]; norm_num

/-- The point $(0, 0)$ on $y^2 = x^3 - x$ satisfies $(0, 0) + (0, 0) = O$. -/
theorem add_self_congruentPointZero : congruentPointZero + congruentPointZero = 0 :=
  Affine.Point.add_self_of_Y_eq (by simp [congruentEllipticCurveRat, Affine.negY])

/-- The point $(1, 0)$ on $y^2 = x^3 - x$ satisfies $(1, 0) + (1, 0) = O$. -/
theorem add_self_congruentPointOne : congruentPointOne + congruentPointOne = 0 :=
  Affine.Point.add_self_of_Y_eq (by simp [congruentEllipticCurveRat, Affine.negY])

/-- The point $(-1, 0)$ on $y^2 = x^3 - x$ satisfies $(-1, 0) + (-1, 0) = O$. -/
theorem add_self_congruentPointNegOne : congruentPointNegOne + congruentPointNegOne = 0 :=
  Affine.Point.add_self_of_Y_eq (by simp [congruentEllipticCurveRat, Affine.negY])

/-- Doubling kills the two-torsion point $(0, 0)$ on $y^2 = x^3 - x$. -/
theorem two_nsmul_congruentPointZero : (2 : ℕ) • congruentPointZero = 0 := by
  rw [two_nsmul, add_self_congruentPointZero]

/-- Doubling kills the two-torsion point $(1, 0)$ on $y^2 = x^3 - x$. -/
theorem two_nsmul_congruentPointOne : (2 : ℕ) • congruentPointOne = 0 := by
  rw [two_nsmul, add_self_congruentPointOne]

/-- Doubling kills the two-torsion point $(-1, 0)$ on $y^2 = x^3 - x$. -/
theorem two_nsmul_congruentPointNegOne : (2 : ℕ) • congruentPointNegOne = 0 := by
  rw [two_nsmul, add_self_congruentPointNegOne]

private noncomputable def congruentPicZeroClassOfPoint
    (P : congruentEllipticCurveRat.toAffine.Point) :
    (relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ))))) :=
  Additive.toMul ((pointAddEquivRelativePicardDegreeZero congruentEllipticCurveRat :
    congruentEllipticCurveRat.toAffine.Point → _) P)

private lemma congruentPicZeroClassOfPoint_ne_one {P : congruentEllipticCurveRat.toAffine.Point}
    (hP : P ≠ 0) : congruentPicZeroClassOfPoint P ≠ 1 := fun h ↦
  hP <| pointAddEquivRelativePicardDegreeZero_injective congruentEllipticCurveRat <| by
    rw [pointAddEquivRelativePicardDegreeZero_zero]; exact Additive.toMul.injective h

private lemma congruentPicZeroClassOfPoint_ne_of_ne
    {P Q : congruentEllipticCurveRat.toAffine.Point} (hPQ : P ≠ Q) :
    congruentPicZeroClassOfPoint P ≠ congruentPicZeroClassOfPoint Q := fun h ↦
  hPQ (pointAddEquivRelativePicardDegreeZero_injective congruentEllipticCurveRat
    (Additive.toMul.injective h))

private lemma sq_congruentPicZeroClassOfPoint {P : congruentEllipticCurveRat.toAffine.Point}
    (h2P : P + P = 0) : congruentPicZeroClassOfPoint P ^ 2 = 1 := by
  unfold congruentPicZeroClassOfPoint
  rw [sq, ← toMul_add, ← (pointAddEquivRelativePicardDegreeZero congruentEllipticCurveRat).map_add,
    h2P, map_zero, toMul_zero]

/-- The degree-zero relative Picard class in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ corresponding to
$(0, 0) \in W_0(\mathbb{Q})$. -/
noncomputable def congruentPicZeroClassZero :
    (relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ))))) :=
  congruentPicZeroClassOfPoint congruentPointZero

/-- The degree-zero relative Picard class in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ corresponding to
$(1, 0) \in W_0(\mathbb{Q})$. -/
noncomputable def congruentPicZeroClassOne :
    (relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ))))) :=
  congruentPicZeroClassOfPoint congruentPointOne

/-- The degree-zero relative Picard class in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ corresponding to
$(-1, 0) \in W_0(\mathbb{Q})$. -/
noncomputable def congruentPicZeroClassNegOne :
    (relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ))))) :=
  congruentPicZeroClassOfPoint congruentPointNegOne

/-- Definitional formula for `congruentPicZeroClassZero` as the image of `congruentPointZero` under
`pointAddEquivRelativePicardDegreeZero`. -/
theorem congruentPicZeroClassZero_def :
    congruentPicZeroClassZero =
      Additive.toMul ((pointAddEquivRelativePicardDegreeZero congruentEllipticCurveRat :
        congruentEllipticCurveRat.toAffine.Point → _) congruentPointZero) := by rfl

/-- Definitional formula for `congruentPicZeroClassOne` as the image of `congruentPointOne` under
`pointAddEquivRelativePicardDegreeZero`. -/
theorem congruentPicZeroClassOne_def :
    congruentPicZeroClassOne =
      Additive.toMul ((pointAddEquivRelativePicardDegreeZero congruentEllipticCurveRat :
        congruentEllipticCurveRat.toAffine.Point → _) congruentPointOne) := by rfl

/-- Definitional formula for `congruentPicZeroClassNegOne` as the image of `congruentPointNegOne`
under `pointAddEquivRelativePicardDegreeZero`. -/
theorem congruentPicZeroClassNegOne_def :
    congruentPicZeroClassNegOne =
      Additive.toMul ((pointAddEquivRelativePicardDegreeZero congruentEllipticCurveRat :
        congruentEllipticCurveRat.toAffine.Point → _) congruentPointNegOne) := by rfl

/-- The class `congruentPicZeroClassZero` in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ is non-identity. -/
theorem congruentPicZeroClassZero_ne_one : congruentPicZeroClassZero ≠ 1 :=
  congruentPicZeroClassOfPoint_ne_one congruentPointZero_ne_zero

/-- The class `congruentPicZeroClassOne` in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ is non-identity. -/
theorem congruentPicZeroClassOne_ne_one : congruentPicZeroClassOne ≠ 1 :=
  congruentPicZeroClassOfPoint_ne_one congruentPointOne_ne_zero

/-- The class `congruentPicZeroClassNegOne` in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ is non-identity. -/
theorem congruentPicZeroClassNegOne_ne_one : congruentPicZeroClassNegOne ≠ 1 :=
  congruentPicZeroClassOfPoint_ne_one congruentPointNegOne_ne_zero

/-- The classes corresponding to $(0, 0)$ and $(1, 0)$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ are distinct. -/
theorem congruentPicZeroClassZero_ne_congruentPicZeroClassOne :
    congruentPicZeroClassZero ≠ congruentPicZeroClassOne :=
  congruentPicZeroClassOfPoint_ne_of_ne congruentPointZero_ne_congruentPointOne

/-- The classes corresponding to $(0, 0)$ and $(-1, 0)$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ are distinct. -/
theorem congruentPicZeroClassZero_ne_congruentPicZeroClassNegOne :
    congruentPicZeroClassZero ≠ congruentPicZeroClassNegOne :=
  congruentPicZeroClassOfPoint_ne_of_ne congruentPointZero_ne_congruentPointNegOne

/-- The classes corresponding to $(1, 0)$ and $(-1, 0)$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ are distinct. -/
theorem congruentPicZeroClassOne_ne_congruentPicZeroClassNegOne :
    congruentPicZeroClassOne ≠ congruentPicZeroClassNegOne :=
  congruentPicZeroClassOfPoint_ne_of_ne congruentPointOne_ne_congruentPointNegOne

/-- The class `congruentPicZeroClassZero` has square equal to $1$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$. -/
theorem sq_congruentPicZeroClassZero : congruentPicZeroClassZero ^ 2 = 1 :=
  sq_congruentPicZeroClassOfPoint add_self_congruentPointZero

/-- The class `congruentPicZeroClassOne` has square equal to $1$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$. -/
theorem sq_congruentPicZeroClassOne : congruentPicZeroClassOne ^ 2 = 1 :=
  sq_congruentPicZeroClassOfPoint add_self_congruentPointOne

/-- The class `congruentPicZeroClassNegOne` has square equal to $1$ in
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$. -/
theorem sq_congruentPicZeroClassNegOne : congruentPicZeroClassNegOne ^ 2 = 1 :=
  sq_congruentPicZeroClassOfPoint add_self_congruentPointNegOne

/-- Over $\mathbb{Q}$, the degree-zero relative Picard group
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ of the projective model of
$y^2 = x^3 - x$ is nontrivial. -/
scoped instance instNontrivialCongruentRelativePicardDegreeZero :
    Nontrivial
      ((relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ)))))) :=
  ⟨⟨congruentPicZeroClassZero, 1, congruentPicZeroClassZero_ne_one⟩⟩

/-- Arithmetic two-torsion witness over $\mathbb{Q}$: the group
$\mathrm{Pic}^0_{E_0/\mathbb{Q}}(\mathrm{Spec}\,\mathbb{Q})$ on the projective model of
$W_0 \colon y^2 = x^3 - x$ contains three pairwise distinct non-identity elements of order two. -/
theorem exists_three_two_torsion_congruentEllipticCurveRat :
    ∃ c₀ c₁ c₂ :
      (relativePicardDegreeZeroFunctor congruentEllipticCurveRat.projModelOver).obj
        (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ))))),
      c₀ ≠ 1 ∧ c₁ ≠ 1 ∧ c₂ ≠ 1 ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      c₀ ^ 2 = 1 ∧ c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 :=
  ⟨congruentPicZeroClassZero, congruentPicZeroClassOne, congruentPicZeroClassNegOne,
    congruentPicZeroClassZero_ne_one, congruentPicZeroClassOne_ne_one,
    congruentPicZeroClassNegOne_ne_one,
    congruentPicZeroClassZero_ne_congruentPicZeroClassOne,
    congruentPicZeroClassZero_ne_congruentPicZeroClassNegOne,
    congruentPicZeroClassOne_ne_congruentPicZeroClassNegOne,
    sq_congruentPicZeroClassZero, sq_congruentPicZeroClassOne, sq_congruentPicZeroClassNegOne⟩

end CongruentEllipticCurveRat

end WeierstrassCurve

end
