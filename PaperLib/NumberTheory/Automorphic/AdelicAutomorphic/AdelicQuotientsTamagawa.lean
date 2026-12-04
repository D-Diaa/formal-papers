module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Automorphic.StrongApproximation
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticLattices
public import PaperLib.RepresentationTheory.ReductiveGroup.GaloisForms
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation

import PaperLib.NumberTheory.Automorphic.WeilRestrictionReductive
import PaperLib.NumberTheory.Automorphic.WeilRestrictionReduction
import PaperLib.Topology.LocallyCompactGroupLie.Basic
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.Derived.Character
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Adelic Reductive Groups, Automorphic Quotients, Borel–Serre Faces, and Tamagawa Measures

For a number field $F$ and an affine algebraic $F$-group $G = \mathrm{Spec}(H)$ of finite type
(specializing to smooth geometrically connected reductive and semisimple $F$-groups via
`TauCeti.reductiveCommHopfAlgProperty` and `TauCeti.semisimpleCommHopfAlgProperty`), this module
develops adelic point groups, automorphic quotients, arithmetic locally symmetric spaces, Siegel
reduction domains, Borel–Harish-Chandra and Godement lattice criteria, Borel–Serre parabolic
boundary faces and corner compactification, and invariant algebraic gauge forms
(including Weil's Artin product-formula gauge invariance `ideleNorm_gaugeForm_scalar_eq_one`)
with the Siegel–Weil–Tamagawa covolume formula under standard Lean axioms.
-/

public section
noncomputable section

open AutomorphicForm CategoryTheory IsDedekindDomain Matrix MeasureTheory NumberField Topology
  WithConv
open scoped ENNReal LaurentPolynomial Manifold NNReal NumberField Pointwise

namespace PaperLib.AutomorphicForm

universe u v w₁ w₂

/-! ### 1. Adelic, finite-adelic, archimedean, and local point groups -/

section ProdPoints
variable (F : Type u) [CommRing F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Canonical topological group isomorphism $G(R_1 \times R_2) \simeq_{\mathrm{top}} G(R_1) \times
G(R_2)$ for topological $F$-algebras $R_1, R_2$. -/
@[expose] def prodPointsContinuousMulEquiv (R₁ : Type w₁) (R₂ : Type w₂)
    [CommRing R₁] [Algebra F R₁] [TopologicalSpace R₁]
    [CommRing R₂] [Algebra F R₂] [TopologicalSpace R₂] :
    WithConv (H →ₐ[F] R₁ × R₂) ≃ₜ* WithConv (H →ₐ[F] R₁) × WithConv (H →ₐ[F] R₂) where
  toFun g := (AlgHom.mapValue (H := H) (AlgHom.fst F R₁ R₂) g,
    AlgHom.mapValue (H := H) (AlgHom.snd F R₁ R₂) g)
  invFun p := toConv (p.1.ofConv.prod p.2.ofConv)
  left_inv g := by apply WithConv.ext; ext h <;> simp [AlgHom.mapValue_apply]
  right_inv p := by ext1 <;> apply WithConv.ext <;> ext h <;> simp [AlgHom.mapValue_apply]
  map_mul' g₁ g₂ := Prod.ext (map_mul _ g₁ g₂) (map_mul _ g₁ g₂)
  continuous_toFun := (AlgHom.continuous_mapValue (H₁ := H) continuous_fst).prodMk
    (AlgHom.continuous_mapValue (H₁ := H) continuous_snd)
  continuous_invFun := by
    rw [TauCeti.PointTopology.continuous_withConv_iff]; intro a
    exact ((TauCeti.PointTopology.continuous_eval_ofConv a).comp continuous_fst).prodMk
      ((TauCeti.PointTopology.continuous_eval_ofConv a).comp continuous_snd)

/-- First projection of `prodPointsContinuousMulEquiv` on an element. -/
@[simp]
theorem prodPointsContinuousMulEquiv_fst {R₁ : Type w₁} {R₂ : Type w₂}
    [CommRing R₁] [Algebra F R₁] [TopologicalSpace R₁]
    [CommRing R₂] [Algebra F R₂] [TopologicalSpace R₂]
    (g : WithConv (H →ₐ[F] R₁ × R₂)) (h : H) :
    (prodPointsContinuousMulEquiv F H R₁ R₂ g).1.ofConv h = (g.ofConv h).1 := by
  simp [prodPointsContinuousMulEquiv, AlgHom.mapValue_apply]

/-- Second projection of `prodPointsContinuousMulEquiv` on an element. -/
@[simp]
theorem prodPointsContinuousMulEquiv_snd {R₁ : Type w₁} {R₂ : Type w₂}
    [CommRing R₁] [Algebra F R₁] [TopologicalSpace R₁]
    [CommRing R₂] [Algebra F R₂] [TopologicalSpace R₂]
    (g : WithConv (H →ₐ[F] R₁ × R₂)) (h : H) :
    (prodPointsContinuousMulEquiv F H R₁ R₂ g).2.ofConv h = (g.ofConv h).2 := by
  simp [prodPointsContinuousMulEquiv, AlgHom.mapValue_apply]

/-- Inverse evaluation of `prodPointsContinuousMulEquiv` on a pair of points. -/
@[simp]
theorem prodPointsContinuousMulEquiv_symm_apply {R₁ : Type w₁} {R₂ : Type w₂}
    [CommRing R₁] [Algebra F R₁] [TopologicalSpace R₁]
    [CommRing R₂] [Algebra F R₂] [TopologicalSpace R₂]
    (p : WithConv (H →ₐ[F] R₁) × WithConv (H →ₐ[F] R₂)) (h : H) :
    ((prodPointsContinuousMulEquiv F H R₁ R₂).symm p).ofConv h =
      (p.1.ofConv h, p.2.ofConv h) := rfl

end ProdPoints

section AdelicPointGroups
variable (F : Type u) [Field F] [NumberField F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Group of $F$-rational points $G(F) = \mathrm{Hom}_{F\text{-}\mathrm{Alg}}(H, F)$. -/
abbrev RationalPoints : Type (max u v) := WithConv (H →ₐ[F] F)
/-- Group of archimedean points $G(F_\infty)$. -/
abbrev ArchimedeanPoints : Type (max u v) := WithConv (H →ₐ[F] InfiniteAdeleRing F)
/-- Group of finite-adelic points $G(\mathbb{A}_{F,f})$. -/
abbrev FiniteAdelicPoints : Type (max u v) := WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)
/-- Group of full adelic points $G(\mathbb{A}_F)$. -/
abbrev AdelicPoints : Type (max u v) := WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)
/-- Group of local archimedean points $G(F_w)$ at an infinite place $w$ of $F$. -/
abbrev LocalArchimedeanPoints (w : InfinitePlace F) : Type (max u v) :=
  WithConv (H →ₐ[F] w.Completion)
/-- Group of local nonarchimedean points $G(F_v)$ at a finite prime $v$ of $\mathcal{O}_F$. -/
abbrev LocalNonarchimedeanPoints (v : HeightOneSpectrum (𝓞 F)) : Type (max u v) :=
  WithConv (H →ₐ[F] v.adicCompletion F)

/-- Canonical topological group isomorphism $G(\mathbb{A}_F) \simeq_{\mathrm{top}} G(F_\infty)
\times G(\mathbb{A}_{F,f})$. -/
def adelicProdContinuousMulEquiv :
    AdelicPoints F H ≃ₜ* ArchimedeanPoints F H × FiniteAdelicPoints F H :=
  prodPointsContinuousMulEquiv F H (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)

/-- Diagonal group homomorphism $G(F) \to G(\mathbb{A}_F)$. -/
@[expose] def adelicDiagHom : RationalPoints F H →* AdelicPoints F H :=
  AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
/-- Diagonal group homomorphism $G(F) \to G(F_\infty)$. -/
def archimedeanDiagHom : RationalPoints F H →* ArchimedeanPoints F H :=
  AlgHom.mapValue (H := H) (Algebra.ofId F (InfiniteAdeleRing F))
/-- Diagonal group homomorphism $G(F) \to G(\mathbb{A}_{F,f})$. -/
def finiteAdelicDiagHom : RationalPoints F H →* FiniteAdelicPoints F H :=
  AlgHom.mapValue (H := H) (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F))
/-- Unfolding formula for `adelicDiagHom`. -/
theorem adelicDiagHom_def :
    adelicDiagHom F H = AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F)) := rfl

/-- Coordinate evaluation of `adelicDiagHom`. -/
@[simp]
theorem adelicDiagHom_ofConv_apply (γ : RationalPoints F H) (h : H) :
    (adelicDiagHom F H γ).ofConv h = algebraMap F (AdeleRing (𝓞 F) F) (γ.ofConv h) := by
  simp [adelicDiagHom, AlgHom.mapValue_apply]

omit [NumberField F] in
/-- Coordinate evaluation of `archimedeanDiagHom`. -/
@[simp]
theorem archimedeanDiagHom_ofConv_apply (γ : RationalPoints F H) (h : H) :
    (archimedeanDiagHom F H γ).ofConv h = algebraMap F (InfiniteAdeleRing F) (γ.ofConv h) := by
  simp [archimedeanDiagHom, AlgHom.mapValue_apply]

/-- Coordinate evaluation of `finiteAdelicDiagHom`. -/
@[simp]
theorem finiteAdelicDiagHom_ofConv_apply (γ : RationalPoints F H) (h : H) :
    (finiteAdelicDiagHom F H γ).ofConv h =
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (γ.ofConv h) := by
  simp [finiteAdelicDiagHom, AlgHom.mapValue_apply]

/-- Compatibility of `adelicProdContinuousMulEquiv` with the diagonal embedding of $G(F)$. -/
@[simp]
theorem adelicProdContinuousMulEquiv_adelicDiagHom (γ : RationalPoints F H) :
    adelicProdContinuousMulEquiv F H (adelicDiagHom F H γ) =
      (archimedeanDiagHom F H γ, finiteAdelicDiagHom F H γ) := by
  refine Prod.ext (WithConv.ext <| AlgHom.ext fun h ↦ ?_)
    (WithConv.ext <| AlgHom.ext fun h ↦ ?_)
  · rw [adelicProdContinuousMulEquiv, prodPointsContinuousMulEquiv_fst,
      adelicDiagHom_ofConv_apply, archimedeanDiagHom_ofConv_apply]; rfl
  · rw [adelicProdContinuousMulEquiv, prodPointsContinuousMulEquiv_snd,
      adelicDiagHom_ofConv_apply, finiteAdelicDiagHom_ofConv_apply]; rfl

omit [NumberField F] in
private lemma mapValue_ofId_injective' (R : Type*) [CommRing R] [Algebra F R] [Nontrivial R] :
    Function.Injective (AlgHom.mapValue (H := H) (Algebra.ofId F R)) := by
  intro x y hxy; apply WithConv.ext; ext h
  have hev := DFunLike.congr_fun (congrArg WithConv.ofConv hxy) h
  simp only [AlgHom.mapValue_apply, AlgHom.comp_apply, Algebra.ofId_apply] at hev
  exact (algebraMap F R).injective hev

/-- Injectivity of the diagonal embedding $G(F) \hookrightarrow G(F_\infty)$. -/
theorem archimedeanDiagHom_injective : Function.Injective (archimedeanDiagHom F H) :=
  mapValue_ofId_injective' F H (InfiniteAdeleRing F)

/-- Injectivity of the diagonal embedding $G(F) \hookrightarrow G(\mathbb{A}_F)$. -/
theorem adelicDiagHom_injective : Function.Injective (adelicDiagHom F H) := by
  have : Nontrivial (AdeleRing (𝓞 F) F) :=
    ⟨⟨(1, 0), (0, 0), fun h ↦ one_ne_zero (Prod.mk.inj h).1⟩⟩
  exact mapValue_ofId_injective' F H (AdeleRing (𝓞 F) F)

/-- Injectivity of the diagonal embedding $G(F) \hookrightarrow G(\mathbb{A}_{F,f})$. -/
theorem finiteAdelicDiagHom_injective : Function.Injective (finiteAdelicDiagHom F H) := by
  obtain ⟨p, hp_ne, hp_max⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField F)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp_max.isPrime, hp_ne⟩
  have : Nontrivial (FiniteAdeleRing (𝓞 F) F) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := v.adicCompletion F) (congrArg (· v) h)⟩⟩
  exact mapValue_ofId_injective' F H (FiniteAdeleRing (𝓞 F) F)

/-- Functorial homomorphism $G(\mathbb{A}_F) \to G'(\mathbb{A}_F)$ along $\varphi : H' \to H$. -/
def adelicMap {H' : Type*} [CommRing H'] [HopfAlgebra F H'] (φ : H' →ₐc[F] H) :
    AdelicPoints F H →* AdelicPoints F H' :=
  BialgHom.mapDomain (A := AdeleRing (𝓞 F) F) φ

/-- Continuity of the functorial adelic homomorphism `adelicMap`. -/
theorem continuous_adelicMap {H' : Type*} [CommRing H'] [HopfAlgebra F H'] (φ : H' →ₐc[F] H) :
    Continuous (adelicMap F H φ) :=
  BialgHom.continuous_mapDomain φ

/-- Naturality of `adelicDiagHom` under Hopf $F$-algebra morphisms. -/
@[simp]
theorem adelicMap_adelicDiagHom {H' : Type*} [CommRing H'] [HopfAlgebra F H']
    (φ : H' →ₐc[F] H) (γ : RationalPoints F H) :
    adelicMap F H φ (adelicDiagHom F H γ) =
      adelicDiagHom F H' (BialgHom.mapDomain (A := F) φ γ) := by
  apply WithConv.ext; ext h'; simp [adelicMap, adelicDiagHom, AlgHom.mapValue_apply]

/-- Local compactness of $G(\mathbb{A}_{F,f})$ for finite-type $H$ over a number field $F$. -/
theorem locallyCompactSpace_finiteAdelicPoints [Algebra.FiniteType F H] :
    LocallyCompactSpace (FiniteAdelicPoints F H) := inferInstance
/-- Local compactness of $G(F_\infty)$ for finite-type $H$ over a number field $F$. -/
theorem locallyCompactSpace_archimedeanPoints [Algebra.FiniteType F H] :
    LocallyCompactSpace (ArchimedeanPoints F H) := inferInstance
/-- Local compactness of $G(\mathbb{A}_F)$ for finite-type $H$ over a number field $F$. -/
theorem locallyCompactSpace_adelicPoints [Algebra.FiniteType F H] :
    LocallyCompactSpace (AdelicPoints F H) := inferInstance

private theorem secondCountableTopology_adeleRing' :
    SecondCountableTopology (AdeleRing (𝓞 F) F) := by
  have : Countable F := Countable.of_moduleFinite (R := ℚ)
  have : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  have : Countable (Multiset (𝓞 F)) :=
    Function.Surjective.countable (f := Quot.mk List.Perm) Quot.exists_rep
  have : Countable (Finset (𝓞 F)) := Finset.val_injective.countable
  have : Countable (Ideal (𝓞 F)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F)))
      fun I ↦ IsNoetherian.noetherian I
  have : Countable (HeightOneSpectrum (𝓞 F)) :=
    Function.Injective.countable (f := HeightOneSpectrum.asIdeal) fun _ _ h ↦
      HeightOneSpectrum.ext h
  have : SecondCountableTopology (FiniteAdeleRing.sIntegralAdeles (𝓞 F) F ∅) :=
    (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles Set.finite_empty).secondCountableTopology
  let U (x : F) : Set (FiniteAdeleRing (𝓞 F) F) :=
    (fun a ↦ algebraMap F _ x + a) ⁻¹' (FiniteAdeleRing.sIntegralAdeles (𝓞 F) F ∅ : Set _)
  have : ∀ x : F, SecondCountableTopology (U x) := fun x ↦ by
    let f : U x → FiniteAdeleRing.sIntegralAdeles (𝓞 F) F ∅ :=
      fun y ↦ ⟨algebraMap F _ x + y.1, y.2⟩
    have hf : Topology.IsInducing f := Topology.IsInducing.subtypeVal.of_comp_iff.mp
      ((Homeomorph.addLeft (algebraMap F _ x)).isInducing.comp Topology.IsInducing.subtypeVal)
    exact hf.secondCountableTopology
  have hcover : ⋃ x : F, U x = Set.univ := Set.eq_univ_of_forall fun a ↦ by
    obtain ⟨x, hx⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a
    refine Set.mem_iUnion.mpr ⟨-x, FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v _ ↦ ?_⟩
    dsimp only
    have ha' : algebraMap F (FiniteAdeleRing (𝓞 F) F) (-x) + a =
        a - algebraMap F (FiniteAdeleRing (𝓞 F) F) x := by rw [map_neg, neg_add_eq_sub]
    rw [ha', FiniteAdeleRing.sub_apply, FiniteAdeleRing.algebraMap_apply]
    exact hx v
  have : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
      (fun x ↦ (FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F ∅).preimage
        (continuous_const.add continuous_id)) hcover
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

/-- Second-countability of the adelic point group $G(\mathbb{A}_F)$ for finite-type $H$. -/
theorem secondCountableTopology_adelicPoints [Algebra.FiniteType F H] :
    SecondCountableTopology (AdelicPoints F H) := by
  have : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing' F
  exact inferInstance

private theorem totallyDisconnectedSpace_finiteAdeleRing' :
    TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 F) F) := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  ext v : 1
  exact (hs.image _ (RestrictedProduct.continuous_eval v).continuousOn).subsingleton
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Total disconnectedness of the finite-adelic point group $G(\mathbb{A}_{F,f})$. -/
theorem totallyDisconnectedSpace_finiteAdelicPoints :
    TotallyDisconnectedSpace (FiniteAdelicPoints F H) := by
  have : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 F) F) :=
    totallyDisconnectedSpace_finiteAdeleRing' F
  exact inferInstance

/-- Every neighborhood of $1$ in $G(\mathbb{A}_{F,f})$ contains a compact open subgroup when $H$
is of finite type over $F$. -/
theorem exists_compact_open_finiteAdelicSubgroup [Algebra.FiniteType F H]
    {U : Set (FiniteAdelicPoints F H)} (hU : U ∈ 𝓝 (1 : FiniteAdelicPoints F H)) :
    ∃ K_f : Subgroup (FiniteAdelicPoints F H),
      IsOpen (K_f : Set (FiniteAdelicPoints F H)) ∧
      IsCompact (K_f : Set (FiniteAdelicPoints F H)) ∧
      (K_f : Set (FiniteAdelicPoints F H)) ⊆ U := by
  have : TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 F) F) :=
    totallyDisconnectedSpace_finiteAdeleRing' F
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hU
  exact ⟨K.toSubgroup, K.isOpen', isCompact_iff_compactSpace.mpr hK_comp, hK_sub⟩

end AdelicPointGroups

/-! ### 2. Discreteness of $G(F)$ and the automorphic quotient $[G]$ -/

section AutomorphicQuotient
variable (F : Type u) [Field F] [NumberField F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Subgroup of principal ($F$-rational) adelic points $G(F) \le G(\mathbb{A}_F)$. -/
def principalAdelicSubgroup : Subgroup (AdelicPoints F H) := (adelicDiagHom F H).range
/-- Subgroup of principal ($F$-rational) finite-adelic points $G(F) \le G(\mathbb{A}_{F,f})$. -/
def principalFiniteAdelicSubgroup : Subgroup (FiniteAdelicPoints F H) :=
  (finiteAdelicDiagHom F H).range
/-- Membership in `principalAdelicSubgroup` via `adelicDiagHom`. -/
@[grind =]
theorem mem_principalAdelicSubgroup_iff {g : AdelicPoints F H} :
    g ∈ principalAdelicSubgroup F H ↔ ∃ γ : RationalPoints F H, adelicDiagHom F H γ = g := Iff.rfl
/-- Membership in `principalFiniteAdelicSubgroup` via `finiteAdelicDiagHom`. -/
@[grind =]
theorem mem_principalFiniteAdelicSubgroup_iff {g : FiniteAdelicPoints F H} :
    g ∈ principalFiniteAdelicSubgroup F H ↔
      ∃ γ : RationalPoints F H, finiteAdelicDiagHom F H γ = g := Iff.rfl

/-- **Discreteness of $G(F)$ in $G(\mathbb{A}_F)$.** -/
theorem discreteTopology_principalAdelicSubgroup [Algebra.FiniteType F H] :
    DiscreteTopology (principalAdelicSubgroup F H) := by
  let _ : TopologicalSpace (H →ₐ[F] AdeleRing (𝓞 F) F) := TauCeti.PointTopology.topology
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := H)
  let a : s → H := Subtype.val
  have ha : Algebra.adjoin F (Set.range a) = ⊤ := by simpa [a] using hs
  have hEmbConv : Topology.IsEmbedding (fun (g : AdelicPoints F H) (i : s) ↦ g.ofConv (a i)) :=
    (TauCeti.PointTopology.isEmbedding_eval_generators ha).comp
      TauCeti.PointTopology.isHomeomorph_ofConv.isEmbedding
  let φ : principalAdelicSubgroup F H → s → AdeleRing.principalSubgroup (𝓞 F) F :=
    fun g i ↦ ⟨g.1.ofConv (a i), by
      obtain ⟨γ, hγ⟩ := g.2; exact ⟨γ.ofConv (a i), by rw [← hγ]; simp⟩⟩
  have hEmbSub : Topology.IsEmbedding
      (Pi.map fun _ : s ↦ (Subtype.val : AdeleRing.principalSubgroup (𝓞 F) F → _)) :=
    Topology.IsEmbedding.piMap fun _ ↦ Topology.IsEmbedding.subtypeVal
  have hφ : Topology.IsEmbedding φ := by
    rw [← hEmbSub.of_comp_iff]; exact hEmbConv.comp Topology.IsEmbedding.subtypeVal
  exact hφ.discreteTopology

/-- The principal subgroup $G(F)$ is closed in $G(\mathbb{A}_F)$. -/
theorem isClosed_principalAdelicSubgroup [Algebra.FiniteType F H] :
    IsClosed (principalAdelicSubgroup F H : Set (AdelicPoints F H)) := by
  have : DiscreteTopology (principalAdelicSubgroup F H) :=
    discreteTopology_principalAdelicSubgroup F H
  exact Subgroup.isClosed_of_discreteTopology

/-- Countability of the rational point subgroup $G(F) \le G(\mathbb{A}_F)$ for finite-type $H$. -/
theorem countable_principalAdelicSubgroup [Algebra.FiniteType F H] :
    Countable (principalAdelicSubgroup F H) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := H)
  have : Countable F := Countable.of_moduleFinite (R := ℚ)
  have ha : Algebra.adjoin F (Set.range (Subtype.val : s → H)) = ⊤ := by simpa using hs
  have hinj : Function.Injective (fun (x : RationalPoints F H) (i : s) ↦ x.ofConv i.1) := by
    intro x y hxy; apply WithConv.ext
    exact AlgHom.ext_of_adjoin_eq_top ha fun z hz ↦ by obtain ⟨i, rfl⟩ := hz; exact congrFun hxy i
  have : Countable (RationalPoints F H) := hinj.countable
  exact Function.Surjective.countable (adelicDiagHom F H).rangeRestrict_surjective

/-- The **automorphic quotient** $[G] = G(F) \backslash G(\mathbb{A}_F)$. -/
abbrev AutomorphicQuotient : Type (max u v) :=
  RightCosetQuotient (principalAdelicSubgroup F H)

/-- Canonical homeomorphism $H \backslash G \simeq_{\mathrm{top}} G / H$ via $g \mapsto g^{-1}$. -/
@[expose] def rightCosetQuotientHomeomorphLeft {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] (Γ : Subgroup G) : RightCosetQuotient Γ ≃ₜ G ⧸ Γ where
  toFun := Quotient.map' (fun g : G ↦ g⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab; rw [QuotientGroup.leftRel_apply]
    simpa [inv_inv] using inv_mem hab
  invFun := Quotient.map' (fun g : G ↦ g⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab; rw [QuotientGroup.rightRel_apply]
    simpa [inv_inv] using inv_mem hab
  left_inv z := Quotient.inductionOn z fun g ↦ congrArg (Quotient.mk _) (inv_inv g)
  right_inv z := Quotient.inductionOn z fun g ↦ congrArg (Quotient.mk _) (inv_inv g)
  continuous_toFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _

/-- Evaluation of `rightCosetQuotientHomeomorphLeft` on a coset representative. -/
@[simp]
theorem rightCosetQuotientHomeomorphLeft_mk {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] (Γ : Subgroup G) (g : G) :
    rightCosetQuotientHomeomorphLeft Γ (Quotient.mk _ g) = QuotientGroup.mk g⁻¹ := rfl

/-- Evaluation of the inverse of `rightCosetQuotientHomeomorphLeft` on a coset representative. -/
@[simp]
theorem rightCosetQuotientHomeomorphLeft_symm_mk {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] (Γ : Subgroup G) (g : G) :
    (rightCosetQuotientHomeomorphLeft Γ).symm (QuotientGroup.mk g) = Quotient.mk _ g⁻¹ := rfl

/-- The automorphic quotient $[G] = G(F) \backslash G(\mathbb{A}_F)$ is Hausdorff ($T_2$). -/
theorem t2Space_automorphicQuotient [Algebra.FiniteType F H] :
    T2Space (AutomorphicQuotient F H) := by
  have hClosed := isClosed_principalAdelicSubgroup F H
  have : T2Space (AdelicPoints F H ⧸ principalAdelicSubgroup F H) := by
    rw [t2Space_iff_of_isOpenQuotientMap QuotientGroup.isOpenQuotientMap_mk]
    have hEq : {q : AdelicPoints F H × AdelicPoints F H |
        (QuotientGroup.mk q.1 : AdelicPoints F H ⧸ principalAdelicSubgroup F H) =
          QuotientGroup.mk q.2} =
        (fun q : AdelicPoints F H × AdelicPoints F H ↦ q.1⁻¹ * q.2) ⁻¹'
          (principalAdelicSubgroup F H : Set (AdelicPoints F H)) := by
      ext q; simp [QuotientGroup.eq]
    rw [hEq]; exact hClosed.preimage (continuous_fst.inv.mul continuous_snd)
  exact (rightCosetQuotientHomeomorphLeft (principalAdelicSubgroup F H)).isEmbedding.t2Space

/-- Local compactness of the automorphic quotient $[G] = G(F) \backslash G(\mathbb{A}_F)$. -/
theorem locallyCompactSpace_automorphicQuotient [Algebra.FiniteType F H] :
    LocallyCompactSpace (AutomorphicQuotient F H) := by
  have : LocallyCompactSpace (AdelicPoints F H ⧸ principalAdelicSubgroup F H) :=
    QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  exact (rightCosetQuotientHomeomorphLeft
    (principalAdelicSubgroup F H)).isClosedEmbedding.locallyCompactSpace

/-- Compactness of $[G]$ iff `principalAdelicSubgroup F H` is cocompact. -/
theorem compactSpace_automorphicQuotient_iff_isCocompact :
    CompactSpace (AutomorphicQuotient F H) ↔ (principalAdelicSubgroup F H).IsCocompact := by
  rw [Subgroup.isCocompact_iff]
  let e := rightCosetQuotientHomeomorphLeft (principalAdelicSubgroup F H)
  exact ⟨fun _ ↦ e.compactSpace, fun _ ↦ e.symm.compactSpace⟩

/-- Continuity of right translation by $g_0 \in G(\mathbb{A}_F)$ on $[G]$. -/
theorem continuous_rightMulCoset_automorphicQuotient (g₀ : AdelicPoints F H) :
    Continuous (rightMulCoset (principalAdelicSubgroup F H) g₀) :=
  (continuous_quotient_mk'.comp (continuous_mul_const g₀)).quotient_lift _

end AutomorphicQuotient

/-! ### 3. Compact open levels, locally symmetric spaces, and Borel's double-coset finiteness -/

section LocallySymmetricAndBorelFiniteness

private lemma finite_quotient_of_compact_open_subgroup {G_f : Type*} [Group G_f]
    [TopologicalSpace G_f] [IsTopologicalGroup G_f] {A B : Subgroup G_f}
    (hA : IsCompact (A : Set G_f)) (hB : IsOpen (B : Set G_f)) :
    Finite (A ⧸ B.subgroupOf A) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace (A ⧸ B.subgroupOf A) :=
    QuotientGroup.mk_surjective.compactSpace continuous_quotient_mk'
  have hOpenCoset : ∀ q : A ⧸ B.subgroupOf A, IsOpen ({q} : Set (A ⧸ B.subgroupOf A)) := by
    intro q; induction q using QuotientGroup.induction_on with | H a =>
    change IsOpen ((QuotientGroup.mk : A → A ⧸ B.subgroupOf A) ⁻¹' {QuotientGroup.mk a})
    have hpre : (QuotientGroup.mk : A → A ⧸ B.subgroupOf A) ⁻¹' {QuotientGroup.mk a} =
        (fun x : A ↦ x⁻¹ * a) ⁻¹' (B.subgroupOf A : Set A) := by ext x; simp [QuotientGroup.eq]
    rw [hpre]
    exact (hB.preimage continuous_subtype_val).preimage (continuous_inv.mul continuous_const)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q : A ⧸ B.subgroupOf A ↦ ({q} : Set _))
    hOpenCoset fun q _ ↦ Set.mem_iUnion.mpr ⟨q, rfl⟩
  exact Set.finite_univ_iff.mp
    ((t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht)

/-- Predicate asserting that a subgroup $K_f \le G_f$ is both open and compact. -/
@[expose] def IsCompactOpenLevelSubgroup {G_f : Type*} [Group G_f] [TopologicalSpace G_f]
    (K_f : Subgroup G_f) : Prop :=
  IsOpen (K_f : Set G_f) ∧ IsCompact (K_f : Set G_f)
/-- Defining equality for `IsCompactOpenLevelSubgroup`. -/
theorem isCompactOpenLevelSubgroup_def {G_f : Type*} [Group G_f] [TopologicalSpace G_f]
    (K_f : Subgroup G_f) :
    IsCompactOpenLevelSubgroup K_f = (IsOpen (K_f : Set G_f) ∧ IsCompact (K_f : Set G_f)) := rfl
/-- Logical characterization of `IsCompactOpenLevelSubgroup`. -/
@[simp, grind =]
theorem isCompactOpenLevelSubgroup_iff {G_f : Type*} [Group G_f] [TopologicalSpace G_f]
    {K_f : Subgroup G_f} :
    IsCompactOpenLevelSubgroup K_f ↔ IsOpen (K_f : Set G_f) ∧ IsCompact (K_f : Set G_f) := Iff.rfl
/-- Intersection of two compact open level subgroups in a Hausdorff group is compact and open. -/
theorem IsCompactOpenLevelSubgroup.inf {G_f : Type*} [Group G_f] [TopologicalSpace G_f]
    [T2Space G_f] {K₁ K₂ : Subgroup G_f}
    (h₁ : IsCompactOpenLevelSubgroup K₁) (h₂ : IsCompactOpenLevelSubgroup K₂) :
    IsCompactOpenLevelSubgroup (K₁ ⊓ K₂) :=
  ⟨h₁.1.inter h₂.1, h₁.2.inter_right h₂.2.isClosed⟩

/-- Any two compact open level subgroups of a topological group are commensurable. -/
theorem IsCompactOpenLevelSubgroup.commensurable {G_f : Type*} [Group G_f] [TopologicalSpace G_f]
    [IsTopologicalGroup G_f] {K₁ K₂ : Subgroup G_f}
    (h₁ : IsCompactOpenLevelSubgroup K₁) (h₂ : IsCompactOpenLevelSubgroup K₂) :
    K₁.Commensurable K₂ := by
  have : Finite (K₁ ⧸ K₂.subgroupOf K₁) := finite_quotient_of_compact_open_subgroup h₁.2 h₂.1
  have : Finite (K₂ ⧸ K₁.subgroupOf K₂) := finite_quotient_of_compact_open_subgroup h₂.2 h₁.1
  exact ⟨⟨Subgroup.finiteIndex_of_finite_quotient.index_ne_zero⟩,
    ⟨Subgroup.finiteIndex_of_finite_quotient.index_ne_zero⟩⟩

section AdelicCongruenceAndDoubleCoset
variable (F : Type u) [Field F] [NumberField F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Archimedean congruence subgroup $\Gamma_{K_f}(x_f) = G(F) \cap x_f K_f x_f^{-1} \le
G(F_\infty)$. -/
@[expose] def adelicCongruenceSubgroup (K_f : Subgroup (FiniteAdelicPoints F H))
    (x_f : FiniteAdelicPoints F H) : Subgroup (ArchimedeanPoints F H) :=
  Subgroup.archimedeanCongruenceSubgroup (archimedeanDiagHom F H) (finiteAdelicDiagHom F H) K_f x_f

/-- Unfolding formula for `adelicCongruenceSubgroup`. -/
theorem adelicCongruenceSubgroup_def (K_f : Subgroup (FiniteAdelicPoints F H))
    (x_f : FiniteAdelicPoints F H) :
    adelicCongruenceSubgroup F H K_f x_f =
      Subgroup.archimedeanCongruenceSubgroup (archimedeanDiagHom F H)
        (finiteAdelicDiagHom F H) K_f x_f := rfl

/-- Discreteness of every adelic congruence subgroup $\Gamma_{K_f}(x_f) \le G(F_\infty)$ for
finite-type $H$ and compact $K_f$. -/
theorem discreteTopology_adelicCongruenceSubgroup [Algebra.FiniteType F H]
    (K_f : Subgroup (FiniteAdelicPoints F H))
    (hKf : IsCompact (K_f : Set (FiniteAdelicPoints F H)))
    (x_f : FiniteAdelicPoints F H) :
    DiscreteTopology (adelicCongruenceSubgroup F H K_f x_f) := by
  have : DiscreteTopology (principalAdelicSubgroup F H) :=
    discreteTopology_principalAdelicSubgroup F H
  obtain ⟨W, hW_compact, hW_nhds⟩ := exists_compact_mem_nhds (1 : ArchimedeanPoints F H)
  let C_f : Set (FiniteAdelicPoints F H) :=
    (fun k : FiniteAdelicPoints F H ↦ x_f * k * x_f⁻¹) '' (K_f : Set (FiniteAdelicPoints F H))
  have hCf_compact : IsCompact C_f :=
    hKf.image ((continuous_const.mul continuous_id).mul continuous_const)
  let K_prod : Set (AdelicPoints F H) :=
    (adelicProdContinuousMulEquiv F H).toHomeomorph.symm '' (W ×ˢ C_f)
  have hK_compact : IsCompact K_prod :=
    (hW_compact.prod hCf_compact).image (adelicProdContinuousMulEquiv F H).symm.continuous
  have hfin_adelic : ((principalAdelicSubgroup F H : Set (AdelicPoints F H)) ∩ K_prod).Finite := by
    have hraw := Subgroup.finite_coe_inter_mul_inv (principalAdelicSubgroup F H)
      hK_compact.inv (isCompact_singleton (x := (1 : AdelicPoints F H)))
    have hmul1 : ({(1 : AdelicPoints F H)} : Set _) * (K_prod⁻¹)⁻¹ = K_prod := by ext z; simp
    rwa [hmul1] at hraw
  let proj₁ : AdelicPoints F H → ArchimedeanPoints F H :=
    Prod.fst ∘ adelicProdContinuousMulEquiv F H
  have hsub : (adelicCongruenceSubgroup F H K_f x_f : Set (ArchimedeanPoints F H)) ∩ W ⊆
      proj₁ '' ((principalAdelicSubgroup F H : Set (AdelicPoints F H)) ∩ K_prod) := by
    rintro g ⟨hgΓ, hgW⟩
    change g ∈ Subgroup.archimedeanCongruenceSubgroup _ _ _ _ at hgΓ
    rw [Subgroup.mem_archimedeanCongruenceSubgroup_iff] at hgΓ
    obtain ⟨γ, hγK, rfl⟩ := hgΓ
    refine ⟨adelicDiagHom F H γ, ⟨⟨γ, rfl⟩, ?_⟩, by simp [proj₁]⟩
    refine ⟨(archimedeanDiagHom F H γ, finiteAdelicDiagHom F H γ), ⟨hgW, ?_⟩, ?_⟩
    · exact ⟨x_f⁻¹ * finiteAdelicDiagHom F H γ * x_f, hγK, by group⟩
    · rw [← adelicProdContinuousMulEquiv_adelicDiagHom]
      exact (adelicProdContinuousMulEquiv F H).symm_apply_apply (adelicDiagHom F H γ)
  have hfin_arch :
      ((adelicCongruenceSubgroup F H K_f x_f : Set (ArchimedeanPoints F H)) ∩ W).Finite :=
    (hfin_adelic.image proj₁).subset hsub
  have hclosed_rest : IsClosed
      (((adelicCongruenceSubgroup F H K_f x_f : Set (ArchimedeanPoints F H)) ∩ W) \ {1}) :=
    (hfin_arch.subset Set.sdiff_subset).isClosed
  have hU_nhds : W ∩ (((adelicCongruenceSubgroup F H K_f x_f : Set _) ∩ W) \ {1})ᶜ ∈
      𝓝 (1 : ArchimedeanPoints F H) :=
    Filter.inter_mem hW_nhds (hclosed_rest.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  have hOpen1 : IsOpen ({(1 : adelicCongruenceSubgroup F H K_f x_f)} : Set _) := by
    have hsing : ({(1 : adelicCongruenceSubgroup F H K_f x_f)} : Set _) = Subtype.val ⁻¹' V := by
      ext ⟨x, hx⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun h ↦ by cases h; exact h1V, fun hxV ↦ Subtype.ext ?_⟩
      by_contra hx1; exact (hV_sub hxV).2 ⟨⟨hx, (hV_sub hxV).1⟩, hx1⟩
    rw [hsing]; exact hV_open.preimage continuous_subtype_val
  exact discreteTopology_iff_isOpen_singleton_one.mpr hOpen1

/-- Arithmetic locally symmetric space $\Gamma \backslash G_\infty / K_\infty$. -/
@[expose] def LocallySymmetricQuotient {G_inf : Type*} [Group G_inf] (Γ K_inf : Subgroup G_inf) :
    Type _ :=
  DoubleCoset.Quotient (Γ : Set G_inf) K_inf

/-- Quotient topology on `LocallySymmetricQuotient`. -/
instance instTopologicalSpaceLocallySymmetricQuotient {G_inf : Type*} [Group G_inf]
    [TopologicalSpace G_inf] (Γ K_inf : Subgroup G_inf) :
    TopologicalSpace (LocallySymmetricQuotient Γ K_inf) :=
  instTopologicalSpaceQuotient

/-- Global adelic double-coset quotient $G(F) \backslash G(\mathbb{A}_F) / (K_\infty \times
K_f)$. -/
abbrev AdelicLevelQuotient (K_inf : Subgroup (ArchimedeanPoints F H))
    (K_f : Subgroup (FiniteAdelicPoints F H)) : Type (max u v) :=
  DoubleCoset.Quotient (principalAdelicSubgroup F H : Set (AdelicPoints F H))
    ((K_inf.prod K_f).comap (adelicProdContinuousMulEquiv F H).toMonoidHom)

/-- Canonical decomposition of the global adelic level quotient into arithmetic locally symmetric
spaces indexed by $G(F) \backslash G(\mathbb{A}_{F,f}) / K_f$. -/
def adelicLevelQuotientSigmaEquiv
    (K_inf : Subgroup (ArchimedeanPoints F H)) (K_f : Subgroup (FiniteAdelicPoints F H)) :
    (Σ c : DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F H : Set (FiniteAdelicPoints F H)) K_f,
      LocallySymmetricQuotient (adelicCongruenceSubgroup F H K_f c.out) K_inf) ≃
      AdelicLevelQuotient F H K_inf K_f := by
  refine (DoubleCoset.adelicDoubleCosetSigmaOutEquiv
    (archimedeanDiagHom F H) (finiteAdelicDiagHom F H) K_inf K_f).trans ?_
  let e := (adelicProdContinuousMulEquiv F H).toMulEquiv.symm
  have hL : ((archimedeanDiagHom F H).prod (finiteAdelicDiagHom F H)).range.map e.toMonoidHom =
      principalAdelicSubgroup F H := by
    ext g
    simp only [Subgroup.mem_map, MonoidHom.mem_range, Prod.exists, mem_principalAdelicSubgroup_iff]
    refine ⟨fun ⟨_, _, ⟨γ, hγ⟩, hg⟩ ↦ ⟨γ, ?_⟩, fun ⟨γ, hγ⟩ ↦
      ⟨archimedeanDiagHom F H γ, finiteAdelicDiagHom F H γ, ⟨γ, rfl⟩, ?_⟩⟩
    · rw [← hg, ← hγ, MonoidHom.prod_apply, ← adelicProdContinuousMulEquiv_adelicDiagHom]
      exact ((adelicProdContinuousMulEquiv F H).symm_apply_apply _).symm
    · rw [← hγ, ← adelicProdContinuousMulEquiv_adelicDiagHom]
      exact (adelicProdContinuousMulEquiv F H).symm_apply_apply _
  have hR : (K_inf.prod K_f).map e.toMonoidHom =
      (K_inf.prod K_f).comap (adelicProdContinuousMulEquiv F H).toMonoidHom := by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_comap]
    refine ⟨fun ⟨p, hp, hpg⟩ ↦ ?_, fun hg ↦ ⟨_, hg, ?_⟩⟩
    · rw [← hpg]; simpa [e] using hp
    · exact (adelicProdContinuousMulEquiv F H).symm_apply_apply g
  exact
    { toFun := Quotient.map' e fun a b hab ↦ by
        rw [DoubleCoset.rel_iff] at hab ⊢; obtain ⟨l, hl, k, hk, rfl⟩ := hab
        exact ⟨e l, hL ▸ ⟨l, hl, rfl⟩, e k, hR ▸ ⟨k, hk, rfl⟩, by simp [map_mul]⟩
      invFun := Quotient.map' e.symm fun a b hab ↦ by
        rw [DoubleCoset.rel_iff] at hab ⊢; obtain ⟨l, hl, k, hk, rfl⟩ := hab
        rw [← hL] at hl; obtain ⟨p, hp, rfl⟩ := hl
        exact ⟨e.symm (e p), by simpa using hp, e.symm k, hk, by simp [map_mul]⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg Quotient.mk'' (e.symm_apply_apply x)
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg Quotient.mk'' (e.apply_symm_apply x) }

/-- **Borel's Adelic Double-Coset Finiteness Theorem** (A. Borel, *Some finiteness properties of
adele groups over number fields*, Publ. Math. IHÉS 16 (1963), 5–30, Theorem 5.1). -/
megatheorem borel_adelic_doubleCoset_finite
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G)
    (K_f : Subgroup (FiniteAdelicPoints F G.obj))
    (hKf : IsOpen (K_f : Set (FiniteAdelicPoints F G.obj))) :
    Finite (DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F G.obj : Set (FiniteAdelicPoints F G.obj)) K_f)

/-- Finiteness of `AdelicLevelQuotient` when component locally symmetric quotients are finite. -/
@[megatheorem_corollary]
theorem finite_adelicLevelQuotient_index_of_reductive
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G)
    (K_f : Subgroup (FiniteAdelicPoints F G.obj))
    (hKf : IsOpen (K_f : Set (FiniteAdelicPoints F G.obj)))
    (K_inf : Subgroup (ArchimedeanPoints F G.obj))
    [∀ c : DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F G.obj : Set (FiniteAdelicPoints F G.obj)) K_f,
      Finite (LocallySymmetricQuotient (adelicCongruenceSubgroup F G.obj K_f c.out) K_inf)] :
    Finite (AdelicLevelQuotient F G.obj K_inf K_f) := by
  have : Finite (DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F G.obj : Set (FiniteAdelicPoints F G.obj)) K_f) :=
    borel_adelic_doubleCoset_finite F G hRed K_f hKf
  exact Finite.of_equiv _ (adelicLevelQuotientSigmaEquiv F G.obj K_inf K_f)

end AdelicCongruenceAndDoubleCoset

/-- Topological group isomorphism $\mathbb{G}_m(R) \simeq_{\mathrm{top}} R^\times$. -/
def gmPointsContinuousMulEquiv (F : Type u) [CommRing F]
    (R : Type v) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalSemiring R] :
    WithConv (LaurentPolynomial F →ₐ[F] R) ≃ₜ* Rˣ where
  toMulEquiv := TauCeti.MultiplicativeGroup.pointsMulEquiv (R := F) (A := R)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(TauCeti.PointTopology.continuous_eval_ofConv (LaurentPolynomial.T 1)).congr fun f ↦
        ((congrArg Units.val (TauCeti.MultiplicativeGroup.pointsMulEquiv_apply f)).trans
          (TauCeti.laurentEvalEquiv_symm_apply f.ofConv)).symm,
      (TauCeti.PointTopology.continuous_eval_ofConv (LaurentPolynomial.T (-1))).congr fun f ↦
        ((congrArg (fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R))
          (TauCeti.MultiplicativeGroup.pointsMulEquiv_apply f)).trans
          (TauCeti.laurentEvalEquiv_symm_apply_inv f.ofConv)).symm⟩
  continuous_invFun := by
    rw [TauCeti.PointTopology.continuous_withConv_iff]; intro p
    refine LaurentPolynomial.induction_on' p (fun f g hf hg ↦ ?_) (fun n c ↦ ?_)
    · exact (Continuous.add hf hg).congr fun u ↦ by
        change _ + _ = ((TauCeti.MultiplicativeGroup.pointsMulEquiv
          (R := F) (A := R)).symm u).ofConv (f + g)
        rw [map_add]; rfl
    · exact (continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))).congr fun u ↦ by
        change algebraMap F R c * ((u ^ n : Rˣ) : R) =
          ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := F) (A := R)).symm u).ofConv _
        simp [TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply, map_mul,
          TauCeti.laurentEval_T]

/-- **Unconditional Borel Finiteness for $\mathbb{G}_{m, F}$ over Arbitrary Number Fields.** -/
theorem finite_gm_finiteAdelic_doubleCoset (F : Type u) [Field F] [NumberField F]
    (K_f : Subgroup (FiniteAdelicPoints F (LaurentPolynomial F)))
    (hKf : IsOpen (K_f : Set (FiniteAdelicPoints F (LaurentPolynomial F)))) :
    Finite (DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F (LaurentPolynomial F) :
        Set (FiniteAdelicPoints F (LaurentPolynomial F))) K_f) := by
  let e := gmPointsContinuousMulEquiv F (FiniteAdeleRing (𝓞 F) F)
  let U : Subgroup (FiniteAdeleRing (𝓞 F) F)ˣ := K_f.map e.toMonoidHom
  have hU_open : IsOpen (U : Set (FiniteAdeleRing (𝓞 F) F)ˣ) := by
    have hEq : (U : Set (FiniteAdeleRing (𝓞 F) F)ˣ) = e.symm ⁻¹' (K_f : Set _) := by
      ext x; simp only [Set.mem_preimage, SetLike.mem_coe, U, Subgroup.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (e.symm_apply_apply y).symm ▸ hy,
        fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    rw [hEq]; exact hKf.preimage e.continuous_invFun
  let I₀ : Subgroup (FiniteAdeleRing (𝓞 F) F)ˣ := FiniteAdeleRing.integralUnits (𝓞 F) F
  have hI₀_compact : IsCompact (I₀ : Set (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    TauCeti.isCompact_integralUnits (R := 𝓞 F) (K := F)
  have hI₀_open : IsOpen (I₀ : Set (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    TauCeti.isOpen_integralUnits (R := 𝓞 F) (K := F)
  let V : Subgroup (FiniteAdeleRing (𝓞 F) F)ˣ := I₀ ⊓ U
  have : Finite (I₀ ⧸ V.subgroupOf I₀) :=
    finite_quotient_of_compact_open_subgroup hI₀_compact (hI₀_open.inter hU_open)
  let P : Subgroup (FiniteAdeleRing (𝓞 F) F)ˣ := (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range
  have : Finite ((FiniteAdeleRing (𝓞 F) F)ˣ ⧸ (I₀ ⊔ P)) :=
    Finite.of_equiv (ClassGroup (𝓞 F)) (FiniteAdeleRing.quotientEquivClassGroup (𝓞 F) F).symm
  have : Finite (↥(I₀ ⊔ P) ⧸ (V ⊔ P).subgroupOf (I₀ ⊔ P)) := by
    let φ : I₀ →* ↥(I₀ ⊔ P) ⧸ (V ⊔ P).subgroupOf (I₀ ⊔ P) :=
      (QuotientGroup.mk' ((V ⊔ P).subgroupOf (I₀ ⊔ P))).comp (Subgroup.inclusion le_sup_left)
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      induction q using QuotientGroup.induction_on with | H x =>
      obtain ⟨i, hi, p, hp, hxeq⟩ := Subgroup.mem_sup.mp x.2
      refine ⟨⟨i, hi⟩, QuotientGroup.eq.mpr ?_⟩
      change i⁻¹ * x.1 ∈ V ⊔ P; rw [← hxeq, inv_mul_cancel_left]; exact Subgroup.mem_sup_right hp
    have hker : V.subgroupOf I₀ ≤ φ.ker := fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hx)
    refine Finite.of_surjective (QuotientGroup.lift (V.subgroupOf I₀) φ hker) fun q ↦ ?_
    obtain ⟨i, hi⟩ := hφ_surj q; exact ⟨QuotientGroup.mk i, hi⟩
  have hFI₁ : ((V ⊔ P).subgroupOf (I₀ ⊔ P)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hFI₂ : (I₀ ⊔ P).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (V ⊔ P).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index
      (sup_le (le_sup_of_le_left inf_le_left) le_sup_right : V ⊔ P ≤ I₀ ⊔ P)]
    exact mul_ne_zero hFI₁.index_ne_zero hFI₂.index_ne_zero⟩
  have : Finite ((FiniteAdeleRing (𝓞 F) F)ˣ ⧸ (P ⊔ V)) := by
    rw [sup_comm]; exact Subgroup.finite_quotient_of_finiteIndex
  have : Finite ((FiniteAdeleRing (𝓞 F) F)ˣ ⧸ (P ⊔ U)) :=
    Finite.of_surjective
      (Subgroup.quotientMapOfLE (sup_le le_sup_left (le_sup_of_le_right inf_le_right) :
        P ⊔ V ≤ P ⊔ U))
      (Subgroup.surjective_quotientMapOfLE _)
  have hP_eq : (principalFiniteAdelicSubgroup F (LaurentPolynomial F)).map e.toMonoidHom = P := by
    ext u; simp only [Subgroup.mem_map, mem_principalFiniteAdelicSubgroup_iff, P,
      MonoidHom.mem_range]
    refine ⟨fun ⟨_, ⟨γ, rfl⟩, hu⟩ ↦ ⟨TauCeti.MultiplicativeGroup.pointsMulEquiv γ, ?_⟩,
      fun ⟨k, hk⟩ ↦ ⟨_, ⟨(TauCeti.MultiplicativeGroup.pointsMulEquiv).symm k, rfl⟩, ?_⟩⟩
    · rw [← hu]; apply Units.ext; simp [e, gmPointsContinuousMulEquiv,
        TauCeti.MultiplicativeGroup.pointsMulEquiv_apply, FiniteAdeleRing.unitEmbedding_apply]
    · rw [← hk]; apply Units.ext; simp [e, gmPointsContinuousMulEquiv,
        TauCeti.MultiplicativeGroup.pointsMulEquiv_apply, FiniteAdeleRing.unitEmbedding_apply]
  let eqvDC : DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F (LaurentPolynomial F) : Set _) K_f ≃
      DoubleCoset.Quotient (P : Set (FiniteAdeleRing (𝓞 F) F)ˣ) U :=
    { toFun := Quotient.map' e fun a b hab ↦ by
        rw [DoubleCoset.rel_iff] at hab ⊢; obtain ⟨l, hl, k, hk, rfl⟩ := hab
        exact ⟨e l, hP_eq ▸ ⟨l, hl, rfl⟩, e k, ⟨k, hk, rfl⟩, by simp [map_mul]⟩
      invFun := Quotient.map' e.symm fun a b hab ↦ by
        rw [DoubleCoset.rel_iff] at hab ⊢; obtain ⟨l, hl, k, hk, rfl⟩ := hab
        rw [← hP_eq] at hl; obtain ⟨l', hl', rfl⟩ := hl; obtain ⟨k', hk', rfl⟩ := hk
        exact ⟨l', hl', k', hk', by simp [map_mul]⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg Quotient.mk'' (e.symm_apply_apply x)
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg Quotient.mk'' (e.apply_symm_apply x) }
  exact Finite.of_equiv _ (eqvDC.trans (DoubleCoset.commGroupQuotientEquiv P U)).symm

private lemma not_isUnit_natCast_ringOfIntegers (F : Type u) [Field F] [NumberField F]
    {p : ℕ} (hp : 2 ≤ p) : ¬ IsUnit (p : 𝓞 F) := fun ⟨u, hu⟩ ↦ by
  let w : 𝓞 F := ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have hu1 : (p : 𝓞 F) * w = 1 := hu ▸ u.val_inv
  have huF : (p : F) * algebraMap (𝓞 F) F w = 1 := by
    simpa [map_mul, map_natCast, map_one] using congrArg (algebraMap (𝓞 F) F) hu1
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : algebraMap ℚ F ((p : ℚ)⁻¹) = algebraMap (𝓞 F) F w := by
    apply mul_left_cancel₀ hp0
    rw [huF, ← map_natCast (algebraMap ℚ F) p, ← map_mul, mul_inv_cancel₀ hpQ0, map_one]
  have hwInt : IsIntegral ℤ (algebraMap (𝓞 F) F w) := RingOfIntegers.isIntegral_coe w
  rw [← heq] at hwInt
  have hIntQ : IsIntegral ℤ ((p : ℚ)⁻¹) := isIntegral_algebraMap_iff.mp hwInt
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntQ
  have hzQ : (z : ℚ) * (p : ℚ) = 1 := (congrArg (· * (p : ℚ)) hz).trans (inv_mul_cancel₀ hpQ0)
  have hzZ : z * (p : ℤ) = 1 := by exact_mod_cast hzQ
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨z, by linarith⟩
  omega

private lemma infinite_finiteIdele_mod_principal (F : Type u) [Field F] [NumberField F] :
    Infinite ((FiniteAdeleRing (𝓞 F) F)ˣ ⧸ (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range) := by
  have hv_pair : ∃ v₂ v₃ : HeightOneSpectrum (𝓞 F), v₂ ≠ v₃ := by
    obtain ⟨m₂, hm₂_max, hm₂_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 F)})
      (Ideal.span_singleton_ne_top (not_isUnit_natCast_ringOfIntegers F (p := 2) (by omega)))
    obtain ⟨m₃, hm₃_max, hm₃_le⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : 𝓞 F)})
      (Ideal.span_singleton_ne_top (not_isUnit_natCast_ringOfIntegers F (p := 3) (by omega)))
    have h2_mem : (2 : 𝓞 F) ∈ m₂ := hm₂_le (Ideal.subset_span rfl)
    have h3_mem : (3 : 𝓞 F) ∈ m₃ := hm₃_le (Ideal.subset_span rfl)
    have h2_ne : (2 : 𝓞 F) ≠ 0 := fun h ↦
      two_ne_zero (α := F) (by simpa using congrArg (algebraMap (𝓞 F) F) h)
    have h3_ne : (3 : 𝓞 F) ≠ 0 := fun h ↦
      (by norm_num : (3 : F) ≠ 0) (by simpa using congrArg (algebraMap (𝓞 F) F) h)
    refine ⟨⟨m₂, hm₂_max.isPrime, fun h ↦ h2_ne (Ideal.mem_bot.mp (h ▸ h2_mem))⟩,
      ⟨m₃, hm₃_max.isPrime, fun h ↦ h3_ne (Ideal.mem_bot.mp (h ▸ h3_mem))⟩, fun h ↦ ?_⟩
    apply hm₂_max.ne_top; rw [Ideal.eq_top_iff_one]
    have h32 : (3 : 𝓞 F) ∈ m₂ := by
      rw [show m₂ = m₃ from congrArg HeightOneSpectrum.asIdeal h]; exact h3_mem
    have hsub : (3 : 𝓞 F) - 2 = 1 :=
      (IsFractionRing.injective (𝓞 F) F) (by simp only [map_sub, map_ofNat, map_one]; norm_num)
    exact hsub ▸ m₂.sub_mem h32 h2_mem
  obtain ⟨v₂, v₃, hv23⟩ := hv_pair
  have hx_exists : ∃ x : ℕ → (FiniteAdeleRing (𝓞 F) F)ˣ,
      (∀ r, ((x r : _) : FiniteAdeleRing (𝓞 F) F) v₂ = (algebraMap F _ 2) ^ r) ∧
      (∀ r, ((x r : _) : FiniteAdeleRing (𝓞 F) F) v₃ = 1) := by
    let u₂ : (v₂.adicCompletion F)ˣ := Units.mk0 (algebraMap F (v₂.adicCompletion F) 2)
      ((algebraMap F (v₂.adicCompletion F)).injective.ne two_ne_zero)
    refine ⟨fun n ↦ IdeleGroup.toFiniteIdele (𝓞 F) F
      (IdeleGroup.ofAdicCompletion (𝓞 F) F v₂ (u₂ ^ n)), fun r ↦ ?_, fun r ↦ ?_⟩
    · rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self v₂ (u₂ ^ r),
        Units.val_pow_eq_pow_val]; rfl
    · rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v₃ hv23.symm (u₂ ^ r),
        Units.val_one]
  obtain ⟨x, hx_v2, hx_v3⟩ := hx_exists
  refine Infinite.of_injective (fun n : ℕ ↦ QuotientGroup.mk (x n)) fun m n hmn ↦ ?_
  obtain ⟨q, hq⟩ := QuotientGroup.eq.mp hmn
  have hq' : x m * FiniteAdeleRing.unitEmbedding (𝓞 F) F q = x n := by rw [hq, mul_inv_cancel_left]
  have hv3_eq :=
    congrArg (fun a : (FiniteAdeleRing (𝓞 F) F)ˣ ↦ (a : FiniteAdeleRing (𝓞 F) F) v₃) hq'
  rw [Units.val_mul, FiniteAdeleRing.mul_apply, hx_v3 m, hx_v3 n, one_mul,
    FiniteAdeleRing.unitEmbedding_apply, FiniteAdeleRing.algebraMap_apply] at hv3_eq
  have hq1 : q = 1 := Units.ext ((algebraMap F (v₃.adicCompletion F)).injective
    (hv3_eq.trans (map_one _).symm))
  rw [hq1, map_one, mul_one] at hq'
  have hv2_eq :=
    congrArg (fun a : (FiniteAdeleRing (𝓞 F) F)ˣ ↦ (a : FiniteAdeleRing (𝓞 F) F) v₂) hq'
  rw [hx_v2 m, hx_v2 n, ← map_pow, ← map_pow] at hv2_eq
  have hF : (2 : F) ^ m = (2 : F) ^ n := (algebraMap F (v₂.adicCompletion F)).injective hv2_eq
  rw [← map_ofNat (algebraMap ℚ F) 2, ← map_pow, ← map_pow] at hF
  exact pow_right_injective₀ (by norm_num) (by norm_num) ((algebraMap ℚ F).injective hF)

/-- **Sharpness of Openness in Borel's Finiteness Theorem over Arbitrary Number Fields.** -/
theorem infinite_gm_finiteAdelic_doubleCoset_bot (F : Type u) [Field F] [NumberField F] :
    Infinite (DoubleCoset.Quotient
      (principalFiniteAdelicSubgroup F (LaurentPolynomial F) :
        Set (FiniteAdelicPoints F (LaurentPolynomial F)))
      (⊥ : Subgroup (FiniteAdelicPoints F (LaurentPolynomial F)))) := by
  have : Infinite ((FiniteAdeleRing (𝓞 F) F)ˣ ⧸ (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range) :=
    infinite_finiteIdele_mod_principal F
  let e := gmPointsContinuousMulEquiv F (FiniteAdeleRing (𝓞 F) F)
  let P := (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range
  let B : Subgroup (FiniteAdelicPoints F (LaurentPolynomial F)) := ⊥
  let π : DoubleCoset.Quotient (principalFiniteAdelicSubgroup F (LaurentPolynomial F) : Set _) B →
      (FiniteAdeleRing (𝓞 F) F)ˣ ⧸ P :=
    Quotient.lift (fun g ↦ QuotientGroup.mk (e g)) fun a b hab ↦ by
      change DoubleCoset.setoid _ _ a b at hab
      rw [DoubleCoset.rel_iff] at hab; obtain ⟨l, ⟨γ, rfl⟩, k, hk, rfl⟩ := hab
      rw [Subgroup.mem_bot.mp hk, mul_one, map_mul, QuotientGroup.eq, mul_comm (e _),
        inv_mul_cancel_left]
      refine ⟨TauCeti.MultiplicativeGroup.pointsMulEquiv (R := F) (A := F) γ, ?_⟩
      apply Units.ext
      simp [e, gmPointsContinuousMulEquiv, TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
        FiniteAdeleRing.unitEmbedding_apply]
  refine Infinite.of_surjective π fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H u =>
  exact ⟨Quotient.mk'' (e.symm u), congrArg QuotientGroup.mk (e.apply_symm_apply u)⟩

end LocallySymmetricAndBorelFiniteness

/-! ### 4. Adelic character moduli, $G(\mathbb{A}_F)^1$, Siegel sets, and adelic lattice criteria -/

section AdelicLatticesAndSiegelSets
variable (F : Type u) [Field F] [NumberField F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Continuous idele evaluation $G(\mathbb{A}_F) \to \mathbb{I}_F$ attached to $\chi \in
\mathrm{GroupLike}_F(H)$. -/
def adelicCharacterIdeleHom (χ : GroupLike F H) : AdelicPoints F H →* IdeleGroup (𝓞 F) F where
  toFun g := Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)
  map_one' := by apply Units.ext; simp [GroupLike.toUnits]
  map_mul' g₁ g₂ := by
    apply Units.ext; change (g₁ * g₂).ofConv χ.1 = g₁.ofConv χ.1 * g₂.ofConv χ.1
    rw [AlgHom.convMul_apply, χ.2.2]; simp

/-- Continuity of `adelicCharacterIdeleHom`. -/
theorem continuous_adelicCharacterIdeleHom (χ : GroupLike F H) :
    Continuous (adelicCharacterIdeleHom F H χ) :=
  Units.continuous_iff.mpr
    ⟨(TauCeti.PointTopology.continuous_eval_ofConv χ.1).congr fun _ ↦ rfl,
      (TauCeti.PointTopology.continuous_eval_ofConv
        ((GroupLike.toUnits F χ)⁻¹ : Hˣ).1).congr fun _ ↦ rfl⟩

/-- Adelic character modulus $|\chi|_{\mathbb{A}_F} : G(\mathbb{A}_F) \to \mathbb{R}_{>0}$. -/
def adelicCharacterNormHom (χ : GroupLike F H) : AdelicPoints F H →* ℝ≥0ˣ :=
  TauCeti.GlobalNumberFields.ideleNorm.comp (adelicCharacterIdeleHom F H χ)
/-- Continuity of `adelicCharacterNormHom`. -/
theorem continuous_adelicCharacterNormHom (χ : GroupLike F H) :
    Continuous (adelicCharacterNormHom F H χ) :=
  TauCeti.GlobalNumberFields.continuous_ideleNorm.comp (continuous_adelicCharacterIdeleHom F H χ)
/-- Canonical unimodular adelic subgroup $G(\mathbb{A}_F)^1 = \bigcap_{\chi \in
\mathrm{GroupLike}_F(H)} \ker(|\chi|_{\mathbb{A}_F})$. -/
def adelicNormOneSubgroup : Subgroup (AdelicPoints F H) :=
  ⨅ χ : GroupLike F H, (adelicCharacterNormHom F H χ).ker
/-- Membership in $G(\mathbb{A}_F)^1$ holds iff every $F$-character has trivial idele norm. -/
@[grind =]
theorem mem_adelicNormOneSubgroup_iff {g : AdelicPoints F H} :
    g ∈ adelicNormOneSubgroup F H ↔
      ∀ χ : GroupLike F H, adelicCharacterNormHom F H χ g = 1 := by simp [adelicNormOneSubgroup]

/-- Closedness of $G(\mathbb{A}_F)^1$ in $G(\mathbb{A}_F)$. -/
theorem isClosed_adelicNormOneSubgroup :
    IsClosed (adelicNormOneSubgroup F H : Set (AdelicPoints F H)) := by
  have hEq : (adelicNormOneSubgroup F H : Set (AdelicPoints F H)) =
      ⋂ χ : GroupLike F H, (adelicCharacterNormHom F H χ) ⁻¹' {1} := by
    ext g; simp [mem_adelicNormOneSubgroup_iff]
  rw [hEq]
  exact isClosed_iInter fun χ ↦
    isClosed_singleton.preimage (continuous_adelicCharacterNormHom F H χ)

/-- **Artin Product-Formula Inclusion $G(F) \le G(\mathbb{A}_F)^1$.** -/
theorem principalAdelicSubgroup_le_adelicNormOneSubgroup :
    principalAdelicSubgroup F H ≤ adelicNormOneSubgroup F H := by
  rintro _ ⟨γ, rfl⟩; rw [mem_adelicNormOneSubgroup_iff]; intro χ
  let u : Fˣ := Units.map γ.ofConv.toMonoidHom (GroupLike.toUnits F χ)
  have heq : adelicCharacterIdeleHom F H χ (adelicDiagHom F H γ) =
      IdeleGroup.unitEmbedding (𝓞 F) F u := by
    apply Units.ext; simp [adelicCharacterIdeleHom, u, GroupLike.toUnits]
  simp [adelicCharacterNormHom, heq, TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding]

/-- When $\mathrm{GroupLike}_F(H)$ is a subsingleton, $G(\mathbb{A}_F)^1 = G(\mathbb{A}_F)$. -/
theorem adelicNormOneSubgroup_eq_top_of_subsingleton [Subsingleton (GroupLike F H)] :
    adelicNormOneSubgroup F H = ⊤ := by
  ext g; simp only [mem_adelicNormOneSubgroup_iff, Subgroup.mem_top, iff_true]; intro χ
  rw [Subsingleton.elim χ 1]
  have h1 : adelicCharacterIdeleHom F H 1 g = 1 := by
    apply Units.ext; simp [adelicCharacterIdeleHom, GroupLike.toUnits]
  simp [adelicCharacterNormHom, h1]

/-- Every smooth geometrically connected semisimple group over a characteristic-zero field $k$ has
trivial `GroupLike`. -/
theorem subsingleton_groupLike_of_semisimple_field {k : Type u} [Field k] [CharZero k]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k)
    (hSS : TauCeti.semisimpleCommHopfAlgProperty k G) :
    Subsingleton (GroupLike k G.obj) := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hone : ∀ z : GroupLike k G.obj, z = 1 := fun z ↦ by
    apply GroupLike.ext; have hmem := GroupLike.sub_one_mem_derivedDefiningIdeal z
    rw [hSS.derivedDefiningIdeal_eq_bot] at hmem
    exact sub_eq_zero.mp (TauCeti.HopfIdeal.mem_bot.mp hmem)
  exact (hone x).trans (hone y).symm

/-- Generalized archimedean Siegel domain $\omega \cdot A_t \cdot K_\infty \subseteq
G(F_\infty)$. -/
@[expose] def archimedeanSiegelSet (ω A_t : Set (ArchimedeanPoints F H))
    (K_inf : Subgroup (ArchimedeanPoints F H)) : Set (ArchimedeanPoints F H) :=
  ω * A_t * (K_inf : Set (ArchimedeanPoints F H))
omit [NumberField F] in
/-- Unfolding formula for `archimedeanSiegelSet`. -/
theorem archimedeanSiegelSet_def (ω A_t : Set (ArchimedeanPoints F H))
    (K_inf : Subgroup (ArchimedeanPoints F H)) :
    archimedeanSiegelSet F H ω A_t K_inf = ω * A_t * (K_inf : Set (ArchimedeanPoints F H)) := rfl
/-- Generalized adelic Siegel domain in $G(\mathbb{A}_F)$. -/
def adelicSiegelSet (ω A_t : Set (ArchimedeanPoints F H))
    (K_inf : Subgroup (ArchimedeanPoints F H))
    (K_f : Subgroup (FiniteAdelicPoints F H)) : Set (AdelicPoints F H) :=
  (adelicProdContinuousMulEquiv F H).symm ''
    (archimedeanSiegelSet F H ω A_t K_inf ×ˢ (K_f : Set (FiniteAdelicPoints F H)))

/-- Compactness of a bounded adelic Siegel set when $\omega, A_t, K_\infty, K_f$ are compact. -/
theorem isCompact_adelicSiegelSet {ω A_t : Set (ArchimedeanPoints F H)}
    {K_inf : Subgroup (ArchimedeanPoints F H)} {K_f : Subgroup (FiniteAdelicPoints F H)}
    (hω : IsCompact ω) (hAt : IsCompact A_t)
    (hKinf : IsCompact (K_inf : Set (ArchimedeanPoints F H)))
    (hKf : IsCompact (K_f : Set (FiniteAdelicPoints F H))) :
    IsCompact (adelicSiegelSet F H ω A_t K_inf K_f) :=
  (((hω.mul hAt).mul hKinf).prod hKf).image (adelicProdContinuousMulEquiv F H).symm.continuous

/-- Finite Siegel transporter property for compact adelic Siegel sets. -/
theorem finite_transporter_adelicSiegelSet [Algebra.FiniteType F H]
    {ω A_t : Set (ArchimedeanPoints F H)}
    {K_inf : Subgroup (ArchimedeanPoints F H)} {K_f : Subgroup (FiniteAdelicPoints F H)}
    (hω : IsCompact ω) (hAt : IsCompact A_t)
    (hKinf : IsCompact (K_inf : Set (ArchimedeanPoints F H)))
    (hKf : IsCompact (K_f : Set (FiniteAdelicPoints F H))) :
    {γ : principalAdelicSubgroup F H |
      ((γ • adelicSiegelSet F H ω A_t K_inf K_f) ∩
        adelicSiegelSet F H ω A_t K_inf K_f).Nonempty}.Finite := by
  have : DiscreteTopology (principalAdelicSubgroup F H) :=
    discreteTopology_principalAdelicSubgroup F H
  have hS := isCompact_adelicSiegelSet F H hω hAt hKinf hKf
  exact Subgroup.finite_transporter (principalAdelicSubgroup F H) hS hS

private lemma map_principalAdelicSubgroup_adelicProd :
    (principalAdelicSubgroup F H).map (adelicProdContinuousMulEquiv F H).toMonoidHom =
      ((archimedeanDiagHom F H).prod (finiteAdelicDiagHom F H)).range := by
  ext ⟨x, y⟩
  simp only [Subgroup.mem_map, mem_principalAdelicSubgroup_iff, MonoidHom.mem_range,
    MonoidHom.prod_apply]
  exact ⟨fun ⟨_, ⟨γ, rfl⟩, h⟩ ↦ ⟨γ, by simp [← h]⟩,
    fun ⟨γ, h⟩ ↦ ⟨adelicDiagHom F H γ, ⟨γ, rfl⟩, by simp [h]⟩⟩

/-- **Adelic Borel–Harish-Chandra Finite-Covolume Criterion** (A. Borel and Harish-Chandra,
*Ann. of Math.* (2) 75 (1962), Theorem 9.4; A. Borel, *Publ. Math. IHÉS* 16 (1963), Theorem 5.8;
T. Ono, *Ann. of Math.* (2) 82 (1965), Theorem 2.1.1). -/
@[megatheorem_corollary]
theorem adelic_borel_harish_chandra_isLattice_iff
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G)
    [MeasurableSpace (AdelicPoints F G.obj)] [BorelSpace (AdelicPoints F G.obj)]
    (μ : Measure (AdelicPoints F G.obj)) [μ.IsHaarMeasure] :
    (principalAdelicSubgroup F G.obj).IsLattice μ ↔ Subsingleton (GroupLike F G.obj) := by
  have : SecondCountableTopology (AdelicPoints F G.obj) := secondCountableTopology_adelicPoints F _
  obtain ⟨n, I, ⟨eW⟩, hRedQ⟩ :=
    PaperLib.AdelicAutomorphic.exists_generalLinearQuotient_reductive_weilRestriction F G hRed
  exact (PaperLib.AdelicAutomorphic.isLattice_iff_of_prodContinuousMulEquiv_weilRestriction G.obj
      (adelicProdContinuousMulEquiv F G.obj) (map_principalAdelicSubgroup_adelicProd F G.obj) eW μ
      (archimedeanDiagHom_injective F G.obj) (discreteTopology_principalAdelicSubgroup F G.obj)
      (borel_adelic_doubleCoset_finite F G hRed)
      fun _ hΓ μ_Q _ ↦ HopfAlgebra.borel_harish_chandra_isLattice_iff I hRedQ hΓ μ_Q).trans
    ((PaperLib.AdelicAutomorphic.subsingleton_groupLike_congr eW).trans
      (PaperLib.AdelicAutomorphic.subsingleton_groupLike_weilRestriction_iff F G))

/-- **Adelic Godement Compactness Criterion** (R. Godement, *Séminaire Bourbaki* 15 (1962/63),
Exp. 257; A. Borel, *Publ. Math. IHÉS* 16 (1963), Theorem 5.6). -/
@[megatheorem_corollary]
theorem adelic_godement_isUniformLattice_iff
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G) :
    (principalAdelicSubgroup F G.obj).IsUniformLattice ↔ HopfAlgebra.IsAnisotropicGroup F G.obj :=
  by
  obtain ⟨n, I, ⟨eW⟩, hRedQ⟩ :=
    PaperLib.AdelicAutomorphic.exists_generalLinearQuotient_reductive_weilRestriction F G hRed
  exact (PaperLib.AdelicAutomorphic.isUniformLattice_iff_of_prodContinuousMulEquiv_weilRestriction
      G.obj (adelicProdContinuousMulEquiv F G.obj) (map_principalAdelicSubgroup_adelicProd F G.obj)
      eW (discreteTopology_principalAdelicSubgroup F G.obj)
      (borel_adelic_doubleCoset_finite F G hRed)
      fun _ hΓ ↦ HopfAlgebra.godement_isUniformLattice_iff I hRedQ hΓ).trans
    ((HopfAlgebra.isRationalAnisotropic_congr eW).trans
      (PaperLib.AdelicAutomorphic.isRationalAnisotropic_weilRestriction_iff F G.obj))

/-- Every $F$-anisotropic connected reductive $F$-group has trivial $F$-rational character group. -/
@[megatheorem_corollary]
theorem subsingleton_groupLike_of_isAnisotropicGroup_of_reductive
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hRed : TauCeti.reductiveCommHopfAlgProperty F G)
    (hAniso : HopfAlgebra.IsAnisotropicGroup F G.obj) :
    Subsingleton (GroupLike F G.obj) := by
  have : SecondCountableTopology (AdelicPoints F G.obj) :=
    secondCountableTopology_adelicPoints F G.obj
  let _ : MeasurableSpace (AdelicPoints F G.obj) := borel (AdelicPoints F G.obj)
  have : BorelSpace (AdelicPoints F G.obj) := ⟨rfl⟩
  let μ : Measure (AdelicPoints F G.obj) := Measure.haar
  have : (principalAdelicSubgroup F G.obj).IsUniformLattice :=
    (adelic_godement_isUniformLattice_iff F G hRed).mpr hAniso
  have hLat : (principalAdelicSubgroup F G.obj).IsLattice μ := inferInstance
  exact (adelic_borel_harish_chandra_isLattice_iff F G hRed μ).mp hLat

/-- **Adelic Borel–Harish-Chandra for Connected Semisimple $F$-Groups.** -/
@[megatheorem_corollary]
theorem isLattice_principalAdelicSubgroup_of_semisimple
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F)
    (hSS : TauCeti.semisimpleCommHopfAlgProperty F G)
    [MeasurableSpace (AdelicPoints F G.obj)] [BorelSpace (AdelicPoints F G.obj)]
    (μ : Measure (AdelicPoints F G.obj)) [μ.IsHaarMeasure] :
    (principalAdelicSubgroup F G.obj).IsLattice μ :=
  (adelic_borel_harish_chandra_isLattice_iff F G hSS.reductive μ).mpr
    (subsingleton_groupLike_of_semisimple_field G hSS)

private lemma map_gm_principalAdelicSubgroup :
    (principalAdelicSubgroup F (LaurentPolynomial F)).map
      (gmPointsContinuousMulEquiv F (AdeleRing (𝓞 F) F)).toMonoidHom =
      IdeleGroup.principalSubgroup (𝓞 F) F := by
  ext x; simp only [Subgroup.mem_map, mem_principalAdelicSubgroup_iff]
  refine ⟨fun ⟨_, ⟨γ, rfl⟩, hgx⟩ ↦ ⟨TauCeti.MultiplicativeGroup.pointsMulEquiv γ, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨adelicDiagHom F (LaurentPolynomial F)
      (TauCeti.MultiplicativeGroup.pointsMulEquiv.symm k), ⟨_, rfl⟩, ?_⟩⟩
  · rw [← hgx]; apply Units.ext
    simp [gmPointsContinuousMulEquiv, TauCeti.MultiplicativeGroup.pointsMulEquiv_apply]
  · rw [← hk]; apply Units.ext
    simp [gmPointsContinuousMulEquiv, TauCeti.MultiplicativeGroup.pointsMulEquiv_apply]

/-- **Unconditional Fujisaki Compactness of $[\mathbb{G}_m]^1$ over Arbitrary Number Fields.** -/
theorem isUniformLattice_gm_normOne :
    ((principalAdelicSubgroup F (LaurentPolynomial F)).subgroupOf
      (adelicNormOneSubgroup F (LaurentPolynomial F))).IsUniformLattice := by
  let e := gmPointsContinuousMulEquiv F (AdeleRing (𝓞 F) F)
  have hker : (adelicNormOneSubgroup F (LaurentPolynomial F)).map e.toMonoidHom =
      TauCeti.GlobalNumberFields.ideleNorm.ker := by
    ext x; simp only [Subgroup.mem_map, mem_adelicNormOneSubgroup_iff, MonoidHom.mem_ker]
    refine ⟨fun ⟨g, hg, hgx⟩ ↦ ?_, fun hx ↦ ⟨e.symm x, fun χ ↦ ?_, e.apply_symm_apply x⟩⟩
    · rw [← hgx]
      have hT := hg (TauCeti.MultiplicativeGroup.groupLikeT F)
      have heq : adelicCharacterIdeleHom F (LaurentPolynomial F)
          (TauCeti.MultiplicativeGroup.groupLikeT F) g = e g := by
        apply Units.ext; simp [e, gmPointsContinuousMulEquiv, adelicCharacterIdeleHom,
          TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
          TauCeti.MultiplicativeGroup.groupLikeT_val, GroupLike.toUnits]
      simpa [adelicCharacterNormHom, heq] using hT
    · let ψ := (HopfAlgebra.characterGroupLikeMulEquiv F F[T;T⁻¹]).symm χ
      let f : ℤ →+ ℤ :=
        (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := F) (G := ℤ) (H := ℤ)).symm ψ.ofConv
      have hf : AddMonoidAlgebra.mapDomainBialgHom F f = ψ.ofConv :=
        (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := F) (G := ℤ) (H := ℤ)).apply_symm_apply _
      have hχ_val : (χ : LaurentPolynomial F) = LaurentPolynomial.T (f 1) := by
        have happ := ((HopfAlgebra.characterGroupLikeMulEquiv F F[T;T⁻¹]).apply_symm_apply χ).symm
        calc (χ : F[T;T⁻¹])
            = (HopfAlgebra.characterGroupLikeMulEquiv F F[T;T⁻¹] ψ : F[T;T⁻¹]) := by rw [← happ]
          _ = ψ.ofConv (LaurentPolynomial.T 1) := HopfAlgebra.characterGroupLikeMulEquiv_apply ψ
          _ = AddMonoidAlgebra.mapDomainBialgHom F f (AddMonoidAlgebra.single 1 1) := by
                rw [← hf]; rfl
          _ = LaurentPolynomial.T (f 1) := AddMonoidAlgebra.mapDomain_single
      have hzn : adelicCharacterIdeleHom F (LaurentPolynomial F) χ (e.symm x) = x ^ (f 1) := by
        apply Units.ext
        change ((TauCeti.MultiplicativeGroup.pointsMulEquiv
          (R := F) (A := AdeleRing (𝓞 F) F)).symm x).ofConv (χ : LaurentPolynomial F) =
          ((x ^ (f 1) : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)
        rw [hχ_val, TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply, ofConv_toConv,
          TauCeti.laurentEval_T]
      simp [adelicCharacterNormHom, hzn, map_zpow, hx]
  have hP := map_gm_principalAdelicSubgroup F
  have : DiscreteTopology (principalAdelicSubgroup F (LaurentPolynomial F)) :=
    discreteTopology_principalAdelicSubgroup F (LaurentPolynomial F)
  have hDisc : DiscreteTopology
      ((principalAdelicSubgroup F (LaurentPolynomial F)).subgroupOf
        (adelicNormOneSubgroup F (LaurentPolynomial F))) := by
    let inc : (principalAdelicSubgroup F (LaurentPolynomial F)).subgroupOf
        (adelicNormOneSubgroup F (LaurentPolynomial F)) →
        principalAdelicSubgroup F (LaurentPolynomial F) := fun x ↦ ⟨x.1.1, x.2⟩
    have hinc : Continuous inc :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have h1 : ({(1 : (principalAdelicSubgroup F (LaurentPolynomial F)).subgroupOf _)} : Set _) =
        inc ⁻¹' {(1 : principalAdelicSubgroup F (LaurentPolynomial F))} := by
      ext x
      refine ⟨fun h ↦ by cases h; rfl, fun h ↦ ?_⟩
      have h' : x.1.1 = 1 := congrArg Subtype.val (show inc x = 1 from h)
      exact Subtype.ext (Subtype.ext h')
    refine discreteTopology_iff_isOpen_singleton_one.mpr ?_
    rw [h1]; exact (isOpen_discrete _).preimage hinc
  refine { compactSpace_quotient := ?_, discreteTopology := hDisc }
  have hto_mem : ∀ g : adelicNormOneSubgroup F F[T;T⁻¹],
      e g.1 ∈ TauCeti.GlobalNumberFields.ideleNorm.ker := fun g ↦ hker ▸ ⟨g.1, g.2, rfl⟩
  have hinv_mem : ∀ y : TauCeti.GlobalNumberFields.ideleNorm.ker,
      e.symm y.1 ∈ adelicNormOneSubgroup F F[T;T⁻¹] := fun y ↦ by
    have hy : y.1 ∈ (adelicNormOneSubgroup F F[T;T⁻¹]).map e.toMonoidHom := hker.symm ▸ y.2
    obtain ⟨g, hg, hgy⟩ := hy
    exact (show e.symm y.1 = g by rw [← hgy]; exact e.symm_apply_apply g) ▸ hg
  let eSub : adelicNormOneSubgroup F F[T;T⁻¹] ≃ₜ* TauCeti.GlobalNumberFields.ideleNorm.ker :=
    { toFun := fun g ↦ ⟨e g.1, hto_mem g⟩
      invFun := fun y ↦ ⟨e.symm y.1, hinv_mem y⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hto_mem
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv_mem }
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let s := TauCeti.GlobalNumberFields.ideleNormSection F w₀
  let r : IdeleGroup (𝓞 F) F →* TauCeti.GlobalNumberFields.ideleNorm (K := F).ker :=
    { toFun := fun z ↦ ⟨z * (s (TauCeti.GlobalNumberFields.ideleNorm z))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv,
          TauCeti.GlobalNumberFields.ideleNorm_ideleNormSection, mul_inv_cancel]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun z₁ z₂ ↦ by
        apply Subtype.ext; change _ = (_ * _) * (_ * _); simp only [map_mul, mul_inv]; ac_rfl }
  have hr_cont : Continuous r := Continuous.subtype_mk
    (continuous_id.mul (s.continuous.comp TauCeti.GlobalNumberFields.continuous_ideleNorm).inv) _
  let qTarget := adelicNormOneSubgroup F (LaurentPolynomial F) ⧸
    (principalAdelicSubgroup F (LaurentPolynomial F)).subgroupOf
      (adelicNormOneSubgroup F (LaurentPolynomial F))
  let φ : IdeleGroup (𝓞 F) F →* qTarget :=
    (QuotientGroup.mk' _).comp (eSub.symm.toMonoidHom.comp r)
  have hker_le : IdeleGroup.principalSubgroup (𝓞 F) F ≤ φ.ker := fun p hp ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply]
    apply (QuotientGroup.eq_one_iff _).mpr
    have hp1 : TauCeti.GlobalNumberFields.ideleNorm p = 1 :=
      TauCeti.GlobalNumberFields.principalSubgroup_le_ker_ideleNorm hp
    have hp_map : p ∈ (principalAdelicSubgroup F (LaurentPolynomial F)).map e.toMonoidHom :=
      hP.symm ▸ hp
    obtain ⟨g, hgP, hgp⟩ := hp_map
    have hrp : r p = ⟨p, hp1⟩ := Subtype.ext (by simp [r, hp1])
    rw [hrp]; change e.symm p ∈ principalAdelicSubgroup F (LaurentPolynomial F)
    rw [← hgp]; simpa using hgP
  let ψ := QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 F) F) φ hker_le
  have hψ_cont : Continuous ψ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_quotient_mk'.comp (eSub.symm.continuous.comp hr_cont))
  have hSurj : Function.Surjective
      (fun c : TauCeti.GlobalNumberFields.IdeleClassGroup.normOne F ↦ ψ c.1) := by
    intro q; induction q using QuotientGroup.induction_on with | H g =>
    have hg1 : TauCeti.GlobalNumberFields.ideleNorm (e g.1) = 1 := (eSub g).2
    refine ⟨⟨QuotientGroup.mk (e g.1),
      TauCeti.GlobalNumberFields.IdeleClassGroup.mk_mem_normOne_iff.mpr hg1⟩, ?_⟩
    have hrg : r (e g.1) = eSub g := Subtype.ext (by
      change e g.1 * (s (TauCeti.GlobalNumberFields.ideleNorm (e g.1)))⁻¹ = e g.1
      rw [hg1, map_one, inv_one, mul_one])
    simp [ψ, φ, hrg]
  exact hSurj.compactSpace (hψ_cont.comp continuous_subtype_val)

omit [NumberField F] in
/-- The character group $\mathrm{GroupLike}_F(F[T, T^{-1}])$ of $\mathbb{G}_{m,F}$ is nontrivial. -/
theorem nontrivial_groupLike_gm : Nontrivial (GroupLike F (LaurentPolynomial F)) :=
  ⟨⟨1, TauCeti.MultiplicativeGroup.groupLikeT F, fun h ↦ by
    have heq := congrArg (fun x : GroupLike F F[T;T⁻¹] ↦ x.1.coeff 0) h
    simp [TauCeti.MultiplicativeGroup.groupLikeT_val] at heq⟩⟩

/-- For $\mathbb{G}_{m, F}$, $\mathbb{G}_m(F) \le \mathbb{G}_m(\mathbb{A}_F)$ is not cocompact. -/
theorem not_isCocompact_gm_adelic :
    ¬ (principalAdelicSubgroup F (LaurentPolynomial F)).IsCocompact := fun hCo ↦ by
  have hMap : (IdeleGroup.principalSubgroup (𝓞 F) F).IsCocompact := by
    rw [← map_gm_principalAdelicSubgroup F]
    exact (Subgroup.isCocompact_map_continuousMulEquiv_iff
      (gmPointsContinuousMulEquiv F (AdeleRing (𝓞 F) F)) _).mpr hCo
  exact not_compactSpace_iff.mpr inferInstance hMap.compactSpace_quotient

/-- For $\mathbb{G}_{m, F}$, $\mathbb{G}_m(F) \le \mathbb{G}_m(\mathbb{A}_F)$ is not a uniform
lattice. -/
theorem not_isUniformLattice_gm_adelic :
    ¬ (principalAdelicSubgroup F (LaurentPolynomial F)).IsUniformLattice :=
  fun h ↦ not_isCocompact_gm_adelic F h.toIsCocompact

end AdelicLatticesAndSiegelSets

/-! ### 5. Borel–Serre parabolic boundary faces and corner compactification -/

section BorelSerreCompactification

/-- **Borel–Serre Parabolic Boundary Face** $e(P_l) = P_l(F_\infty) / (A_l \vee (M_l(F_\infty) \cap
K_\infty))$. -/
abbrev BorelSerreParabolicFace (F : Type u) [Field F]
    (H : Type v) [CommRing H] [HopfAlgebra F H]
    (l : H →ₐc[F] LaurentPolynomial F)
    (K_inf : Subgroup (ArchimedeanPoints F H)) : Type (max u v) :=
  ↥(TauCeti.Cocharacter.parabolic (InfiniteAdeleRing F) l) ⧸
    (((TauCeti.Cocharacter.pointsHom (InfiniteAdeleRing F) l).range ⊔
      (TauCeti.Cocharacter.levi (InfiniteAdeleRing F) l ⊓ K_inf)).subgroupOf
      (TauCeti.Cocharacter.parabolic (InfiniteAdeleRing F) l))

/-- At the trivial cocharacter $l = \eta \circ \varepsilon$, $e(G) \simeq_{\mathrm{top}}
G(F_\infty) / K_\infty$. -/
def borelSerreParabolicFaceTrivialHomeomorph (F : Type u) [Field F]
    (H : Type v) [CommRing H] [HopfAlgebra F H]
    (K_inf : Subgroup (ArchimedeanPoints F H)) :
    BorelSerreParabolicFace F H (HopfAlgebra.trivialCocharacter F H) K_inf ≃ₜ
      ArchimedeanPoints F H ⧸ K_inf := by
  let l₀ := HopfAlgebra.trivialCocharacter F H
  have hGen : TauCeti.Cocharacter.genericPoint (InfiniteAdeleRing F) l₀ = 1 := by
    refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
    rw [TauCeti.Cocharacter.genericPoint_ofConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      HopfAlgebra.trivialCocharacter_apply]
    exact (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId F (InfiniteAdeleRing F))).commutes
      (Coalgebra.counit (R := F) h)
  have hLevi : TauCeti.Cocharacter.levi (InfiniteAdeleRing F) l₀ = ⊤ := by
    ext g; simp [TauCeti.Cocharacter.mem_levi_iff, TauCeti.Cocharacter.conjugate_apply, hGen]
  have hTop : TauCeti.Cocharacter.parabolic (InfiniteAdeleRing F) l₀ = ⊤ := by
    rw [← TauCeti.Cocharacter.unipotent_sup_levi, hLevi, sup_top_eq]
  have hPts : (TauCeti.Cocharacter.pointsHom (InfiniteAdeleRing F) l₀).range = ⊥ := by
    ext g; simp only [MonoidHom.mem_range, Subgroup.mem_bot]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hg ↦ ⟨1, hg ▸ map_one _⟩⟩
    rw [← hu]; refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
    rw [TauCeti.Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv,
      AlgHom.comp_apply, BialgHom.coe_toAlgHom, HopfAlgebra.trivialCocharacter_apply]
    exact (TauCeti.laurentEval (R := F) u).commutes (Coalgebra.counit (R := F) h)
  let eTop : ↥(TauCeti.Cocharacter.parabolic (InfiniteAdeleRing F) l₀) ≃ₜ* ArchimedeanPoints F H :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, hTop.symm ▸ Subgroup.mem_top g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  let S₀ : Subgroup (ArchimedeanPoints F H) :=
    (((TauCeti.Cocharacter.pointsHom (InfiniteAdeleRing F) l₀).range ⊔
      (TauCeti.Cocharacter.levi (InfiniteAdeleRing F) l₀ ⊓ K_inf)).subgroupOf
      (TauCeti.Cocharacter.parabolic (InfiniteAdeleRing F) l₀)).map eTop.toMonoidHom
  have hSub : S₀ = K_inf := by
    ext g; simp only [S₀, Subgroup.mem_map, hPts, hLevi, bot_sup_eq, top_inf_eq,
      Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hTop.symm ▸ Subgroup.mem_top g⟩, hg, rfl⟩⟩
  let qEqv : (ArchimedeanPoints F H ⧸ S₀) ≃ₜ (ArchimedeanPoints F H ⧸ K_inf) :=
    { toFun := Quotient.map' (s₁ := QuotientGroup.leftRel S₀) (s₂ := QuotientGroup.leftRel K_inf)
        id fun x y hxy ↦ by rw [QuotientGroup.leftRel_apply] at hxy ⊢; exact hSub ▸ hxy
      invFun := Quotient.map' (s₁ := QuotientGroup.leftRel K_inf) (s₂ := QuotientGroup.leftRel S₀)
        id fun x y hxy ↦ by rw [QuotientGroup.leftRel_apply] at hxy ⊢; exact hSub.symm ▸ hxy
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      continuous_toFun := continuous_quotient_mk'.quotient_lift _
      continuous_invFun := continuous_quotient_mk'.quotient_lift _ }
  exact (eTop.quotientHomeomorph _).trans qEqv

/-- Predicate characterizing a maximal compact subgroup $K \le G$ of a topological group. -/
@[expose] def IsMaximalCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K
/-- Defining equality for `IsMaximalCompactSubgroup`. -/
theorem isMaximalCompactSubgroup_def {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    IsMaximalCompactSubgroup K =
      (IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) := rfl
/-- Logical characterization of `IsMaximalCompactSubgroup`. -/
@[grind =]
theorem isMaximalCompactSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} :
    IsMaximalCompactSubgroup K ↔
      IsCompact (K : Set G) ∧ ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K := Iff.rfl
/-- In any compact topological group $G$, $\top$ is a maximal compact subgroup. -/
theorem isMaximalCompactSubgroup_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] : IsMaximalCompactSubgroup (⊤ : Subgroup G) :=
  ⟨isCompact_univ, fun _ _ hL ↦ le_antisymm le_top hL⟩

/-- In $\mathbb{R}^\times$, $\bot$ is not maximal compact (strictly contained in $\{\pm 1\}$). -/
theorem not_isMaximalCompactSubgroup_bot_real_mul :
    ¬ IsMaximalCompactSubgroup (⊥ : Subgroup ℝˣ) := fun hMax ↦ by
  let pm : Subgroup ℝˣ :=
    { carrier := {-1, 1}
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp
      inv_mem' := by rintro _ (rfl | rfl) <;> simp }
  have hpm_comp : IsCompact (pm : Set ℝˣ) :=
    (Set.Finite.insert (-1 : ℝˣ) (Set.finite_singleton (1 : ℝˣ))).isCompact
  have heq := hMax.2 pm hpm_comp bot_le
  have hmem : (-1 : ℝˣ) ∈ (⊥ : Subgroup ℝˣ) := heq ▸ (by simp [pm])
  exact absurd (Subgroup.mem_bot.mp hmem) (Units.ext_iff.not.mpr (by norm_num))

/-- **Borel–Serre Compactification Theorem** (A. Borel and J.-P. Serre, *Corners and arithmetic
groups*, Comment. Math. Helv. 48 (1973), 436–491, Theorem 9.3). -/
megatheorem borel_serre_corner_compactification {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hSS : TauCeti.semisimpleCommHopfAlgProperty ℚ (HopfAlgebra.generalLinearQuotient ℚ n I))
    (K_inf : Subgroup ↥(HopfAlgebra.realPointsSubgroup I))
    (hK : IsMaximalCompactSubgroup K_inf)
    (Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup I))
    (hΓ : HopfAlgebra.IsArithmeticSubgroupOf I Γ)
    (hTf : ∀ γ : Γ, γ ≠ 1 → ¬ IsOfFinOrder γ) :
    ∃ (d : ℕ) (Z : Type) (tZ : TopologicalSpace Z)
      (_ : @T2Space Z tZ) (_ : @CompactSpace Z tZ)
      (_ : @ChartedSpace (EuclideanQuadrant d) _ Z tZ)
      (e : @ContinuousMap.HomotopyEquiv (LocallySymmetricQuotient Γ K_inf) Z _ tZ),
      @Topology.IsOpenEmbedding _ _ _ tZ e.toFun ∧ @DenseRange Z tZ _ e.toFun

/-- **Unconditional 1D Corner Collar Model $(0, 1] \hookrightarrow [0, 1]$.** -/
theorem halfOpenCollar_open_dense_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv (Set.Ioc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1),
      Topology.IsOpenEmbedding e.toFun ∧ DenseRange e.toFun := by
  let inc : C(Set.Ioc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨x.1, le_of_lt x.2.1, x.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let pt : Set.Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  let ret : C(Set.Icc (0 : ℝ) 1, Set.Ioc (0 : ℝ) 1) := ContinuousMap.const _ pt
  let H₁ : C(unitInterval × Set.Ioc (0 : ℝ) 1, Set.Ioc (0 : ℝ) 1) :=
    ⟨fun p ↦ ⟨p.1.1 * p.2.1 + (1 - p.1.1),
      by rcases eq_or_lt_of_le p.1.2.2 with hp1 | hp_lt
         · simpa [hp1] using p.2.2.1
         · exact add_pos_of_nonneg_of_pos
             (mul_nonneg p.1.2.1 (le_of_lt p.2.2.1)) (sub_pos.mpr hp_lt),
      by linarith [mul_le_of_le_one_right p.1.2.1 p.2.2.2]⟩,
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).add
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))) _⟩
  let H₂ : C(unitInterval × Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    ⟨fun p ↦ ⟨p.1.1 * p.2.1 + (1 - p.1.1),
      add_nonneg (mul_nonneg p.1.2.1 p.2.2.1) (sub_nonneg.mpr p.1.2.2),
      by linarith [mul_le_of_le_one_right p.1.2.1 p.2.2.2]⟩,
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).add
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))) _⟩
  refine ⟨{ toFun := inc, invFun := ret
            left_inv := ⟨{ toContinuousMap := H₁
                           map_zero_left := fun x ↦ Subtype.ext (by simp [H₁, ret, inc, pt])
                           map_one_left := fun x ↦ Subtype.ext (by simp [H₁]) }⟩
            right_inv := ⟨{ toContinuousMap := H₂
                            map_zero_left := fun x ↦ Subtype.ext (by simp [H₂, ret, inc, pt])
                            map_one_left := fun x ↦ Subtype.ext (by simp [H₂]) }⟩ }, ?_, ?_⟩
  · refine ⟨Topology.IsEmbedding.of_comp inc.continuous continuous_subtype_val
      Topology.IsEmbedding.subtypeVal, ?_⟩
    have hRange : Set.range inc = Subtype.val ⁻¹' Set.Ioi (0 : ℝ) := by
      ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2.1, fun hy ↦ ⟨⟨y.1, hy, y.2.2⟩, rfl⟩⟩
    rw [hRange]; exact isOpen_Ioi.preimage continuous_subtype_val
  · intro y; rw [mem_closure_iff]; intro U hU hyU
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    by_cases hy0 : y.1 = 0
    · obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open y.1 (by simpa [hy0] using hyU)
      let δ : ℝ := min (ε / 2) 1
      have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) one_pos
      refine ⟨⟨δ, le_of_lt hδ_pos, min_le_right _ _⟩, ?_, ⟨⟨δ, hδ_pos, min_le_right _ _⟩, rfl⟩⟩
      apply hball; rw [Metric.mem_ball, Real.dist_eq, hy0, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    · exact ⟨y, hyU, ⟨⟨y.1, lt_of_le_of_ne y.2.1 (Ne.symm hy0), y.2.2⟩, rfl⟩⟩

end BorelSerreCompactification

/-! ### 6. Invariant algebraic gauge forms and the Siegel–Weil–Tamagawa volume formula -/

section GaugeFormsAndTamagawaVolume

/-- One-dimensional $F$-vector space of left-invariant algebraic gauge forms on $G =
\mathrm{Spec}(H)$. -/
abbrev GaugeFormSpace (F : Type u) [Field F] (H : Type v) [CommRing H] [HopfAlgebra F H] :
    Type (max u v) :=
  AlternatingMap F (Module.Dual F (TauCeti.Bialgebra.CotangentSpace F H)) F
    (Fin (Module.finrank F (TauCeti.Bialgebra.CotangentSpace F H)))
/-- One-dimensionality of `GaugeFormSpace F H` when $\Omega^1_{G/F}(e)$ is finite-dimensional. -/
theorem finrank_gaugeFormSpace_eq_one (F : Type u) [Field F]
    (H : Type v) [CommRing H] [HopfAlgebra F H]
    [FiniteDimensional F (TauCeti.Bialgebra.CotangentSpace F H)] :
    Module.finrank F (GaugeFormSpace F H) = 1 := by
  let b := (Module.finBasis F
    (Module.Dual F (TauCeti.Bialgebra.CotangentSpace F H))).reindex
    (finCongr Subspace.dual_finrank_eq)
  let eqv : F ≃ₗ[F] GaugeFormSpace F H :=
    { toFun := fun c ↦ c • b.det, map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ b.det
      map_smul' := fun r c ↦ by simp [mul_smul], invFun := fun ω ↦ ω b
      left_inv := fun c ↦ by simp [b.det_self], right_inv := fun ω ↦ (ω.eq_smul_basis_det b).symm }
  simpa using eqv.symm.finrank_eq
/-- Nontriviality of `GaugeFormSpace F H` for finite-dimensional cotangent space. -/
theorem nontrivial_gaugeFormSpace (F : Type u) [Field F]
    (H : Type v) [CommRing H] [HopfAlgebra F H]
    [FiniteDimensional F (TauCeti.Bialgebra.CotangentSpace F H)] :
    Nontrivial (GaugeFormSpace F H) :=
  Module.nontrivial_of_finrank_eq_succ (finrank_gaugeFormSpace_eq_one F H)

/-- Two nonzero $F$-rational invariant gauge forms differ by a unique scalar $c \in F^\times$. -/
theorem existsUnique_unit_smul_gaugeForm (F : Type u) [Field F]
    (H : Type v) [CommRing H] [HopfAlgebra F H]
    [FiniteDimensional F (TauCeti.Bialgebra.CotangentSpace F H)]
    {ω₁ ω₂ : GaugeFormSpace F H} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    ∃! c : Fˣ, (c : F) • ω₁ = ω₂ := by
  have : FiniteDimensional F (GaugeFormSpace F H) :=
    Module.finite_of_finrank_pos (by rw [finrank_gaugeFormSpace_eq_one]; omega)
  have hspan : Submodule.span F {ω₁} = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton hω₁).trans (finrank_gaugeFormSpace_eq_one F H).symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top)
  have hc0 : c ≠ 0 := by rintro rfl; exact hω₂ (by simpa using hc.symm)
  exact ⟨Units.mk0 c hc0, hc, fun _ hu ↦ Units.ext (smul_left_injective F hω₁ (hu.trans hc.symm))⟩

/-- **Weil's Artin Product-Formula Gauge Invariance Identity.** -/
theorem ideleNorm_gaugeForm_scalar_eq_one (F : Type u) [Field F] [NumberField F] (c : Fˣ) :
    TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.unitEmbedding (𝓞 F) F c) = 1 :=
  TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding c

/-- Positive-determinant unit cone $\Omega_n = \{A \in M_n(\mathbb{R}) \mid 0 < \det A \le 1\}$. -/
def siegelSLConeSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det ∧ A.det ≤ 1}
/-- Radial determinant-one projection $\pi_n : M_n(\mathbb{R}) \to \mathrm{SL}_n(\mathbb{R})$. -/
def siegelSLProj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix.SpecialLinearGroup (Fin n) ℝ :=
  if h : 0 < n ∧ 0 < A.det then
    ⟨(A.det ^ (-(n : ℝ)⁻¹)) • A, by
      rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt h.2), neg_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h.1.ne'),
        Real.rpow_neg_one, inv_mul_cancel₀ h.2.ne']⟩
  else 1
/-- **Canonical Gauge-Form Siegel–Tamagawa Measure on $\mathrm{SL}_n(\mathbb{R})$.** -/
def siegelSLHaarMeasure (n : ℕ) [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] :
    Measure (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
  (n : ℝ≥0∞) • Measure.map (siegelSLProj n)
    (((Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).map
      Matrix.of).restrict (siegelSLConeSet n))

/-- **Unconditional Base Case $n = 1$ of the Siegel–Weil Volume Formula.** -/
theorem covolume_siegelSLHaarMeasure_one {n : ℕ} (hn : n = 1)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] :
    covolume (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range
      (Matrix.SpecialLinearGroup (Fin n) ℝ) (siegelSLHaarMeasure n) = 1 := by
  subst hn
  rw [MeasureTheory.covolume_of_subsingleton, siegelSLHaarMeasure]
  simp only [Nat.cast_one, one_smul]
  rw [Measure.map_apply (measurable_of_subsingleton_codomain _) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  have hMeasCone : MeasurableSet (siegelSLConeSet 1) := by
    have hdet : Continuous (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A.det) :=
      Continuous.matrix_det continuous_id
    exact (isOpen_lt continuous_const hdet).measurableSet.inter
      (isClosed_le hdet continuous_const).measurableSet
  rw [Measure.map_apply (by fun_prop) hMeasCone]
  let e1 : (Fin 1 → Fin 1 → ℝ) ≃ᵐ ℝ :=
    (MeasurableEquiv.piUnique _).trans (MeasurableEquiv.piUnique _)
  have hPre : (Matrix.of : (Fin 1 → Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) ⁻¹' siegelSLConeSet 1 =
      e1 ⁻¹' Set.Ioc (0 : ℝ) 1 := by ext f; simp [siegelSLConeSet, e1]
  have hmp : MeasurePreserving e1
      (Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) volume :=
    (volume_preserving_piUnique _).trans (volume_preserving_piUnique _)
  rw [hPre, ← Measure.map_apply e1.measurable measurableSet_Ioc, hmp.map_eq, Real.volume_Ioc]
  simp

/-- **Siegel–Weil Fundamental-Domain Volume and Tamagawa Formula for $\mathrm{SL}_n$**
(C. L. Siegel, *Ann. of Math.* (2) 46 (1945), 340–347; A. Weil, *Adeles and Algebraic Groups*,
Birkhäuser Progress in Math. 23, 1982, Ch. III, equivalent to $\tau(\mathrm{SL}_{n,\mathbb{Q}}) =
1$). -/
megatheorem siegel_weil_specialLinear_covolume {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] :
    covolume (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range
      (Matrix.SpecialLinearGroup (Fin n) ℝ) (siegelSLHaarMeasure n) =
      ∏ k ∈ Finset.Icc 2 n, ∑' m : ℕ, (((m + 1 : ℕ) : ℝ≥0∞) ^ k)⁻¹

end GaugeFormsAndTamagawaVolume

end PaperLib.AutomorphicForm
