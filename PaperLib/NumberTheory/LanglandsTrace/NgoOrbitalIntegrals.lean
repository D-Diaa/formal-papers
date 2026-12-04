module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.RationalWitnesses
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation

import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
import TauCeti.Topology.Algebra.PointTopology.IntegralPoints

/-!
# Local Orbital Integrals and Unramified Endoscopic Matching

Local harmonic-analysis infrastructure (under standard Lean axioms) for smooth affine group
schemes $\mathcal{G}$ over
the ring of integers $\mathcal{O}_F$ of a nonarchimedean local field $F$: local and geometric
points, hyperspecial subgroups $K_G = \mathcal{G}(\mathcal{O}_F)$, Haar and Weil quotient measures,
Weyl discriminants, rational and stable conjugacy, orbital / $\kappa$-orbital / stable orbital
integrals, normalizer-anchored unramified endoscopic matching, and compatible Weil orbit measures.

## Main declarations
- Local points, hyperspecial subgroups & Weyl discriminants: `genericFiber`, `geomFiber`,
  `LocalPoints`, `GeomPoints`, `genericFiberPointEquiv`, `integralPointsInclusion`,
  `hyperspecialSubgroup`, `sphericalHeckeUnit`, `lieAlgebraDim`, `oneSubAdjointEnd`,
  `weylDiscriminant`, `hyperspecialPositiveCompacts`, `hyperspecialHaarMeasure`,
  `weylDiscriminantFactor`.
- Conjugacy, Weil measures & orbital integrals: `geomPointsInclusion`, `IsRationallyConjugate`,
  `IsStablyConjugate`, `stableConjSetoid`, `StableConjClassQuot`, `stableConjBasepoint`,
  `stableConjRep`, `centralizerSubgroup`, `IsStronglyRegularSemisimple`, `conjOrbEval`,
  `IsWeilQuotientMeasure`, `OrbitMeasure`, `OrbitMeasureFamily`, `orbitalIntegral`,
  `kappaOrbitalIntegral`, `stableOrbitalIntegral`.
- Endoscopic matching & compatible measures: `IsNormalizerRootReflection`,
  `IsUnramifiedEndoscopicMatching`, `isUnramifiedEndoscopicMatching_refl_of_isCocomm`,
  `IsCompatibleWeilOrbitMeasures`, `UnramifiedEndoscopicTorusDatum`.

## References
- B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), 1–169;
  R. P. Langlands & D. Shelstad, Math. Ann. 278 (1987), 219–271;
  R. E. Kottwitz, Math. Ann. 275 (1986), 365–399.
-/

@[expose] public section
open CategoryTheory MeasureTheory TauCeti ValuativeRel WithConv
open scoped BigOperators ENNReal TensorProduct
namespace AutomorphicForm
universe u
/-! ### 1. Local Points, Hyperspecial Subgroups, Haar Measure, Lie Dimension & Weyl Discriminant -/
section LocalPointsAndWeyl
variable (F : Type u) [Field F] [ValuativeRel F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
/-- Generic fiber $G_F = \mathcal{G} \times_{\mathcal{O}_F} F$. -/
noncomputable abbrev genericFiber : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} F :=
  TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := F) G
/-- Geometric fiber $G_{\overline{F}} = G_F \times_F \overline{F}$. -/
noncomputable abbrev geomFiber : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure F) :=
  TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) (genericFiber F G)
/-- Group of local $F$-points $G(F) = \mathcal{G}(F)$ equipped with convolution multiplication. -/
abbrev LocalPoints : Type u := WithConv (G.obj →ₐ[𝒪[F]] F)
/-- Group of geometric $\overline{F}$-points $G(\overline{F}) = G_F(\overline{F})$. -/
abbrev GeomPoints : Type u := WithConv ((genericFiber F G).obj →ₐ[F] AlgebraicClosure F)
/-- Canonical group isomorphism $\mathcal{G}(F) \simeq G_F(F)$ with the generic fiber points. -/
noncomputable def genericFiberPointEquiv :
    LocalPoints F G ≃* WithConv ((genericFiber F G).obj →ₐ[F] F) :=
  TauCeti.AlgHom.baseChangePointsMulEquiv (k := 𝒪[F]) (K := F) (A := G.obj) (R := F)
/-- Defining formula for `AutomorphicForm.genericFiberPointEquiv`. -/
theorem genericFiberPointEquiv_def : genericFiberPointEquiv F G =
      TauCeti.AlgHom.baseChangePointsMulEquiv (k := 𝒪[F]) (K := F) (A := G.obj) (R := F) := rfl
/-- Canonical inclusion of integral points $\mathcal{G}(\mathcal{O}_F) \hookrightarrow G(F)$. -/
noncomputable def integralPointsInclusion : WithConv (G.obj →ₐ[𝒪[F]] 𝒪[F]) →* LocalPoints F G :=
  AlgHom.mapValue (H := G.obj) (Algebra.ofId 𝒪[F] F)
/-- Defining formula for `AutomorphicForm.integralPointsInclusion`. -/
theorem integralPointsInclusion_def :
    integralPointsInclusion F G = AlgHom.mapValue (H := G.obj) (Algebra.ofId 𝒪[F] F) := rfl
/-- Injectivity of the canonical inclusion $\mathcal{G}(\mathcal{O}_F) \hookrightarrow G(F)$. -/
theorem integralPointsInclusion_injective : Function.Injective (integralPointsInclusion F G) := by
  intro x y hxy; apply WithConv.ofConv_injective; ext a
  simpa [integralPointsInclusion, AlgHom.mapValue_apply] using
    DFunLike.congr_fun (congrArg WithConv.ofConv hxy) a
/-- Hyperspecial subgroup $K_G = \mathcal{G}(\mathcal{O}_F) \le G(F)$. -/
noncomputable def hyperspecialSubgroup : Subgroup (LocalPoints F G) :=
  (integralPointsInclusion F G).range
/-- Membership in $K_G = \mathcal{G}(\mathcal{O}_F)$ via the range of `integralPointsInclusion`. -/
@[simp, grind =] lemma mem_hyperspecialSubgroup_iff {g : LocalPoints F G} :
    g ∈ hyperspecialSubgroup F G ↔
      ∃ x : WithConv (G.obj →ₐ[𝒪[F]] 𝒪[F]), integralPointsInclusion F G x = g := Iff.rfl
/-- A local point $g \in G(F)$ lies in $K_G$ iff every coordinate function maps into
$\mathcal{O}_F$. -/
theorem mem_hyperspecialSubgroup_iff_forall_mem_integer {g : LocalPoints F G} :
    g ∈ hyperspecialSubgroup F G ↔ ∀ a : G.obj, g.ofConv a ∈ 𝒪[F] := by
  refine ⟨fun ⟨x, hx⟩ a ↦ ?_, fun hg ↦ ?_⟩
  · subst hx; rw [integralPointsInclusion, AlgHom.mapValue_apply]; exact (x.ofConv a).2
  · obtain ⟨x, hx⟩ : g.ofConv ∈ Set.range (fun x : G.obj →ₐ[𝒪[F]] 𝒪[F] ↦
        (Algebra.ofId 𝒪[F] F).comp x) := by
      rw [TauCeti.PointTopology.range_integralPoints]; exact hg
    exact ⟨WithConv.toConv x, WithConv.ofConv_injective
      (by simpa [integralPointsInclusion, AlgHom.mapValue_apply] using hx)⟩
/-- Spherical Hecke unit $\mathbf{1}_{K_G} \colon G(F) \to \mathbb{C}$. -/
noncomputable def sphericalHeckeUnit : LocalPoints F G → ℂ :=
  Set.indicator (hyperspecialSubgroup F G) (fun _ ↦ 1)
/-- Defining formula for `AutomorphicForm.sphericalHeckeUnit`. -/
theorem sphericalHeckeUnit_def :
    sphericalHeckeUnit F G = Set.indicator (hyperspecialSubgroup F G) (fun _ ↦ 1) := rfl
/-- Evaluation of $\mathbf{1}_{K_G}$ on elements of $K_G$. -/
@[simp, grind =] lemma sphericalHeckeUnit_apply_of_mem {g : LocalPoints F G}
    (hg : g ∈ hyperspecialSubgroup F G) : sphericalHeckeUnit F G g = 1 := Set.indicator_of_mem hg _
/-- Evaluation of $\mathbf{1}_{K_G}$ outside $K_G$. -/
@[simp, grind =] lemma sphericalHeckeUnit_apply_of_notMem {g : LocalPoints F G}
    (hg : g ∉ hyperspecialSubgroup F G) : sphericalHeckeUnit F G g = 0 :=
  Set.indicator_of_notMem hg _
/-- Evaluation of $\mathbf{1}_{K_G}$ at the identity element $1 \in K_G$. -/
lemma sphericalHeckeUnit_one : sphericalHeckeUnit F G 1 = 1 :=
  sphericalHeckeUnit_apply_of_mem F G (hyperspecialSubgroup F G).one_mem
/-- Dimension $\dim_F \mathrm{Lie}(G_F)$ of the tangent Lie algebra of the generic fiber. -/
noncomputable def lieAlgebraDim : ℕ :=
  Module.finrank F (Module.Dual F (Bialgebra.CotangentSpace F (genericFiber F G).obj))
/-- Defining formula for `AutomorphicForm.lieAlgebraDim`. -/
theorem lieAlgebraDim_def : lieAlgebraDim F G =
      Module.finrank F (Module.Dual F (Bialgebra.CotangentSpace F (genericFiber F G).obj)) := rfl
/-- Linear endomorphism $1 - \mathrm{Ad}(\gamma)$ on $\mathrm{Lie}(G_F)$. -/
noncomputable def oneSubAdjointEnd (γ : LocalPoints F G) :
    Module.Dual F (Bialgebra.CotangentSpace F (genericFiber F G).obj) →ₗ[F]
      Module.Dual F (Bialgebra.CotangentSpace F (genericFiber F G).obj) :=
  LinearMap.id - (Derivation.basePointsAdjointLieEquiv (R := F)
    (H := (genericFiber F G).obj) (genericFiberPointEquiv F G γ)).toLinearMap
/-- Defining formula for `AutomorphicForm.oneSubAdjointEnd`. -/
theorem oneSubAdjointEnd_def (γ : LocalPoints F G) : oneSubAdjointEnd F G γ =
      LinearMap.id - (Derivation.basePointsAdjointLieEquiv (R := F)
        (H := (genericFiber F G).obj) (genericFiberPointEquiv F G γ)).toLinearMap := rfl
/-- Weyl discriminant $D_G(\gamma) = \det\bigl((1 - \mathrm{Ad}(\gamma))|_{\mathfrak{g}/\ker}\bigr)
\in F$. -/
noncomputable def weylDiscriminant (γ : LocalPoints F G) : F :=
  LinearMap.det (Submodule.mapQ (LinearMap.ker (oneSubAdjointEnd F G γ))
    (LinearMap.ker (oneSubAdjointEnd F G γ)) (oneSubAdjointEnd F G γ)
    (fun _ hx ↦ by rw [Submodule.mem_comap, LinearMap.mem_ker]; simp [LinearMap.mem_ker.mp hx]))
/-- Defining formula for `AutomorphicForm.weylDiscriminant`. -/
theorem weylDiscriminant_def (γ : LocalPoints F G) : weylDiscriminant F G γ =
      LinearMap.det (Submodule.mapQ (LinearMap.ker (oneSubAdjointEnd F G γ))
        (LinearMap.ker (oneSubAdjointEnd F G γ)) (oneSubAdjointEnd F G γ)
        (fun _ hx ↦ by
          rw [Submodule.mem_comap, LinearMap.mem_ker]; simp [LinearMap.mem_ker.mp hx])) :=
  rfl
/-- On any commutative group scheme, $\mathrm{Ad}(\gamma) = \mathrm{id}$ and $D_G(\gamma) = 1$. -/
theorem weylDiscriminant_eq_one_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ : LocalPoints F G) : weylDiscriminant F G γ = 1 := by
  let H := (genericFiber F G).obj; let g := genericFiberPointEquiv F G γ
  have had : (Derivation.basePointsAdjointLieEquiv (R := F) (H := H) g).toLinearMap =
      LinearMap.id := by
    let _ := Derivation.adjointComodule (R := F) (H := H); refine LinearMap.ext fun x ↦ ?_
    rw [Derivation.basePointsAdjointLieEquiv_toLinearMap, LinearMap.id_apply]
    let A : CommAlgCat.{u} F := CommAlgCat.of F (ULift.{u} F)
    have hfix : Comodule.endOfPoint (Module.Dual F (Bialgebra.CotangentSpace F H))
        (AlgHom.mapValue (Algebra.ofId F A) g).ofConv ((1 : A) ⊗ₜ[F] x) = (1 : A) ⊗ₜ[F] x := by
      apply (Derivation.tangentScalarExtensionEquiv (R := F) (A := H) (B := A)).injective
      rw [Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint]
      exact Derivation.adDerivation_eq_self_of_isCentralPoint _
        (HopfAlgebra.isCentralPoint_of_isCocomm _)
    rw [Comodule.endOfPoint_mapValue_algebraOfId_tmul] at hfix; simpa using congrArg
      ((TensorProduct.lid F (Module.Dual F (Bialgebra.CotangentSpace F H))).toLinearMap.comp
        ((ULift.algEquiv (R := F) (A := F)).toLinearMap.rTensor _)) hfix
  have _ : Subsingleton (Module.Dual F (Bialgebra.CotangentSpace F H) ⧸
      LinearMap.ker (oneSubAdjointEnd F G γ)) := Submodule.Quotient.subsingleton_iff.mpr (by
    rw [show oneSubAdjointEnd F G γ = 0 from by
      change LinearMap.id - (Derivation.basePointsAdjointLieEquiv (R := F) (H := H) g).toLinearMap
        = 0
      rw [had, sub_self], LinearMap.ker_zero])
  rw [weylDiscriminant]
  exact (congrArg LinearMap.det (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)).trans
    LinearMap.det_id
section LocalFieldTopology
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- The hyperspecial subgroup $K_G = \mathcal{G}(\mathcal{O}_F)$ is compact in $G(F)$. -/
theorem isCompact_hyperspecialSubgroup :
    IsCompact (hyperspecialSubgroup F G : Set (LocalPoints F G)) :=
  TauCeti.PointTopology.isCompact_range_mapValue_integer
/-- The hyperspecial subgroup $K_G = \mathcal{G}(\mathcal{O}_F)$ is open in $G(F)$. -/
theorem isOpen_hyperspecialSubgroup : IsOpen (hyperspecialSubgroup F G : Set (LocalPoints F G)) :=
  (TauCeti.PointTopology.isOpenEmbedding_mapValue_integer (E := F) (H := G.obj)).isOpen_range
/-- Hyperspecial subgroup $K_G$ packaged as a positive compact set in $G(F)$. -/
noncomputable def hyperspecialPositiveCompacts :
    TopologicalSpace.PositiveCompacts (LocalPoints F G) where
  carrier := hyperspecialSubgroup F G
  isCompact' := isCompact_hyperspecialSubgroup F G
  interior_nonempty' := ⟨1, by
    rw [(isOpen_hyperspecialSubgroup F G).interior_eq]; exact (hyperspecialSubgroup F G).one_mem⟩
/-- Borel Haar measure $\mu_G$ on $G(F)$ normalized by $\mu_G(K_G) = 1$. -/
noncomputable def hyperspecialHaarMeasure : @Measure (LocalPoints F G) (borel (LocalPoints F G)) :=
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  Measure.haarMeasure (hyperspecialPositiveCompacts F G)
/-- Normalization $\mu_G(K_G) = 1$ of `AutomorphicForm.hyperspecialHaarMeasure`. -/
@[simp] theorem hyperspecialHaarMeasure_apply_hyperspecial :
    hyperspecialHaarMeasure F G (hyperspecialSubgroup F G) = 1 :=
  let _ : MeasurableSpace (LocalPoints F G) := borel _
  let _ : BorelSpace (LocalPoints F G) := ⟨rfl⟩
  Measure.haarMeasure_self
/-- Normalized Weyl discriminant factor $|D_G(\gamma)|_F^{1/2} \in \mathbb{R}_{\ge 0}$. -/
noncomputable def weylDiscriminantFactor (γ : LocalPoints F G) : ℝ :=
  Real.sqrt (TauCeti.normalizedAbsoluteValue F (weylDiscriminant F G γ) : ℝ)
/-- Defining formula for `AutomorphicForm.weylDiscriminantFactor`. -/
theorem weylDiscriminantFactor_def (γ : LocalPoints F G) : weylDiscriminantFactor F G γ =
      Real.sqrt (TauCeti.normalizedAbsoluteValue F (weylDiscriminant F G γ) : ℝ) := rfl
/-- Nonnegativity of $|D_G(\gamma)|_F^{1/2}$. -/
lemma weylDiscriminantFactor_nonneg (γ : LocalPoints F G) : 0 ≤ weylDiscriminantFactor F G γ :=
  Real.sqrt_nonneg _
/-- Strict positivity of $|D_G(\gamma)|_F^{1/2}$ whenever $D_G(\gamma) \ne 0$. -/
theorem weylDiscriminantFactor_pos_of_ne_zero {γ : LocalPoints F G}
    (hγ : weylDiscriminant F G γ ≠ 0) : 0 < weylDiscriminantFactor F G γ :=
  Real.sqrt_pos.mpr (by exact_mod_cast (TauCeti.normalizedAbsoluteValue F).pos hγ)
/-- Evaluation $|D_G(\gamma)|_F^{1/2} = 1$ whenever $D_G(\gamma) = 1$. -/
@[simp] theorem weylDiscriminantFactor_eq_one_of_weylDiscriminant_eq_one {γ : LocalPoints F G}
    (hγ : weylDiscriminant F G γ = 1) : weylDiscriminantFactor F G γ = 1 := by
  rw [weylDiscriminantFactor, hγ, map_one]; norm_num
end LocalFieldTopology
end LocalPointsAndWeyl
/-! ### 2. Stable Conjugacy, Strong Regularity, Weil Quotient Measure & Orbital Integrals -/
section ConjugacyAndOrbitalIntegrals
variable (F : Type u) [Field F] [ValuativeRel F]
variable (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
/-- Canonical inclusion $G(F) \hookrightarrow G(\overline{F})$ into geometric points. -/
noncomputable def geomPointsInclusion : LocalPoints F G →* GeomPoints F G :=
  (AlgHom.mapValue (H := (genericFiber F G).obj) (Algebra.ofId F (AlgebraicClosure F))).comp
    (genericFiberPointEquiv F G).toMonoidHom
/-- Defining formula for `AutomorphicForm.geomPointsInclusion`. -/
theorem geomPointsInclusion_def : geomPointsInclusion F G =
      (AlgHom.mapValue (H := (genericFiber F G).obj) (Algebra.ofId F (AlgebraicClosure F))).comp
        (genericFiberPointEquiv F G).toMonoidHom := rfl
/-- Injectivity of the canonical embedding $G(F) \hookrightarrow G(\overline{F})$. -/
theorem geomPointsInclusion_injective : Function.Injective (geomPointsInclusion F G) := by
  intro x y hxy; apply (genericFiberPointEquiv F G).injective
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  have ha := DFunLike.congr_fun (congrArg WithConv.ofConv hxy) a
  simp only [geomPointsInclusion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply] at ha
  exact (algebraMap F (AlgebraicClosure F)).injective ha
/-- Rational conjugacy $\gamma \sim_{G(F)} \gamma'$ via an element of $G(F)$. -/
def IsRationallyConjugate (γ γ' : LocalPoints F G) : Prop :=
  ∃ g : LocalPoints F G, g⁻¹ * γ * g = γ'
/-- Characterization of rational conjugacy in $G(F)$. -/
@[simp, grind =] lemma isRationallyConjugate_iff (γ γ' : LocalPoints F G) :
    IsRationallyConjugate F G γ γ' ↔ ∃ g : LocalPoints F G, g⁻¹ * γ * g = γ' := Iff.rfl
/-- Reflexivity of rational conjugacy. -/
theorem IsRationallyConjugate.refl (γ : LocalPoints F G) : IsRationallyConjugate F G γ γ :=
  ⟨1, by simp⟩
/-- Symmetry of rational conjugacy. -/
theorem IsRationallyConjugate.symm {γ γ' : LocalPoints F G}
    (h : IsRationallyConjugate F G γ γ') : IsRationallyConjugate F G γ' γ := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, by group⟩
/-- Transitivity of rational conjugacy. -/
theorem IsRationallyConjugate.trans {γ₁ γ₂ γ₃ : LocalPoints F G}
    (h₁₂ : IsRationallyConjugate F G γ₁ γ₂)
    (h₂₃ : IsRationallyConjugate F G γ₂ γ₃) : IsRationallyConjugate F G γ₁ γ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, by group⟩
/-- Stable conjugacy $\gamma \sim_{\mathrm{st}} \gamma'$ via an element of $G(\overline{F})$. -/
def IsStablyConjugate (γ γ' : LocalPoints F G) : Prop :=
  ∃ g : GeomPoints F G, g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ'
/-- Characterization of stable conjugacy in $G(\overline{F})$. -/
@[simp, grind =] lemma isStablyConjugate_iff (γ γ' : LocalPoints F G) :
    IsStablyConjugate F G γ γ' ↔ ∃ g : GeomPoints F G,
      g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ' := Iff.rfl
/-- Reflexivity of stable conjugacy. -/
theorem IsStablyConjugate.refl (γ : LocalPoints F G) : IsStablyConjugate F G γ γ := ⟨1, by simp⟩
/-- Symmetry of stable conjugacy. -/
theorem IsStablyConjugate.symm {γ γ' : LocalPoints F G} (h : IsStablyConjugate F G γ γ') :
    IsStablyConjugate F G γ' γ := by rcases h with ⟨g, hg⟩; exact ⟨g⁻¹, by rw [← hg]; group⟩
/-- Transitivity of stable conjugacy. -/
theorem IsStablyConjugate.trans {γ₁ γ₂ γ₃ : LocalPoints F G}
    (h₁₂ : IsStablyConjugate F G γ₁ γ₂) (h₂₃ : IsStablyConjugate F G γ₂ γ₃) :
    IsStablyConjugate F G γ₁ γ₃ := by
  rcases h₁₂ with ⟨g₁, h1⟩; rcases h₂₃ with ⟨g₂, h2⟩; exact ⟨g₁ * g₂, by rw [← h2, ← h1]; group⟩
/-- Every rational conjugacy implies stable conjugacy. -/
theorem IsRationallyConjugate.isStablyConjugate {γ γ' : LocalPoints F G}
    (h : IsRationallyConjugate F G γ γ') : IsStablyConjugate F G γ γ' := by
  rcases h with ⟨g, rfl⟩; exact ⟨geomPointsInclusion F G g, by simp [map_mul, map_inv]⟩
/-- Only the identity element is rationally conjugate to $1$ in $G(F)$. -/
theorem isRationallyConjugate_one_iff (γ : LocalPoints F G) :
    IsRationallyConjugate F G 1 γ ↔ γ = 1 :=
  ⟨fun ⟨g, hg⟩ ↦ by simpa using hg.symm, fun h ↦ h ▸ .refl F G 1⟩
/-- Only the identity element is stably conjugate to $1$ in $G(F)$. -/
theorem isStablyConjugate_one_iff (γ : LocalPoints F G) : IsStablyConjugate F G 1 γ ↔ γ = 1 :=
  ⟨fun ⟨g, hg⟩ ↦ geomPointsInclusion_injective F G (by simpa [map_one] using hg.symm),
    fun h ↦ h ▸ .refl F G 1⟩
/-- On a commutative (cocommutative) group scheme, rational conjugacy coincides with equality. -/
theorem isRationallyConjugate_iff_eq_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ γ' : LocalPoints F G) : IsRationallyConjugate F G γ γ' ↔ γ = γ' :=
  ⟨fun ⟨g, hg⟩ ↦ by simpa [mul_comm g⁻¹ γ, mul_assoc] using hg, fun h ↦ h ▸ .refl F G γ⟩
/-- On a commutative (cocommutative) group scheme, stable conjugacy coincides with equality. -/
theorem isStablyConjugate_iff_eq_of_isCocomm [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ γ' : LocalPoints F G) : IsStablyConjugate F G γ γ' ↔ γ = γ' :=
  ⟨fun ⟨g, hg⟩ ↦ geomPointsInclusion_injective F G
    (by simpa [mul_comm g⁻¹, mul_assoc] using hg), fun h ↦ h ▸ .refl F G γ⟩
/-- Setoid of rational conjugacy inside the stable conjugacy class of $\gamma$. -/
def stableConjSetoid (γ : LocalPoints F G) :
    Setoid {γ' : LocalPoints F G // IsStablyConjugate F G γ γ'} where
  r a b := IsRationallyConjugate F G a.1 b.1
  iseqv := ⟨fun a ↦ .refl F G a.1, fun h ↦ .symm F G h, fun h1 h2 ↦ .trans F G h1 h2⟩
/-- Quotient $\mathcal{O}_{\mathrm{st}}(\gamma) / \!\sim_{G(F)}$ of rational conjugacy classes
within the stable conjugacy class of $\gamma$. -/
abbrev StableConjClassQuot (γ : LocalPoints F G) : Type u := Quotient (stableConjSetoid F G γ)
/-- Distinguished basepoint class
$[\gamma] \in \mathcal{O}_{\mathrm{st}}(\gamma) / \!\sim_{G(F)}$. -/
def stableConjBasepoint (γ : LocalPoints F G) : StableConjClassQuot F G γ :=
  Quotient.mk (stableConjSetoid F G γ) ⟨γ, .refl F G γ⟩
/-- Chosen representative $\gamma_c \in G(F)$ of a rational conjugacy class $c$ within the stable
class of $\gamma$, normalized so that $\gamma_{[\gamma]} = \gamma$. -/
noncomputable def stableConjRep (γ : LocalPoints F G) (c : StableConjClassQuot F G γ) :
    LocalPoints F G := @ite _ (c = stableConjBasepoint F G γ) (Classical.propDecidable _) γ c.out.1
/-- Defining formula for `AutomorphicForm.stableConjRep`. -/
theorem stableConjRep_def (γ : LocalPoints F G) (c : StableConjClassQuot F G γ) :
    stableConjRep F G γ c =
      @ite _ (c = stableConjBasepoint F G γ) (Classical.propDecidable _) γ c.out.1 := rfl
/-- Basepoint normalization $\gamma_{[\gamma]} = \gamma$ of `stableConjRep`. -/
@[simp] theorem stableConjRep_basepoint (γ : LocalPoints F G) :
    stableConjRep F G γ (stableConjBasepoint F G γ) = γ := ite_eq_left rfl
/-- Every chosen class representative $\gamma_c$ is stably conjugate to $\gamma$. -/
theorem isStablyConjugate_stableConjRep (γ : LocalPoints F G) (c : StableConjClassQuot F G γ) :
    IsStablyConjugate F G γ (stableConjRep F G γ c) := by
  rw [stableConjRep_def]; split_ifs with h; exacts [.refl F G γ, c.out.2]
/-- Rational centralizer subgroup $G_\gamma(F) = Z_{G(F)}(\gamma) \le G(F)$. -/
noncomputable def centralizerSubgroup (γ : LocalPoints F G) : Subgroup (LocalPoints F G) :=
  Subgroup.centralizer {γ}
/-- Membership in $G_\gamma(F)$ means commuting with $\gamma$. -/
@[simp, grind =] lemma mem_centralizerSubgroup_iff {γ g : LocalPoints F G} :
    g ∈ centralizerSubgroup F G γ ↔ γ * g = g * γ := by
  simp [centralizerSubgroup, Subgroup.mem_centralizer_iff]
/-- Strong regular semisimplicity: the geometric centralizer $Z_{G(\overline{F})}(\gamma)$ equals
$T(\overline{F})$ for some maximal $F$-torus $T \subset G_F$. -/
def IsStronglyRegularSemisimple (γ : LocalPoints F G) : Prop :=
  ∃ I : TauCeti.HopfIdeal F (genericFiber F G).obj,
    TauCeti.HopfIdeal.IsMaximalTorus F (genericFiber F G).obj I ∧
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj I
      (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ}
/-- Characterization of `AutomorphicForm.IsStronglyRegularSemisimple`. -/
theorem isStronglyRegularSemisimple_iff (γ : LocalPoints F G) : IsStronglyRegularSemisimple F G γ ↔
      ∃ I : TauCeti.HopfIdeal F (genericFiber F G).obj,
        TauCeti.HopfIdeal.IsMaximalTorus F (genericFiber F G).obj I ∧
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj I
          (CommAlgCat.of F (AlgebraicClosure F)) =
            Subgroup.centralizer {geomPointsInclusion F G γ} := Iff.rfl
/-- Conjugation orbit map $G_\gamma(F) \backslash G(F) \to G(F)$ sending $G_\gamma(F) g$ to
$g^{-1} \gamma g$. -/
noncomputable def conjOrbEval (γ : LocalPoints F G) :
    RightCosetQuotient (centralizerSubgroup F G γ) → LocalPoints F G :=
  Quotient.lift (fun g : LocalPoints F G ↦ g⁻¹ * γ * g) fun a b hab ↦ by
    have hcomm := (mem_centralizerSubgroup_iff F G).mp (QuotientGroup.rightRel_apply.mp hab)
    exact (calc b⁻¹ * γ * b = b⁻¹ * (γ * (b * a⁻¹)) * a := by group
      _ = b⁻¹ * ((b * a⁻¹) * γ) * a := by rw [hcomm]
      _ = a⁻¹ * γ * a := by group).symm
/-- Evaluation of `conjOrbEval` on a right coset representative. -/
@[simp, grind =] lemma conjOrbEval_mk (γ g : LocalPoints F G) :
    conjOrbEval F G γ (Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup F G γ)) g) =
      g⁻¹ * γ * g := rfl
/-- Weil quotient measure predicate on $H \backslash G$. -/
def IsWeilQuotientMeasure {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (H : Subgroup Γ) [MeasurableSpace Γ] [MeasurableSpace (RightCosetQuotient H)]
    (μG : Measure Γ) (μH : Measure H) (μQ : Measure (RightCosetQuotient H)) : Prop :=
  IsRightInvariantCosetMeasure H μQ ∧ ∀ U : Set Γ, IsOpen U → IsCompact U →
      μG U = ∫⁻ q, μH {h : H | (h : Γ) * Quotient.out q ∈ U} ∂μQ
/-- Characterization of `AutomorphicForm.IsWeilQuotientMeasure`. -/
theorem isWeilQuotientMeasure_iff {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (H : Subgroup Γ) [MeasurableSpace Γ] [MeasurableSpace (RightCosetQuotient H)]
    (μG : Measure Γ) (μH : Measure H) (μQ : Measure (RightCosetQuotient H)) :
    IsWeilQuotientMeasure H μG μH μQ ↔ IsRightInvariantCosetMeasure H μQ ∧
        ∀ U : Set Γ, IsOpen U → IsCompact U →
          μG U = ∫⁻ q, μH {h : H | (h : Γ) * Quotient.out q ∈ U} ∂μQ := Iff.rfl
/-- If $H \le K$ with $K$ compact open, $\mu_G(K) = 1$, and $\mu_H(H) = 1$, then any Weil
quotient measure assigns volume $1$ to the image of $K$ in $H \backslash G$. -/
theorem isWeilQuotientMeasure_apply_mk_image_eq_one {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {H K : Subgroup Γ} (hHK : H ≤ K) [MeasurableSpace Γ]
    [MeasurableSpace (RightCosetQuotient H)] {μG : Measure Γ} {μH : Measure H}
    {μQ : Measure (RightCosetQuotient H)} (hW : IsWeilQuotientMeasure H μG μH μQ)
    (hKopen : IsOpen (K : Set Γ)) (hKcomp : IsCompact (K : Set Γ))
    (hμG : μG K = 1) (hμH : μH Set.univ = 1)
    (hA : MeasurableSet (Quotient.mk (QuotientGroup.rightRel H) '' (K : Set Γ))) :
    μQ (Quotient.mk (QuotientGroup.rightRel H) '' (K : Set Γ)) = 1 := by
  let A : Set (RightCosetQuotient H) := Quotient.mk (QuotientGroup.rightRel H) '' (K : Set Γ)
  have h1 := hW.2 (K : Set Γ) hKopen hKcomp; rw [hμG] at h1
  have hpt : (fun q : RightCosetQuotient H ↦
      μH {h : H | (h : Γ) * Quotient.out q ∈ (K : Set Γ)}) = Set.indicator A 1 := by
    funext q; by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq]; rcases hq with ⟨k, hkK, hkq⟩
      have hout : Quotient.out q ∈ K := by
        simpa using K.mul_mem (hHK (QuotientGroup.rightRel_apply.mp
          (Quotient.exact (hkq.trans (Quotient.out_eq q).symm)))) hkK
      have hset : {h : H | (h : Γ) * Quotient.out q ∈ (K : Set Γ)} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun h ↦ K.mul_mem (hHK h.2) hout
      rw [hset, hμH]; rfl
    · rw [Set.indicator_of_notMem hq]
      have hout : Quotient.out q ∉ K := fun hm ↦ hq ⟨Quotient.out q, hm, Quotient.out_eq q⟩
      have hset : {h : H | (h : Γ) * Quotient.out q ∈ (K : Set Γ)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun h hm ↦
          hout (by simpa using K.mul_mem (K.inv_mem (hHK h.2)) hm)
      rw [hset, measure_empty]
  rw [hpt, lintegral_indicator_one hA] at h1; exact h1.symm
section OrbitMeasures
variable [TopologicalSpace F]
/-- Borel measure on the conjugation orbit quotient $G_\gamma(F) \backslash G(F)$. -/
abbrev OrbitMeasure (γ : LocalPoints F G) :=
  @Measure (RightCosetQuotient (centralizerSubgroup F G γ)) (borel _)
/-- Family of Borel orbit measures indexed by rational classes inside the stable class of
$\gamma$. -/
abbrev OrbitMeasureFamily (γ : LocalPoints F G) :=
  ∀ c : StableConjClassQuot F G γ, OrbitMeasure F G (stableConjRep F G γ c)
/-- Rational orbital integral
$O_\gamma(f, \mu) = \int_{G_\gamma(F) \backslash G(F)} f(g^{-1}\gamma g)\,\mathrm{d}\mu$. -/
noncomputable def orbitalIntegral (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ f (conjOrbEval F G γ q))
/-- Defining Bochner-integral expansion of `AutomorphicForm.orbitalIntegral`. -/
theorem orbitalIntegral_def (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) :
    orbitalIntegral F G γ f μ =
      @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ f (conjOrbEval F G γ q)) := rfl
/-- Vanishing of the rational orbital integral of $0$. -/
@[simp] lemma orbitalIntegral_zero (γ : LocalPoints F G) (μ : OrbitMeasure F G γ) :
    orbitalIntegral F G γ 0 μ = 0 :=
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  integral_zero _ _
/-- Scalar linearity of rational orbital integrals. -/
theorem orbitalIntegral_smul (γ : LocalPoints F G) (c : ℂ) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) :
    orbitalIntegral F G γ (c • f) μ = c * orbitalIntegral F G γ f μ := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  simpa [orbitalIntegral, smul_eq_mul] using
    integral_smul c (fun q ↦ f (conjOrbEval F G γ q)) (μ := μ)
/-- Additivity of rational orbital integrals on integrable test functions. -/
theorem orbitalIntegral_add (γ : LocalPoints F G) {f₁ f₂ : LocalPoints F G → ℂ}
    {μ : OrbitMeasure F G γ}
    (h₁ : Integrable[borel _] (fun q ↦ f₁ (conjOrbEval F G γ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ f₂ (conjOrbEval F G γ q)) μ) :
    orbitalIntegral F G γ (f₁ + f₂) μ = orbitalIntegral F G γ f₁ μ + orbitalIntegral F G γ f₂ μ :=
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  integral_add h₁ h₂
/-- If $f$ vanishes on the entire rational conjugacy class of $\gamma$, then
$O_\gamma(f, \mu) = 0$. -/
theorem orbitalIntegral_eq_zero_of_disjoint (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) (h : ∀ g : LocalPoints F G, f (g⁻¹ * γ * g) = 0) :
    orbitalIntegral F G γ f μ = 0 := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  rw [orbitalIntegral, show (fun q ↦ f (conjOrbEval F G γ q)) = 0 from
    funext fun q ↦ Quotient.inductionOn q fun g ↦ h g]; exact integral_zero _ _
/-- $\kappa$-orbital integral
$O_\gamma^\kappa(f, \mu) = \sum_c \kappa(c) O_{\gamma_c}(f, \mu_c)$ over rational classes in the
stable conjugacy class of $\gamma$. -/
noncomputable def kappaOrbitalIntegral (γ : LocalPoints F G)
    (κ : StableConjClassQuot F G γ → ℂ) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) : ℂ :=
  ∑' c : StableConjClassQuot F G γ, κ c * orbitalIntegral F G (stableConjRep F G γ c) f (μ c)
/-- Defining `tsum` expansion of `AutomorphicForm.kappaOrbitalIntegral`. -/
theorem kappaOrbitalIntegral_def (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ) :
    kappaOrbitalIntegral F G γ κ f μ = ∑' c : StableConjClassQuot F G γ,
        κ c * orbitalIntegral F G (stableConjRep F G γ c) f (μ c) := rfl
/-- Vanishing of the $\kappa$-orbital integral of $0$. -/
@[simp] lemma kappaOrbitalIntegral_zero (γ : LocalPoints F G)
    (κ : StableConjClassQuot F G γ → ℂ) (μ : OrbitMeasureFamily F G γ) :
    kappaOrbitalIntegral F G γ κ 0 μ = 0 := by simp [kappaOrbitalIntegral]
/-- Scalar linearity of $\kappa$-orbital integrals. -/
theorem kappaOrbitalIntegral_smul (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    (a : ℂ) (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ) :
    kappaOrbitalIntegral F G γ κ (a • f) μ = a * kappaOrbitalIntegral F G γ κ f μ := by
  simp only [kappaOrbitalIntegral, orbitalIntegral_smul]
  rw [← tsum_mul_left]; congr 1; ext c; ring
/-- Stable orbital integral
$SO_\gamma(f, \mu) = O_\gamma^1(f, \mu) = \sum_c O_{\gamma_c}(f, \mu_c)$. -/
noncomputable def stableOrbitalIntegral (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) : ℂ := kappaOrbitalIntegral F G γ (fun _ ↦ 1) f μ
/-- Defining identification of `stableOrbitalIntegral` as `kappaOrbitalIntegral` at $\kappa = 1$. -/
theorem stableOrbitalIntegral_def (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) :
    stableOrbitalIntegral F G γ f μ = kappaOrbitalIntegral F G γ (fun _ ↦ 1) f μ := rfl
/-- Vanishing of the stable orbital integral of $0$. -/
@[simp] lemma stableOrbitalIntegral_zero (γ : LocalPoints F G) (μ : OrbitMeasureFamily F G γ) :
    stableOrbitalIntegral F G γ 0 μ = 0 := by simp [stableOrbitalIntegral]
/-- Scalar linearity of stable orbital integrals. -/
theorem stableOrbitalIntegral_smul (γ : LocalPoints F G) (a : ℂ) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) :
    stableOrbitalIntegral F G γ (a • f) μ = a * stableOrbitalIntegral F G γ f μ :=
  kappaOrbitalIntegral_smul F G γ (fun _ ↦ 1) a f μ
/-- When the stable conjugacy class consists of a single rational orbit, $SO_\gamma = O_\gamma$. -/
theorem stableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton (γ : LocalPoints F G)
    [Subsingleton (StableConjClassQuot F G γ)] (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) :
    stableOrbitalIntegral F G γ f μ =
      orbitalIntegral F G (stableConjRep F G γ (stableConjBasepoint F G γ)) f
        (μ (stableConjBasepoint F G γ)) := by
  simp only [stableOrbitalIntegral, kappaOrbitalIntegral, one_mul]
  exact tsum_eq_single (stableConjBasepoint F G γ) fun c hc ↦ absurd (Subsingleton.elim c _) hc
/-- Triangle inequality for $\kappa$-orbital integrals with unit-circle character $\kappa$. -/
theorem norm_kappaOrbitalIntegral_le (γ : LocalPoints F G)
    {κ : StableConjClassQuot F G γ → ℂ} (hκ : ∀ c, ‖κ c‖ = 1)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ)
    (hsum : Summable fun c ↦ ‖orbitalIntegral F G (stableConjRep F G γ c) f (μ c)‖) :
    ‖kappaOrbitalIntegral F G γ κ f μ‖ ≤
      ∑' c, ‖orbitalIntegral F G (stableConjRep F G γ c) f (μ c)‖ := by
  have hnorm : (fun c ↦ ‖κ c * orbitalIntegral F G (stableConjRep F G γ c) f (μ c)‖) =
      fun c ↦ ‖orbitalIntegral F G (stableConjRep F G γ c) f (μ c)‖ :=
    funext fun c ↦ by rw [norm_mul, hκ c, one_mul]
  rw [kappaOrbitalIntegral]
  exact (norm_tsum_le_tsum_norm (by rw [hnorm]; exact hsum)).trans_eq (by rw [hnorm])
/-- Nonvanishing of $O_\gamma^\kappa(\mathbf{1}_{K_G}, \mu)$ forces some stably conjugate
$\gamma'$ to have a rational conjugate in $K_G$. -/
theorem exists_hyperspecial_conjugate_of_kappaOrbitalIntegral_ne_zero (γ : LocalPoints F G)
    {κ : StableConjClassQuot F G γ → ℂ} {μ : OrbitMeasureFamily F G γ}
    (hne : kappaOrbitalIntegral F G γ κ (sphericalHeckeUnit F G) μ ≠ 0) :
    ∃ γ' : LocalPoints F G, IsStablyConjugate F G γ γ' ∧
      ∃ g : LocalPoints F G, g⁻¹ * γ' * g ∈ hyperspecialSubgroup F G := by
  by_contra hnone; push Not at hnone; apply hne; rw [kappaOrbitalIntegral]
  have h0 : ∀ c : StableConjClassQuot F G γ,
      κ c * orbitalIntegral F G (stableConjRep F G γ c) (sphericalHeckeUnit F G) (μ c) = 0 :=
    fun c ↦ by
      rw [orbitalIntegral_eq_zero_of_disjoint F G _ _ _ fun g ↦
        sphericalHeckeUnit_apply_of_notMem F G
          (hnone _ (isStablyConjugate_stableConjRep F G γ c) g), mul_zero]
  simp [h0]
end OrbitMeasures
end ConjugacyAndOrbitalIntegrals
/-! ### 3. Unramified Endoscopic Matching & Compatible Weil Orbit Measures -/
section EndoscopicMatching
variable (F : Type u) [Field F] [ValuativeRel F]
/-- Existence of a normalizer point in $N_G(T)(K)$ acting on the character lattice
$X^*(T) \simeq \mathbb{Z}^r$ by the reflection $\chi \mapsto \chi - \langle \chi, v \rangle \alpha$.
-/
def IsNormalizerRootReflection {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
    {r : ℕ} (π : H →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hπ : Function.Surjective π) (α : Multiplicative (Fin r →₀ ℤ)) (v : Fin r → ℤ) : Prop :=
  ∃ n : BialgHom.normalizerPoints π hπ, ∀ χ : Multiplicative (Fin r →₀ ℤ),
    BialgHom.normalizerCharacterHom π hπ n χ = Multiplicative.ofAdd (Multiplicative.toAdd χ -
        (∑ i : Fin r, Multiplicative.toAdd χ i * v i) • Multiplicative.toAdd α)
/-- Characterization of `AutomorphicForm.IsNormalizerRootReflection`. -/
theorem isNormalizerRootReflection_iff {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
    {r : ℕ} (π : H →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hπ : Function.Surjective π) (α : Multiplicative (Fin r →₀ ℤ)) (v : Fin r → ℤ) :
    IsNormalizerRootReflection π hπ α v ↔
      ∃ n : BialgHom.normalizerPoints π hπ, ∀ χ : Multiplicative (Fin r →₀ ℤ),
        BialgHom.normalizerCharacterHom π hπ n χ = Multiplicative.ofAdd (Multiplicative.toAdd χ -
            (∑ i : Fin r, Multiplicative.toAdd χ i * v i) • Multiplicative.toAdd α) := Iff.rfl
/-- Positive witness for `AutomorphicForm.IsNormalizerRootReflection`: the identity element of the
normalizer realizes the trivial reflection at $v = 0$. -/
theorem isNormalizerRootReflection_zero {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
    {r : ℕ} (π : H →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hπ : Function.Surjective π) (α : Multiplicative (Fin r →₀ ℤ)) :
    IsNormalizerRootReflection π hπ α 0 := ⟨1, fun χ ↦ by simp⟩
/-- Negative witness for `AutomorphicForm.IsNormalizerRootReflection`: on a split torus
($\pi = \mathrm{id}$), every normalizer point acts trivially on characters, so no nontrivial pair
$(\alpha \ne 1, v \ne 0)$ is realized as a normalizer root reflection. -/
theorem not_isNormalizerRootReflection_id (K : Type u) [Field K] {r : ℕ}
    {α : Multiplicative (Fin r →₀ ℤ)} {v : Fin r → ℤ} (hα : α ≠ 1) (hv : v ≠ 0) :
    ¬ IsNormalizerRootReflection (BialgHom.id K (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))))
        (fun y ↦ ⟨y, rfl⟩) α v := by
  let π := BialgHom.id K (MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
  have hπ : Function.Surjective π := fun y ↦ ⟨y, rfl⟩; rintro ⟨n, hn⟩
  have htriv : BialgHom.normalizerCharacterHom π hπ n = 1 := by
    have hmap : BialgHom.mapDomainToNormalizer π hπ n.1 = n := Subtype.ext <| by
      rw [BialgHom.coe_mapDomainToNormalizer]
      exact WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by
        rw [BialgHom.mapDomain_apply]; rfl)
    rw [← hmap]; exact BialgHom.normalizerCharacterHom_mapDomainToNormalizer π hπ n.1
  obtain ⟨i, hi⟩ : ∃ i : Fin r, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨k, hk⟩ : ∃ k : Fin r, Multiplicative.toAdd α k ≠ 0 := by
    by_contra h
    push Not at h; exact hα (Multiplicative.toAdd.injective (Finsupp.ext fun j ↦ h j))
  have hχ := hn (Multiplicative.ofAdd (Finsupp.single i 1)); rw [htriv, MulAut.one_apply] at hχ
  have hadd := congrArg (fun x : Multiplicative (Fin r →₀ ℤ) ↦ Multiplicative.toAdd x k) hχ
  simp only [toAdd_ofAdd, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hadd
  exact mul_ne_zero hi hk (sub_eq_self.mp hadd.symm)
/-- Unramified endoscopic matching predicate between strongly regular semisimple elements
$\gamma \in G(F)$ and $\gamma_H \in H(F)$: requires an $F$-isomorphism $T_H \simeq T_G$ of maximal
centralizer tori carrying $\gamma_H \mapsto \gamma$, compatible geometric split-torus coordinates
identifying $\Phi(H_{\overline{F}}, T_{\overline{F}}) \subseteq \Phi(G_{\overline{F}},
T_{\overline{F}})$, coroots $\alpha^\vee \in X_*(T)$ realized on $X^*(T_{\overline{F}})$ by
normalizer reflections in $N_{G_{\overline{F}}}(T_{\overline{F}})(\overline{F})$ (and in
$N_{H_{\overline{F}}}(T_{\overline{F}})(\overline{F})$ for roots of $H_{\overline{F}}$), and a
$\mathrm{Gal}(\overline{F}/F)$-invariant dual-torus element
$s \in \widehat{T}(\mathbb{C})^{\mathrm{Gal}(\overline{F}/F)} =
\mathrm{Hom}(X_*(T), \mathbb{C}^\times)^{\mathrm{Gal}(\overline{F}/F)}$ cutting out
$\Phi(H_{\overline{F}}, T_{\overline{F}}) = \{\alpha \in \Phi(G_{\overline{F}}, T_{\overline{F}}) :
s(\alpha^\vee) = 1\}$. -/
def IsUnramifiedEndoscopicMatching (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    (γ : LocalPoints F G) (γH : LocalPoints F H) : Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  let G_K := geomFiber F G; let H_K := geomFiber F H
  ∃ (IG : TauCeti.HopfIdeal F G_F.obj) (IH : TauCeti.HopfIdeal F H_F.obj)
    (e : CommHopfAlgCat.quotient G_F.obj IG ≅ CommHopfAlgCat.quotient H_F.obj IH),
    TauCeti.HopfIdeal.IsMaximalTorus F G_F.obj IG ∧ TauCeti.HopfIdeal.IsMaximalTorus F H_F.obj IH ∧
    CommHopfAlgCat.quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F K) =
      Subgroup.centralizer {geomPointsInclusion F G γ} ∧
    CommHopfAlgCat.quotientPointsSubgroup H_F.obj IH (CommAlgCat.of F K) =
      Subgroup.centralizer {geomPointsInclusion F H γH} ∧
    (∃ (tG : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient G_F.obj IG)
          (CommAlgCat.of F F))
       (tH : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient H_F.obj IH)
          (CommAlgCat.of F F)),
      CommHopfAlgCat.quotientPointsHom G_F.obj IG (CommAlgCat.of F F) tG =
        genericFiberPointEquiv F G γ ∧
      CommHopfAlgCat.quotientPointsHom H_F.obj IH (CommAlgCat.of F F) tH =
        genericFiberPointEquiv F H γH ∧ BialgHom.mapDomain e.hom.hom tH = tG) ∧
    (∃ (r : ℕ) (πG : G_K.obj →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
       (πH : H_K.obj →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
       (hπG : Function.Surjective πG) (hπH : Function.Surjective πH)
       (ψG : (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient G_F.obj IG)) →ₐc[K]
          MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
       (ψH : (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H_F.obj IH)) →ₐc[K]
          MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
       (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
       (coroot : Derivation.nontrivialAdjointWeights πG → (Fin r → ℤ)),
      Function.Bijective ψG ∧ Function.Bijective ψH ∧
      πG = ψG.comp (CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.mkQuotient G_F.obj IG)).hom ∧
      πH = ψH.comp (CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.mkQuotient H_F.obj IH)).hom ∧
      ψH.comp (CommHopfAlgCat.baseChangeMap (K := K) e.hom).hom = ψG ∧
      RingHom.ker πG.toAlgHom.toRingHom =
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IG).toIdeal ∧
      RingHom.ker πH.toAlgHom.toRingHom =
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IH).toIdeal ∧
      Derivation.nontrivialAdjointWeights πH ⊆ Derivation.nontrivialAdjointWeights πG ∧
      (∀ α : Derivation.nontrivialAdjointWeights πG,
        (∑ i : Fin r, Multiplicative.toAdd α.1 i * coroot α i = 2) ∧
        IsNormalizerRootReflection πG hπG α.1 (coroot α) ∧
        (α.1 ∈ Derivation.nontrivialAdjointWeights πH ↔ s (Multiplicative.ofAdd (coroot α)) = 1) ∧
        (α.1 ∈ Derivation.nontrivialAdjointWeights πH →
          IsNormalizerRootReflection πH hπH α.1 (coroot α))) ∧
      (∀ (σ : K ≃ₐ[F] K) (g : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ)),
        (∀ (c : K) (x : CommHopfAlgCat.quotient G_F.obj IG) (χ : Multiplicative (Fin r →₀ ℤ)),
          MonoidAlgebra.coeffEquiv (ψG (σ c ⊗ₜ[F] x)) (AddEquiv.toMultiplicative g χ) =
            σ (MonoidAlgebra.coeffEquiv (ψG (c ⊗ₜ[F] x)) χ)) → ∀ v : Fin r → ℤ,
          s (Multiplicative.ofAdd (fun j ↦ ∑ i, g (Finsupp.single j 1) i * v i)) =
            s (Multiplicative.ofAdd v)) ∧ lieAlgebraDim F H ≤ lieAlgebraDim F G)
/-- Characterization of `AutomorphicForm.IsUnramifiedEndoscopicMatching`. -/
theorem isUnramifiedEndoscopicMatching_iff (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    (γ : LocalPoints F G) (γH : LocalPoints F H) :
    IsUnramifiedEndoscopicMatching F G H γ γH ↔
      let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
      let G_K := geomFiber F G; let H_K := geomFiber F H
      ∃ (IG : TauCeti.HopfIdeal F G_F.obj) (IH : TauCeti.HopfIdeal F H_F.obj)
        (e : CommHopfAlgCat.quotient G_F.obj IG ≅ CommHopfAlgCat.quotient H_F.obj IH),
        TauCeti.HopfIdeal.IsMaximalTorus F G_F.obj IG ∧
        TauCeti.HopfIdeal.IsMaximalTorus F H_F.obj IH ∧
        CommHopfAlgCat.quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F K) =
          Subgroup.centralizer {geomPointsInclusion F G γ} ∧
        CommHopfAlgCat.quotientPointsSubgroup H_F.obj IH (CommAlgCat.of F K) =
          Subgroup.centralizer {geomPointsInclusion F H γH} ∧
        (∃ (tG : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient G_F.obj IG)
              (CommAlgCat.of F F))
           (tH : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient H_F.obj IH)
              (CommAlgCat.of F F)),
          CommHopfAlgCat.quotientPointsHom G_F.obj IG (CommAlgCat.of F F) tG =
            genericFiberPointEquiv F G γ ∧
          CommHopfAlgCat.quotientPointsHom H_F.obj IH (CommAlgCat.of F F) tH =
            genericFiberPointEquiv F H γH ∧ BialgHom.mapDomain e.hom.hom tH = tG) ∧
        (∃ (r : ℕ) (πG : G_K.obj →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
           (πH : H_K.obj →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
           (hπG : Function.Surjective πG) (hπH : Function.Surjective πH)
           (ψG : (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient G_F.obj IG)) →ₐc[K]
              MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
           (ψH : (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H_F.obj IH)) →ₐc[K]
              MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
           (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
           (coroot : Derivation.nontrivialAdjointWeights πG → (Fin r → ℤ)),
          Function.Bijective ψG ∧ Function.Bijective ψH ∧
          πG = ψG.comp (CommHopfAlgCat.baseChangeMap (K := K)
            (CommHopfAlgCat.mkQuotient G_F.obj IG)).hom ∧
          πH = ψH.comp (CommHopfAlgCat.baseChangeMap (K := K)
            (CommHopfAlgCat.mkQuotient H_F.obj IH)).hom ∧
          ψH.comp (CommHopfAlgCat.baseChangeMap (K := K) e.hom).hom = ψG ∧
          RingHom.ker πG.toAlgHom.toRingHom =
            (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IG).toIdeal ∧
          RingHom.ker πH.toAlgHom.toRingHom =
            (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IH).toIdeal ∧
          Derivation.nontrivialAdjointWeights πH ⊆ Derivation.nontrivialAdjointWeights πG ∧
          (∀ α : Derivation.nontrivialAdjointWeights πG,
            (∑ i : Fin r, Multiplicative.toAdd α.1 i * coroot α i = 2) ∧
            IsNormalizerRootReflection πG hπG α.1 (coroot α) ∧
            (α.1 ∈ Derivation.nontrivialAdjointWeights πH ↔
              s (Multiplicative.ofAdd (coroot α)) = 1) ∧
            (α.1 ∈ Derivation.nontrivialAdjointWeights πH →
              IsNormalizerRootReflection πH hπH α.1 (coroot α))) ∧
          (∀ (σ : K ≃ₐ[F] K) (g : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ)),
            (∀ (c : K) (x : CommHopfAlgCat.quotient G_F.obj IG) (χ : Multiplicative (Fin r →₀ ℤ)),
              MonoidAlgebra.coeffEquiv (ψG (σ c ⊗ₜ[F] x)) (AddEquiv.toMultiplicative g χ) =
                σ (MonoidAlgebra.coeffEquiv (ψG (c ⊗ₜ[F] x)) χ)) → ∀ v : Fin r → ℤ,
              s (Multiplicative.ofAdd (fun j ↦ ∑ i, g (Finsupp.single j 1) i * v i)) =
                s (Multiplicative.ofAdd v)) ∧ lieAlgebraDim F H ≤ lieAlgebraDim F G) := Iff.rfl
/-- A cocommutative (commutative) affine group scheme has no nontrivial adjoint weights. -/
private lemma nontrivialAdjointWeights_eq_empty_of_isCocomm
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]) [Coalgebra.IsCocomm 𝒪[F] G.obj]
    {r : ℕ} (πG : (geomFiber F G).obj →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ))) :
    Derivation.nontrivialAdjointWeights πG = ∅ := by
  let K := AlgebraicClosure F; let H := (geomFiber F G).obj; let M := Multiplicative (Fin r →₀ ℤ)
  let eM : M ≃* ULift.{u} M := MulEquiv.ulift.symm
  let πG' : H →ₐc[K] MonoidAlgebra K (ULift.{u} M) :=
    (MonoidAlgebra.domCongrBialgEquiv K K eM).toBialgHom.comp πG
  rw [Set.eq_empty_iff_forall_notMem]; intro α hα
  obtain ⟨hαne, hnebot⟩ := (Derivation.mem_nontrivialAdjointWeights (π := πG)).mp hα
  rw [Submodule.ne_bot_iff] at hnebot; obtain ⟨x, hxmem, hxne⟩ := hnebot
  have hxmem' : x ∈ Derivation.adjointWeightSpace πG' (eM α) := by
    rwa [Derivation.adjointWeightSpace_domCongr eM πG α]
  have huniv := (Derivation.mem_adjointWeightSpace_iff_universalPointAction πG' (eM α) x).mp hxmem'
  have htriv : (Derivation.adjointAction (CommAlgCat.of K (MonoidAlgebra K (ULift.{u} M)))
        (WithConv.toConv (πG' : H →ₐ[K] MonoidAlgebra K (ULift.{u} M)))).val (1 ⊗ₜ[K] x) =
        (1 : MonoidAlgebra K (ULift.{u} M)) ⊗ₜ[K] x := by
    let B := CommAlgCat.of K (MonoidAlgebra K (ULift.{u} M))
    apply (Derivation.tangentScalarExtensionEquiv (R := K) (A := H) (B := B)).injective
    rw [Derivation.tangentScalarExtensionEquiv_adjointAction]
    exact Derivation.adDerivation_eq_self_of_isCentralPoint (R := K) (H := H) (B := B) _
      (HopfAlgebra.isCentralPoint_of_isCocomm (R := K) (H := H) (A := B) _)
  have heq : MonoidAlgebra.single (eM α) (1 : K) ⊗ₜ[K] x =
      MonoidAlgebra.single (1 : ULift.{u} M) (1 : K) ⊗ₜ[K] x := by
    rw [← huniv, htriv]; rfl
  have ⟨v, hv⟩ : ∃ v : Bialgebra.CotangentSpace K H, x v ≠ 0 := by
    by_contra hall; push Not at hall; exact hxne (LinearMap.ext hall)
  let φ : Module.Dual K (Bialgebra.CotangentSpace K H) →ₗ[K] K :=
    Module.Dual.eval K (Bialgebra.CotangentSpace K H) v
  have hscalar := congrArg ((TensorProduct.rid K (MonoidAlgebra K (ULift.{u} M))).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id φ) heq
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul] at hscalar
  have heMne : (1 : ULift.{u} M) ≠ eM α := fun h ↦ hαne (eM.injective (by simpa using h.symm))
  have hcoeff := congrArg (fun f : MonoidAlgebra K (ULift.{u} M) ↦ f.coeff (eM α)) hscalar
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, φ, Module.Dual.eval_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ite_true, ite_eq_right heMne,
    mul_one, mul_zero] at hcoeff
  exact hv hcoeff
/-- Trivial endoscopy ($H = G$, $\gamma_H = \gamma$, $s = 1$) satisfies matching for every
commutative group scheme (e.g. a torus) at any strongly regular semisimple element. -/
theorem isUnramifiedEndoscopicMatching_refl_of_isCocomm
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]) [Coalgebra.IsCocomm 𝒪[F] G.obj]
    {γ : LocalPoints F G} (hγ : IsStronglyRegularSemisimple F G γ) :
    IsUnramifiedEndoscopicMatching F G G γ γ := by
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let G_K := geomFiber F G
  rcases hγ with ⟨IG, hIG, hcentG⟩; have hγK : geomPointsInclusion F G γ ∈
      CommHopfAlgCat.quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F K) := by
    rw [hcentG, Subgroup.mem_centralizer_iff]; intro m hm; rw [Set.mem_singleton_iff.mp hm]
  obtain ⟨tG, htG⟩ : genericFiberPointEquiv F G γ ∈
      CommHopfAlgCat.quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F F) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hγK ⊢
    exact fun h hh ↦ (algebraMap F K).injective
      (by simpa [geomPointsInclusion, AlgHom.mapValue_apply] using hγK h hh)
  obtain ⟨r, ⟨i⟩⟩ := (torusCommHopfAlgProperty_iff F _).mp
    ((TauCeti.HopfIdeal.isMaximalTorus_iff F G_F.obj IG).mp hIG).1
  let domEq := MonoidAlgebra.domCongrBialgEquiv K K (AddEquiv.toMultiplicative
    (Finsupp.domCongr (M := ℤ) (α := ULift.{u} (Fin r)) (β := Fin r) Equiv.ulift))
  let ψG := domEq.toBialgHom.comp i.inv.hom.hom
  let mkQ := (CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient G_F.obj IG)).hom
  let πG := ψG.comp mkQ; have hψG_bij : Function.Bijective ψG := domEq.bijective.comp
    (ConcreteCategory.bijective_of_isIso
      ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} K) (_root_.CommHopfAlgCat.{u} K)).map i.inv))
  let hqIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) IG
  have hqComp : ∀ x : G_K.obj, mkQ x = hqIso.hom.hom
      ((CommHopfAlgCat.mkQuotient G_K.obj (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IG)).hom
        x) := fun x ↦ (congrArg (fun f ↦ f.hom x)
    (CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom (K := K) IG)).symm
  have hqBij : Function.Bijective hqIso.hom.hom := ConcreteCategory.bijective_of_isIso hqIso.hom
  have hmkQ_surj : Function.Surjective mkQ := fun y ↦ by
    obtain ⟨z, hz⟩ := hqBij.2 y; obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, by rw [hqComp]; change hqIso.hom.hom (Ideal.Quotient.mk _ x) = y; rw [hx, hz]⟩
  have hkerπG : RingHom.ker πG.toAlgHom.toRingHom =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IG).toIdeal := by
    ext x; simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      BialgHom.coe_toAlgHom]
    have h1 : πG x = 0 ↔ mkQ x = 0 :=
      ⟨fun hx ↦ hψG_bij.1 (hx.trans (map_zero ψG).symm), fun hx ↦ by simp [πG, hx]⟩
    have h2 : mkQ x = 0 ↔
        Ideal.Quotient.mk (CommHopfAlgCat.baseChangeHopfIdeal (K := K) IG).toIdeal x = 0 := by
      rw [hqComp]; exact ⟨fun hm ↦ hqBij.1 (hm.trans (map_zero _).symm),
        fun hm ↦ by change hqIso.hom.hom (Ideal.Quotient.mk _ x) = 0; rw [hm, map_zero]⟩
    rw [h1, h2]; exact Ideal.Quotient.eq_zero_iff_mem
  have hempty : ∀ α : Derivation.nontrivialAdjointWeights πG, False := fun α ↦
    Set.eq_empty_iff_forall_notMem.mp (nontrivialAdjointWeights_eq_empty_of_isCocomm F G πG)
      α.1 α.2
  refine ⟨IG, IG, Iso.refl _, hIG, hIG, hcentG, hcentG,
    ⟨tG, tG, htG, htG, WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by
      simp)⟩,
    ⟨r, πG, πG, hψG_bij.2.comp hmkQ_surj, hψG_bij.2.comp hmkQ_surj,
      ψG, ψG, 1, fun α ↦ False.elim (hempty α), hψG_bij, hψG_bij, rfl, rfl, by
        rw [show CommHopfAlgCat.baseChangeMap (K := K) (Iso.refl _).hom = 𝟙 _ from
          (CommHopfAlgCat.baseChangeFunctor (K := K)).map_id _]; ext x; rfl,
      hkerπG, hkerπG, Set.Subset.refl _, fun α ↦ False.elim (hempty α), fun _ _ _ _ ↦ rfl, le_rfl⟩⟩
/-- Compatibility of orbit measure families `μG` and `μH`: there exists a single Haar measure `μT`
on $G_\gamma(F)$ whose pushforwards along the stable-conjugacy isomorphisms
$G_\gamma(F) \simeq G_{\gamma_c}(F)$ and along topological group isomorphisms
$G_\gamma(F) \simeq H_{\gamma_{H,c}}(F)$ form Weil quotient measures against the hyperspecial Haar
measures on $G(F)$ and $H(F)$. -/
def IsCompatibleWeilOrbitMeasures [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    (γ : LocalPoints F G) (γH : LocalPoints F H)
    (μG : OrbitMeasureFamily F G γ) (μH : OrbitMeasureFamily F H γH) : Prop :=
  ∃ μT : @Measure (centralizerSubgroup F G γ) (@Subtype.instMeasurableSpace _ _ (borel _)),
    @Measure.IsHaarMeasure (centralizerSubgroup F G γ) _ _
      (@Subtype.instMeasurableSpace _ _ (borel _)) μT ∧ (∀ c, ∃ (φ : centralizerSubgroup F G γ ≃ₜ*
          centralizerSubgroup F G (stableConjRep F G γ c))
        (g : GeomPoints F G), g⁻¹ * geomPointsInclusion F G γ * g =
        geomPointsInclusion F G (stableConjRep F G γ c) ∧ (∀ t : centralizerSubgroup F G γ,
        geomPointsInclusion F G (φ t).1 = g⁻¹ * geomPointsInclusion F G t.1 * g) ∧
      @IsWeilQuotientMeasure (LocalPoints F G) _ _
        (centralizerSubgroup F G (stableConjRep F G γ c)) (borel _) (borel _)
        (hyperspecialHaarMeasure F G)
        (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
          (@Subtype.instMeasurableSpace _ _ (borel _)) φ μT) (μG c)) ∧
    (∀ c, ∃ ψ : centralizerSubgroup F G γ ≃ₜ* centralizerSubgroup F H (stableConjRep F H γH c),
      @IsWeilQuotientMeasure (LocalPoints F H) _ _
        (centralizerSubgroup F H (stableConjRep F H γH c)) (borel _) (borel _)
        (hyperspecialHaarMeasure F H)
        (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
          (@Subtype.instMeasurableSpace _ _ (borel _)) ψ μT) (μH c))
/-- Characterization of `AutomorphicForm.IsCompatibleWeilOrbitMeasures`. -/
theorem isCompatibleWeilOrbitMeasures_iff [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    (γ : LocalPoints F G) (γH : LocalPoints F H)
    (μG : OrbitMeasureFamily F G γ) (μH : OrbitMeasureFamily F H γH) :
    IsCompatibleWeilOrbitMeasures F G H γ γH μG μH ↔
      ∃ μT : @Measure (centralizerSubgroup F G γ) (@Subtype.instMeasurableSpace _ _ (borel _)),
        @Measure.IsHaarMeasure (centralizerSubgroup F G γ) _ _
          (@Subtype.instMeasurableSpace _ _ (borel _)) μT ∧
        (∀ c, ∃ (φ : centralizerSubgroup F G γ ≃ₜ* centralizerSubgroup F G (stableConjRep F G γ c))
            (g : GeomPoints F G), g⁻¹ * geomPointsInclusion F G γ * g =
            geomPointsInclusion F G (stableConjRep F G γ c) ∧ (∀ t : centralizerSubgroup F G γ,
            geomPointsInclusion F G (φ t).1 = g⁻¹ * geomPointsInclusion F G t.1 * g) ∧
          @IsWeilQuotientMeasure (LocalPoints F G) _ _
            (centralizerSubgroup F G (stableConjRep F G γ c)) (borel _) (borel _)
            (hyperspecialHaarMeasure F G)
            (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
              (@Subtype.instMeasurableSpace _ _ (borel _)) φ μT) (μG c)) ∧
        (∀ c, ∃ ψ : centralizerSubgroup F G γ ≃ₜ* centralizerSubgroup F H (stableConjRep F H γH c),
          @IsWeilQuotientMeasure (LocalPoints F H) _ _
            (centralizerSubgroup F H (stableConjRep F H γH c)) (borel _) (borel _)
            (hyperspecialHaarMeasure F H)
            (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
              (@Subtype.instMeasurableSpace _ _ (borel _)) ψ μT) (μH c)) := Iff.rfl
end EndoscopicMatching
section EndoscopicDatum
variable (F : Type u) [Field F] [ValuativeRel F]
  (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
/-- Explicit unramified endoscopic torus datum matching a maximal `F`-torus `T_G = V(IG)` of `G_F`
with a maximal `F`-torus `T_H = V(IH)` of `H_F` via `e`, together with geometric split-torus
trivializations `ψG, ψH`, dual endoscopic semisimple element `s : X_*(T) →* ℂˣ`, and coroots. -/
structure UnramifiedEndoscopicTorusDatum where
  /-- Hopf ideal cutting out the maximal `F`-torus `T_G ⊆ G_F`. -/
  IG : TauCeti.HopfIdeal F (genericFiber F G).obj
  /-- Hopf ideal cutting out the maximal `F`-torus `T_H ⊆ H_F`. -/
  IH : TauCeti.HopfIdeal F (genericFiber F H).obj
  /-- Contravariant `F`-torus isomorphism `𝒪(T_G) ≅ 𝒪(T_H)` (`T_H ≅ T_G`). -/
  e : CommHopfAlgCat.quotient (genericFiber F G).obj IG ≅
    CommHopfAlgCat.quotient (genericFiber F H).obj IH
  /-- Common geometric rank `r` of `T_G` and `T_H`. -/
  rank : ℕ
  /-- Geometric restriction `𝒪(G_K) → K[X^*(T)]`. -/
  πG : (geomFiber F G).obj →ₐc[AlgebraicClosure F]
    MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin rank →₀ ℤ))
  /-- Geometric restriction `𝒪(H_K) → K[X^*(T)]`. -/
  πH : (geomFiber F H).obj →ₐc[AlgebraicClosure F]
    MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin rank →₀ ℤ))
  /-- Geometric split-torus trivialization `K ⊗_F 𝒪(T_G) → K[X^*(T)]`. -/
  ψG : CommHopfAlgCat.baseChange (K := AlgebraicClosure F)
      (CommHopfAlgCat.quotient (genericFiber F G).obj IG) →ₐc[AlgebraicClosure F]
    MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin rank →₀ ℤ))
  /-- Geometric split-torus trivialization `K ⊗_F 𝒪(T_H) → K[X^*(T)]`. -/
  ψH : CommHopfAlgCat.baseChange (K := AlgebraicClosure F)
      (CommHopfAlgCat.quotient (genericFiber F H).obj IH) →ₐc[AlgebraicClosure F]
    MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin rank →₀ ℤ))
  /-- Dual endoscopic semisimple element `s ∈ T̂(ℂ) = Hom(X_*(T), ℂˣ)`. -/
  s : Multiplicative (Fin rank → ℤ) →* ℂˣ
  /-- Coroot assignment `α ↦ α^∨ ∈ X_*(T)` on `Φ(G, T_G)`. -/
  coroot : Derivation.nontrivialAdjointWeights πG → Fin rank → ℤ
variable {F G H}
/-- Validity predicate for an unramified endoscopic torus datum `D`: maximal `F`-tori `T_G, T_H`,
bijective geometric split-torus coordinates `ψG, ψH` compatible with `e`, normalizer-realized
coroots cutting out `Φ(H, T_H) = {α ∈ Φ(G, T_G) : s(α^∨) = 1}`, and Galois invariance of `s`. -/
def UnramifiedEndoscopicTorusDatum.IsValid (D : UnramifiedEndoscopicTorusDatum F G H) : Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  TauCeti.HopfIdeal.IsMaximalTorus F G_F.obj D.IG ∧
  TauCeti.HopfIdeal.IsMaximalTorus F H_F.obj D.IH ∧
  Function.Bijective D.ψG ∧ Function.Bijective D.ψH ∧
  ∃ (hπG : Function.Surjective D.πG) (hπH : Function.Surjective D.πH),
    D.πG = D.ψG.comp (CommHopfAlgCat.baseChangeMap (K := K)
      (CommHopfAlgCat.mkQuotient G_F.obj D.IG)).hom ∧
    D.πH = D.ψH.comp (CommHopfAlgCat.baseChangeMap (K := K)
      (CommHopfAlgCat.mkQuotient H_F.obj D.IH)).hom ∧
    D.ψH.comp (CommHopfAlgCat.baseChangeMap (K := K) D.e.hom).hom = D.ψG ∧
    RingHom.ker D.πG.toAlgHom.toRingHom =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.IG).toIdeal ∧
    RingHom.ker D.πH.toAlgHom.toRingHom =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.IH).toIdeal ∧
    Derivation.nontrivialAdjointWeights D.πH ⊆ Derivation.nontrivialAdjointWeights D.πG ∧
    (∀ α : Derivation.nontrivialAdjointWeights D.πG,
      (∑ i : Fin D.rank, Multiplicative.toAdd α.1 i * D.coroot α i = 2) ∧
      IsNormalizerRootReflection D.πG hπG α.1 (D.coroot α) ∧
      (α.1 ∈ Derivation.nontrivialAdjointWeights D.πH ↔
        D.s (Multiplicative.ofAdd (D.coroot α)) = 1) ∧
      (α.1 ∈ Derivation.nontrivialAdjointWeights D.πH →
        IsNormalizerRootReflection D.πH hπH α.1 (D.coroot α))) ∧
    (∀ (σ : K ≃ₐ[F] K) (g : (Fin D.rank →₀ ℤ) ≃+ (Fin D.rank →₀ ℤ)),
      (∀ (c : K) (x : CommHopfAlgCat.quotient G_F.obj D.IG) (χ : Multiplicative (Fin D.rank →₀ ℤ)),
        MonoidAlgebra.coeffEquiv (D.ψG (σ c ⊗ₜ[F] x)) (AddEquiv.toMultiplicative g χ) =
          σ (MonoidAlgebra.coeffEquiv (D.ψG (c ⊗ₜ[F] x)) χ)) → ∀ v : Fin D.rank → ℤ,
        D.s (Multiplicative.ofAdd (fun j ↦ ∑ i, g (Finsupp.single j 1) i * v i)) =
          D.s (Multiplicative.ofAdd v)) ∧ lieAlgebraDim F H ≤ lieAlgebraDim F G
/-- Point-level matching of `(γ, γH) ∈ G(F) × H(F)` along `D`: `T_G = Z_G(γ)`, `T_H = Z_H(γH)`,
and the `F`-torus isomorphism `D.e` transports `γH` to `γ`. -/
def UnramifiedEndoscopicTorusDatum.Matches
    (D : UnramifiedEndoscopicTorusDatum F G H) (γ : LocalPoints F G) (γH : LocalPoints F H) :
    Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  CommHopfAlgCat.quotientPointsSubgroup G_F.obj D.IG (CommAlgCat.of F K) =
    Subgroup.centralizer {geomPointsInclusion F G γ} ∧
  CommHopfAlgCat.quotientPointsSubgroup H_F.obj D.IH (CommAlgCat.of F K) =
    Subgroup.centralizer {geomPointsInclusion F H γH} ∧
  ∃ (tG : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient G_F.obj D.IG)
        (CommAlgCat.of F F))
    (tH : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient H_F.obj D.IH)
        (CommAlgCat.of F F)),
    CommHopfAlgCat.quotientPointsHom G_F.obj D.IG (CommAlgCat.of F F) tG =
      genericFiberPointEquiv F G γ ∧
    CommHopfAlgCat.quotientPointsHom H_F.obj D.IH (CommAlgCat.of F F) tH =
      genericFiberPointEquiv F H γH ∧ BialgHom.mapDomain D.e.hom.hom tH = tG
/-- Datum-anchored Weil orbit measure compatibility: a single Haar measure `μT` on `G_γ(F)` pushes
forward along stable-conjugacy transport in `G` and along `D.e⁻¹` composed with stable-conjugacy
transport in `H` to form Weil quotient measures against the hyperspecial Haar measures on `G(F)`
and `H(F)`. -/
def UnramifiedEndoscopicTorusDatum.IsCompatibleMeasures
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (D : UnramifiedEndoscopicTorusDatum F G H)
    (γ : LocalPoints F G) (γH : LocalPoints F H)
    (μG : OrbitMeasureFamily F G γ) (μH : OrbitMeasureFamily F H γH) : Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  ∃ μT : @Measure (centralizerSubgroup F G γ) (@Subtype.instMeasurableSpace _ _ (borel _)),
    @Measure.IsHaarMeasure (centralizerSubgroup F G γ) _ _
      (@Subtype.instMeasurableSpace _ _ (borel _)) μT ∧ (∀ c, ∃ (φ : centralizerSubgroup F G γ ≃ₜ*
          centralizerSubgroup F G (stableConjRep F G γ c))
        (g : GeomPoints F G), g⁻¹ * geomPointsInclusion F G γ * g =
        geomPointsInclusion F G (stableConjRep F G γ c) ∧ (∀ t : centralizerSubgroup F G γ,
        geomPointsInclusion F G (φ t).1 = g⁻¹ * geomPointsInclusion F G t.1 * g) ∧
      @IsWeilQuotientMeasure (LocalPoints F G) _ _
        (centralizerSubgroup F G (stableConjRep F G γ c)) (borel _) (borel _)
        (hyperspecialHaarMeasure F G)
        (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
          (@Subtype.instMeasurableSpace _ _ (borel _)) φ μT) (μG c)) ∧
    (∀ c, ∃ (ψ : centralizerSubgroup F G γ ≃ₜ* centralizerSubgroup F H (stableConjRep F H γH c))
        (h : GeomPoints F H), h⁻¹ * geomPointsInclusion F H γH * h =
        geomPointsInclusion F H (stableConjRep F H γH c) ∧ (∀ (t : centralizerSubgroup F G γ)
          (tG : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient G_F.obj D.IG)
            (CommAlgCat.of F F)),
        CommHopfAlgCat.quotientPointsHom G_F.obj D.IG (CommAlgCat.of F F) tG =
          genericFiberPointEquiv F G t.1 → geomPointsInclusion F H (ψ t).1 =
          h⁻¹ * AlgHom.mapValue (Algebra.ofId F K)
            (CommHopfAlgCat.quotientPointsHom H_F.obj D.IH (CommAlgCat.of F F)
              (BialgHom.mapDomain D.e.inv.hom tG)) * h) ∧
      @IsWeilQuotientMeasure (LocalPoints F H) _ _
        (centralizerSubgroup F H (stableConjRep F H γH c)) (borel _) (borel _)
        (hyperspecialHaarMeasure F H)
        (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
          (@Subtype.instMeasurableSpace _ _ (borel _)) ψ μT) (μH c))
/-- Datum-anchored measure compatibility implies `IsCompatibleWeilOrbitMeasures`. -/
theorem UnramifiedEndoscopicTorusDatum.IsCompatibleMeasures.toWeil
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : UnramifiedEndoscopicTorusDatum F G H}
    {γ : LocalPoints F G} {γH : LocalPoints F H}
    {μG : OrbitMeasureFamily F G γ} {μH : OrbitMeasureFamily F H γH}
    (h : D.IsCompatibleMeasures γ γH μG μH) :
    IsCompatibleWeilOrbitMeasures F G H γ γH μG μH := by
  rcases h with ⟨μT, hHaar, hG, hH⟩
  exact ⟨μT, hHaar, hG, fun c ↦ let ⟨ψ, _, _, _, hW⟩ := hH c; ⟨ψ, hW⟩⟩
/-- Equivalence between `IsUnramifiedEndoscopicMatching` and a valid matching torus datum. -/
theorem isUnramifiedEndoscopicMatching_iff_exists_datum (F : Type u) [Field F] [ValuativeRel F]
    (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    (γ : LocalPoints F G) (γH : LocalPoints F H) :
    IsUnramifiedEndoscopicMatching F G H γ γH ↔
      ∃ D : UnramifiedEndoscopicTorusDatum F G H, D.IsValid ∧ D.Matches γ γH := by
  refine ⟨?_, ?_⟩
  · rintro ⟨IG, IH, e, hIG, hIH, hcG, hcH, ht, r, πG, πH, hπG, hπH, ψG, ψH, s, cr, hbG, hbH, hr⟩
    exact ⟨⟨IG, IH, e, r, πG, πH, ψG, ψH, s, cr⟩, ⟨hIG, hIH, hbG, hbH, hπG, hπH, hr⟩, hcG, hcH, ht⟩
  · rintro ⟨⟨IG, IH, e, r, πG, πH, ψG, ψH, s, cr⟩, ⟨hIG, hIH, hbG, hbH, hπG, hπH, hr⟩, hcG, hcH, ht⟩
    exact ⟨IG, IH, e, hIG, hIH, hcG, hcH, ht, r, πG, πH, hπG, hπH, ψG, ψH, s, cr, hbG, hbH, hr⟩
end EndoscopicDatum
end AutomorphicForm
end
public noncomputable section
open CategoryTheory MeasureTheory TauCeti TauCeti.ClassFieldTheory ValuativeRel WithConv
open scoped BigOperators TensorProduct
namespace AutomorphicForm
section CharacterGaloisAction
private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.lapply (R := ℕ) a) f s
private lemma exists_eq_single_of_isGroupLike {K M : Type*} [Field K] [Monoid M]
    {y : MonoidAlgebra K M} (hcomul : Coalgebra.comul (R := K) y = y ⊗ₜ[K] y)
    (hcounit : Coalgebra.counit (R := K) y = 1) :
    ∃ m : M, y = MonoidAlgebra.single m 1 := by
  classical
  let lc (m : M) : MonoidAlgebra K M →ₗ[K] K :=
    { toFun z := z.coeff m, map_add' _ _ := by simp, map_smul' _ _ := by simp }
  let coeff2 (m₁ m₂ : M) : (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M) →ₗ[K] K :=
    TensorProduct.lift ((lc m₁).smulRight (lc m₂))
  have hc2_single (b m₁ m₂ : M) (a : K) :
      coeff2 m₁ m₂ (Coalgebra.comul (R := K) (MonoidAlgebra.single b a)) =
        (if b = m₁ then 1 else 0) * (if b = m₂ then a else 0) := by
    rw [MonoidAlgebra.comul_single]
    change (MonoidAlgebra.single b (1 : K)).coeff m₁ * (MonoidAlgebra.single b a).coeff m₂ = _
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hpair (m₁ m₂ : M) : (if m₁ = m₂ then y.coeff m₁ else 0) = y.coeff m₁ * y.coeff m₂ := by
    have h := congrArg (coeff2 m₁ m₂) hcomul
    have hlhs : coeff2 m₁ m₂ (Coalgebra.comul (R := K) y) = if m₁ = m₂ then y.coeff m₁ else 0 := by
      have hsum : y = ∑ b ∈ y.coeff.support, MonoidAlgebra.single b (y.coeff b) :=
        MonoidAlgebra.ext <| Finsupp.ext fun b ↦ by
          change y.coeff b = (∑ c ∈ y.coeff.support, MonoidAlgebra.single c (y.coeff c)).coeff b
          rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
          simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases hb : b ∈ y.coeff.support
          · rw [Finset.sum_eq_single b (fun c _ hc ↦ ite_eq_right hc) (fun h' ↦ (h' hb).elim),
              ite_eq_left rfl]
          · rw [Finsupp.notMem_support_iff.mp hb, Finset.sum_eq_zero]
            exact fun c hc ↦ ite_eq_right fun h' : c = b ↦ hb (h' ▸ hc)
      conv_lhs => rw [hsum]
      simp only [map_sum, hc2_single]
      by_cases h12 : m₁ = m₂
      · subst h12; by_cases hm : m₁ ∈ y.coeff.support
        · rw [Finset.sum_eq_single m₁ (fun b _ hb ↦ by simp [hb]) (fun h' ↦ (h' hm).elim)]; simp
        · have h0 : y.coeff m₁ = 0 := Finsupp.notMem_support_iff.mp hm
          rw [ite_eq_left rfl, h0, Finset.sum_eq_zero]
          intro b hb; simp [show b ≠ m₁ from fun h' ↦ hm (h' ▸ hb)]
      · rw [ite_eq_right h12, Finset.sum_eq_zero]
        intro b _; by_cases hb1 : b = m₁
        · subst hb1; rw [ite_eq_right h12, mul_zero]
        · rw [ite_eq_right hb1, zero_mul]
    exact hlhs.symm.trans h
  have hne0 : y ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by rw [← hcounit, h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m : M, y.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne0 (MonoidAlgebra.ext (Finsupp.ext fun m ↦ (hall m).trans rfl))
  have h1 : y.coeff m = 1 := mul_left_cancel₀ hm (by simpa using (hpair m m).symm)
  refine ⟨m, MonoidAlgebra.ext (Finsupp.ext fun b ↦ ?_)⟩
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hbm : m = b
  · subst hbm; simpa using h1
  · exact ((mul_eq_zero.mp (by simpa [hbm] using (hpair m b).symm)).resolve_left hm).trans
      (ite_eq_right hbm).symm
/-- Coefficient-semilinear action on `K ⊗_F A`. -/
@[expose] def baseChangeSemilin (F : Type*) [Field F] {K A : Type*} [CommRing K] [Algebra F K]
    [CommRing A] [Algebra F A] (σ : K ≃ₐ[F] K) : (K ⊗[F] A) →+* (K ⊗[F] A) :=
  (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A)).toRingHom
private lemma exists_unique_charGalMap (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : K ≃ₐ[F] K) (χ : Multiplicative (Fin r →₀ ℤ)) :
    ∃! χ' : Multiplicative (Fin r →₀ ℤ),
      ψ (baseChangeSemilin F σ ((AlgEquiv.ofBijective ψ.toAlgHom hψ).symm
        (MonoidAlgebra.single χ 1))) = MonoidAlgebra.single χ' 1 := by
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ; have he (w : K ⊗[F] Q) : ψ w = e w := rfl
  have hsm (c : K) (z : K ⊗[F] Q) :
      baseChangeSemilin F σ (c • z) = σ c • baseChangeSemilin F σ z := TensorProduct.inductionOn z
      (fun a q ↦ by change σ (c * a) ⊗ₜ[F] q = (σ c * σ a) ⊗ₜ[F] q; rw [map_mul])
      (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, smul_add, hx, hy])
  let σ2 : (K ⊗[F] Q) ⊗[K] (K ⊗[F] Q) →+ (K ⊗[F] Q) ⊗[K] (K ⊗[F] Q) := TensorProduct.liftAddHom
      { toFun u := {
          toFun v := baseChangeSemilin F σ u ⊗ₜ[K] baseChangeSemilin F σ v
          map_zero' := by simp
          map_add' _ _ := by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := AddMonoidHom.ext fun _ ↦ by simp
        map_add' _ _ := AddMonoidHom.ext fun _ ↦ by simp [map_add, TensorProduct.add_tmul] }
      (fun c u v ↦ by simp [hsm, TensorProduct.smul_tmul])
  have hσ2_sm (a : K) (w : (K ⊗[F] Q) ⊗[K] (K ⊗[F] Q)) : σ2 (a • w) = σ a • σ2 w :=
    TensorProduct.inductionOn w (fun u v ↦ by
        change baseChangeSemilin F σ (a • u) ⊗ₜ[K] baseChangeSemilin F σ v = _; rw [hsm]; rfl)
      (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, smul_add, hx, hy])
  have hcomul_semilin (z : K ⊗[F] Q) :
      Coalgebra.comul (R := K) (baseChangeSemilin F σ z) = σ2 (Coalgebra.comul (R := K) z) :=
    TensorProduct.inductionOn z (fun a q ↦ by
        have h1s : σ2 (Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[F] q)) =
            Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[F] q) := by
          rw [TensorProduct.comul_tmul, show Coalgebra.comul (R := K) (1 : K) = 1 ⊗ₜ[K] 1 from rfl]
          exact TensorProduct.inductionOn (Coalgebra.comul (R := F) q) (fun q₁ q₂ ↦ by
              change (σ 1 ⊗ₜ[F] q₁) ⊗ₜ[K] (σ 1 ⊗ₜ[F] q₂) = (1 ⊗ₜ[F] q₁) ⊗ₜ[K] (1 ⊗ₜ[F] q₂)
              rw [map_one])
            (fun _ _ hx hy ↦ by rw [TensorProduct.tmul_add, map_add, map_add, hx, hy])
        have ha : (a ⊗ₜ[F] q : K ⊗[F] Q) = a • ((1 : K) ⊗ₜ[F] q) := by
          change a ⊗ₜ[F] q = (a * 1) ⊗ₜ[F] q; rw [mul_one]
        have hσa : baseChangeSemilin F σ (a ⊗ₜ[F] q) = σ a • ((1 : K) ⊗ₜ[F] q) := by
          change σ a ⊗ₜ[F] q = (σ a * 1) ⊗ₜ[F] q; rw [mul_one]
        rw [hσa, map_smul, ha, map_smul, hσ2_sm, h1s])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy])
  have hcounit_semilin (z : K ⊗[F] Q) :
      Coalgebra.counit (R := K) (baseChangeSemilin F σ z) = σ (Coalgebra.counit (R := K) z) :=
    TensorProduct.inductionOn z (fun a q ↦ by
        change Coalgebra.counit (R := K) (σ a ⊗ₜ[F] q) = _
        rw [TensorProduct.counit_tmul, TensorProduct.counit_tmul]
        change Coalgebra.counit (R := F) q • σ a = σ (Coalgebra.counit (R := F) q • a)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy])
  let z := e.symm (MonoidAlgebra.single χ 1)
  have hψz : ψ z = MonoidAlgebra.single χ 1 := e.apply_symm_apply _
  have hψcomul (w : K ⊗[F] Q) : Coalgebra.comul (R := K) (ψ w) =
      TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Coalgebra.comul (R := K) w) :=
    DFunLike.congr_fun ψ.map_comp_comul.symm w
  have hcz : Coalgebra.comul (R := K) z = z ⊗ₜ[K] z :=
    (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).injective <| by
      have hl : (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv)
          (Coalgebra.comul (R := K) z) =
          TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Coalgebra.comul (R := K) z) := rfl
      rw [hl, ← hψcomul, hψz, MonoidAlgebra.comul_single,
        show Coalgebra.comul (R := K) (1 : K) = 1 ⊗ₜ[K] 1 from rfl, TensorProduct.map_tmul,
        TensorProduct.congr_tmul]
      exact congrArg₂ (· ⊗ₜ[K] ·) hψz.symm hψz.symm
  have hez : Coalgebra.counit (R := K) z = 1 := by
    rw [← DFunLike.congr_fun ψ.counit_comp z, LinearMap.comp_apply,
      show ψ.toLinearMap z = MonoidAlgebra.single χ 1 from hψz, MonoidAlgebra.counit_single,
      Bialgebra.counit_one]
  have hcomulΦ : Coalgebra.comul (R := K) (ψ (baseChangeSemilin F σ z)) =
      ψ (baseChangeSemilin F σ z) ⊗ₜ[K] ψ (baseChangeSemilin F σ z) := by
    rw [hψcomul, hcomul_semilin, hcz]; rfl
  have hcounitΦ : Coalgebra.counit (R := K) (ψ (baseChangeSemilin F σ z)) = 1 := by
    have hc := DFunLike.congr_fun ψ.counit_comp (baseChangeSemilin F σ z)
    change Coalgebra.counit (R := K) (ψ (baseChangeSemilin F σ z)) = _ at hc
    rw [hc, hcounit_semilin, hez, map_one]
  obtain ⟨χ', hχ'⟩ := exists_eq_single_of_isGroupLike hcomulΦ hcounitΦ
  refine ⟨χ', hχ', fun χ'' hχ'' ↦ ?_⟩
  by_contra hne
  have := congrArg (fun f : MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)) ↦ f.coeff χ')
    (hχ''.symm.trans hχ')
  simp [MonoidAlgebra.coeff_single, hne] at this
/-- Semilinear Galois action on the character lattice of a geometric torus. -/
def charGalEquiv (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : K ≃ₐ[F] K) : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ) := by
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ
  let Φ (τ : K ≃ₐ[F] K) (y : MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))) :=
    e (baseChangeSemilin F τ (e.symm y))
  have hΦ_comp (σ₁ σ₂ : K ≃ₐ[F] K) (y) : Φ (σ₂.trans σ₁) y = Φ σ₁ (Φ σ₂ y) := by
    dsimp [Φ]; rw [e.symm_apply_apply]; congr 1
    exact TensorProduct.inductionOn (e.symm y) (fun _ _ ↦ rfl)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])
  have hΦ_refl (y) : Φ AlgEquiv.refl y = y := by
    dsimp [Φ]; have hid : baseChangeSemilin F (AlgEquiv.refl : K ≃ₐ[F] K) (e.symm y) = e.symm y :=
      TensorProduct.inductionOn (e.symm y) (fun _ _ ↦ rfl)
        (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂])
    rw [hid]; exact e.apply_symm_apply y
  have hΦ_mul (τ : K ≃ₐ[F] K) (y₁ y₂) : Φ τ (y₁ * y₂) = Φ τ y₁ * Φ τ y₂ := by
    dsimp [Φ]; rw [map_mul, map_mul, map_mul]
  let g (τ : K ≃ₐ[F] K) (χ : Multiplicative (Fin r →₀ ℤ)) : Multiplicative (Fin r →₀ ℤ) :=
    (exists_unique_charGalMap F ψ hψ τ χ).exists.choose
  have hg (τ χ) : Φ τ (MonoidAlgebra.single χ 1) = MonoidAlgebra.single (g τ χ) 1 :=
    (exists_unique_charGalMap F ψ hψ τ χ).exists.choose_spec
  have huniq (τ χ χ') (h : Φ τ (MonoidAlgebra.single χ 1) = MonoidAlgebra.single χ' 1) :
      g τ χ = χ' := ((exists_unique_charGalMap F ψ hψ τ χ).unique h (hg τ χ)).symm
  exact MulEquiv.toAdditive
    { toFun := g σ
      invFun := g σ.symm
      left_inv χ := (huniq AlgEquiv.refl χ (g σ.symm (g σ χ)) <| by
        have htr : σ.trans σ.symm = AlgEquiv.refl := AlgEquiv.self_trans_symm σ
        rw [← htr, hΦ_comp, hg, hg]).symm.trans (huniq AlgEquiv.refl χ χ (hΦ_refl _))
      right_inv χ := (huniq AlgEquiv.refl χ (g σ (g σ.symm χ)) <| by
        have htr : σ.symm.trans σ = AlgEquiv.refl := AlgEquiv.symm_trans_self σ
        rw [← htr, hΦ_comp, hg, hg]).symm.trans (huniq AlgEquiv.refl χ χ (hΦ_refl _))
      map_mul' χ₁ χ₂ := huniq σ (χ₁ * χ₂) (g σ χ₁ * g σ χ₂) <| by
        have hs : (MonoidAlgebra.single (χ₁ * χ₂) (1 : K)) =
            MonoidAlgebra.single χ₁ 1 * MonoidAlgebra.single χ₂ 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hs, hΦ_mul, hg, hg, MonoidAlgebra.single_mul_single, one_mul] }
/-- Action of `charGalEquiv` on group-like basis characters. -/
lemma charGalEquiv_single (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : K ≃ₐ[F] K) (χ : Multiplicative (Fin r →₀ ℤ)) :
    ψ (baseChangeSemilin F σ ((AlgEquiv.ofBijective ψ.toAlgHom hψ).symm
      (MonoidAlgebra.single χ 1))) =
      MonoidAlgebra.single (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ) χ) 1 :=
  (exists_unique_charGalMap F ψ hψ σ χ).exists.choose_spec
/-- `charGalEquiv` sends `AlgEquiv.refl` to `AddEquiv.refl`. -/
lemma charGalEquiv_refl (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) :
    charGalEquiv F ψ hψ (AlgEquiv.refl : K ≃ₐ[F] K) = AddEquiv.refl _ := by
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ
  refine AddEquiv.ext fun a ↦ Multiplicative.ofAdd.injective <|
    (exists_unique_charGalMap F ψ hψ AlgEquiv.refl (Multiplicative.ofAdd a)).unique
      (charGalEquiv_single F ψ hψ AlgEquiv.refl _) ?_
  have hid : baseChangeSemilin F (AlgEquiv.refl : K ≃ₐ[F] K)
      (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd a) 1)) =
      e.symm (MonoidAlgebra.single (Multiplicative.ofAdd a) 1) :=
    TensorProduct.inductionOn (e.symm _) (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂])
  rw [hid]; exact e.apply_symm_apply _
/-- `charGalEquiv` respects composition of field automorphisms. -/
lemma charGalEquiv_trans (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ τ : K ≃ₐ[F] K) :
    charGalEquiv F ψ hψ (τ.trans σ) = (charGalEquiv F ψ hψ τ).trans (charGalEquiv F ψ hψ σ) := by
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ
  refine AddEquiv.ext fun a ↦ Multiplicative.ofAdd.injective ?_
  have h2 : baseChangeSemilin F (τ.trans σ)
      (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd a) 1)) =
      baseChangeSemilin F σ (e.symm (e (baseChangeSemilin F τ
        (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd a) 1))))) := by
    rw [e.symm_apply_apply]; exact TensorProduct.inductionOn (e.symm _) (fun _ _ ↦ rfl)
      (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
  refine (exists_unique_charGalMap F ψ hψ (τ.trans σ) (Multiplicative.ofAdd a)).unique
    (charGalEquiv_single F ψ hψ (τ.trans σ) _) ?_
  rw [h2, show e (baseChangeSemilin F τ _) = ψ (baseChangeSemilin F τ _) from rfl,
    charGalEquiv_single, charGalEquiv_single]; rfl
/-- Coefficient equivariance of `charGalEquiv` under `MonoidAlgebra.coeffEquiv`. -/
lemma charGalEquiv_coeff (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {Q : Type*} [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (K ⊗[F] Q) →ₐc[K] MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : K ≃ₐ[F] K)
    (c : K) (x : Q) (χ : Multiplicative (Fin r →₀ ℤ)) :
    MonoidAlgebra.coeffEquiv (ψ (σ c ⊗ₜ[F] x))
        (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ) χ) =
      σ (MonoidAlgebra.coeffEquiv (ψ (c ⊗ₜ[F] x)) χ) := by
  classical
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ; have hsm (a : K) (z : K ⊗[F] Q) :
      baseChangeSemilin F σ (a • z) = σ a • baseChangeSemilin F σ z := TensorProduct.inductionOn z
      (fun b q ↦ by change σ (a * b) ⊗ₜ[F] q = (σ a * σ b) ⊗ₜ[F] q; rw [map_mul])
      (fun _ _ hu hv ↦ by rw [smul_add, map_add, map_add, smul_add, hu, hv])
  set y := ψ (c ⊗ₜ[F] x)
  have hxy : ψ (σ c ⊗ₜ[F] x) = ψ (baseChangeSemilin F σ (e.symm y)) := by
    rw [show e.symm y = c ⊗ₜ[F] x from e.symm_apply_apply _]; rfl
  have hy : y = ∑ b ∈ y.coeff.support, y.coeff b • MonoidAlgebra.single b 1 :=
    MonoidAlgebra.ext <| Finsupp.ext fun b ↦ by
      change y.coeff b = (∑ d ∈ y.coeff.support, y.coeff d • MonoidAlgebra.single d (1 : K)).coeff b
      simp_rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hb : b ∈ y.coeff.support
      · rw [Finset.sum_eq_single b (fun d _ hd ↦ ite_eq_right hd) (fun h' ↦ (h' hb).elim),
          ite_eq_left rfl]
      · rw [Finsupp.notMem_support_iff.mp hb, Finset.sum_eq_zero]
        exact fun d hd ↦ ite_eq_right fun h' : d = b ↦ hb (h' ▸ hd)
  have hterm (b : Multiplicative (Fin r →₀ ℤ)) (a : K) :
      ψ (baseChangeSemilin F σ (e.symm (a • MonoidAlgebra.single b 1))) =
        MonoidAlgebra.single (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ) b) (σ a) := by
    have h1 : e.symm (a • MonoidAlgebra.single b 1) = a • e.symm (MonoidAlgebra.single b 1) :=
      map_smul e.symm a _
    have h2 : ψ (σ a • baseChangeSemilin F σ (e.symm (MonoidAlgebra.single b 1))) =
        σ a • ψ (baseChangeSemilin F σ (e.symm (MonoidAlgebra.single b 1))) := map_smul ψ _ _
    rw [h1, hsm, h2, charGalEquiv_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hxy]; conv_lhs => rw [hy]; simp only [map_sum, hterm]
  change (∑ b ∈ y.coeff.support, MonoidAlgebra.single
      (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ) b) (σ (y.coeff b))).coeff
      (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ) χ) = σ (y.coeff χ)
  rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply,
    (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ σ)).injective.eq_iff]
  by_cases hχ : χ ∈ y.coeff.support
  · rw [Finset.sum_eq_single χ (fun b _ hb ↦ ite_eq_right hb) (fun h ↦ (h hχ).elim),
      ite_eq_left rfl]
  · rw [show y.coeff χ = 0 from Finsupp.notMem_support_iff.mp hχ, map_zero, Finset.sum_eq_zero]
    exact fun b hb ↦ ite_eq_right fun h : b = χ ↦ hχ (h ▸ hb)
/-- Every finite subset of `AlgebraicClosure F` is fixed by an open normal subgroup. -/
lemma exists_openNormalSubgroup_fixing_finset (F : Type) [Field F]
    (S : Finset (SeparableClosure F)) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup F), ∀ a ∈ S, ∀ σ ∈ V, σ a = a := by
  classical
  have hone (a : SeparableClosure F) :
      ∃ U : OpenSubgroup (AbsoluteGaloisGroup F), ∀ σ ∈ U, σ a = a := by
    by_cases ha : a = 0
    · exact ⟨⊤, fun _ _ ↦ by simp [ha]⟩
    · let u := unitsCoeffEquivUnitsFormation F (Additive.ofMul (Units.mk0 a ha))
      let _ := (unitsFormation F).obj.distribMulAction
      have ho : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) u :
          Set (AbsoluteGaloisGroup F)) := by
        rw [(unitsFormation F).obj.coe_stabilizer]
        exact (unitsFormation F).property.stabilizer_isOpen u
      refine ⟨⟨MulAction.stabilizer (AbsoluteGaloisGroup F) u, ho⟩, fun σ hσ ↦ ?_⟩
      have h := (unitsCoeffEquivUnitsFormation_smul F σ (Additive.ofMul (Units.mk0 a ha))).trans hσ
      exact congrArg Units.val (Additive.toMul.injective
        ((unitsCoeffEquivUnitsFormation F).injective h))
  choose U hU using hone
  let Wsub : Subgroup (AbsoluteGaloisGroup F) := ⨅ a ∈ S, (U a).toSubgroup
  have hWset : (Wsub : Set (AbsoluteGaloisGroup F)) =
      ⋂ a ∈ (S : Set (SeparableClosure F)), ((U a).toSubgroup : Set (AbsoluteGaloisGroup F)) := by
    ext σ; simp [Wsub]
  have hWopen : IsOpen (Wsub : Set (AbsoluteGaloisGroup F)) := by
    rw [hWset]; exact S.finite_toSet.isOpen_biInter fun a _ ↦ (U a).isOpen
  let W : OpenSubgroup (AbsoluteGaloisGroup F) := ⟨Wsub, hWopen⟩
  have : DiscreteTopology (AbsoluteGaloisGroup F ⧸ W.toSubgroup) :=
    discreteTopology_iff_forall_isOpen.mpr fun s ↦ isOpen_coinduced.mpr <| by
      have hpre : (QuotientGroup.mk : AbsoluteGaloisGroup F →
          AbsoluteGaloisGroup F ⧸ W.toSubgroup) ⁻¹' s =
          ⋃ g ∈ (QuotientGroup.mk ⁻¹' s), (g * ·) '' (W : Set (AbsoluteGaloisGroup F)) := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
        refine ⟨fun hx ↦ ⟨x, hx, 1, W.one_mem, mul_one x⟩, ?_⟩
        rintro ⟨g, hg, w, hw, rfl⟩
        rwa [show (QuotientGroup.mk (g * w) : AbsoluteGaloisGroup F ⧸ W.toSubgroup) =
          QuotientGroup.mk g from QuotientGroup.eq.mpr (by simpa using hw)]
      change IsOpen ((QuotientGroup.mk : AbsoluteGaloisGroup F →
        AbsoluteGaloisGroup F ⧸ W.toSubgroup) ⁻¹' s)
      rw [hpre]; exact isOpen_biUnion fun g _ ↦ (Homeomorph.mulLeft g).isOpenMap _ W.isOpen
  have : Finite (AbsoluteGaloisGroup F ⧸ W.toSubgroup) :=
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have : W.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨{ toSubgroup := W.toSubgroup.normalCore
           isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
             (W.normalCore_isClosed W.isClosed) },
    fun a ha σ hσ ↦ hU a σ ((Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (W.normalCore_le hσ) a))
      ha)⟩
/-- Canonical `F`-algebra equivalence `SeparableClosure F ≃ₐ[F] AlgebraicClosure F` in char 0. -/
@[expose] def sepClosureEquivAlgClosure (F : Type) [Field F] [CharZero F] :
    SeparableClosure F ≃ₐ[F] AlgebraicClosure F :=
  IsAlgClosure.equiv F (SeparableClosure F) (AlgebraicClosure F)
/-- Canonical action of `AbsoluteGaloisGroup F` on `AlgebraicClosure F` in char 0. -/
@[expose] def galToAlgClosure (F : Type) [Field F] [CharZero F] (σ : AbsoluteGaloisGroup F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
  (sepClosureEquivAlgClosure F).symm.trans (σ.trans (sepClosureEquivAlgClosure F))
/-- `galToAlgClosure` maps `1` to `AlgEquiv.refl`. -/
lemma galToAlgClosure_one (F : Type) [Field F] [CharZero F] :
    galToAlgClosure F 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ (sepClosureEquivAlgClosure F).apply_symm_apply x
/-- `galToAlgClosure` maps products to reversed `AlgEquiv.trans`. -/
lemma galToAlgClosure_mul (F : Type) [Field F] [CharZero F] (σ τ : AbsoluteGaloisGroup F) :
    galToAlgClosure F (σ * τ) = (galToAlgClosure F τ).trans (galToAlgClosure F σ) :=
  AlgEquiv.ext fun x ↦ by
    dsimp [galToAlgClosure]; rw [(sepClosureEquivAlgClosure F).symm_apply_apply]
private lemma galToAlgClosure_inv (F : Type) [Field F] [CharZero F] (σ : AbsoluteGaloisGroup F) :
    galToAlgClosure F σ⁻¹ = (galToAlgClosure F σ).symm :=
  AlgEquiv.ext fun x ↦ (galToAlgClosure F σ).injective <| by
    simpa [galToAlgClosure_one] using (AlgEquiv.congr_fun (galToAlgClosure_mul F σ σ⁻¹) x).symm
/-- Galois action on `AlgebraicClosure F`-points of an `F`-Hopf algebra. -/
@[expose] def galActPoint (F : Type) [Field F] [CharZero F] {A : Type} [CommRing A]
    [HopfAlgebra F A] (σ : AbsoluteGaloisGroup F) :
    HopfAlgebra.points (R := F) (H := A) (CommAlgCat.of F (AlgebraicClosure F)) →*
      HopfAlgebra.points (R := F) (H := A) (CommAlgCat.of F (AlgebraicClosure F)) :=
  AlgHom.mapValue (galToAlgClosure F σ).toAlgHom
/-- Multiplicativity of `galActPoint` in the Galois element. -/
lemma galActPoint_mul_gal (F : Type) [Field F] [CharZero F] {A : Type} [CommRing A]
    [HopfAlgebra F A] (σ τ : AbsoluteGaloisGroup F)
    (p : HopfAlgebra.points (R := F) (H := A) (CommAlgCat.of F (AlgebraicClosure F))) :
    galActPoint F (σ * τ) p = galActPoint F σ (galActPoint F τ p) :=
  WithConv.ofConv_injective <| AlgHom.ext fun a ↦ by
    simp only [galActPoint, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    change galToAlgClosure F (σ * τ) (p.ofConv a) =
      galToAlgClosure F σ (galToAlgClosure F τ (p.ofConv a))
    rw [galToAlgClosure_mul]; rfl
/-- Rational local points are fixed by `galActPoint`. -/
lemma galActPoint_geomInclusion (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F])
    (σ : AbsoluteGaloisGroup F) (γ : LocalPoints F G) :
    galActPoint F σ (geomPointsInclusion F G γ) = geomPointsInclusion F G γ :=
  WithConv.ofConv_injective <| AlgHom.ext fun a ↦ by
    simp only [galActPoint, geomPointsInclusion_def, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    exact (galToAlgClosure F σ).commutes ((genericFiberPointEquiv F G γ).ofConv a)
/-- Scalar extension of a geometric torus point to `K ⊗_F Q`. -/
@[expose] def extTorusPoint (F : Type) [Field F] {Q : Type} [CommRing Q] [HopfAlgebra F Q]
    (t : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F))) :
    (AlgebraicClosure F ⊗[F] Q) →ₐ[AlgebraicClosure F] AlgebraicClosure F :=
  Algebra.TensorProduct.lift (AlgHom.id (AlgebraicClosure F) (AlgebraicClosure F))
    { t.ofConv.toRingHom with commutes' := t.ofConv.commutes' } (fun _ _ ↦ Commute.all _ _)
/-- Character evaluation of a geometric torus point on `X^*(T)`. -/
@[expose] def torusPointCharEval (F : Type) [Field F] {Q : Type} [CommRing Q] [HopfAlgebra F Q]
    {r : ℕ} (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ)
    (t : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F))) :
    Multiplicative (Fin r →₀ ℤ) →* (AlgebraicClosure F)ˣ :=
  let ev := (extTorusPoint F t).comp (AlgEquiv.ofBijective ψ.toAlgHom hψ).symm.toAlgHom
  { toFun χ :=
      { val := ev (MonoidAlgebra.single χ 1)
        inv := ev (MonoidAlgebra.single χ⁻¹ 1)
        val_inv := by
          rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
          exact map_one ev
        inv_val := by
          rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
          exact map_one ev }
    map_one' := Units.ext (by
      change ev (MonoidAlgebra.single 1 1) = 1; rw [← MonoidAlgebra.one_def]; exact map_one ev)
    map_mul' χ₁ χ₂ := Units.ext <| by
      change ev (MonoidAlgebra.single (χ₁ * χ₂) 1) = _
      rw [show MonoidAlgebra.single (χ₁ * χ₂) (1 : AlgebraicClosure F) =
        MonoidAlgebra.single χ₁ 1 * MonoidAlgebra.single χ₂ 1 by
        rw [MonoidAlgebra.single_mul_single, one_mul], map_mul]; rfl }
/-- Character evaluation turns convolution multiplication into multiplication in `F̄ˣ`. -/
lemma torusPointCharEval_mul (F : Type) [Field F] {Q : Type} [CommRing Q] [HopfAlgebra F Q]
    {r : ℕ} (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ)
    (t₁ t₂ : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F)))
    (χ : Multiplicative (Fin r →₀ ℤ)) :
    torusPointCharEval F ψ hψ (t₁ * t₂) χ =
      torusPointCharEval F ψ hψ t₁ χ * torusPointCharEval F ψ hψ t₂ χ := by
  let K := AlgebraicClosure F; let e := AlgEquiv.ofBijective ψ.toAlgHom hψ
  let z := e.symm (MonoidAlgebra.single χ 1); have hcz : Coalgebra.comul (R := K) z = z ⊗ₜ[K] z :=
    (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).injective <| by
      have hl : (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv)
          (Coalgebra.comul (R := K) z) =
          TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Coalgebra.comul (R := K) z) := rfl
      have hψz : ψ z = MonoidAlgebra.single χ 1 := e.apply_symm_apply _
      have hψc : Coalgebra.comul (R := K) (ψ z) =
          TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Coalgebra.comul (R := K) z) :=
        DFunLike.congr_fun ψ.map_comp_comul.symm z
      rw [hl, ← hψc, hψz, MonoidAlgebra.comul_single,
        show Coalgebra.comul (R := K) (1 : K) = 1 ⊗ₜ[K] 1 from rfl, TensorProduct.map_tmul,
        TensorProduct.congr_tmul]
      exact congrArg₂ (· ⊗ₜ[K] ·) hψz.symm hψz.symm
  have hmul (w : K ⊗[F] Q) : extTorusPoint F (t₁ * t₂) w =
      LinearMap.mul' K K (TensorProduct.map (extTorusPoint F t₁).toLinearMap
        (extTorusPoint F t₂).toLinearMap (Coalgebra.comul (R := K) w)) :=
    TensorProduct.inductionOn w (fun a q ↦ by
        rw [TensorProduct.comul_tmul, show Coalgebra.comul (R := K) a = 1 ⊗ₜ[K] a from rfl]
        change a * (t₁ * t₂).ofConv q = _; rw [AlgHom.convMul_apply]
        exact TensorProduct.inductionOn (Coalgebra.comul (R := F) q) (fun q₁ q₂ ↦ by
            change a * (t₁.ofConv q₁ * t₂.ofConv q₂) = (1 * t₁.ofConv q₁) * (a * t₂.ofConv q₂)
            ring)
          (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, mul_add, h₁, h₂]))
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  apply Units.ext; change extTorusPoint F (t₁ * t₂) z = extTorusPoint F t₁ z * extTorusPoint F t₂ z
  rw [hmul z, hcz]; rfl
/-- Galois equivariance of `torusPointCharEval` against `charGalEquiv`. -/
lemma torusPointCharEval_gal (F : Type) [Field F] [CharZero F] {Q : Type}
    [CommRing Q] [HopfAlgebra F Q]
    {r : ℕ} (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : AbsoluteGaloisGroup F)
    (t : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F)))
    (χ : Multiplicative (Fin r →₀ ℤ)) :
    (torusPointCharEval F ψ hψ (galActPoint F σ t) χ : AlgebraicClosure F) =
      galToAlgClosure F σ (torusPointCharEval F ψ hψ t
        (AddEquiv.toMultiplicative (charGalEquiv F ψ hψ (galToAlgClosure F σ⁻¹)) χ)) := by
  let e := AlgEquiv.ofBijective ψ.toAlgHom hψ; have hrel (w : AlgebraicClosure F ⊗[F] Q) :
      extTorusPoint F (galActPoint F σ t) w =
        galToAlgClosure F σ (extTorusPoint F t (baseChangeSemilin F (galToAlgClosure F σ⁻¹) w)) :=
    TensorProduct.inductionOn w (fun a q ↦ by
        have hgt : (galActPoint F σ t).ofConv q = galToAlgClosure F σ (t.ofConv q) := by
          rw [galActPoint, AlgHom.mapValue_apply]; rfl
        change a * (galActPoint F σ t).ofConv q =
          galToAlgClosure F σ (galToAlgClosure F σ⁻¹ a * t.ofConv q)
        rw [hgt]; rw [map_mul, galToAlgClosure_inv, AlgEquiv.apply_symm_apply])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
  change extTorusPoint F (galActPoint F σ t) (e.symm (MonoidAlgebra.single χ 1)) = _; rw [hrel]
  refine congrArg (fun u ↦ galToAlgClosure F σ (extTorusPoint F t u)) (e.injective ?_)
  exact (charGalEquiv_single F ψ hψ (galToAlgClosure F σ⁻¹) χ).trans (e.apply_symm_apply _).symm
/-- Multiplicative coordinates in `(Fˢ)ˣ` of a geometric torus point. -/
@[expose] def torusPointCoord (F : Type) [Field F] [CharZero F] {Q : Type}
    [CommRing Q] [HopfAlgebra F Q] {r : ℕ}
    (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ)
    (t : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F)))
    (j : Fin r) : UnitsCoeff F :=
  Additive.ofMul <| Units.map (sepClosureEquivAlgClosure F).symm.toRingEquiv.toRingHom.toMonoidHom
    (torusPointCharEval F ψ hψ t (Multiplicative.ofAdd (Finsupp.single j 1)))
/-- `torusPointCoord` converts convolution products to coordinatewise products. -/
lemma torusPointCoord_mul (F : Type) [Field F] [CharZero F] {Q : Type}
    [CommRing Q] [HopfAlgebra F Q]
    {r : ℕ} (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ)
    (t₁ t₂ : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F)))
    (j : Fin r) :
    torusPointCoord F ψ hψ (t₁ * t₂) j =
      torusPointCoord F ψ hψ t₁ j + torusPointCoord F ψ hψ t₂ j := by
  change Additive.ofMul _ = Additive.ofMul _ + Additive.ofMul _
  rw [torusPointCharEval_mul, map_mul, ofMul_mul]
end CharacterGaloisAction
end AutomorphicForm
