module

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.TangentSpace
public import PaperLib.NumberTheory.Selmer.Cocycle
public import PaperLib.RepresentationTheory.GaloisDeformation.InfinitesimalLift

/-!
# Galois Deformation Schlessinger Instances and Adjoint Tangent Cohomology

Building on `CentralizerRigidity`, `TangentSpace`, `Selmer.Cocycle`, and `InfinitesimalLift`, this
module bridges Mazur's framed and unframed Galois deformation functors to the abstract Schlessinger
typeclasses in `TauCeti.Deformation`, constructs the adjoint representation module
`GaloisDeformation.AdjointModule` and its trace-zero submodule
`GaloisDeformation.tracelessAdjointSubmodule`, defines restriction and trace homomorphisms on
adjoint first cohomology, and proves Mazur's canonical $k$-linear tangent isomorphisms with adjoint
$1$-cocycles and first cohomology.

## Main declarations

* `GaloisDeformation.instIsPredeformationFunctorFramedDeformationFunctor`,
  `GaloisDeformation.instPreservesSurjectivePullbacksFramedDeformationFunctor`,
  `GaloisDeformation.instIsPredeformationFunctorDeformationFunctor`,
  `GaloisDeformation.instHasSurjectivePullbackLiftingDeformationFunctor`,
  `GaloisDeformation.instSatisfiesH2DeformationFunctor`,
  `GaloisDeformation.preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.satisfiesH4_deformationFunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.not_satisfiesH4_deformationFunctor_trivial`.
* `GaloisDeformation.AdjointModule`, `GaloisDeformation.tracelessAdjointSubmodule`,
  `GaloisDeformation.bot_lt_and_lt_top_tracelessAdjointSubmodule`,
  `GaloisDeformation.restrictAdjointCocycleLinearMap`,
  `GaloisDeformation.restrictAdjointH1LinearMap`,
  `GaloisDeformation.adjointH1TraceLinearMap`.
* `GaloisDeformation.framedTangentCohomologyLinearEquiv`,
  `GaloisDeformation.framedTangentCohomologyLinearEquiv_apply_fromResidueDualNumbers`,
  `GaloisDeformation.areStrictlyEquivalent_framedTangent_iff`,
  `GaloisDeformation.deformationTangentCohomologyLinearEquiv`,
  `GaloisDeformation.tangentLinearMap_restrictDeformationNatTrans_comp_deformationTangent`.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)

universe uG

namespace GaloisDeformation

/-! ### 1. Schlessinger instances on `framedDeformationFunctor` and `deformationFunctor` -/

section PullbackBridge
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

private theorem pullbackComparison_framedDeformationFunctor (ρ₀ : G →* GeneralLinearGroup n k)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    pullbackComparison (framedDeformationFunctor (Λ := Λ) ρ₀) f g hg =
      framedPullbackComparison ρ₀ f g hg := by funext z; ext <;> rfl

private theorem pullbackComparison_deformationFunctor (ρ₀ : G →* GeneralLinearGroup n k)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    pullbackComparison (deformationFunctor (Λ := Λ) ρ₀) f g hg =
      deformationPullbackComparison ρ₀ f g hg := by funext x; ext <;> rfl
end PullbackBridge

section SchlessingerInstances
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- `framedDeformationFunctor ρ₀` satisfies Schlessinger's Condition `(H_0)`. -/
instance instIsPredeformationFunctorFramedDeformationFunctor (ρ₀ : G →* GeneralLinearGroup n k) :
    IsPredeformationFunctor (framedDeformationFunctor (Λ := Λ) ρ₀) :=
  ⟨instNonemptyResidueFramedLift ρ₀, instSubsingletonResidueFramedLift ρ₀⟩

/-- `framedDeformationFunctor ρ₀` preserves surjective pullbacks (hence `(H_1)`, `(H_2)`, `(H_4)`).
-/
instance instPreservesSurjectivePullbacksFramedDeformationFunctor
    (ρ₀ : G →* GeneralLinearGroup n k) :
    PreservesSurjectivePullbacks (framedDeformationFunctor (Λ := Λ) ρ₀) :=
  ⟨fun f g hg ↦ pullbackComparison_framedDeformationFunctor ρ₀ f g hg ▸
    framedPullbackBijective ρ₀ f g hg⟩

/-- `deformationFunctor ρ₀` satisfies Schlessinger's Condition `(H_0)`. -/
instance instIsPredeformationFunctorDeformationFunctor (ρ₀ : G →* GeneralLinearGroup n k) :
    IsPredeformationFunctor (deformationFunctor (Λ := Λ) ρ₀) :=
  ⟨instNonemptyResidueDeformation ρ₀, instSubsingletonResidueDeformation ρ₀⟩

/-- `deformationFunctor ρ₀` unconditionally satisfies `HasSurjectivePullbackLifting`
(hence `(H_1)`). -/
instance instHasSurjectivePullbackLiftingDeformationFunctor (ρ₀ : G →* GeneralLinearGroup n k) :
    HasSurjectivePullbackLifting (deformationFunctor (Λ := Λ) ρ₀) :=
  ⟨fun f g hg ↦ pullbackComparison_deformationFunctor ρ₀ f g hg ▸
    deformationPullbackSurjective ρ₀ f g hg⟩

/-- `deformationFunctor ρ₀` unconditionally satisfies Condition `(H_2)`. -/
instance instSatisfiesH2DeformationFunctor (ρ₀ : G →* GeneralLinearGroup n k) :
    SatisfiesH2 (deformationFunctor (Λ := Λ) ρ₀) :=
  ⟨fun A' ↦ pullbackComparison_deformationFunctor (Λ := Λ) ρ₀ _ _ _ ▸
    deformationDualNumbersPullbackBijective ρ₀ A'⟩

/-- Under `HasScalarCentralizer ρ₀`, `deformationFunctor ρ₀` preserves all surjective pullbacks. -/
theorem preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀) :
    PreservesSurjectivePullbacks (deformationFunctor (Λ := Λ) ρ₀) :=
  ⟨fun f g hg ↦ pullbackComparison_deformationFunctor ρ₀ f g hg ▸
    deformationPullbackBijective_of_hasScalarCentralizer hρ₀ f g hg⟩

/-- Mazur's `(H_4)` theorem: under `HasScalarCentralizer ρ₀`, `deformationFunctor ρ₀` satisfies
Condition `(H_4)`. -/
theorem satisfiesH4_deformationFunctor_of_hasScalarCentralizer
    {ρ₀ : G →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀) :
    SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) := by
  let _ := preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀
  infer_instance
end SchlessingerInstances

/-- Over any field `k`, the unframed deformation functor of `1 : Multiplicative ℤ →* GL (Fin 2) k`
fails Condition `(H_4)`. -/
theorem not_satisfiesH4_deformationFunctor_trivial (k : Type*) [Field k] :
    ¬ SatisfiesH4
      (deformationFunctor (Λ := k) (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) k)) :=
  fun h ↦ not_injective_deformationPullbackComparison_trivial k <| by
    have hbij := h.bijective_self_smallExtension (ArtinLocalAlg.truncatedPolyCubeToDualNumbers k)
      (ArtinLocalAlg.isSmallExtension_truncatedPolyCubeToDualNumbers k)
    rw [pullbackComparison_deformationFunctor] at hbij
    exact hbij.1

/-! ### 2. Adjoint representation modules, trace-zero submodules, and cohomology restriction -/

/-- The adjoint $R$-module $\mathrm{Ad}(\rho_0)$ of $\rho_0 : G \to \mathrm{GL}_n(R)$ ($M_n(R)$
equipped with left conjugation $g \cdot X := \rho_0(g) X \rho_0(g)^{-1}$). -/
@[ext] structure AdjointModule {R : Type*} [CommRing R] {G : Type*} [Monoid G]
    {n : Type*} [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R) where
  /-- Construct an element of `AdjointModule ρ₀` from an $n \times n$ matrix. -/
  ofMatrix ::
  /-- The underlying matrix in $M_n(R)$. -/
  toMatrix : Matrix n n R

namespace AdjointModule
section Instances
variable {R : Type*} [CommRing R] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- Underlying matrix of `AdjointModule.ofMatrix X`. -/
@[simp] theorem toMatrix_ofMatrix {ρ₀ : G →* GeneralLinearGroup n R} (X : Matrix n n R) :
    (ofMatrix (ρ₀ := ρ₀) X).toMatrix = X := rfl

/-- Eta simplification for `AdjointModule`. -/
@[simp, grind =] theorem ofMatrix_toMatrix {ρ₀ : G →* GeneralLinearGroup n R}
    (x : AdjointModule ρ₀) : ofMatrix x.toMatrix = x := rfl

/-- Pointwise additive commutative group structure on `AdjointModule ρ₀`. -/
instance instAddCommGroup (ρ₀ : G →* GeneralLinearGroup n R) :
    AddCommGroup (AdjointModule ρ₀) where
  zero := ⟨0⟩
  add x y := ⟨x.toMatrix + y.toMatrix⟩
  neg x := ⟨-x.toMatrix⟩
  sub x y := ⟨x.toMatrix - y.toMatrix⟩
  nsmul m x := ⟨m • x.toMatrix⟩
  zsmul m x := ⟨m • x.toMatrix⟩
  add_assoc _ _ _ := AdjointModule.ext (add_assoc _ _ _)
  zero_add _ := AdjointModule.ext (zero_add _)
  add_zero _ := AdjointModule.ext (add_zero _)
  nsmul_zero _ := AdjointModule.ext (zero_smul ℕ _)
  nsmul_succ _ _ := AdjointModule.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := AdjointModule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AdjointModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := AdjointModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AdjointModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := AdjointModule.ext (neg_add_cancel _)
  add_comm _ _ := AdjointModule.ext (add_comm _ _)

/-- Entrywise $R$-module structure on `AdjointModule ρ₀`. -/
instance instModule (ρ₀ : G →* GeneralLinearGroup n R) :
    Module R (AdjointModule ρ₀) where
  smul c x := ⟨c • x.toMatrix⟩
  one_smul _ := AdjointModule.ext (one_smul R _)
  mul_smul _ _ _ := AdjointModule.ext (mul_smul _ _ _)
  smul_zero _ := AdjointModule.ext (smul_zero _)
  smul_add _ _ _ := AdjointModule.ext (smul_add _ _ _)
  add_smul _ _ _ := AdjointModule.ext (add_smul _ _ _)
  zero_smul _ := AdjointModule.ext (zero_smul R _)

/-- Distributive left conjugation action $g \cdot X = \rho_0(g) X \rho_0(g)^{-1}$ of `G`. -/
instance instDistribMulAction (ρ₀ : G →* GeneralLinearGroup n R) :
    DistribMulAction G (AdjointModule ρ₀) where
  smul g x := ⟨(ρ₀ g).val * x.toMatrix * (ρ₀ g)⁻¹.val⟩
  one_smul x := AdjointModule.ext <| by
    change (ρ₀ 1).val * x.toMatrix * (ρ₀ 1)⁻¹.val = x.toMatrix; simp
  mul_smul g h x := AdjointModule.ext <| by
    change (ρ₀ (g * h)).val * x.toMatrix * (ρ₀ (g * h))⁻¹.val =
      (ρ₀ g).val * ((ρ₀ h).val * x.toMatrix * (ρ₀ h)⁻¹.val) * (ρ₀ g)⁻¹.val
    rw [map_mul, mul_inv_rev]; simp [Matrix.mul_assoc]
  smul_zero g := AdjointModule.ext <| by change (ρ₀ g).val * 0 * (ρ₀ g)⁻¹.val = 0; simp
  smul_add g x y := AdjointModule.ext <| by
    change (ρ₀ g).val * (x.toMatrix + y.toMatrix) * (ρ₀ g)⁻¹.val = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl

/-- The adjoint `G`-action on `AdjointModule ρ₀` commutes with `R`-scalar multiplication. -/
instance instSMulCommClass (ρ₀ : G →* GeneralLinearGroup n R) :
    SMulCommClass G R (AdjointModule ρ₀) :=
  ⟨fun g c x ↦ AdjointModule.ext <| by
    change (ρ₀ g).val * (c • x.toMatrix) * (ρ₀ g)⁻¹.val = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl⟩

section SimpAPI
variable {ρ₀ : G →* GeneralLinearGroup n R}

/-- Underlying matrix of `0 : AdjointModule ρ₀`. -/
@[simp, grind =] theorem toMatrix_zero : (0 : AdjointModule ρ₀).toMatrix = 0 := rfl

/-- Underlying matrix of `x + y` in `AdjointModule ρ₀`. -/
@[simp, grind =] theorem toMatrix_add (x y : AdjointModule ρ₀) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl

/-- Underlying matrix of `-x` in `AdjointModule ρ₀`. -/
@[simp, grind =] theorem toMatrix_neg (x : AdjointModule ρ₀) : (-x).toMatrix = -x.toMatrix := rfl

/-- Underlying matrix of `x - y` in `AdjointModule ρ₀`. -/
@[simp, grind =] theorem toMatrix_sub (x y : AdjointModule ρ₀) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl

/-- Underlying matrix of `m • x` (`m : ℤ`) in `AdjointModule ρ₀`. -/
@[simp, grind =] theorem toMatrix_zsmul (m : ℤ) (x : AdjointModule ρ₀) :
    (m • x).toMatrix = m • x.toMatrix := rfl

/-- Underlying matrix of `c • x` (`c : R`) in `AdjointModule ρ₀`. -/
theorem toMatrix_smul (c : R) (x : AdjointModule ρ₀) : (c • x).toMatrix = c • x.toMatrix := rfl

/-- Underlying matrix of `g • x` (`g : G`) in `AdjointModule ρ₀`. -/
theorem smul_toMatrix (g : G) (x : AdjointModule ρ₀) :
    (g • x).toMatrix = (ρ₀ g : Matrix n n R) * x.toMatrix * (↑(ρ₀ g)⁻¹ : Matrix n n R) := rfl

/-- Matrix trace as an $R$-linear functional `AdjointModule ρ₀ →ₗ[R] R`. -/
@[expose] def traceLinearMap (ρ₀ : G →* GeneralLinearGroup n R) : AdjointModule ρ₀ →ₗ[R] R where
  toFun x := x.toMatrix.trace
  map_add' x y := Matrix.trace_add x.toMatrix y.toMatrix
  map_smul' c x := Matrix.trace_smul c x.toMatrix

/-- Evaluation of `AdjointModule.traceLinearMap`. -/
@[simp, grind =] theorem traceLinearMap_apply (x : AdjointModule ρ₀) :
    traceLinearMap ρ₀ x = x.toMatrix.trace := rfl

/-- Conjugation by `ρ₀ g` preserves matrix trace on `AdjointModule ρ₀`. -/
@[simp] theorem trace_toMatrix_smul (g : G) (x : AdjointModule ρ₀) :
    (g • x).toMatrix.trace = x.toMatrix.trace := by
  rw [smul_toMatrix, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul (ρ₀ g),
    Matrix.one_mul]
end SimpAPI
end Instances
end AdjointModule

section TracelessAndRestriction
variable {R : Type*} [CommRing R] {G : Type uG} [Monoid G] {H : Type uG} [Monoid H]
  {K : Type uG} [Monoid K] {n : Type*} [DecidableEq n] [Fintype n]

/-- The trace-zero $R$-submodule $\mathrm{Ad}^0(\rho_0) = \ker(\mathrm{tr})$. -/
@[expose] def tracelessAdjointSubmodule (ρ₀ : G →* GeneralLinearGroup n R) :
    Submodule R (AdjointModule ρ₀) := LinearMap.ker (AdjointModule.traceLinearMap ρ₀)

/-- Membership in `tracelessAdjointSubmodule ρ₀` is equivalent to vanishing matrix trace. -/
@[simp, grind =] theorem mem_tracelessAdjointSubmodule_iff
    {ρ₀ : G →* GeneralLinearGroup n R} {x : AdjointModule ρ₀} :
    x ∈ tracelessAdjointSubmodule ρ₀ ↔ x.toMatrix.trace = 0 := Iff.rfl

/-- Induced distributive `G`-action on `tracelessAdjointSubmodule ρ₀`. -/
instance instDistribMulActionTracelessAdjointSubmodule
    (ρ₀ : G →* GeneralLinearGroup n R) :
    DistribMulAction G (tracelessAdjointSubmodule ρ₀) where
  smul g x := ⟨g • x.1, by
    rw [mem_tracelessAdjointSubmodule_iff, AdjointModule.trace_toMatrix_smul]; exact x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)

/-- Commutativity of the `G`-action and `R`-module structure on `tracelessAdjointSubmodule ρ₀`. -/
instance instSMulCommClassTracelessAdjointSubmodule (ρ₀ : G →* GeneralLinearGroup n R) :
    SMulCommClass G R (tracelessAdjointSubmodule ρ₀) :=
  ⟨fun g c x ↦ Subtype.ext (smul_comm g c x.1)⟩

/-- Restriction of adjoint $1$-cocycles along a monoid homomorphism $\iota : H \to^* G$. -/
@[expose] def restrictAdjointCocycleLinearMap (ρ₀ : G →* GeneralLinearGroup n R) (ι : H →* G) :
    NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀) →ₗ[R]
      NumberTheory.oneCocycleSubmodule R H (AdjointModule (ρ₀.comp ι)) where
  toFun z := ⟨fun h ↦ ⟨(z.1 (ι h)).toMatrix⟩, fun h₁ h₂ ↦ AdjointModule.ext <| by
    change (z.1 (ι (h₁ * h₂))).toMatrix = (z.1 (ι h₁)).toMatrix +
      (ρ₀ (ι h₁)).val * (z.1 (ι h₂)).toMatrix * (ρ₀ (ι h₁))⁻¹.val
    rw [map_mul]; exact congrArg AdjointModule.toMatrix (z.2 (ι h₁) (ι h₂))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ AdjointModule.ext rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ AdjointModule.ext rfl)

/-- Underlying matrix of a restricted adjoint $1$-cocycle at `h : H`. -/
@[simp, grind =] theorem toMatrix_restrictAdjointCocycleLinearMap_apply
    (ρ₀ : G →* GeneralLinearGroup n R) (ι : H →* G)
    (z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)) (h : H) :
    ((restrictAdjointCocycleLinearMap ρ₀ ι z).1 h).toMatrix = (z.1 (ι h)).toMatrix := rfl

/-- Restriction of adjoint $1$-cocycles along `MonoidHom.id G` is `LinearMap.id`. -/
@[simp] theorem restrictAdjointCocycleLinearMap_id (ρ₀ : G →* GeneralLinearGroup n R) :
    restrictAdjointCocycleLinearMap ρ₀ (MonoidHom.id G) = LinearMap.id := by
  ext z : 1; apply Subtype.ext; funext g; exact AdjointModule.ext rfl

/-- Contravariant functoriality of `restrictAdjointCocycleLinearMap` under composition. -/
@[simp] theorem restrictAdjointCocycleLinearMap_comp (ρ₀ : G →* GeneralLinearGroup n R)
    (ι : H →* G) (κ : K →* H) :
    restrictAdjointCocycleLinearMap ρ₀ (ι.comp κ) =
      (restrictAdjointCocycleLinearMap (ρ₀.comp ι) κ).comp
        (restrictAdjointCocycleLinearMap ρ₀ ι) := by
  ext z : 1; apply Subtype.ext; funext x; exact AdjointModule.ext rfl

private theorem firstCohomologyQuotKerEquiv_symm_mk (ρ₀ : G →* GeneralLinearGroup n R)
    (z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)) :
    ((NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm
      (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z) =
      (LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀))).mkQ z :=
  ((NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)).quotKerEquivOfSurjective
    NumberTheory.firstCohomologyLinearMk_surjective).symm_apply_eq.mpr rfl

private noncomputable def liftFirstCohomology {M : Type*} [AddCommGroup M] [Module R M]
    (ρ₀ : G →* GeneralLinearGroup n R)
    (f : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀) →ₗ[R] M)
    (hf : LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)) ≤
      LinearMap.ker f) :
    NumberTheory.FirstCohomology G (AdjointModule ρ₀) →ₗ[R] M :=
  (Submodule.liftQ _ f hf).comp
    ((NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm.toLinearMap

private theorem liftFirstCohomology_mk {M : Type*} [AddCommGroup M] [Module R M]
    (ρ₀ : G →* GeneralLinearGroup n R)
    (f : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀) →ₗ[R] M)
    (hf : LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)) ≤
      LinearMap.ker f)
    (z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)) :
    liftFirstCohomology ρ₀ f hf
      (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z) = f z := by
  change (Submodule.liftQ _ f hf)
    (((NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm
      (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z)) = f z
  rw [firstCohomologyQuotKerEquiv_symm_mk, Submodule.mkQ_apply, Submodule.liftQ_apply]

private theorem ker_firstCohomologyLinearMk_le_restrict (ρ₀ : G →* GeneralLinearGroup n R)
    (ι : H →* G) :
    LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)) ≤
      LinearMap.ker
        ((NumberTheory.firstCohomologyLinearMk R H (AdjointModule (ρ₀.comp ι))).comp
          (restrictAdjointCocycleLinearMap ρ₀ ι)) := fun z hz ↦ by
  obtain ⟨X, hX⟩ := NumberTheory.mem_oneCoboundarySubmodule_iff.mp <| Submodule.mem_comap.mp <|
    NumberTheory.ker_firstCohomologyLinearMk R G (AdjointModule ρ₀) ▸ hz
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
    NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
    NumberTheory.mem_oneCoboundarySubmodule_iff]
  exact ⟨⟨X.toMatrix⟩, funext fun h ↦ AdjointModule.ext <|
    congrArg (fun f : G → AdjointModule ρ₀ ↦ (f (ι h)).toMatrix) hX⟩

/-- Restriction homomorphism $\iota^* : H^1(G, \mathrm{Ad}(\rho_0)) \to_R
H^1(H, \mathrm{Ad}(\rho_0 \circ \iota))$ on first cohomology along $\iota : H \to^* G$. -/
noncomputable def restrictAdjointH1LinearMap (ρ₀ : G →* GeneralLinearGroup n R) (ι : H →* G) :
    NumberTheory.FirstCohomology G (AdjointModule ρ₀) →ₗ[R]
      NumberTheory.FirstCohomology H (AdjointModule (ρ₀.comp ι)) :=
  liftFirstCohomology ρ₀
    ((NumberTheory.firstCohomologyLinearMk R H (AdjointModule (ρ₀.comp ι))).comp
      (restrictAdjointCocycleLinearMap ρ₀ ι))
    (ker_firstCohomologyLinearMk_le_restrict ρ₀ ι)

/-- Evaluation of `restrictAdjointH1LinearMap` on a cocycle class `[z]`. -/
@[grind =] theorem restrictAdjointH1LinearMap_mk (ρ₀ : G →* GeneralLinearGroup n R)
    (ι : H →* G) (z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)) :
    restrictAdjointH1LinearMap ρ₀ ι
      (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z) =
      NumberTheory.firstCohomologyLinearMk R H (AdjointModule (ρ₀.comp ι))
        (restrictAdjointCocycleLinearMap ρ₀ ι z) :=
  liftFirstCohomology_mk ρ₀ _ (ker_firstCohomologyLinearMk_le_restrict ρ₀ ι) z

/-- Simp-normal evaluation of `restrictAdjointH1LinearMap` on `firstCohomologyMk`. -/
@[simp, grind =] theorem restrictAdjointH1LinearMap_firstCohomologyMk
    (ρ₀ : G →* GeneralLinearGroup n R) (ι : H →* G)
    (c : NumberTheory.oneCocycleAddSubgroup G (AdjointModule ρ₀)) :
    restrictAdjointH1LinearMap ρ₀ ι (NumberTheory.firstCohomologyMk G (AdjointModule ρ₀) c) =
      NumberTheory.firstCohomologyLinearMk R H (AdjointModule (ρ₀.comp ι))
        (restrictAdjointCocycleLinearMap ρ₀ ι ⟨c.1, c.2⟩) :=
  restrictAdjointH1LinearMap_mk ρ₀ ι ⟨c.1, c.2⟩

/-- Restriction on adjoint $H^1$ along `MonoidHom.id G` is `LinearMap.id`. -/
@[simp] theorem restrictAdjointH1LinearMap_id (ρ₀ : G →* GeneralLinearGroup n R) :
    restrictAdjointH1LinearMap ρ₀ (MonoidHom.id G) = LinearMap.id := by
  ext ξ; obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := R) (G := G) (M := AdjointModule ρ₀) ξ
  rw [restrictAdjointH1LinearMap_mk, restrictAdjointCocycleLinearMap_id]; rfl

/-- Contravariant functoriality of `restrictAdjointH1LinearMap` under composition. -/
@[simp] theorem restrictAdjointH1LinearMap_comp (ρ₀ : G →* GeneralLinearGroup n R)
    (ι : H →* G) (κ : K →* H) :
    restrictAdjointH1LinearMap ρ₀ (ι.comp κ) =
      (restrictAdjointH1LinearMap (ρ₀.comp ι) κ).comp (restrictAdjointH1LinearMap ρ₀ ι) := by
  ext ξ; obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := R) (G := G) (M := AdjointModule ρ₀) ξ
  rw [restrictAdjointH1LinearMap_mk, LinearMap.comp_apply, restrictAdjointH1LinearMap_mk,
    restrictAdjointH1LinearMap_mk, restrictAdjointCocycleLinearMap_comp, LinearMap.comp_apply]; rfl

private def adjointCocycleTraceLinearMap (ρ₀ : G →* GeneralLinearGroup n R) :
    NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀) →ₗ[R] (Additive G →+ R) where
  toFun z :=
    { toFun := fun g ↦ (z.1 (Additive.toMul g)).toMatrix.trace
      map_zero' := by
        change (z.1 (1 : G)).toMatrix.trace = 0
        rw [z.2.map_one, AdjointModule.toMatrix_zero, Matrix.trace_zero]
      map_add' := fun g h ↦ by
        change (z.1 (Additive.toMul g * Additive.toMul h)).toMatrix.trace = _
        rw [z.2 (Additive.toMul g) (Additive.toMul h), AdjointModule.toMatrix_add,
          Matrix.trace_add, AdjointModule.trace_toMatrix_smul] }
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ Matrix.trace_add _ _
  map_smul' c z := AddMonoidHom.ext fun g ↦ Matrix.trace_smul c (z.1 (Additive.toMul g)).toMatrix

private theorem ker_firstCohomologyLinearMk_le_trace (ρ₀ : G →* GeneralLinearGroup n R) :
    LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀)) ≤
      LinearMap.ker (adjointCocycleTraceLinearMap ρ₀) := fun z hz ↦ by
  obtain ⟨X, hX⟩ := NumberTheory.mem_oneCoboundarySubmodule_iff.mp <| Submodule.mem_comap.mp <|
    NumberTheory.ker_firstCohomologyLinearMk R G (AdjointModule ρ₀) ▸ hz
  rw [LinearMap.mem_ker]; refine AddMonoidHom.ext fun g ↦ ?_
  have hg : NumberTheory.principalOneCoboundary G X (Additive.toMul g) = z.1 (Additive.toMul g) :=
    congrFun hX (Additive.toMul g)
  change (z.1 (Additive.toMul g)).toMatrix.trace = 0
  rw [← hg, NumberTheory.principalOneCoboundary_apply, AdjointModule.toMatrix_sub,
    Matrix.trace_sub, AdjointModule.trace_toMatrix_smul, sub_self]

/-- The trace homomorphism $\mathrm{tr}_* : H^1(G, \mathrm{Ad}(\rho_0)) \to_R
\mathrm{Hom}_{\mathrm{Mon}}(G, (R, +))$ (`Additive G →+ R`) induced by matrix trace. -/
noncomputable def adjointH1TraceLinearMap (ρ₀ : G →* GeneralLinearGroup n R) :
    NumberTheory.FirstCohomology G (AdjointModule ρ₀) →ₗ[R] (Additive G →+ R) :=
  liftFirstCohomology ρ₀ (adjointCocycleTraceLinearMap ρ₀)
    (ker_firstCohomologyLinearMk_le_trace ρ₀)

/-- Evaluation of `adjointH1TraceLinearMap` on a cocycle class `[z]` at `g : Additive G`. -/
@[grind =] theorem adjointH1TraceLinearMap_mk_apply (ρ₀ : G →* GeneralLinearGroup n R)
    (z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)) (g : Additive G) :
    adjointH1TraceLinearMap ρ₀
      (NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z) g =
      (z.1 (Additive.toMul g)).toMatrix.trace :=
  congrArg (fun φ : Additive G →+ R ↦ φ g)
    (liftFirstCohomology_mk ρ₀ _ (ker_firstCohomologyLinearMk_le_trace ρ₀) z)

/-- Simp-normal evaluation of `adjointH1TraceLinearMap` on `firstCohomologyMk`. -/
@[simp, grind =] theorem adjointH1TraceLinearMap_firstCohomologyMk_apply
    (ρ₀ : G →* GeneralLinearGroup n R)
    (c : NumberTheory.oneCocycleAddSubgroup G (AdjointModule ρ₀)) (g : Additive G) :
    adjointH1TraceLinearMap ρ₀ (NumberTheory.firstCohomologyMk G (AdjointModule ρ₀) c) g =
      (c.1 (Additive.toMul g)).toMatrix.trace :=
  adjointH1TraceLinearMap_mk_apply ρ₀ ⟨c.1, c.2⟩ g

/-- A cocycle class `[z]` lies in `ker (adjointH1TraceLinearMap ρ₀)` iff `z(g)` has trace `0` for
every `g : G`. -/
@[grind =] theorem mem_ker_adjointH1TraceLinearMap_mk_iff
    (ρ₀ : G →* GeneralLinearGroup n R)
    {z : NumberTheory.oneCocycleSubmodule R G (AdjointModule ρ₀)} :
    NumberTheory.firstCohomologyLinearMk R G (AdjointModule ρ₀) z ∈
        LinearMap.ker (adjointH1TraceLinearMap ρ₀) ↔
      ∀ g : G, (z.1 g).toMatrix.trace = 0 := by
  rw [LinearMap.mem_ker, DFunLike.ext_iff]
  exact ⟨fun h g ↦ (adjointH1TraceLinearMap_mk_apply ρ₀ z (Additive.ofMul g)).symm.trans
      (h (Additive.ofMul g)),
    fun h g ↦ (adjointH1TraceLinearMap_mk_apply ρ₀ z g).trans (h (Additive.toMul g))⟩
end TracelessAndRestriction

/-- Over any field `k` and any representation `ρ₀ : G →* GL (Fin 2) k`, `tracelessAdjointSubmodule`
strictly contains `⊥` and is strictly contained in `⊤`. -/
theorem bot_lt_and_lt_top_tracelessAdjointSubmodule {k G : Type*} [Field k] [Monoid G]
    (ρ₀ : G →* GeneralLinearGroup (Fin 2) k) :
    ⊥ < tracelessAdjointSubmodule ρ₀ ∧ tracelessAdjointSubmodule ρ₀ < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_top_iff_ne_top.mpr fun h ↦ ?_⟩
  · let e₀₁ : AdjointModule ρ₀ := ⟨Matrix.single 0 1 1⟩
    have hmem : e₀₁ ∈ tracelessAdjointSubmodule ρ₀ := by
      rw [mem_tracelessAdjointSubmodule_iff, Matrix.trace_fin_two]; simp [e₀₁]
    rw [← h, Submodule.mem_bot] at hmem
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1)
      (congrArg AdjointModule.toMatrix hmem)
    simp [e₀₁] at h01
  · let e₀₀ : AdjointModule ρ₀ := ⟨Matrix.single 0 0 1⟩
    have hmem : e₀₀ ∈ tracelessAdjointSubmodule ρ₀ := by rw [h]; trivial
    rw [mem_tracelessAdjointSubmodule_iff, Matrix.trace_fin_two] at hmem; simp [e₀₀] at hmem

/-! ### 3. Mazur's tangent isomorphism with adjoint cohomology -/

section TangentCohomologyIso
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {H : Type uG} [Monoid H] {n : Type*} [DecidableEq n] [Fintype n]

private theorem dualNumbers_augmentation_toRingHom :
    ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k) =
      (TrivSqZeroExt.fstHom k k k).toRingHom :=
  congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_dualNumbers (Λ := Λ) (k := k))

/-- Every `z : oneCocycleSubmodule k G (AdjointModule ρ₀)` satisfies
`GeneralLinearGroup.IsAdjointCocycle` on underlying matrices. -/
theorem isAdjointCocycle_of_mem_oneCocycleSubmodule {ρ₀ : G →* GeneralLinearGroup n k}
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    GeneralLinearGroup.IsAdjointCocycle ρ₀ (fun g ↦ (z.1 g).toMatrix) :=
  fun g h ↦ congrArg AdjointModule.toMatrix (z.2 g h)

private theorem isInfinitesimalLift_framedLift_dualNumbers {ρ₀ : G →* GeneralLinearGroup n k}
    (ρ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)) :
    GeneralLinearGroup.IsInfinitesimalLift ρ₀ ρ.hom :=
  GeneralLinearGroup.isInfinitesimalLift_iff.mpr fun g ↦ by
    have haug := ρ.augmentation_map g
    rwa [dualNumbers_augmentation_toRingHom (Λ := Λ) (k := k)] at haug

private def framedDualLiftOfCocycle (ρ₀ : G →* GeneralLinearGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) where
  hom := GeneralLinearGroup.infinitesimalLiftOfCocycle
    (isAdjointCocycle_of_mem_oneCocycleSubmodule z)
  augmentation_map g := by
    rw [dualNumbers_augmentation_toRingHom (Λ := Λ) (k := k)]
    exact GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply _ g

private theorem fst_infinitesimalLiftOfCocycle_apply {ρ₀ : G →* GeneralLinearGroup n k}
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) (g : G) (i j : n) :
    ((GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule z) g).val i j).fst = (ρ₀ g).val i j :=
  congrArg (fun M : GeneralLinearGroup n k ↦ M.val i j)
    (GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply _ g)

private theorem snd_infinitesimalLiftOfCocycle_apply {ρ₀ : G →* GeneralLinearGroup n k}
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) (g : G) (i j : n) :
    ((GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule z) g).val i j).snd =
      ((z.1 g).toMatrix * (ρ₀ g).val) i j := by
  change ((((1 : Matrix n n k[ε]) + (z.1 g).toMatrix.map (inr : k → k[ε])) *
      (ρ₀ g).val.map (inl : k → k[ε])) i j).snd = _
  rw [add_mul, one_mul, Matrix.add_apply, snd_add, Matrix.map_apply, snd_inl, zero_add,
    Matrix.mul_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

private def cocycleOfFramedDualLift (ρ₀ : G →* GeneralLinearGroup n k)
    (ρ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)) :
    NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀) :=
  ⟨fun g ↦ ⟨GeneralLinearGroup.adjointCocycleOfLift ρ₀ ρ.hom g⟩, fun g h ↦
    AdjointModule.ext <| GeneralLinearGroup.isAdjointCocycle_adjointCocycleOfLift
      (isInfinitesimalLift_framedLift_dualNumbers ρ) g h⟩

/-- **Mazur's framed tangent isomorphism**: canonical $k$-linear isomorphism
$Z^1(G, \mathrm{Ad}(\rho_0)) \simeq_k t_{\mathrm{Lift}_{\rho_0}}$ sending $z$ to
$g \mapsto (I_n + \varepsilon z(g)) \iota_0(\rho_0(g))$ and intertwining Schlessinger's
intrinsic dual-number operations with pointwise operations on $1$-cocycles. -/
noncomputable def framedTangentCohomologyLinearEquiv (ρ₀ : G →* GeneralLinearGroup n k) :
    NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀) ≃ₗ[k]
      TangentSpace (framedDeformationFunctor (Λ := Λ) ρ₀) where
  toFun z := ⟨framedDualLiftOfCocycle (Λ := Λ) ρ₀ z⟩
  invFun v := cocycleOfFramedDualLift (Λ := Λ) ρ₀ v.val
  map_add' z₁ z₂ := by
    apply TangentSpace.ext; rw [TangentSpace.toDualNumbers_add]
    let F := framedDeformationFunctor (Λ := Λ) ρ₀
    let D := ArtinLocalAlg.dualNumbers Λ k
    let ρ₁ := framedDualLiftOfCocycle (Λ := Λ) ρ₀ z₁
    let ρ₂ := framedDualLiftOfCocycle (Λ := Λ) ρ₀ z₂
    let w : FramedLift ρ₀ (ArtinLocalAlg.dualNumbersPullback Λ k) :=
      (dualNumbersPairEquiv F D).symm (ρ₁, ρ₂)
    have hw1 := map_pullbackFst_dualNumbersPairEquiv_symm F D (ρ₁, ρ₂)
    have hw2 := map_pullbackSnd_dualNumbersPairEquiv_symm F D (ρ₁, ρ₂)
    change framedDualLiftOfCocycle (Λ := Λ) ρ₀ (z₁ + z₂) =
      FramedLift.map (ArtinLocalAlg.addDualNumbers Λ k) w
    apply FramedLift.ext; ext g i j
    let xpb : (ArtinLocalAlg.dualNumbersPullback Λ k).obj.left := (w.hom g).val i j
    have hmap1 : (((FramedLift.map (ArtinLocalAlg.dualNumbersPullbackFst Λ k) w).hom g).val i j :
        k[ε]) = (xpb.1.1 : k[ε]) := by
      rw [FramedLift.map_hom_apply]; exact ArtinLocalAlg.dualNumbersPullbackFst_hom_left_hom_apply _
    have hmap2 : (((FramedLift.map (ArtinLocalAlg.dualNumbersPullbackSnd Λ k) w).hom g).val i j :
        k[ε]) = (xpb.1.2 : k[ε]) := by
      rw [FramedLift.map_hom_apply]; exact ArtinLocalAlg.dualNumbersPullbackSnd_hom_left_hom_apply _
    have h1 : (xpb.1.1 : k[ε]) = ((ρ₁.hom g).val i j : k[ε]) :=
      hmap1.symm.trans (congrArg (fun ρ : FramedLift ρ₀ D ↦ ((ρ.hom g).val i j : k[ε])) hw1)
    have h2 : (xpb.1.2 : k[ε]) = ((ρ₂.hom g).val i j : k[ε]) :=
      hmap2.symm.trans (congrArg (fun ρ : FramedLift ρ₀ D ↦ ((ρ.hom g).val i j : k[ε])) hw2)
    have hadd : (((FramedLift.map (ArtinLocalAlg.addDualNumbers Λ k) w).hom g).val i j : k[ε]) =
        ((ArtinLocalAlg.addDualNumbers Λ k).hom.left.hom xpb : k[ε]) := by
      rw [FramedLift.map_hom_apply]; rfl
    rw [hadd, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, h1, h2]
    change ((GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule (z₁ + z₂)) g).val i j : k[ε]) = _
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_infinitesimalLiftOfCocycle_apply, fst_add, fst_inl, fst_inr, add_zero]
      exact (fst_infinitesimalLiftOfCocycle_apply z₁ g i j).symm
    · rw [snd_infinitesimalLiftOfCocycle_apply, snd_add, snd_inl, snd_inr, zero_add]
      change (((z₁.1 g).toMatrix + (z₂.1 g).toMatrix) * (ρ₀ g).val) i j = _
      rw [Matrix.add_mul, Matrix.add_apply]
      exact congrArg₂ (· + ·) (snd_infinitesimalLiftOfCocycle_apply z₁ g i j).symm
        (snd_infinitesimalLiftOfCocycle_apply z₂ g i j).symm
  map_smul' c z := by
    rw [RingHom.id_apply]; apply TangentSpace.ext; rw [TangentSpace.smul_val]
    change framedDualLiftOfCocycle (Λ := Λ) ρ₀ (c • z) =
      FramedLift.map (ArtinLocalAlg.scaleDualNumbers Λ c) (framedDualLiftOfCocycle (Λ := Λ) ρ₀ z)
    apply FramedLift.ext; ext g i j
    let xd : (ArtinLocalAlg.dualNumbers Λ k).obj.left :=
      ((framedDualLiftOfCocycle (Λ := Λ) ρ₀ z).hom g).val i j
    have hsc : (((FramedLift.map (ArtinLocalAlg.scaleDualNumbers Λ c)
        (framedDualLiftOfCocycle (Λ := Λ) ρ₀ z)).hom g).val i j : k[ε]) =
        ((ArtinLocalAlg.scaleDualNumbers Λ c).hom.left.hom xd : k[ε]) := by
      rw [FramedLift.map_hom_apply]; rfl
    rw [hsc, ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    change ((GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule (c • z)) g).val i j : k[ε]) = _
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_infinitesimalLiftOfCocycle_apply, fst_add, fst_inl, fst_inr, add_zero]
      exact (fst_infinitesimalLiftOfCocycle_apply z g i j).symm
    · rw [snd_infinitesimalLiftOfCocycle_apply, snd_add, snd_inl, snd_inr, zero_add]
      change ((c • (z.1 g).toMatrix) * (ρ₀ g).val) i j = c * (xd : k[ε]).snd
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (snd_infinitesimalLiftOfCocycle_apply z g i j).symm
  left_inv z := Subtype.ext <| funext fun g ↦ AdjointModule.ext <|
    congrFun (GeneralLinearGroup.adjointCocycleOfLift_infinitesimalLiftOfCocycle
      (isAdjointCocycle_of_mem_oneCocycleSubmodule z)) g
  right_inv v := by
    apply TangentSpace.ext
    let ρ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) := v.val
    change framedDualLiftOfCocycle (Λ := Λ) ρ₀ (cocycleOfFramedDualLift (Λ := Λ) ρ₀ ρ) = ρ
    exact FramedLift.ext (GeneralLinearGroup.infinitesimalLiftOfCocycle_adjointCocycleOfLift
      (isInfinitesimalLift_framedLift_dualNumbers ρ))

private theorem framedTangentCohomologyLinearEquiv_def (ρ₀ : G →* GeneralLinearGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val =
      framedDualLiftOfCocycle (Λ := Λ) ρ₀ z := rfl

/-- Underlying group homomorphism of `framedTangentCohomologyLinearEquiv ρ₀ z` at `g : G`:
`(1 + ε z(g)) * map inlHom (ρ₀ g)` (`GeneralLinearGroup.infinitesimalLiftOfCocycle`). -/
@[simp, grind =] theorem framedTangentCohomologyLinearEquiv_apply_hom
    (ρ₀ : G →* GeneralLinearGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) (g : G) :
    (((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val :
        FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)).hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.infinitesimalLiftOfCocycle
        (isAdjointCocycle_of_mem_oneCocycleSubmodule z) g := (rfl)

/-- Explicit $\iota_0$ (`ArtinLocalAlg.fromResidueDualNumbers`) matrix formula for
`framedTangentCohomologyLinearEquiv ρ₀ z`: $\rho_z(g) = (I_n + \varepsilon z(g))
\iota_0(\rho_0(g))$. -/
theorem framedTangentCohomologyLinearEquiv_apply_fromResidueDualNumbers
    (ρ₀ : G →* GeneralLinearGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) (g : G) :
    (((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val :
        FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)).hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.oneAddEps (z.1 g).toMatrix *
        show GeneralLinearGroup n k[ε] from
          (FramedLift.map (ArtinLocalAlg.fromResidueDualNumbers Λ k)
            (residueFramedLift (Λ := Λ) ρ₀)).hom g := by
  rw [framedTangentCohomologyLinearEquiv_apply_hom,
    GeneralLinearGroup.infinitesimalLiftOfCocycle_apply]
  refine congrArg (GeneralLinearGroup.oneAddEps (z.1 g).toMatrix * ·)
    (Units.ext (Matrix.ext fun r s ↦ ?_))
  have hmap := congrArg (fun M : GeneralLinearGroup n (ArtinLocalAlg.dualNumbers Λ k).obj.left ↦
      (M.val r s : k[ε]))
    (FramedLift.map_hom_apply (ArtinLocalAlg.fromResidueDualNumbers Λ k)
      (residueFramedLift (Λ := Λ) ρ₀) g)
  rw [residueFramedLift_hom_apply] at hmap
  exact (ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply
    ((ρ₀ g).val r s : (ArtinLocalAlg.residue Λ k).obj.left)).symm.trans hmap.symm

/-- Inverse evaluation of `framedTangentCohomologyLinearEquiv` via
`GeneralLinearGroup.adjointCocycleOfLift`. -/
@[simp, grind =] theorem toMatrix_framedTangentCohomologyLinearEquiv_symm_apply
    (ρ₀ : G →* GeneralLinearGroup n k)
    (v : TangentSpace (framedDeformationFunctor (Λ := Λ) ρ₀)) (g : G) :
    (((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm v).1 g).toMatrix =
      GeneralLinearGroup.adjointCocycleOfLift ρ₀
        (v.val : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)).hom g := (rfl)

/-- Naturality of `framedTangentCohomologyLinearEquiv` with respect to restriction along
$\iota : H \to^* G$. -/
theorem tangentLinearMap_restrictFramedNatTrans_comp_framedTangent
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : H →* G) :
    (tangentLinearMap (restrictFramedNatTrans (Λ := Λ) ρ₀ ι)).comp
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      (framedTangentCohomologyLinearEquiv (Λ := Λ) (ρ₀.comp ι)).toLinearMap.comp
        (restrictAdjointCocycleLinearMap ρ₀ ι) := by
  ext z : 1; apply TangentSpace.ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tangentLinearMap_apply_toDualNumbers,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    framedTangentCohomologyLinearEquiv_def, framedTangentCohomologyLinearEquiv_def,
    restrictFramedNatTrans_app_apply]
  apply FramedLift.ext; ext h : 1; rw [FramedLift.restrict_hom_apply]; rfl

/-- Two framed tangent liftings $\rho_{z_1}, \rho_{z_2}$ over `dualNumbers Λ k` are strictly
equivalent if and only if $z_2 - z_1 \in B^1(G, \mathrm{Ad}(\rho_0))$. -/
theorem areStrictlyEquivalent_framedTangent_iff (ρ₀ : G →* GeneralLinearGroup n k)
    (z₁ z₂ : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    AreStrictlyEquivalent
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z₁).val
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z₂).val ↔
      (z₂ - z₁ : G → AdjointModule ρ₀) ∈
        NumberTheory.oneCoboundarySubmodule k G (AdjointModule ρ₀) := by
  let hc₁ := isAdjointCocycle_of_mem_oneCocycleSubmodule z₁
  let hc₂ := isAdjointCocycle_of_mem_oneCocycleSubmodule z₂
  let ρ₁ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z₁).val
  let ρ₂ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z₂).val
  have hker : AreStrictlyEquivalent ρ₁ ρ₂ ↔
      ∃ u ∈ (GeneralLinearGroup.map (n := n) (TrivSqZeroExt.fstHom k k k : k[ε] →+* k)).ker,
        ∀ g, u⁻¹ * GeneralLinearGroup.infinitesimalLiftOfCocycle hc₁ g * u =
          GeneralLinearGroup.infinitesimalLiftOfCocycle hc₂ g := by
    rw [areStrictlyEquivalent_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu_ker, hu⟩ ↦ ?_⟩
    · let uGL : GeneralLinearGroup n k[ε] := u.1
      have hu2 : GeneralLinearGroup.map
          ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k) uGL = 1 :=
        mem_kerAugmentationGL_iff_map.mp u.2
      rw [dualNumbers_augmentation_toRingHom (Λ := Λ) (k := k)] at hu2
      refine ⟨uGL⁻¹, Subgroup.inv_mem _ hu2, fun g ↦ ?_⟩
      have hg1 : ((u • ρ₁).hom g : GeneralLinearGroup n k[ε]) =
          uGL * GeneralLinearGroup.infinitesimalLiftOfCocycle hc₁ g * uGL⁻¹ := by
        rw [FramedLift.smul_hom_apply]; rfl
      rw [inv_inv]; exact hg1.symm.trans
        (congrArg (fun ρ : FramedLift ρ₀ _ ↦ (ρ.hom g : GeneralLinearGroup n k[ε])) hu)
    · let uD : GeneralLinearGroup n (ArtinLocalAlg.dualNumbers Λ k).obj.left := u⁻¹
      have hu' : uD ∈ kerAugmentationGL n (ArtinLocalAlg.dualNumbers Λ k) := by
        rw [mem_kerAugmentationGL_iff_map]
        change GeneralLinearGroup.map
          ((ArtinLocalAlg.dualNumbers Λ k).augmentation.toRingHom : k[ε] →+* k) u⁻¹ = 1
        rw [dualNumbers_augmentation_toRingHom (Λ := Λ) (k := k)]; exact Subgroup.inv_mem _ hu_ker
      refine ⟨⟨uD, hu'⟩, FramedLift.ext (MonoidHom.ext fun g ↦ ?_)⟩
      rw [FramedLift.smul_hom_apply]
      have hg : u⁻¹ * GeneralLinearGroup.infinitesimalLiftOfCocycle hc₁ g * (u⁻¹)⁻¹ =
          GeneralLinearGroup.infinitesimalLiftOfCocycle hc₂ g := by rw [inv_inv]; exact hu g
      exact hg
  change AreStrictlyEquivalent ρ₁ ρ₂ ↔ _
  rw [hker, GeneralLinearGroup.exists_ker_conj_infinitesimalLiftOfCocycle_iff hc₁ hc₂,
    GeneralLinearGroup.areAdjointCohomologous_iff, NumberTheory.mem_oneCoboundarySubmodule_iff]
  exact ⟨fun ⟨Y, hY⟩ ↦ ⟨⟨Y⟩, funext fun g ↦ AdjointModule.ext (hY g).symm⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.toMatrix, fun g ↦
      (congrArg (fun f : G → AdjointModule ρ₀ ↦ (f g).toMatrix) hX).symm⟩⟩

private theorem surjective_toDeformationTangentCompFramed (ρ₀ : G →* GeneralLinearGroup n k) :
    Function.Surjective
      ((tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)).comp
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap) := fun w ↦ by
  obtain ⟨ρ, hρ⟩ := toDeformationNatTrans_app_surjective (Λ := Λ) ρ₀
    (ArtinLocalAlg.dualNumbers Λ k) w.val
  refine ⟨(framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm ⟨ρ⟩, TangentSpace.ext ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    tangentLinearMap_apply_toDualNumbers]
  exact hρ

private theorem ker_toDeformationTangentCompFramed (ρ₀ : G →* GeneralLinearGroup n k) :
    LinearMap.ker
        ((tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)).comp
          (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap) =
      LinearMap.ker (NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)) := by
  let φ := (tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)).comp
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap
  ext z
  rw [LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap]
  have hzero : φ z = 0 ↔ φ 0 = φ z := by rw [map_zero, eq_comm]
  let ρ₀_tan : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ 0).val
  let ρz_tan : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val
  have hmk : (φ 0).val = (φ z).val ↔ AreStrictlyEquivalent ρ₀_tan ρz_tan := by
    let x₀ : Deformation ρ₀ (ArtinLocalAlg.dualNumbers Λ k) := (φ 0).val
    let xz : Deformation ρ₀ (ArtinLocalAlg.dualNumbers Λ k) := (φ z).val
    have hφ0 : x₀ = Deformation.mk ρ₀_tan :=
      toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k) ρ₀_tan
    have hφz : xz = Deformation.mk ρz_tan :=
      toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k) ρz_tan
    change x₀ = xz ↔ _; rw [hφ0, hφz, Deformation.mk_eq_mk_iff]
  rw [hzero, TangentSpace.ext_iff, hmk]
  exact (areStrictlyEquivalent_framedTangent_iff (Λ := Λ) ρ₀ 0 z).trans (by simp)

/-- **Mazur's unframed tangent isomorphism**: canonical $k$-linear isomorphism
$H^1(G, \mathrm{Ad}(\rho_0)) \simeq_k t_{\mathrm{Def}_{\rho_0}}$ descending along
`tangentLinearMap (toDeformationNatTrans ρ₀)`. -/
noncomputable def deformationTangentCohomologyLinearEquiv (ρ₀ : G →* GeneralLinearGroup n k) :
    NumberTheory.FirstCohomology G (AdjointModule ρ₀) ≃ₗ[k]
      TangentSpace (deformationFunctor (Λ := Λ) ρ₀) :=
  (((NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)).quotKerEquivOfSurjective
    NumberTheory.firstCohomologyLinearMk_surjective).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_toDeformationTangentCompFramed (Λ := Λ) ρ₀).symm)).trans
    (((tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)).comp
      (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap).quotKerEquivOfSurjective
      (surjective_toDeformationTangentCompFramed (Λ := Λ) ρ₀))

private theorem deformationTangentCohomologyLinearEquiv_eq (ρ₀ : G →* GeneralLinearGroup n k) :
    deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ =
      (((NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)).quotKerEquivOfSurjective
        NumberTheory.firstCohomologyLinearMk_surjective).symm.trans
        (Submodule.quotEquivOfEq _ _ (ker_toDeformationTangentCompFramed (Λ := Λ) ρ₀).symm)).trans
        (((tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)).comp
          (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap).quotKerEquivOfSurjective
          (surjective_toDeformationTangentCompFramed (Λ := Λ) ρ₀)) := rfl

/-- Evaluation of `deformationTangentCohomologyLinearEquiv` on a cocycle class `[z]`. -/
@[grind =] theorem deformationTangentCohomologyLinearEquiv_apply_mk
    (ρ₀ : G →* GeneralLinearGroup n k)
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀
        (NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z) =
      tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z) := by
  rw [deformationTangentCohomologyLinearEquiv_eq, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    firstCohomologyQuotKerEquiv_symm_mk, Submodule.mkQ_apply]; rfl

/-- Simp-normal evaluation of `deformationTangentCohomologyLinearEquiv` on `firstCohomologyMk`. -/
@[simp, grind =] theorem deformationTangentCohomologyLinearEquiv_apply_firstCohomologyMk
    (ρ₀ : G →* GeneralLinearGroup n k)
    (c : NumberTheory.oneCocycleAddSubgroup G (AdjointModule ρ₀)) :
    deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀
        (NumberTheory.firstCohomologyMk G (AdjointModule ρ₀) c) =
      tangentLinearMap (toDeformationNatTrans (Λ := Λ) ρ₀)
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ ⟨c.1, c.2⟩) :=
  deformationTangentCohomologyLinearEquiv_apply_mk (Λ := Λ) ρ₀ ⟨c.1, c.2⟩

/-- Inverse of `deformationTangentCohomologyLinearEquiv` on a class `⟨Deformation.mk ρ⟩`. -/
@[simp, grind =] theorem deformationTangentCohomologyLinearEquiv_symm_apply_mk
    (ρ₀ : G →* GeneralLinearGroup n k)
    (ρ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k)) :
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm ⟨Deformation.mk ρ⟩ =
      NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)
        ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm ⟨ρ⟩) := by
  apply (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).injective
  rw [LinearEquiv.apply_symm_apply, deformationTangentCohomologyLinearEquiv_apply_mk,
    LinearEquiv.apply_symm_apply]
  exact TangentSpace.ext
    (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k) ρ).symm

/-- Naturality of `deformationTangentCohomologyLinearEquiv` along $\iota : H \to^* G$. -/
theorem tangentLinearMap_restrictDeformationNatTrans_comp_deformationTangent
    (ρ₀ : G →* GeneralLinearGroup n k) (ι : H →* G) :
    (tangentLinearMap (restrictDeformationNatTrans (Λ := Λ) ρ₀ ι)).comp
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      (deformationTangentCohomologyLinearEquiv (Λ := Λ) (ρ₀.comp ι)).toLinearMap.comp
        (restrictAdjointH1LinearMap ρ₀ ι) := by
  ext ξ : 1
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := k) (G := G) (M := AdjointModule ρ₀) ξ
  have hfr := LinearMap.congr_fun
    (tangentLinearMap_restrictFramedNatTrans_comp_framedTangent (Λ := Λ) ρ₀ ι) z
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    deformationTangentCohomologyLinearEquiv_apply_mk, ← LinearMap.comp_apply,
    ← tangentLinearMap_comp, toDeformationNatTrans_comp_restrictDeformationNatTrans,
    tangentLinearMap_comp, LinearMap.comp_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hfr ⊢
  rw [hfr, restrictAdjointH1LinearMap_mk, deformationTangentCohomologyLinearEquiv_apply_mk]
end TangentCohomologyIso

end GaloisDeformation
