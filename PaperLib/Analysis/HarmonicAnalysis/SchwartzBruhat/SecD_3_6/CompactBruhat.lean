module

public import PaperLib.Topology.LocallyCompactGroupLie.BruhatFunction
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms

/-!
# Locally Convex Bruhat Test-Function Space $\mathcal{D}(K)$ on Compact Abelian Groups

This module constructs the locally convex space $\mathcal{D}(K) := C^\infty(K, \mathbb{C})$ of
Bruhat smooth complex-valued functions on a compact Hausdorff abelian topological group $K$,
equipped with its genuine inductive-limit locally convex topology over compact smooth Lie
quotients $K / N$ (`Subgroup.IsLieQuotientKernel`):

- For each compact normal subgroup $N \trianglelefteq K$ such that $K / N$ is a finite-dimensional
  smooth real Lie group (which exist cofinally by the Peter–Weyl theorem), the canonical smooth
  function space $C^\infty(K / N, \mathbb{C})$ (`ContMDiffMap`) carries its locally convex weak
  Whitney Fréchet topology (`ContMDiffMap.manifoldWeakWhitneyTopology`), embedded into
  $\mathcal{D}(K)$ by pullback along the quotient map $K \to K / N$.
- Complex scalar multiplication on $C^\infty(K / N, \mathbb{C})$ is jointly continuous in the weak
  Whitney topology (`CompactLieQuotient.continuousSMul_complex_smoothTopology`).
- The Bruhat space `CompactBruhatSpace K` carries the final locally convex topology
  (`TauCeti.finalLocallyConvexTopology`) induced by all Lie-quotient pullbacks
  $C^\infty(K / N, \mathbb{C}) \hookrightarrow \mathcal{D}(K)$.
- Evaluation into the Banach space $C(K, \mathbb{C})$ is continuous and injective
  (`CompactBruhatSpace.toContinuousMapCLM`), proving Hausdorffness (`T2Space`), genuine function
  semantics, and nontriviality (`CompactBruhatSpace.const`, including constant $1$ on every
  compact Hausdorff abelian group $K$).

## Main declarations

- `SchwartzBruhat.CompactLieQuotient`: compact smooth real Lie quotient $K / N$ (with bridge to
  `Subgroup.IsLieQuotientKernel`), whose smooth space `SmoothSpace` is the canonical manifold map
  space $C^\infty(K / N, \mathbb{C})$ with `ContMDiffMap.manifoldWeakWhitneyTopology`.
- `SchwartzBruhat.CompactBruhatSpace`: the space $\mathcal{D}(K)$ of Bruhat smooth functions
  (`TopologicalGroup.IsBruhatSmooth K`) on a compact Hausdorff abelian group $K$, with `FunLike`,
  `AddCommGroup`, `Module ℂ`, `Module ℝ`, `IsScalarTower ℝ ℂ`, locally convex inductive-limit
  topology over Lie quotients, continuous inclusion `toContinuousMapCLM : CompactBruhatSpace K
  →L[ℂ] C(K, ℂ)`, `T2Space`, `ContinuousSMul ℂ`, and constant functions `const`.
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold NNReal Topology

namespace SchwartzBruhat

/-! ### Bruhat test-function space $\mathcal{D}(K)$ on a compact Hausdorff abelian group $K$ -/

section CompactBruhat

/-- Data indexing a compact smooth real Lie quotient of $K$: a compact normal subgroup $N \le K$,
a dimension $d \in \mathbb{N}$, a $d$-dimensional smooth charted space on $K / N$, and a proof
that $(K / N, \mathrm{cs})$ is a Hausdorff smooth real Lie group. -/
structure CompactLieQuotient (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- Kernel subgroup $N \le K$. -/
  kernel : Subgroup K
  /-- Dimension $d$ of the Lie quotient $K / N$. -/
  dim : ℕ
  /-- Smooth charted space structure on $K / N$. -/
  chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) (K ⧸ kernel)
  /-- Compactness of $N$. -/
  compact_kernel : CompactSpace kernel
  /-- Hausdorffness of $K / N$. -/
  t2_quotient : T2Space (K ⧸ kernel)
  /-- Smooth real Lie group structure on $K / N$. -/
  hasLieStructure : TopologicalGroup.HasSmoothRealLieStructure dim (K ⧸ kernel) chartedSpace

namespace CompactLieQuotient

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

/-- Smooth manifold instance on the Lie quotient $K / N$. -/
theorem isManifold (q : CompactLieQuotient K) :
    let _ := q.chartedSpace
    IsManifold (𝓡 q.dim) ∞ (K ⧸ q.kernel) := by
  let _ := q.chartedSpace
  exact ((TopologicalGroup.hasSmoothRealLieStructure_iff q.dim (K ⧸ q.kernel)
    q.chartedSpace).mp q.hasLieStructure).toIsManifold

/-- The kernel subgroup of a `CompactLieQuotient K` satisfies `Subgroup.IsLieQuotientKernel`. -/
theorem isLieQuotientKernel (q : CompactLieQuotient K) : q.kernel.IsLieQuotientKernel :=
  ⟨q.compact_kernel, inferInstance, q.t2_quotient, q.dim, q.chartedSpace, q.hasLieStructure⟩

/-- Construct a `CompactLieQuotient K` from any subgroup satisfying `Subgroup.IsLieQuotientKernel`.
-/
def ofIsLieQuotientKernel {N : Subgroup K} (hN : N.IsLieQuotientKernel) :
    CompactLieQuotient K :=
  have hlie := hN.isFiniteDimRealLieGroup
  { kernel := N
    dim := hlie.2.choose
    chartedSpace := hlie.2.choose_spec.choose
    compact_kernel := hN.compactSpace
    t2_quotient := hlie.1
    hasLieStructure := hlie.2.choose_spec.choose_spec }

@[simp]
theorem ofIsLieQuotientKernel_kernel {N : Subgroup K} (hN : N.IsLieQuotientKernel) :
    (ofIsLieQuotientKernel hN).kernel = N := rfl

/-- The canonical smooth function space $C^\infty(K / N, \mathbb{C})$ on the Lie quotient `q`. -/
abbrev SmoothSpace (q : CompactLieQuotient K) : Type _ :=
  let _ := q.chartedSpace
  C^∞⟮𝓡 q.dim, K ⧸ q.kernel; 𝓘(ℝ, ℂ), ℂ⟯

/-- Canonical weak Whitney topology on `q.SmoothSpace`. -/
@[instance_reducible]
def smoothTopology (q : CompactLieQuotient K) : TopologicalSpace q.SmoothSpace :=
  let _ := q.chartedSpace
  let _ := q.isManifold
  ContMDiffMap.manifoldWeakWhitneyTopology

/-- Complex scalar multiplication is jointly continuous on `q.SmoothSpace` with the weak Whitney
topology. -/
theorem continuousSMul_complex_smoothTopology (q : CompactLieQuotient K) :
    let _ := q.chartedSpace
    let _ : TopologicalSpace q.SmoothSpace := q.smoothTopology
    ContinuousSMul ℂ q.SmoothSpace := by
  let _ := q.chartedSpace
  let _ := q.isManifold
  let _ : TopologicalSpace q.SmoothSpace := q.smoothTopology
  have _ : IsTopologicalAddGroup q.SmoothSpace :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  have _ : ContinuousSMul ℝ q.SmoothSpace :=
    ContMDiffMap.polynormableSpace_manifoldWeakWhitney.continuousSMul
  have hmulI : Continuous (fun φ : q.SmoothSpace ↦ Complex.I • φ) := by
    rw [ContMDiffMap.continuous_manifoldWeakWhitney_iff_chartIteratedFDeriv]
    intro x m hm
    have hlin : (fun φ : q.SmoothSpace ↦ ContMDiffMap.chartIteratedFDeriv (Complex.I • φ) x m hm) =
        (fun A : C((extChartAt (𝓡 q.dim) x).target,
            (EuclideanSpace ℝ (Fin q.dim)) [×m]→L[ℝ] ℂ) ↦ Complex.I • A) ∘
          (fun φ : q.SmoothSpace ↦ ContMDiffMap.chartIteratedFDeriv φ x m hm) := by
      funext φ
      apply ContinuousMap.ext
      intro z
      dsimp only [Function.comp_apply]
      rw [ContinuousMap.smul_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
        ContMDiffMap.chartIteratedFDeriv_self_target_apply]
      have hcomp : ((Complex.I • φ : q.SmoothSpace) : K ⧸ q.kernel → ℂ) ∘
          (extChartAt (𝓡 q.dim) x).symm =
          Complex.I • ((φ : K ⧸ q.kernel → ℂ) ∘ (extChartAt (𝓡 q.dim) x).symm) := by
        funext y
        exact ContMDiffMap.complex_smul_apply Complex.I φ _
      rw [hcomp]
      exact iteratedFDerivWithin_const_smul_apply (a := Complex.I)
        ((φ.contMDiff.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm x)).contDiffOn.of_le hm z z.2)
        (uniqueDiffOn_extChartAt_target x) z.2
    rw [hlin]
    exact (continuous_const_smul Complex.I).comp
      (ContMDiffMap.continuous_chartIteratedFDeriv x m hm)
  refine ⟨?_⟩
  have hreal (r : ℝ) (φ : q.SmoothSpace) : (r : ℂ) • φ = r • φ := by
    rw [← algebraMap_smul ℂ r φ]
    rfl
  have hdecomp : (fun p : ℂ × q.SmoothSpace ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    funext ⟨c, φ⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    calc c • φ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • φ := by rw [← hc]
      _ = (c.re : ℂ) • φ + ((c.im : ℂ) * Complex.I) • φ := add_smul _ _ _
      _ = c.re • φ + c.im • (Complex.I • φ) := by rw [hreal, mul_smul, hreal]
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- Every smooth function on the compact Lie quotient $K / N$ pulls back to a Bruhat smooth
function on $K$. -/
theorem isBruhatSmooth_pullback [IsTopologicalGroup K] [CompactSpace K]
    (q : CompactLieQuotient K) (φ : q.SmoothSpace) :
    TopologicalGroup.IsBruhatSmooth K (fun x : K ↦ φ (QuotientGroup.mk x)) := by
  let _ := q.chartedSpace
  let _ := q.t2_quotient
  let U : OpenSubgroup K := ⊤
  let eU : U ≃ₜ* K :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id fun _ ↦ trivial }
  let N : Subgroup U := q.kernel.comap eU.toMulEquiv.toMonoidHom
  have hN_comp : CompactSpace N := by
    have hset : (N : Set U) = eU.symm '' (q.kernel : Set K) := Set.ext fun u ↦
      ⟨fun hu ↦ ⟨eU u, hu, eU.symm_apply_apply u⟩,
       fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx⟩
    exact isCompact_iff_compactSpace.mp
      (hset ▸ (isCompact_iff_compactSpace.mpr q.compact_kernel).image eU.symm.continuous)
  let eQ : (U ⧸ N) ≃ₜ* (K ⧸ q.kernel) :=
    ⟨QuotientGroup.congr N q.kernel eU.toMulEquiv
        (Subgroup.map_comap_eq_self_of_surjective eU.surjective q.kernel),
      (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eU.continuous),
      (QuotientGroup.isQuotientMap_mk q.kernel).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eU.symm.continuous)⟩
  have hQ_t2 : T2Space (U ⧸ N) := eQ.symm.toHomeomorph.t2Space
  let csU : ChartedSpace (EuclideanSpace ℝ (Fin q.dim)) (U ⧸ N) :=
    eQ.toHomeomorph.pullbackChartedSpace
  have hlieU : TopologicalGroup.HasSmoothRealLieStructure q.dim (U ⧸ N) csU :=
    q.hasLieStructure.of_continuousMulEquiv eQ
  have hsm_U : TopologicalGroup.IsSmoothCompactlySupported csU (fun z : U ⧸ N ↦ φ (eQ z)) := by
    let φd := eQ.toHomeomorph.pullbackDiffeomorph (𝓡 q.dim) ∞
    let _ := csU
    have he : (eQ : U ⧸ N → K ⧸ q.kernel) = ⇑φd :=
      (Homeomorph.coe_pullbackDiffeomorph (I := 𝓡 q.dim) (n := ∞) eQ.toHomeomorph).symm
    exact ⟨he ▸ φ.contMDiff.comp φd.contMDiff,
      HasCompactSupport.of_compactSpace _⟩
  have helem : TopologicalGroup.IsElementaryBruhatSmooth K (fun x : K ↦ φ (QuotientGroup.mk x)) :=
    ⟨U, N, inferInstance, q.dim, csU, hN_comp, hQ_t2, hlieU, fun _ hx ↦ (hx trivial).elim,
      fun z ↦ φ (eQ z), hsm_U, fun _ ↦ rfl⟩
  exact helem.isBruhatSmooth

end CompactLieQuotient

/-- The **Bruhat test-function space** $\mathcal{D}(K) := C^\infty(K, \mathbb{C})$ on a compact
Hausdorff abelian group $K$: the complex vector space of Bruhat smooth functions
(`TopologicalGroup.IsBruhatSmooth K`), equipped with the locally convex inductive-limit topology
from all smooth compact Lie quotients $K / N$. -/
structure CompactBruhatSpace (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- Underlying function $K \to \mathbb{C}$. -/
  toFun : K → ℂ
  /-- Proof that `toFun` is Bruhat smooth on $K$. -/
  isBruhatSmooth' : TopologicalGroup.IsBruhatSmooth K toFun

namespace CompactBruhatSpace

section Algebraic

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

instance : FunLike (CompactBruhatSpace K) K ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : CompactBruhatSpace K} (h : ∀ x : K, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem toFun_eq_coe (f : CompactBruhatSpace K) : f.toFun = f := rfl

/-- Proof field extractor showing `f` is Bruhat smooth on $K$. -/
theorem isBruhatSmooth (f : CompactBruhatSpace K) :
    TopologicalGroup.IsBruhatSmooth K (f : K → ℂ) := f.isBruhatSmooth'

/-- Every element of `CompactBruhatSpace K` is continuous on $K$. -/
theorem continuous [IsTopologicalGroup K] (f : CompactBruhatSpace K) : Continuous (f : K → ℂ) :=
  f.isBruhatSmooth.continuous

instance : Zero (CompactBruhatSpace K) := ⟨⟨0, TopologicalGroup.isBruhatSmooth_zero K⟩⟩

instance : IsZeroApply (CompactBruhatSpace K) where

instance : Add (CompactBruhatSpace K) := ⟨fun f g ↦ ⟨f + g, f.isBruhatSmooth.add g.isBruhatSmooth⟩⟩

instance : IsAddApply (CompactBruhatSpace K) where

instance : Neg (CompactBruhatSpace K) := ⟨fun f ↦ ⟨-f, f.isBruhatSmooth.neg⟩⟩

instance : IsNegApply (CompactBruhatSpace K) where

instance : Sub (CompactBruhatSpace K) := ⟨fun f g ↦ ⟨f - g, f.isBruhatSmooth.sub g.isBruhatSmooth⟩⟩

instance : IsSubApply (CompactBruhatSpace K) where

/-- Scalar multiplication on `CompactBruhatSpace K`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (CompactBruhatSpace K) where
  smul c f :=
    { toFun := c • (f : K → ℂ)
      isBruhatSmooth' := by
        have hfun : (c • (f : K → ℂ)) = (c • (1 : ℂ)) • (f : K → ℂ) := by
          ext y
          change c • f y = (c • (1 : ℂ)) * f y
          rw [smul_mul_assoc, one_mul]
        rw [hfun]
        exact f.isBruhatSmooth.const_smul (c • (1 : ℂ)) }

/-- Pointwise evaluation compatibility for scalar multiplication on `CompactBruhatSpace K`. -/
instance instIsSMulApply {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    IsSMulApply R (CompactBruhatSpace K) where
  smul_apply _ _ _ := rfl

instance : AddCommGroup (CompactBruhatSpace K) := fast_instance% FunLike.addCommGroup

/-- Module structure on `CompactBruhatSpace K` over any compatible scalar ring `R`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (CompactBruhatSpace K) := fast_instance% FunLike.module

/-- Scalar tower compatibility on `CompactBruhatSpace K`. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [Module R ℂ] [Module S ℂ]
    [IsScalarTower R ℂ ℂ] [IsScalarTower S ℂ ℂ] [SMul R S] [IsScalarTower R S ℂ] :
    IsScalarTower R S (CompactBruhatSpace K) := FunLike.isScalarTower

@[simp] theorem coe_zero (x : K) : ((0 : CompactBruhatSpace K) : K → ℂ) x = 0 := rfl

@[simp] theorem coe_add (f g : CompactBruhatSpace K) (x : K) : (f + g) x = f x + g x := rfl

@[simp] theorem coe_smul (c : ℂ) (f : CompactBruhatSpace K) (x : K) : (c • f) x = c * f x := rfl

end Algebraic

section Topology

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]

/-- Pullback linear map $C^\infty(K / N, \mathbb{C}) \toₗ[\mathbb{R}] \mathcal{D}(K)$ for a
compact smooth Lie quotient $q$ of $K$. -/
def pullbackLM (q : CompactLieQuotient K) :
    q.SmoothSpace →ₗ[ℝ] CompactBruhatSpace K where
  toFun φ := ⟨fun x ↦ φ (QuotientGroup.mk x), q.isBruhatSmooth_pullback φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pullbackLM_apply (q : CompactLieQuotient K) (φ : q.SmoothSpace) (x : K) :
    pullbackLM q φ x = φ (QuotientGroup.mk x) := rfl

/-- The locally convex inductive-limit topology on `CompactBruhatSpace K`, namely the finest
locally convex real vector space topology making all smooth Lie-quotient pullbacks
$C^\infty(K / N, \mathbb{C}) \to \mathcal{D}(K)$ continuous. -/
instance instTopologicalSpace : TopologicalSpace (CompactBruhatSpace K) :=
  @TauCeti.finalLocallyConvexTopology (CompactLieQuotient K)
    (fun q ↦ q.SmoothSpace) (CompactBruhatSpace K) _ _ (fun q ↦ q.smoothTopology) _ _
    (fun q ↦ pullbackLM q)

/-- Addition on `CompactBruhatSpace K` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (CompactBruhatSpace K) := by
  let _ : ∀ q : CompactLieQuotient K, TopologicalSpace q.SmoothSpace := fun q ↦ q.smoothTopology
  change @IsTopologicalAddGroup (CompactBruhatSpace K)
    (TauCeti.finalLocallyConvexTopology (fun q : CompactLieQuotient K ↦ pullbackLM q)) _
  infer_instance

/-- Real scalar multiplication on `CompactBruhatSpace K` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (CompactBruhatSpace K) := by
  let _ : ∀ q : CompactLieQuotient K, TopologicalSpace q.SmoothSpace := fun q ↦ q.smoothTopology
  change @ContinuousSMul ℝ (CompactBruhatSpace K) _ _
    (TauCeti.finalLocallyConvexTopology (fun q : CompactLieQuotient K ↦ pullbackLM q))
  infer_instance

/-- `CompactBruhatSpace K` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (CompactBruhatSpace K) := by
  let _ : ∀ q : CompactLieQuotient K, TopologicalSpace q.SmoothSpace := fun q ↦ q.smoothTopology
  change @LocallyConvexSpace ℝ (CompactBruhatSpace K) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (fun q : CompactLieQuotient K ↦ pullbackLM q))
  infer_instance

/-- Universal property of the locally convex topology on `CompactBruhatSpace K`: a
$\mathbb{C}$-linear map out of $\mathcal{D}(K)$ into a locally convex space $G$ is continuous
iff its composition with every Lie-quotient pullback is continuous. -/
theorem continuous_iff_forall_pullback {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (L : CompactBruhatSpace K →ₗ[ℂ] G) :
    Continuous L ↔ ∀ q : CompactLieQuotient K,
      @Continuous q.SmoothSpace G q.smoothTopology inferInstance (L ∘ pullbackLM q) := by
  let _ : ∀ q : CompactLieQuotient K, TopologicalSpace q.SmoothSpace := fun q ↦ q.smoothTopology
  exact TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun q : CompactLieQuotient K ↦ pullbackLM q) L

/-- Every Lie-quotient pullback $C^\infty(K / N, \mathbb{C}) \to \mathcal{D}(K)$ is continuous. -/
theorem continuous_pullbackLM (q : CompactLieQuotient K) :
    @Continuous q.SmoothSpace (CompactBruhatSpace K) q.smoothTopology inferInstance
      (pullbackLM q) := by
  let _ : ∀ r : CompactLieQuotient K, TopologicalSpace r.SmoothSpace := fun r ↦ r.smoothTopology
  exact TauCeti.FinalLocallyConvexTopology.continuous
    (fun r : CompactLieQuotient K ↦ pullbackLM r) q

/-- Joint continuity of $\mathbb{C}$-scalar multiplication on `CompactBruhatSpace K`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (CompactBruhatSpace K) := by
  let mulI : CompactBruhatSpace K →ₗ[ℂ] CompactBruhatSpace K :=
    { toFun := fun f ↦ Complex.I • f
      map_add' := fun f g ↦ smul_add _ f g
      map_smul' := fun c f ↦ by simp only [RingHom.id_apply, smul_smul, mul_comm] }
  have hmulI : Continuous mulI := by
    rw [continuous_iff_forall_pullback]
    intro q
    let _ := q.chartedSpace
    let _ : TopologicalSpace q.SmoothSpace := q.smoothTopology
    have _ : ContinuousSMul ℂ q.SmoothSpace := q.continuousSMul_complex_smoothTopology
    have hmulI_q : Continuous (fun φ : q.SmoothSpace ↦ Complex.I • φ) :=
      continuous_const_smul Complex.I
    have hcomm : (mulI ∘ pullbackLM q) = (pullbackLM q) ∘ (fun φ ↦ Complex.I • φ) := by
      funext φ
      change Complex.I • pullbackLM q φ = pullbackLM q (Complex.I • φ)
      refine DFunLike.ext _ _ fun x ↦ ?_
      change Complex.I * φ (QuotientGroup.mk x) = (Complex.I • φ) (QuotientGroup.mk x)
      exact (ContMDiffMap.complex_smul_apply Complex.I φ (QuotientGroup.mk x)).symm
    rw [hcomm]
    exact (continuous_pullbackLM q).comp hmulI_q
  refine ⟨?_⟩
  have hreal (r : ℝ) (u : CompactBruhatSpace K) : (r : ℂ) • u = r • u := by
    rw [← algebraMap_smul ℂ r u]; rfl
  have hdecomp : (fun p : ℂ × CompactBruhatSpace K ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • mulI p.2 := by
    funext ⟨c, u⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    calc c • u = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • u := by rw [← hc]
      _ = (c.re : ℂ) • u + ((c.im : ℂ) * Complex.I) • u := add_smul _ _ _
      _ = c.re • u + c.im • mulI u := by rw [hreal, mul_smul, hreal]; rfl
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- Continuous injective embedding $\mathcal{D}(K) \toL[\mathbb{C}] C(K, \mathbb{C})$. -/
def toContinuousMapCLM : CompactBruhatSpace K →L[ℂ] C(K, ℂ) :=
  let L : CompactBruhatSpace K →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun f ↦ ⟨f, f.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      change Continuous L
      rw [continuous_iff_forall_pullback]
      intro q
      let _ := q.chartedSpace
      let _ := q.isManifold
      let _ : TopologicalSpace q.SmoothSpace := q.smoothTopology
      have h1 : Continuous
          (fun φ : q.SmoothSpace ↦ (⟨φ, φ.contMDiff.continuous⟩ : C(K ⧸ q.kernel, ℂ))) :=
        ContinuousMap.continuous_of_continuous_uncurry _
          ContMDiffMap.continuous_eval_manifoldWeakWhitney
      have h2 : Continuous (fun g : C(K ⧸ q.kernel, ℂ) ↦
          g.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩) :=
        ContinuousMap.continuous_precomp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
      exact h2.comp h1 }

@[simp]
theorem toContinuousMapCLM_apply (f : CompactBruhatSpace K) (x : K) :
    toContinuousMapCLM f x = f x := rfl

/-- The embedding `toContinuousMapCLM` into $C(K, \mathbb{C})$ is injective. -/
theorem toContinuousMapCLM_injective : Function.Injective (toContinuousMapCLM (K := K)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- `CompactBruhatSpace K` is Hausdorff (`T2Space`), since it embeds continuously and injectively
into $C(K, \mathbb{C})$. -/
instance instT2Space : T2Space (CompactBruhatSpace K) :=
  T2Space.of_injective_continuous toContinuousMapCLM_injective toContinuousMapCLM.continuous

/-- Continuous point evaluation $\mathrm{ev}_x \colon \mathcal{D}(K) \toL[\mathbb{C}] \mathbb{C}$
at any $x \in K$. -/
def evalCLM (x : K) : CompactBruhatSpace K →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ x).comp toContinuousMapCLM

@[simp]
theorem evalCLM_apply (x : K) (f : CompactBruhatSpace K) : evalCLM x f = f x := rfl

/-- Constant functions belong to `CompactBruhatSpace K` for every compact abelian group $K$ (via
the trivial Lie quotient $K / K$), witnessing nontriviality of $\mathcal{D}(K)$. -/
def const (c : ℂ) : CompactBruhatSpace K where
  toFun := fun _ ↦ c
  isBruhatSmooth' := by
    have h1 := TopologicalGroup.isElementaryBruhatSmooth_indicator_const (⊤ : OpenSubgroup K) c
    have heq : (((⊤ : OpenSubgroup K) : Set K).indicator fun _ ↦ c) = fun _ ↦ c := by
      funext x; exact Set.indicator_of_mem trivial _
    rw [heq] at h1
    exact h1.isBruhatSmooth

@[simp]
theorem const_apply (c : ℂ) (x : K) : const (K := K) c x = c := rfl

/-- `CompactBruhatSpace K` is nontrivial (witnessed by `const 1`). -/
instance instNontrivial : Nontrivial (CompactBruhatSpace K) :=
  ⟨⟨const 1, 0, fun h ↦ one_ne_zero (DFunLike.congr_fun h 1)⟩⟩

end Topology

end CompactBruhatSpace

end CompactBruhat

end SchwartzBruhat
