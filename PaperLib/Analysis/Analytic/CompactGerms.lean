module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

/-!
# Real-Analytic Germs on Compact Sets and Natural `(DFS)` Inductive-Limit Topology

This module constructs the canonical algebra of real-analytic function germs along a subset
$K \subseteq \mathbb{R}^d$ with values in $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, its
Banach step spaces on open complex thickenings of $K$, and its natural compact-inductive-limit
`(DFS)` locally convex topology when $K$ is compact.

## Main declarations

* `analyticOnSetGerms`, `mem_analyticOnSetGerms_iff`, `analyticOnSetGerms.ofAnalyticOnK`,
  `analyticOnSetGerms.evalDeriv`, `analyticOnSetGerms.eval`,
  `analyticOnSetGerms.continuous_evalDeriv_on_K`,
  `analyticOnSetGerms.eq_zero_of_forall_evalDeriv_eq_zero`: real-analytic germ algebra on
  $K \subseteq \mathbb{R}^d$, jet evaluations, continuity on $K$, and jet-uniqueness identity.
* `complexThickening`, `mem_complexThickening_iff`, `analyticGermStepSubmodule`,
  `mem_analyticGermStepSubmodule_iff`, `isClosed_analyticGermStepSubmodule`,
  `analyticOnSetGerms.stepRestrict`, `analyticOnSetGerms.isCompactOperator_stepRestrict`,
  `analyticOnSetGerms.isWeaklyCompact_stepRestrict`, `analyticOnSetGerms.stepRestrict_injective`,
  `analyticOnSetGerms.stepToGerms`, `analyticOnSetGerms.stepToGerms_injective`,
  `analyticOnSetGerms.exists_stepToGerms_eq`, `analyticOnSetGerms.naturalTopology`,
  `analyticOnSetGerms.norm_evalDeriv_stepToGerms_le`, `analyticOnSetGerms.continuous_evalDeriv`,
  `analyticOnSetGerms.continuous_eval`, `analyticOnSetGerms.separatingDual_of_naturalTopology`,
  `analyticOnSetGerms.t2Space_of_naturalTopology`,
  `analyticOnSetGerms.continuousSMul_of_naturalTopology`,
  `analyticOnSetGerms.locallyConvexSpace_of_naturalTopology`,
  `analyticOnSetGerms.isVonNBounded_iff_exists_subset_image_closedBall`,
  `analyticOnSetGerms.isCompact_closure_of_isVonNBounded`: Banach step spaces, Montel compact
  bonding maps, natural `(DFS)` inductive-limit topology, regularity, and semi-Montel compactness.
* `analyticOnSetGerms.nontrivial_of_nonempty`,
  `analyticOnSetGerms.exists_coord_germ_evalDeriv_single_eq_one`,
  `analyticOnSetGerms.exists_notMem_range_stepToGerms`: non-vacuity and step-strictness witnesses.
-/

@[expose] public section

open BoundedContinuousFunction Filter Finset Function Metric Set Topology TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal

/-! ### Section 1: Canonical Ring `analyticOnSetGerms d K 𝕜` of Real-Analytic Germs on a Set -/

section AnalyticOnSetGerms

/-- The subring of germs along `𝓝ˢ K` of real-analytic `𝕜`-valued functions on `Fin d → ℝ`. -/
def analyticOnSetGerms (d : ℕ) (K : Set (Fin d → ℝ)) (𝕜 : Type*) [RCLike 𝕜] :
    Subring (Filter.Germ (𝓝ˢ K) 𝕜) where
  carrier := {φ | ∃ f : (Fin d → ℝ) → 𝕜, (∀ x ∈ K, AnalyticAt ℝ f x) ∧
    (f : Filter.Germ (𝓝ˢ K) 𝕜) = φ}
  zero_mem' := ⟨0, fun _ _ ↦ analyticAt_const, rfl⟩
  one_mem' := ⟨1, fun _ _ ↦ analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, fun x hx ↦ (hf x hx).add (hg x hx), rfl⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, fun x hx ↦ (hf x hx).neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, fun x hx ↦ (hf x hx).mul (hg x hx), rfl⟩

/-- Membership criterion for `analyticOnSetGerms d K 𝕜`. -/
theorem mem_analyticOnSetGerms_iff {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]
    {φ : Filter.Germ (𝓝ˢ K) 𝕜} :
    φ ∈ analyticOnSetGerms d K 𝕜 ↔
      ∃ f : (Fin d → ℝ) → 𝕜, (∀ x ∈ K, AnalyticAt ℝ f x) ∧ (f : Filter.Germ (𝓝ˢ K) 𝕜) = φ :=
  Iff.rfl

namespace analyticOnSetGerms

variable {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]

/-- Constant functions endow `analyticOnSetGerms d K 𝕜` with its `𝕜`-algebra structure. -/
instance instAlgebra : Algebra 𝕜 (analyticOnSetGerms d K 𝕜) :=
  RingHom.toAlgebra
    { toFun c := ⟨Filter.Germ.const c, mem_analyticOnSetGerms_iff.mpr
        ⟨fun _ ↦ c, fun _ _ ↦ analyticAt_const, rfl⟩⟩
      map_zero' := rfl, map_one' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl }

/-- Real scalar multiplication via `ℝ → 𝕜 → analyticOnSetGerms d K 𝕜`. -/
instance instModuleReal : Module ℝ (analyticOnSetGerms d K 𝕜) :=
  Module.compHom (analyticOnSetGerms d K 𝕜) (algebraMap ℝ 𝕜)

/-- Scalar-tower compatibility `ℝ → 𝕜 → analyticOnSetGerms d K 𝕜`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ 𝕜 (analyticOnSetGerms d K 𝕜) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Construct an element of `analyticOnSetGerms d K 𝕜` from a function analytic at every `x ∈ K`. -/
def ofAnalyticOnK (f : (Fin d → ℝ) → 𝕜) (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    analyticOnSetGerms d K 𝕜 :=
  ⟨(f : Filter.Germ (𝓝ˢ K) 𝕜), mem_analyticOnSetGerms_iff.mpr ⟨f, hf, rfl⟩⟩

@[simp] theorem coe_ofAnalyticOnK (f : (Fin d → ℝ) → 𝕜) (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ((ofAnalyticOnK f hf : analyticOnSetGerms d K 𝕜) : Filter.Germ (𝓝ˢ K) 𝕜) = f := rfl

@[simp, norm_cast] theorem coe_algebraMap (c : 𝕜) :
    ((algebraMap 𝕜 (analyticOnSetGerms d K 𝕜) c : analyticOnSetGerms d K 𝕜) :
      Filter.Germ (𝓝ˢ K) 𝕜) = Filter.Germ.const c := rfl

@[simp, norm_cast] theorem coe_smul (c : 𝕜) (φ : analyticOnSetGerms d K 𝕜) :
    ((c • φ : analyticOnSetGerms d K 𝕜) : Filter.Germ (𝓝ˢ K) 𝕜) =
      c • (φ : Filter.Germ (𝓝ˢ K) 𝕜) := by
  obtain ⟨f, _, hφ⟩ := mem_analyticOnSetGerms_iff.mp φ.2
  rw [Algebra.smul_def, Subring.coe_mul, coe_algebraMap, ← hφ, ← Filter.Germ.coe_smul]
  exact (Filter.Germ.coe_mul (fun _ ↦ c) f).symm.trans
    (Filter.Germ.coe_eq.mpr (.of_forall fun _ ↦ smul_eq_mul c _))

@[simp, norm_cast] theorem coe_real_smul (r : ℝ) (φ : analyticOnSetGerms d K 𝕜) :
    ((r • φ : analyticOnSetGerms d K 𝕜) : Filter.Germ (𝓝ˢ K) 𝕜) =
      (r : 𝕜) • (φ : Filter.Germ (𝓝ˢ K) 𝕜) :=
  coe_smul (r : 𝕜) φ

/-- Every element of `analyticOnSetGerms d K 𝕜` is represented by `ofAnalyticOnK f hf`. -/
theorem exists_ofAnalyticOnK (φ : analyticOnSetGerms d K 𝕜) :
    ∃ (f : (Fin d → ℝ) → 𝕜) (hf : ∀ x ∈ K, AnalyticAt ℝ f x), ofAnalyticOnK f hf = φ := by
  obtain ⟨f, hf, hφ⟩ := mem_analyticOnSetGerms_iff.mp φ.2
  exact ⟨f, hf, Subtype.ext hφ⟩

@[simp] theorem ofAnalyticOnK_zero :
    ofAnalyticOnK (K := K) (0 : (Fin d → ℝ) → 𝕜) (fun _ _ ↦ analyticAt_const) = 0 := rfl

@[simp] theorem ofAnalyticOnK_one :
    ofAnalyticOnK (K := K) (1 : (Fin d → ℝ) → 𝕜) (fun _ _ ↦ analyticAt_const) = 1 := rfl

@[simp] theorem ofAnalyticOnK_const (c : 𝕜) :
    ofAnalyticOnK (K := K) (fun _ ↦ c) (fun _ _ ↦ analyticAt_const) =
      algebraMap 𝕜 (analyticOnSetGerms d K 𝕜) c := rfl

@[simp] theorem ofAnalyticOnK_add {f g : (Fin d → ℝ) → 𝕜}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) (hg : ∀ x ∈ K, AnalyticAt ℝ g x) :
    ofAnalyticOnK (f + g) (fun x hx ↦ (hf x hx).add (hg x hx)) =
      ofAnalyticOnK f hf + ofAnalyticOnK g hg := rfl

@[simp] theorem ofAnalyticOnK_mul {f g : (Fin d → ℝ) → 𝕜}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) (hg : ∀ x ∈ K, AnalyticAt ℝ g x) :
    ofAnalyticOnK (f * g) (fun x hx ↦ (hf x hx).mul (hg x hx)) =
      ofAnalyticOnK f hf * ofAnalyticOnK g hg := rfl

@[simp] theorem ofAnalyticOnK_neg {f : (Fin d → ℝ) → 𝕜} (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ofAnalyticOnK (-f) (fun x hx ↦ (hf x hx).neg) = -ofAnalyticOnK f hf := rfl

@[simp] theorem ofAnalyticOnK_smul (c : 𝕜) {f : (Fin d → ℝ) → 𝕜}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ofAnalyticOnK (c • f) (fun x hx ↦ analyticAt_const.smul (hf x hx)) =
      c • ofAnalyticOnK f hf :=
  Subtype.ext (by rw [coe_ofAnalyticOnK, coe_smul, coe_ofAnalyticOnK, Filter.Germ.coe_smul])

@[simp] theorem ofAnalyticOnK_real_smul (r : ℝ) {f : (Fin d → ℝ) → 𝕜}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ofAnalyticOnK (r • f) (fun x hx ↦ analyticAt_const.smul (hf x hx)) =
      r • ofAnalyticOnK f hf :=
  Subtype.ext (by
    rw [coe_ofAnalyticOnK, coe_real_smul, coe_ofAnalyticOnK, ← Filter.Germ.coe_smul]
    exact Filter.Germ.coe_eq.mpr (.of_forall fun _ ↦ RCLike.real_smul_eq_coe_mul _ _))

/-- Two analytic representatives define the same germ on `K` iff they agree near `K`. -/
theorem ofAnalyticOnK_eq_iff {f g : (Fin d → ℝ) → 𝕜}
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) (hg : ∀ x ∈ K, AnalyticAt ℝ g x) :
    ofAnalyticOnK f hf = ofAnalyticOnK g hg ↔ f =ᶠ[𝓝ˢ K] g :=
  ⟨fun h ↦ Filter.Germ.coe_eq.mp (congr_arg Subtype.val h),
    fun h ↦ Subtype.ext (Filter.Germ.coe_eq.mpr h)⟩

/-- Point-derivative evaluation `φ ↦ ∂^α φ(x)` at `x ∈ K` and multi-index `α`, as a `𝕜`-linear
functional `analyticOnSetGerms d K 𝕜 →ₗ[𝕜] 𝕜`. -/
noncomputable def evalDeriv (x : K) (α : MultiIndex d) : analyticOnSetGerms d K 𝕜 →ₗ[𝕜] 𝕜 where
  toFun φ := (φ : Filter.Germ (𝓝ˢ K) 𝕜).liftOn (fun f ↦ partialDerivVec ℝ α f x)
    fun _ _ h ↦ partialDerivVec_congr_of_eventuallyEq (h.filter_mono (nhds_le_nhdsSet x.2)) α
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticOnK ψ
    rw [← ofAnalyticOnK_add]
    exact partialDerivVec_add ((hf x x.2).contDiffAt.of_le le_top)
      ((hg x x.2).contDiffAt.of_le le_top)
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
    rw [← ofAnalyticOnK_smul, RingHom.id_apply]
    change partialDerivVec ℝ α (c • f) x = c * partialDerivVec ℝ α f x
    have hcd : ContDiffAt ℝ α.degree f x := (hf x x.2).contDiffAt.of_le le_top
    let L : 𝕜 →L[ℝ] 𝕜 := (ContinuousLinearMap.mul ℝ 𝕜 c).restrictScalars ℝ
    have hfeq : c • f = L ∘ f := by ext y; simp [L, smul_eq_mul]
    rw [partialDerivVec_def, partialDerivVec_def, hfeq, L.iteratedFDeriv_comp_left hcd le_rfl]
    rfl

/-- Definitional unfolding of `evalDeriv`. -/
theorem evalDeriv_def (x : K) (α : MultiIndex d) (φ : analyticOnSetGerms d K 𝕜) :
    evalDeriv x α φ = (φ : Filter.Germ (𝓝ˢ K) 𝕜).liftOn (fun f ↦ partialDerivVec ℝ α f x)
      fun _ _ h ↦ partialDerivVec_congr_of_eventuallyEq (h.filter_mono (nhds_le_nhdsSet x.2)) α :=
  rfl

@[simp, grind =] theorem evalDeriv_ofAnalyticOnK (x : K) (α : MultiIndex d)
    (f : (Fin d → ℝ) → 𝕜) (hf : ∀ y ∈ K, AnalyticAt ℝ f y) :
    evalDeriv x α (ofAnalyticOnK f hf) = partialDerivVec ℝ α f x := rfl

/-- Point evaluation `analyticOnSetGerms d K 𝕜 →ₐ[𝕜] 𝕜` at `x ∈ K`. -/
def eval (x : K) : analyticOnSetGerms d K 𝕜 →ₐ[𝕜] 𝕜 where
  toFun φ := (φ : Filter.Germ (𝓝ˢ K) 𝕜).liftOn (fun f ↦ f x)
    fun _ _ h ↦ (h.filter_mono (nhds_le_nhdsSet x.2)).self_of_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticOnK ψ
    rw [← ofAnalyticOnK_add]; rfl
  map_mul' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticOnK ψ
    rw [← ofAnalyticOnK_mul]; rfl
  commutes' _ := rfl

@[simp, grind =] theorem eval_ofAnalyticOnK (x : K) (f : (Fin d → ℝ) → 𝕜)
    (hf : ∀ y ∈ K, AnalyticAt ℝ f y) :
    eval x (ofAnalyticOnK f hf) = f x := rfl

@[simp] theorem evalDeriv_zero (x : K) (φ : analyticOnSetGerms d K 𝕜) :
    evalDeriv x 0 φ = eval x φ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
  rw [evalDeriv_ofAnalyticOnK, eval_ofAnalyticOnK, partialDerivVec_zero]

/-- Local complexification of a `𝕜`-valued real-analytic function at `x`, via `cplxEmbed 𝕜`. -/
theorem exists_local_complexification {f : (Fin d → ℝ) → 𝕜} {x : Fin d → ℝ}
    (hf : AnalyticAt ℝ f x) :
    ∃ (r : ℝ), 0 < r ∧ ∃ (F : (Fin d → ℂ) → ℂ),
      AnalyticOnNhd ℂ F (ball (ofRealPi x) r) ∧
      ∀ y ∈ ball x r, F (ofRealPi y) = cplxEmbed 𝕜 (f y) := by
  obtain ⟨r₁, hr₁, F₁, hF₁, hF₁r, _⟩ :=
    ((RCLike.reCLM (K := 𝕜)).analyticAt _ |>.comp hf).exists_complexification
  obtain ⟨r₂, hr₂, F₂, hF₂, hF₂r, _⟩ :=
    ((RCLike.imCLM (K := 𝕜)).analyticAt _ |>.comp hf).exists_complexification
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z ↦ F₁ z + Complex.I * F₂ z,
    (hF₁.mono (ball_subset_ball (min_le_left _ _))).add
      (analyticOnNhd_const.mul (hF₂.mono (ball_subset_ball (min_le_right _ _)))),
    fun y hy ↦ ?_⟩
  have h1 := hF₁r y (ball_subset_ball (min_le_left _ _) hy)
  have h2 := hF₂r y (ball_subset_ball (min_le_right _ _) hy)
  change F₁ (fun i ↦ (y i : ℂ)) + Complex.I * F₂ (fun i ↦ (y i : ℂ)) =
    (RCLike.re (f y) : ℂ) + Complex.I * (RCLike.im (f y) : ℂ)
  rw [h1, h2]; rfl

/-- Continuity of `x ↦ evalDeriv x α φ` along `K`. -/
theorem continuous_evalDeriv_on_K (α : MultiIndex d) (φ : analyticOnSetGerms d K 𝕜) :
    Continuous (fun x : K ↦ evalDeriv x α φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hcd : ContDiffAt ℝ α.degree f x := (hf x x.2).contDiffAt.of_le le_top
  have heval : Continuous (fun L : (Fin d → ℝ) [×α.degree]→L[ℝ] 𝕜 ↦
      L fun k ↦ Pi.single (α.coordFun k) 1) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) 𝕜
      (fun k ↦ Pi.single (α.coordFun k) 1)).continuous
  exact (heval.continuousAt.comp (hcd.continuousAt_iteratedFDeriv (by simp))).comp
    continuous_subtype_val.continuousAt

/-- **Jet-uniqueness identity principle.** If all partial derivatives `evalDeriv x α φ` vanish at
every `x ∈ K` and every multi-index `α`, then `φ = 0` in `analyticOnSetGerms d K 𝕜`. -/
theorem eq_zero_of_forall_evalDeriv_eq_zero {φ : analyticOnSetGerms d K 𝕜}
    (h : ∀ (x : K) (α : MultiIndex d), evalDeriv x α φ = 0) : φ = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
  refine Subtype.ext (Filter.Germ.coe_eq.mpr ?_)
  change ∀ᶠ y in 𝓝ˢ K, f y = 0
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  obtain ⟨r, hr, F, hF_an, hFf⟩ := exists_local_complexification (hf x hx)
  have hF_x : AnalyticAt ℂ F (ofRealPi x) := hF_an _ (mem_ball_self hr)
  have hcoeff (α : MultiIndex d) : Complex.holomorphicTaylorCoeff F (ofRealPi x) α = 0 := by
    have h1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF_x α
    have h2 := partialDerivVec_eq_ofReal hF_x (eventually_of_mem (ball_mem_nhds x hr) hFf) α
    have h3 : partialDerivVec ℝ α f x = 0 := by simpa using h ⟨x, hx⟩ α
    rw [h3, map_zero] at h2
    exact (smul_eq_zero.mp (h1.symm.trans h2)).resolve_left
      (Nat.cast_ne_zero.mpr α.factorial_ne_zero)
  have hclosed : (univ.pi fun j : Fin d ↦ closedBall (ofRealPi x j) (r / 2)) ⊆
      ball (ofRealPi x) r := by
    rw [← closedBall_pi (ofRealPi x) (half_pos hr).le]
    exact closedBall_subset_ball (half_lt_self hr)
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  have hpi : ofRealPi y ∈ univ.pi fun j : Fin d ↦ ball (ofRealPi x j) (r / 2) := by
    rw [← ball_pi (ofRealPi x) (half_pos hr), mem_ball, dist_ofRealPi]; exact hy
  have hsum := Complex.hasSum_holomorphicTaylorCoeff isOpen_ball hF_an.differentiableOn
    (R := fun _ ↦ r / 2) (fun _ ↦ half_pos hr) hclosed hpi
  simp only [hcoeff, smul_zero] at hsum
  have hFy : F (ofRealPi y) = 0 := hsum.unique hasSum_zero
  exact cplxEmbed_injective 𝕜 (by
    rw [← hFf y (ball_subset_ball (half_lt_self hr).le hy), hFy, map_zero])

end analyticOnSetGerms

end AnalyticOnSetGerms

/-! ### Section 2: Complex Thickening Step Banach Spaces and Natural `(DFS)` Topology -/

section ComplexThickeningAndDFS

/-- The `n`-th open complex thickening `Metric.thickening ((n + 1)⁻¹) (ofRealPi '' K)` in
`Fin d → ℂ`. -/
noncomputable def complexThickening {d : ℕ} (K : Set (Fin d → ℝ)) (n : ℕ) : Opens (Fin d → ℂ) :=
  ⟨Metric.thickening ((n + 1 : ℝ)⁻¹) (ofRealPi '' K), Metric.isOpen_thickening⟩

/-- Membership characterization for `complexThickening K n`. -/
theorem mem_complexThickening_iff {d : ℕ} {K : Set (Fin d → ℝ)} {n : ℕ} {z : Fin d → ℂ} :
    z ∈ complexThickening K n ↔ ∃ x ∈ K, dist z (ofRealPi x) < ((n + 1 : ℝ)⁻¹) := by
  change z ∈ Metric.thickening ((n + 1 : ℝ)⁻¹) (ofRealPi '' K) ↔ _
  rw [Metric.mem_thickening_iff_exists_edist_lt]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨ofRealPi x, ⟨x, hx, rfl⟩,
      by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]⟩

/-- `ofRealPi '' K` lies inside `complexThickening K n` for every `n`. -/
theorem ofRealPi_image_subset_complexThickening {d : ℕ} (K : Set (Fin d → ℝ)) (n : ℕ) :
    ofRealPi '' K ⊆ (complexThickening K n : Set (Fin d → ℂ)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_complexThickening_iff.mpr ⟨x, hx, by rw [dist_self]; positivity⟩

/-- The closure of `complexThickening K (n + 1)` lies inside `complexThickening K n`. -/
theorem closure_complexThickening_succ_subset {d : ℕ} (K : Set (Fin d → ℝ)) (n : ℕ) :
    closure (complexThickening K (n + 1) : Set (Fin d → ℂ)) ⊆
      (complexThickening K n : Set (Fin d → ℂ)) := by
  change closure (Metric.thickening ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) (ofRealPi '' K)) ⊆
    Metric.thickening ((n + 1 : ℝ)⁻¹) (ofRealPi '' K)
  refine (Metric.closure_thickening_subset_cthickening _ _).trans ?_
  have hlt : ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) < ((n + 1 : ℝ)⁻¹) :=
    inv_strictAnti₀ (by positivity) (by push_cast; linarith)
  exact Metric.cthickening_subset_thickening' (by positivity) hlt _

/-- `complexThickening K (n + 1) ≤ complexThickening K n`. -/
theorem complexThickening_succ_le {d : ℕ} (K : Set (Fin d → ℝ)) (n : ℕ) :
    complexThickening K (n + 1) ≤ complexThickening K n :=
  subset_closure.trans (closure_complexThickening_succ_subset K n)

/-- When `K` is compact, `closure (complexThickening K (n + 1))` is compact. -/
theorem isCompact_closure_complexThickening_succ {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (n : ℕ) :
    IsCompact (closure (complexThickening K (n + 1) : Set (Fin d → ℂ))) := by
  change IsCompact (closure (Metric.thickening ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) (ofRealPi '' K)))
  exact ((hK.image (continuous_ofRealPi d)).cthickening).of_isClosed_subset isClosed_closure
    (Metric.closure_thickening_subset_cthickening _ _)

/-- Every connected component of `complexThickening K n` meets `complexThickening K (n + 1)`. -/
theorem connectedComponentIn_complexThickening_inter_succ_nonempty {d : ℕ} (K : Set (Fin d → ℝ))
    (n : ℕ) {z : Fin d → ℂ} (hz : z ∈ complexThickening K n) :
    (connectedComponentIn (complexThickening K n : Set (Fin d → ℂ)) z ∩
      (complexThickening K (n + 1) : Set (Fin d → ℂ))).Nonempty := by
  obtain ⟨x, hxK, hzx⟩ := mem_complexThickening_iff.mp hz
  have hsub := (convex_ball (ofRealPi x) ((n + 1 : ℝ)⁻¹)).isPreconnected.subset_connectedComponentIn
    (mem_ball.mpr hzx) (Metric.ball_subset_thickening (mem_image_of_mem ofRealPi hxK) _)
  exact ⟨ofRealPi x, hsub (mem_ball_self (by positivity)),
    ofRealPi_image_subset_complexThickening K (n + 1) ⟨x, hxK, rfl⟩⟩

/-- Shared finite-cover thickening lemma: if `K` is covered by real balls `ball x (r x / 2)` for
`x ∈ s` (`r x > 0`), then some `complexThickening K n` is covered by `ball (ofRealPi x) (r x)`. -/
theorem exists_complexThickening_subset_biUnion_ball {d : ℕ} {K : Set (Fin d → ℝ)}
    {s : Finset K} {r : K → ℝ} (hr : ∀ x : K, 0 < r x)
    (hs : K ⊆ ⋃ x ∈ s, ball (x : Fin d → ℝ) (r x / 2)) :
    ∃ n : ℕ, (complexThickening K n : Set (Fin d → ℂ)) ⊆
      ⋃ x ∈ s, ball (ofRealPi (x : Fin d → ℝ)) (r x) := by
  by_cases hsne : s.Nonempty
  · let δ := s.inf' hsne fun x ↦ r x / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hsne).mpr fun x _ ↦ half_pos (hr x)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun z hz ↦ ?_⟩
    obtain ⟨y, hyK, hzy⟩ := mem_complexThickening_iff.mp hz
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hyK)
    refine mem_iUnion₂.mpr ⟨x, hxs, mem_ball.mpr ?_⟩
    have hδx : δ ≤ r x / 2 := Finset.inf'_le (fun x ↦ r x / 2) hxs
    have h1 : ((n + 1 : ℝ)⁻¹) < δ := by simpa [one_div] using hn
    calc dist z (ofRealPi (x : Fin d → ℝ))
        ≤ dist z (ofRealPi y) + dist (ofRealPi y) (ofRealPi (x : Fin d → ℝ)) :=
          dist_triangle _ _ _
      _ < ((n + 1 : ℝ)⁻¹) + r x / 2 := by rw [dist_ofRealPi]; exact add_lt_add hzy hyx
      _ < r x := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hsne
    refine ⟨0, fun z hz ↦ ?_⟩
    obtain ⟨y, hyK, _⟩ := mem_complexThickening_iff.mp hz
    have := hs hyK; simp [hsne] at this

/-- The `n`-th Banach step space of bounded holomorphic functions on `complexThickening K n`
satisfying the reality constraint when `𝕜 = ℝ` (`(RCLike.I : 𝕜) = 0`). -/
def analyticGermStepSubmodule (d : ℕ) (K : Set (Fin d → ℝ)) (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Submodule ℝ (TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n)) where
  carrier := {g | (RCLike.I : 𝕜) = 0 → ∀ (x : Fin d → ℝ) (hx : ofRealPi x ∈ complexThickening K n),
    ((g : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩).im = 0}
  zero_mem' _ _ _ := by simp
  add_mem' := by
    intro g₁ g₂ hg₁ hg₂ hI x hx
    change ((g₁ : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩ +
      (g₂ : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩).im = 0
    simp [hg₁ hI x hx, hg₂ hI x hx]
  smul_mem' := by
    intro r g hg hI x hx
    change ((r : ℂ) * (g : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩).im = 0
    simp [hg hI x hx]

/-- Membership criterion for `analyticGermStepSubmodule d K 𝕜 n`. -/
theorem mem_analyticGermStepSubmodule_iff {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {g : TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n)} :
    g ∈ analyticGermStepSubmodule d K 𝕜 n ↔
      ((RCLike.I : 𝕜) = 0 → ∀ (x : Fin d → ℝ) (hx : ofRealPi x ∈ complexThickening K n),
        ((g : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩).im = 0) :=
  Iff.rfl

/-- `analyticGermStepSubmodule d K 𝕜 n` is closed in `H^∞(complexThickening K n, ℂ)`. -/
theorem isClosed_analyticGermStepSubmodule (d : ℕ) (K : Set (Fin d → ℝ)) (𝕜 : Type*) [RCLike 𝕜]
    (n : ℕ) :
    IsClosed (analyticGermStepSubmodule d K 𝕜 n :
      Set (TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n))) := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hset : (analyticGermStepSubmodule d K 𝕜 n :
        Set (TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n))) =
        ⋂ (x : Fin d → ℝ) (hx : ofRealPi x ∈ complexThickening K n),
          {g : TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n) |
            ((g : complexThickening K n →ᵇ ℂ) ⟨ofRealPi x, hx⟩).im = 0} := by
      ext g
      simp only [SetLike.mem_coe, mem_analyticGermStepSubmodule_iff, hI, true_imp_iff, mem_iInter]
      rfl
    rw [hset]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ isClosed_singleton.preimage ?_
    exact Complex.continuous_im.comp
      (((continuous_apply (⟨ofRealPi x, hx⟩ : complexThickening K n)).comp
        BoundedContinuousFunction.continuous_coe).comp continuous_subtype_val)
  · have hset : (analyticGermStepSubmodule d K 𝕜 n :
        Set (TauCeti.boundedHolomorphicFunctions ℂ (complexThickening K n))) = Set.univ := by
      ext g; simp [mem_analyticGermStepSubmodule_iff, hI]
    rw [hset]; exact isClosed_univ

/-- Each step space `analyticGermStepSubmodule d K 𝕜 n` is a real Banach space. -/
instance instCompleteSpaceAnalyticGermStepSubmodule (d : ℕ) (K : Set (Fin d → ℝ))
    (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    CompleteSpace (analyticGermStepSubmodule d K 𝕜 n) :=
  (isClosed_analyticGermStepSubmodule d K 𝕜 n).completeSpace_coe

namespace analyticOnSetGerms

section StepMaps

variable {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]

/-- Restriction bonding map between consecutive Banach step spaces. -/
noncomputable def stepRestrict (n : ℕ) :
    analyticGermStepSubmodule d K 𝕜 n →L[ℝ] analyticGermStepSubmodule d K 𝕜 (n + 1) :=
  (((TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
      (complexThickening_succ_le K n)).restrictScalars ℝ).comp
    (analyticGermStepSubmodule d K 𝕜 n).subtypeL).codRestrict
      (analyticGermStepSubmodule d K 𝕜 (n + 1)) fun g hI x hx ↦ by
        change ((TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
            (complexThickening_succ_le K n) g.1 : complexThickening K (n + 1) →ᵇ ℂ)
          ⟨ofRealPi x, hx⟩).im = 0
        rw [TauCeti.BoundedHolomorphicFunctions.restrict_apply]
        exact g.2 hI x (complexThickening_succ_le K n hx)

@[simp] theorem stepRestrict_apply (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n)
    (z : complexThickening K (n + 1)) :
    (((stepRestrict n g : analyticGermStepSubmodule d K 𝕜 (n + 1)).1 :
        complexThickening K (n + 1) →ᵇ ℂ) z) =
      ((g.1 : complexThickening K n →ᵇ ℂ) ⟨z.1, complexThickening_succ_le K n z.2⟩) :=
  TauCeti.BoundedHolomorphicFunctions.restrict_apply (complexThickening_succ_le K n) g.1 z

/-- For compact `K`, the bonding map `stepRestrict n` is a compact operator (Montel). -/
theorem isCompactOperator_stepRestrict (hK : IsCompact K) (n : ℕ) :
    IsCompactOperator (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) n) := by
  have hcomp : IsCompactOperator (TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
      (complexThickening_succ_le K n)) :=
    TauCeti.BoundedHolomorphicFunctions.isCompactOperator_restrict_of_isCompact_closure
      (isCompact_closure_complexThickening_succ hK n)
      (closure_complexThickening_succ_subset K n)
  exact (hcomp.comp_clm (analyticGermStepSubmodule d K 𝕜 n).subtypeL).codRestrict
    (fun g hI x hx ↦ by
      change ((TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
          (complexThickening_succ_le K n) g.1 : complexThickening K (n + 1) →ᵇ ℂ)
        ⟨ofRealPi x, hx⟩).im = 0
      rw [TauCeti.BoundedHolomorphicFunctions.restrict_apply]
      exact g.2 hI x (complexThickening_succ_le K n hx))
    (isClosed_analyticGermStepSubmodule d K 𝕜 (n + 1))

/-- For compact `K`, the bonding map `stepRestrict n` is weakly compact. -/
theorem isWeaklyCompact_stepRestrict (hK : IsCompact K) (n : ℕ) :
    (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) n).IsWeaklyCompact :=
  (isCompactOperator_stepRestrict hK n).isWeaklyCompact

/-- The bonding map `stepRestrict n` is injective (identity theorem on each component). -/
theorem stepRestrict_injective (n : ℕ) :
    Function.Injective (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) n) := by
  intro g₁ g₂ h
  have hinj := TauCeti.BoundedHolomorphicFunctions.restrict_injective (E := ℂ)
    (complexThickening_succ_le K n)
    (fun z hz ↦ connectedComponentIn_complexThickening_inter_succ_nonempty K n hz)
  have hsub : TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
      (complexThickening_succ_le K n) g₁.1 =
      TauCeti.BoundedHolomorphicFunctions.restrict (E := ℂ)
        (complexThickening_succ_le K n) g₂.1 :=
    Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
      have hz := congr_arg (fun g : analyticGermStepSubmodule d K 𝕜 (n + 1) ↦
        (g.1 : complexThickening K (n + 1) →ᵇ ℂ) z) h
      rw [TauCeti.BoundedHolomorphicFunctions.restrict_apply,
        TauCeti.BoundedHolomorphicFunctions.restrict_apply]
      simpa only [stepRestrict_apply] using hz)
  exact Subtype.ext (hinj hsub)

/-- Restriction of a bounded holomorphic function on `complexThickening K n` along `ofRealPi` is
real-analytic at every point of `K`. -/
theorem analyticAt_cplxEmbedSymm_extend {n : ℕ}
    (g : analyticGermStepSubmodule d K 𝕜 n) {x : Fin d → ℝ} (hx : x ∈ K) :
    AnalyticAt ℝ (fun y : Fin d → ℝ ↦
      cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y))) x := by
  have hxU := ofRealPi_image_subset_complexThickening K n ⟨x, hx, rfl⟩
  have hAn : AnalyticAt ℂ (TauCeti.BoundedHolomorphicFunctions.extend g.1) (ofRealPi x) :=
    (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend
      g.1).analyticAt_of_finiteDimensional ((complexThickening K n).isOpen.mem_nhds hxU)
  have hAnR : AnalyticAt ℝ (fun y : Fin d → ℝ ↦
      TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPiCLM d y)) x :=
    (hAn.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap (u := ofRealPiCLM d)
  exact ((cplxEmbedSymmCLM 𝕜).analyticAt _).comp hAnR

/-- Canonical `ℝ`-linear map sending each step Banach space `analyticGermStepSubmodule d K 𝕜 n`
into `analyticOnSetGerms d K 𝕜` by restriction along `ofRealPi`. -/
noncomputable def stepToGerms (n : ℕ) :
    analyticGermStepSubmodule d K 𝕜 n →ₗ[ℝ] analyticOnSetGerms d K 𝕜 where
  toFun g := ofAnalyticOnK
    (fun y ↦ cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)))
    (fun _ hx ↦ analyticAt_cplxEmbedSymm_extend g hx)
  map_add' g₁ g₂ := by
    refine Subtype.ext (Filter.Germ.coe_eq.mpr ?_)
    change ∀ᶠ y in 𝓝ˢ K,
      cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend (g₁.1 + g₂.1) (ofRealPi y)) =
        cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g₁.1 (ofRealPi y)) +
          cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g₂.1 (ofRealPi y))
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 x :=
      (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
        ((complexThickening K n).isOpen.mem_nhds
          (ofRealPi_image_subset_complexThickening K n ⟨x, hx, rfl⟩))
    filter_upwards [hpre] with y hy
    rw [TauCeti.BoundedHolomorphicFunctions.extend_apply (g₁.1 + g₂.1) ⟨ofRealPi y, hy⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply g₁.1 ⟨ofRealPi y, hy⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply g₂.1 ⟨ofRealPi y, hy⟩, ← map_add]
    rfl
  map_smul' r g := by
    rw [RingHom.id_apply, ← ofAnalyticOnK_real_smul]
    refine Subtype.ext (Filter.Germ.coe_eq.mpr ?_)
    change ∀ᶠ y in 𝓝ˢ K,
      cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend ((r : ℂ) • g.1) (ofRealPi y)) =
        r • cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y))
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 x :=
      (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
        ((complexThickening K n).isOpen.mem_nhds
          (ofRealPi_image_subset_complexThickening K n ⟨x, hx, rfl⟩))
    filter_upwards [hpre] with y hy
    rw [TauCeti.BoundedHolomorphicFunctions.extend_apply ((r : ℂ) • g.1) ⟨ofRealPi y, hy⟩,
      TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 ⟨ofRealPi y, hy⟩, ← map_smul]
    rfl

/-- Definitional evaluation of `stepToGerms`. -/
theorem stepToGerms_apply (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n) :
    stepToGerms n g = ofAnalyticOnK
      (fun y ↦ cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)))
      (fun _ hx ↦ analyticAt_cplxEmbedSymm_extend g hx) := rfl

/-- Compatibility of `stepToGerms` with the restriction bonding maps `stepRestrict`. -/
@[simp] theorem stepToGerms_stepRestrict (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n) :
    stepToGerms (n + 1) (stepRestrict n g) = stepToGerms n g := by
  refine Subtype.ext (Filter.Germ.coe_eq.mpr ?_)
  change ∀ᶠ y in 𝓝ˢ K,
    cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend (stepRestrict n g).1 (ofRealPi y)) =
      cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y))
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  have hpre : ofRealPi ⁻¹' (complexThickening K (n + 1) : Set (Fin d → ℂ)) ∈ 𝓝 x :=
    (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
      ((complexThickening K (n + 1)).isOpen.mem_nhds
        (ofRealPi_image_subset_complexThickening K (n + 1) ⟨x, hx, rfl⟩))
  filter_upwards [hpre] with y hy
  rw [TauCeti.BoundedHolomorphicFunctions.extend_apply (stepRestrict n g).1 ⟨ofRealPi y, hy⟩,
    TauCeti.BoundedHolomorphicFunctions.extend_apply g.1
      ⟨ofRealPi y, complexThickening_succ_le K n hy⟩, stepRestrict_apply]

/-- Compatibility of `evalDeriv` with `stepToGerms`. -/
theorem cplxEmbed_evalDeriv_stepToGerms (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n)
    (x : K) (α : MultiIndex d) :
    cplxEmbed 𝕜 (evalDeriv x α (stepToGerms n g)) =
      partialDerivVec ℂ α (TauCeti.BoundedHolomorphicFunctions.extend g.1) (ofRealPi x) := by
  have hxU := ofRealPi_image_subset_complexThickening K n ⟨x.1, x.2, rfl⟩
  have hAn : AnalyticAt ℂ (TauCeti.BoundedHolomorphicFunctions.extend g.1) (ofRealPi x) :=
    (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend
      g.1).analyticAt_of_finiteDimensional ((complexThickening K n).isOpen.mem_nhds hxU)
  have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 (x : Fin d → ℝ) :=
    (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
      ((complexThickening K n).isOpen.mem_nhds hxU)
  have hFf : ∀ᶠ y in 𝓝 (x : Fin d → ℝ),
      TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y) =
        cplxEmbed 𝕜 (cplxEmbedSymm 𝕜
          (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y))) := by
    filter_upwards [hpre] with y hy
    rw [cplxEmbed_cplxEmbedSymm 𝕜]
    intro hI
    rw [TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 ⟨ofRealPi y, hy⟩]
    exact g.2 hI y hy
  exact (partialDerivVec_eq_ofReal hAn hFf α).symm

/-- Each canonical map `stepToGerms n` is injective. -/
theorem stepToGerms_injective (n : ℕ) :
    Function.Injective (stepToGerms (d := d) (K := K) (𝕜 := 𝕜) n) := by
  refine (injective_iff_map_eq_zero _).mpr fun g hg ↦ ?_
  have hev : (fun y : Fin d → ℝ ↦
      cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y))) =ᶠ[𝓝ˢ K] 0 :=
    Filter.Germ.coe_eq.mp (congr_arg Subtype.val hg)
  have hAnOn :=
    (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend
      g.1).analyticOnNhd_of_finiteDimensional (complexThickening K n).isOpen
  refine Subtype.ext (Subtype.ext (BoundedContinuousFunction.ext fun z ↦ ?_))
  obtain ⟨x, hxK, hzx⟩ := mem_complexThickening_iff.mp z.2
  have hball_sub : ball (ofRealPi x) ((n + 1 : ℝ)⁻¹) ⊆
      (complexThickening K n : Set (Fin d → ℂ)) :=
    Metric.ball_subset_thickening (mem_image_of_mem ofRealPi hxK) _
  have hreal0 : ∀ᶠ y in 𝓝 x, TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y) = 0 := by
    have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 x :=
      (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
        ((complexThickening K n).isOpen.mem_nhds (hball_sub (mem_ball_self (by positivity))))
    filter_upwards [hev.filter_mono (nhds_le_nhdsSet hxK), hpre] with y hy0 hyU
    have him : (RCLike.I : 𝕜) = 0 →
        (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)).im = 0 := fun hI ↦ by
      rw [TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 ⟨ofRealPi y, hyU⟩]
      exact g.2 hI y hyU
    have hy0' :
        cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)) = 0 := hy0
    rw [← cplxEmbed_cplxEmbedSymm 𝕜 him, hy0', map_zero]
  have hev0 : TauCeti.BoundedHolomorphicFunctions.extend g.1 =ᶠ[𝓝 (ofRealPi x)] 0 :=
    (hAnOn _ (hball_sub (mem_ball_self (by positivity)))).eventually_eq_zero_of_eventually_real
      hreal0
  have hzero := (hAnOn.mono hball_sub).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (ofRealPi x) ((n + 1 : ℝ)⁻¹)).isPreconnected
    (mem_ball_self (by positivity)) hev0 (mem_ball.mpr hzx)
  rw [← TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 z, hzero]
  rfl

private lemma exists_local_bounded_complexification {f : (Fin d → ℝ) → 𝕜} {x : Fin d → ℝ}
    (hf : AnalyticAt ℝ f x) :
    ∃ (r : ℝ), 0 < r ∧ ∃ (F : (Fin d → ℂ) → ℂ) (M : ℝ),
      AnalyticOnNhd ℂ F (ball (ofRealPi x) r) ∧
      (∀ y ∈ ball x r, F (ofRealPi y) = cplxEmbed 𝕜 (f y)) ∧
      (∀ z ∈ ball (ofRealPi x) r, ‖F z‖ ≤ M) := by
  obtain ⟨r₀, hr₀, F, hFan, hFr⟩ := exists_local_complexification hf
  have hcl_sub : closedBall (ofRealPi x) (r₀ / 2) ⊆ ball (ofRealPi x) r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (ofRealPi x) (r₀ / 2)).exists_bound_of_continuousOn
    (hFan.continuousOn.mono hcl_sub)
  exact ⟨r₀ / 2, half_pos hr₀, F, M, hFan.mono (ball_subset_closedBall.trans hcl_sub),
    fun y hy ↦ hFr y (ball_subset_ball (half_lt_self hr₀).le hy),
    fun z hz ↦ hM z (ball_subset_closedBall hz)⟩

private lemma eqOn_ball_inter_of_real_eq {f : (Fin d → ℝ) → 𝕜} {x₁ x₂ : Fin d → ℝ}
    {r₁ r₂ : ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ (ball (ofRealPi x₁) r₁))
    (hF₂ : AnalyticOnNhd ℂ F₂ (ball (ofRealPi x₂) r₂))
    (hF₁r : ∀ y ∈ ball x₁ r₁, F₁ (ofRealPi y) = cplxEmbed 𝕜 (f y))
    (hF₂r : ∀ y ∈ ball x₂ r₂, F₂ (ofRealPi y) = cplxEmbed 𝕜 (f y)) :
    EqOn F₁ F₂ (ball (ofRealPi x₁) r₁ ∩ ball (ofRealPi x₂) r₂) := by
  intro z ⟨hz₁, hz₂⟩
  let a : Fin d → ℝ := fun i ↦ (z i).re
  have ha₁ : a ∈ ball x₁ r₁ := Complex.pi_re_mem_ball hz₁
  have ha₂ : a ∈ ball x₂ r₂ := Complex.pi_re_mem_ball hz₂
  have ha₁c : ofRealPi a ∈ ball (ofRealPi x₁) r₁ := Complex.pi_ofReal_re_mem_ball hz₁
  have ha₂c : ofRealPi a ∈ ball (ofRealPi x₂) r₂ := Complex.pi_ofReal_re_mem_ball hz₂
  have hev_real : ∀ᶠ y in 𝓝 a, F₁ (ofRealPi y) = F₂ (ofRealPi y) := by
    filter_upwards [isOpen_ball.mem_nhds ha₁, isOpen_ball.mem_nhds ha₂] with y hy₁ hy₂
    rw [hF₁r y hy₁, hF₂r y hy₂]
  have hev_c := (hF₁ _ ha₁c).eventuallyEq_of_eventually_real (hF₂ _ ha₂c) hev_real
  exact (hF₁.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hF₂.mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨ha₁c, ha₂c⟩ hev_c ⟨hz₁, hz₂⟩

/-- **Surjectivity of the step family on compact `K`.** Every germ `φ ∈ analyticOnSetGerms d K 𝕜`
extends to a bounded holomorphic function in `analyticGermStepSubmodule d K 𝕜 n` for some `n`. -/
theorem exists_stepToGerms_eq (hK : IsCompact K) (φ : analyticOnSetGerms d K 𝕜) :
    ∃ (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n), stepToGerms n g = φ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticOnK φ
  choose r hr F M hFan hFr hFM using fun x : K ↦ exists_local_bounded_complexification (hf x.1 x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K ↦ ball (x : Fin d → ℝ) (r x / 2)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩)
  have hcompat (x₁ x₂ : K) :
      EqOn (F x₁) (F x₂)
        (ball (ofRealPi (x₁ : Fin d → ℝ)) (r x₁) ∩ ball (ofRealPi (x₂ : Fin d → ℝ)) (r x₂)) :=
    eqOn_ball_inter_of_real_eq (hFan x₁) (hFan x₂) (hFr x₁) (hFr x₂)
  obtain ⟨n, hn⟩ := exists_complexThickening_subset_biUnion_ball hr hs
  classical
  let G : (Fin d → ℂ) → ℂ := fun z ↦
    if h : ∃ x ∈ s, z ∈ ball (ofRealPi (x : Fin d → ℝ)) (r x) then
      F (Classical.choose h) z
    else 0
  have hG_eq {x : K} (hx : x ∈ s) {z : Fin d → ℂ}
      (hz : z ∈ ball (ofRealPi (x : Fin d → ℝ)) (r x)) : G z = F x z := by
    have hex : ∃ y ∈ s, z ∈ ball (ofRealPi (y : Fin d → ℝ)) (r y) := ⟨x, hx, hz⟩
    simp only [G, hex, ↓reduceDIte]
    exact hcompat (Classical.choose hex) x ⟨(Classical.choose_spec hex).2, hz⟩
  have hG_diff : DifferentiableOn ℂ G (complexThickening K n) := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hn hz)
    have hev : G =ᶠ[𝓝 z] F x :=
      eventually_of_mem (isOpen_ball.mem_nhds hzx) fun w hw ↦ hG_eq hxs hw
    exact ((hFan x z hzx).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  let Mmax : ℝ := ∑ x ∈ s, max (M x) 0
  have hG_bound : ∀ z ∈ complexThickening K n, ‖G z‖ ≤ Mmax := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hn hz)
    rw [hG_eq hxs hzx]
    exact (hFM x z hzx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun y _ ↦ le_max_right (M y) 0) hxs))
  let g₀ := TauCeti.BoundedHolomorphicFunctions.of (complexThickening K n) G hG_diff Mmax hG_bound
  have hg₀_mem : g₀ ∈ analyticGermStepSubmodule d K 𝕜 n := by
    intro hI y hy
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hn hy)
    rw [TauCeti.BoundedHolomorphicFunctions.of_apply]
    rw [hG_eq hxs hyx, hFr x y (by simpa [mem_ball, dist_ofRealPi] using hyx), cplxEmbed_im]
    have h := RCLike.re_add_im (f y); rw [hI, mul_zero, add_zero] at h; rw [← h, RCLike.ofReal_im]
  refine ⟨n, ⟨g₀, hg₀_mem⟩, Subtype.ext (Filter.Germ.coe_eq.mpr ?_)⟩
  change ∀ᶠ y in 𝓝ˢ K,
    cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g₀ (ofRealPi y)) = f y
  rw [eventually_nhdsSet_iff_forall]
  intro y hyK
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hyK)
  have hy_ball : y ∈ ball (x : Fin d → ℝ) (r x) := ball_subset_ball (half_lt_self (hr x)).le hyx
  have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 y :=
    (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
      ((complexThickening K n).isOpen.mem_nhds
        (ofRealPi_image_subset_complexThickening K n ⟨y, hyK, rfl⟩))
  filter_upwards [isOpen_ball.mem_nhds hy_ball, hpre] with w hw hwU
  rw [TauCeti.BoundedHolomorphicFunctions.extend_apply g₀ ⟨ofRealPi w, hwU⟩,
    TauCeti.BoundedHolomorphicFunctions.of_apply]
  rw [hG_eq hxs (by simpa [mem_ball, dist_ofRealPi] using hw), hFr x w hw,
    cplxEmbedSymm_cplxEmbed]

end StepMaps

/-- The natural locally convex `(DFS)` inductive-limit topology on `analyticOnSetGerms d K 𝕜`,
defined as the final locally convex topology of `stepToGerms`. -/
@[instance_reducible]
noncomputable def naturalTopology (d : ℕ) (K : Set (Fin d → ℝ)) (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace (analyticOnSetGerms d K 𝕜) :=
  TauCeti.finalLocallyConvexTopology (stepToGerms (d := d) (K := K) (𝕜 := 𝕜))

section NaturalTopologyProps

variable {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]

/-- Cauchy continuity estimate on each step space: `evalDeriv x α ∘ stepToGerms n` is bounded
by `α! * (2 * (n + 1)) ^ |α|` times the step norm. -/
theorem norm_evalDeriv_stepToGerms_le (n : ℕ) (g : analyticGermStepSubmodule d K 𝕜 n)
    (x : K) (α : MultiIndex d) :
    ‖evalDeriv x α (stepToGerms n g)‖ ≤
      ‖g‖ * (α.factorial : ℝ) * (2 * ((n : ℝ) + 1)) ^ α.degree := by
  let r : ℝ := (2 * ((n : ℝ) + 1))⁻¹
  have hr : 0 < r := by positivity
  have hsub : closedBall (ofRealPi x) r ⊆ (complexThickening K n : Set (Fin d → ℂ)) := fun z hz ↦
    mem_complexThickening_iff.mpr ⟨x.1, x.2, (mem_closedBall.mp hz).trans_lt
      (inv_strictAnti₀ (by positivity) (by linarith))⟩
  rw [← norm_cplxEmbed 𝕜, cplxEmbed_evalDeriv_stepToGerms n g x α]
  have h := norm_partialDerivVec_le_of_bound (complexThickening K n).isOpen
    (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend g.1) hr hsub
    (fun z _ ↦ (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le g.1 z).trans_eq rfl) α
  simpa [r, inv_inv] using h

/-- In `naturalTopology d K 𝕜`, every point-derivative evaluation `evalDeriv x α` is continuous. -/
theorem continuous_evalDeriv (x : K) (α : MultiIndex d) :
    @Continuous (analyticOnSetGerms d K 𝕜) 𝕜 (naturalTopology d K 𝕜) inferInstance
      (evalDeriv x α) := by
  let _ := naturalTopology d K 𝕜
  refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (stepToGerms (d := d) (K := K) (𝕜 := 𝕜)) ((evalDeriv x α).restrictScalars ℝ)).mpr fun n ↦ ?_
  let L : analyticGermStepSubmodule d K 𝕜 n →ₗ[ℝ] 𝕜 :=
    ((evalDeriv x α).restrictScalars ℝ).comp (stepToGerms n)
  exact (L.mkContinuous ((α.factorial : ℝ) * (2 * ((n : ℝ) + 1)) ^ α.degree) fun g ↦ by
    simpa [L, mul_comm, mul_left_comm, mul_assoc] using
      norm_evalDeriv_stepToGerms_le n g x α).continuous

/-- In `naturalTopology d K 𝕜`, point evaluation `eval x` is continuous. -/
theorem continuous_eval (x : K) :
    @Continuous (analyticOnSetGerms d K 𝕜) 𝕜 (naturalTopology d K 𝕜) inferInstance (eval x) := by
  have heq : (eval (d := d) (K := K) (𝕜 := 𝕜) x : analyticOnSetGerms d K 𝕜 → 𝕜) =
      evalDeriv x 0 := funext fun φ ↦ (evalDeriv_zero x φ).symm
  rw [heq]
  exact continuous_evalDeriv x 0

/-- `analyticOnSetGerms d K 𝕜` with `naturalTopology d K 𝕜` has a separating continuous real
dual. -/
theorem separatingDual_of_naturalTopology :
    @SeparatingDual ℝ (analyticOnSetGerms d K 𝕜) _ _ (naturalTopology d K 𝕜) _ _ := by
  let _ := naturalTopology d K 𝕜
  refine ⟨fun φ hφ ↦ ?_⟩
  have hex : ∃ (x : K) (α : MultiIndex d), evalDeriv x α φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (eq_zero_of_forall_evalDeriv_eq_zero h)
  obtain ⟨x, α, hne⟩ := hex
  by_cases hre : RCLike.re (evalDeriv x α φ) ≠ 0
  · exact ⟨⟨(RCLike.reCLM.toLinearMap).comp ((evalDeriv x α).restrictScalars ℝ),
      RCLike.reCLM.continuous.comp (continuous_evalDeriv x α)⟩, hre⟩
  · push Not at hre
    have him : RCLike.im (evalDeriv x α φ) ≠ 0 := fun him0 ↦
      hne (RCLike.ext (by simp [hre]) (by simp [him0]))
    exact ⟨⟨(RCLike.imCLM.toLinearMap).comp ((evalDeriv x α).restrictScalars ℝ),
      RCLike.imCLM.continuous.comp (continuous_evalDeriv x α)⟩, him⟩

/-- `analyticOnSetGerms d K 𝕜` with `naturalTopology d K 𝕜` is Hausdorff (`T2Space`). -/
theorem t2Space_of_naturalTopology :
    @T2Space (analyticOnSetGerms d K 𝕜) (naturalTopology d K 𝕜) := by
  let _ := naturalTopology d K 𝕜
  have _ : SeparatingDual ℝ (analyticOnSetGerms d K 𝕜) := separatingDual_of_naturalTopology
  exact SeparatingDual.t2Space (R := ℝ)

/-- Continuous `𝕜`-scalar multiplication on `analyticOnSetGerms d K 𝕜` in `naturalTopology`. -/
theorem continuousSMul_of_naturalTopology :
    @ContinuousSMul 𝕜 (analyticOnSetGerms d K 𝕜) _ _ (naturalTopology d K 𝕜) := by
  let _ := naturalTopology d K 𝕜
  have hI_cont : Continuous (fun φ : analyticOnSetGerms d K 𝕜 ↦ (RCLike.I : 𝕜) • φ) := by
    let T : analyticOnSetGerms d K 𝕜 →ₗ[ℝ] analyticOnSetGerms d K 𝕜 :=
      { toFun φ := (RCLike.I : 𝕜) • φ
        map_add' φ ψ := smul_add _ _ _
        map_smul' r φ := by
          simp only [RingHom.id_apply, ← algebraMap_smul 𝕜 r, smul_comm (RCLike.I : 𝕜)] }
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (stepToGerms (d := d) (K := K) (𝕜 := 𝕜)) T).mpr fun n ↦ ?_
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · have hzero : (T ∘ stepToGerms n) = 0 := by ext g; simp [T, hI]
      rw [hzero]; exact continuous_const
    · have hIne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at hI
      let mulI : analyticGermStepSubmodule d K 𝕜 n →L[ℝ] analyticGermStepSubmodule d K 𝕜 n :=
        (((Complex.I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ).comp
          (analyticGermStepSubmodule d K 𝕜 n).subtypeL).codRestrict
            (analyticGermStepSubmodule d K 𝕜 n) fun _ hI' ↦ absurd hI' hIne
      have hfac : (T ∘ stepToGerms n) = (stepToGerms n) ∘ mulI := by
        funext g
        change (RCLike.I : 𝕜) • stepToGerms n g = stepToGerms n (mulI g)
        rw [stepToGerms_apply, stepToGerms_apply, ← ofAnalyticOnK_smul]
        refine Subtype.ext (Filter.Germ.coe_eq.mpr ?_)
        change ∀ᶠ y in 𝓝ˢ K,
          (RCLike.I : 𝕜) * cplxEmbedSymm 𝕜
              (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)) =
            cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend (mulI g).1 (ofRealPi y))
        rw [eventually_nhdsSet_iff_forall]
        intro x hx
        have hpre : ofRealPi ⁻¹' (complexThickening K n : Set (Fin d → ℂ)) ∈ 𝓝 x :=
          (continuous_ofRealPi d).continuousAt.preimage_mem_nhds
            ((complexThickening K n).isOpen.mem_nhds
              (ofRealPi_image_subset_complexThickening K n ⟨x, hx, rfl⟩))
        filter_upwards [hpre] with y hy
        rw [TauCeti.BoundedHolomorphicFunctions.extend_apply (mulI g).1 ⟨ofRealPi y, hy⟩,
          TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 ⟨ofRealPi y, hy⟩]
        change (RCLike.I : 𝕜) * cplxEmbedSymm 𝕜 _ =
          cplxEmbedSymm 𝕜 (Complex.I * ((g.1 : complexThickening K n →ᵇ ℂ) ⟨ofRealPi y, hy⟩))
        have hcI : cplxEmbed 𝕜 (RCLike.I : 𝕜) = Complex.I := by
          rw [cplxEmbed_apply, RCLike.I_re, hI]; simp
        rw [← hcI, cplxEmbedSymm_mul_cplxEmbed 𝕜 (fun hI' ↦ absurd hI' hIne)]
      rw [hfac]
      exact (TauCeti.FinalLocallyConvexTopology.continuous _ n).comp mulI.continuous
  refine ⟨?_⟩
  have heq : (fun p : 𝕜 × analyticOnSetGerms d K 𝕜 ↦ p.1 • p.2) =
      fun p ↦ RCLike.re p.1 • p.2 + RCLike.im p.1 • ((RCLike.I : 𝕜) • p.2) := by
    ext ⟨c, φ⟩
    conv_lhs => rw [← RCLike.re_add_im c, add_smul, mul_smul]
    rfl
  rw [heq]
  exact (continuous_smul.comp
      ((RCLike.reCLM.continuous.comp continuous_fst).prodMk continuous_snd)).add
    (continuous_smul.comp ((RCLike.imCLM.continuous.comp continuous_fst).prodMk
      (hI_cont.comp continuous_snd)))

/-- `analyticOnSetGerms d K 𝕜` with `naturalTopology d K 𝕜` is locally convex over `𝕜`. -/
theorem locallyConvexSpace_of_naturalTopology :
    @LocallyConvexSpace 𝕜 (analyticOnSetGerms d K 𝕜) _ _ _ _ (naturalTopology d K 𝕜) := by
  let _ := naturalTopology d K 𝕜
  exact LocallyConvexSpace.of_real (E := analyticOnSetGerms d K 𝕜)

/-- **Regularity of the natural `(DFS)` inductive limit.** When `K` is compact, a subset `A` of
`analyticOnSetGerms d K 𝕜` is von Neumann bounded over `ℝ` if and only if it lies in the image of a
closed ball `closedBall 0 R` of a single Banach step space `analyticGermStepSubmodule d K 𝕜 j`. -/
theorem isVonNBounded_iff_exists_subset_image_closedBall (hK : IsCompact K)
    {A : Set (analyticOnSetGerms d K 𝕜)} :
    @Bornology.IsVonNBounded ℝ (analyticOnSetGerms d K 𝕜) _ _ _ (naturalTopology d K 𝕜) A ↔
      ∃ (j : ℕ) (R : ℝ), A ⊆ stepToGerms j '' closedBall 0 R := by
  let _ := naturalTopology d K 𝕜
  have _ : SeparatingDual ℝ (analyticOnSetGerms d K 𝕜) := separatingDual_of_naturalTopology
  let ι : ∀ n, analyticGermStepSubmodule d K 𝕜 n →L[ℝ] analyticOnSetGerms d K 𝕜 :=
    fun n ↦ ⟨stepToGerms n,
      TauCeti.FinalLocallyConvexTopology.continuous (stepToGerms (d := d) (K := K) (𝕜 := 𝕜)) n⟩
  exact TauCeti.isVonNBounded_iff_exists_subset_image_closedBall
    (T := stepRestrict (d := d) (K := K) (𝕜 := 𝕜)) (ι := ι)
    (fun n ↦ isWeaklyCompact_stepRestrict hK n)
    (fun n ↦ ContinuousLinearMap.ext fun g ↦ stepToGerms_stepRestrict n g)
    (fun n ↦ stepToGerms_injective n)
    (fun φ ↦ exists_stepToGerms_eq hK φ)
    (fun ψ hψ ↦ (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (stepToGerms (d := d) (K := K) (𝕜 := 𝕜)) ψ).mpr hψ)

/-- **Semi-Montel compactness.** When `K` is compact, every von Neumann bounded subset of
`analyticOnSetGerms d K 𝕜` has compact closure in `naturalTopology d K 𝕜`. -/
theorem isCompact_closure_of_isVonNBounded (hK : IsCompact K)
    {A : Set (analyticOnSetGerms d K 𝕜)}
    (hA : @Bornology.IsVonNBounded ℝ (analyticOnSetGerms d K 𝕜) _ _ _ (naturalTopology d K 𝕜) A) :
    @IsCompact (analyticOnSetGerms d K 𝕜) (naturalTopology d K 𝕜)
      (@closure (analyticOnSetGerms d K 𝕜) (naturalTopology d K 𝕜) A) := by
  let _ := naturalTopology d K 𝕜
  have _ : T2Space (analyticOnSetGerms d K 𝕜) := t2Space_of_naturalTopology
  obtain ⟨j, R, hAR⟩ := (isVonNBounded_iff_exists_subset_image_closedBall hK).mp hA
  have hcomp_step : IsCompact (closure (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) j ''
      closedBall 0 R)) :=
    (isCompactOperator_stepRestrict hK j).isCompact_closure_image_closedBall R
  have hcomp_img : IsCompact (stepToGerms (j + 1) ''
      closure (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) j '' closedBall 0 R)) :=
    hcomp_step.image (TauCeti.FinalLocallyConvexTopology.continuous
      (stepToGerms (d := d) (K := K) (𝕜 := 𝕜)) (j + 1))
  have hA_sub : A ⊆ stepToGerms (j + 1) ''
      closure (stepRestrict (d := d) (K := K) (𝕜 := 𝕜) j '' closedBall 0 R) := fun φ hφ ↦ by
    obtain ⟨g, hg, rfl⟩ := hAR hφ
    exact ⟨stepRestrict j g, subset_closure ⟨g, hg, rfl⟩, stepToGerms_stepRestrict j g⟩
  exact hcomp_img.of_isClosed_subset isClosed_closure
    (closure_minimal hA_sub hcomp_img.isClosed)

end NaturalTopologyProps

end analyticOnSetGerms

end ComplexThickeningAndDFS

/-! ### Section 3: Non-Vacuity and Step-Strictness Witnesses -/

section Witnesses

namespace analyticOnSetGerms

/-- Whenever `K ⊆ Fin d → ℝ` is nonempty, `analyticOnSetGerms d K 𝕜` is nontrivial. -/
theorem nontrivial_of_nonempty {d : ℕ} {K : Set (Fin d → ℝ)} {𝕜 : Type*} [RCLike 𝕜]
    (hK : K.Nonempty) : Nontrivial (analyticOnSetGerms d K 𝕜) := by
  obtain ⟨x, hx⟩ := hK
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h01 := congr_arg (eval (d := d) (K := K) (𝕜 := 𝕜) ⟨x, hx⟩) h
  simp at h01

/-- Concrete coordinate germ in `analyticOnSetGerms d K 𝕜` whose first partial derivative along
coordinate `i` equals `1`. -/
theorem exists_coord_germ_evalDeriv_single_eq_one {d : ℕ} {K : Set (Fin d → ℝ)}
    {𝕜 : Type*} [RCLike 𝕜] (x : K) (i : Fin d) :
    ∃ φ : analyticOnSetGerms d K 𝕜, eval x φ = (x.1 i : 𝕜) ∧
      evalDeriv x (Pi.single i 1) φ = 1 := by
  let L : (Fin d → ℝ) →L[ℝ] 𝕜 := RCLike.ofRealCLM.comp (ContinuousLinearMap.proj i)
  refine ⟨ofAnalyticOnK L fun y _ ↦ L.analyticAt y, rfl, ?_⟩
  rw [evalDeriv_ofAnalyticOnK]
  have h1 := partialDerivVec_single_add (𝕜 := ℝ) (f := L) (x := x.1) i 0
    (L.contDiff.contDiffAt.of_le le_top)
  simp only [add_zero] at h1
  have h0 : partialDerivVec ℝ (0 : MultiIndex d) L = L :=
    funext fun y ↦ partialDerivVec_zero L y
  rw [h1, h0, L.fderiv]
  simp [L]

/-- **Step-strictness witness on `{0} ⊆ Fin 1 → ℝ`.** For every step `n : ℕ`, there exists a
real-analytic germ on `{0}` (namely `(1 + (n + 2)² x²)⁻¹`) outside the range of `stepToGerms n`,
showing that the inductive-limit filtration is strictly increasing. -/
theorem exists_notMem_range_stepToGerms (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ φ : analyticOnSetGerms 1 ({0} : Set (Fin 1 → ℝ)) 𝕜,
      φ ∉ Set.range (stepToGerms (d := 1) (K := {0}) (𝕜 := 𝕜) n) := by
  let a : ℝ := (n : ℝ) + 2
  have ha : 0 < a := by positivity
  let pR : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  let pC : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  let f : (Fin 1 → ℝ) → 𝕜 := fun x ↦ (((1 + (a * x 0) ^ 2)⁻¹ : ℝ) : 𝕜)
  have hf_an : ∀ x ∈ ({0} : Set (Fin 1 → ℝ)), AnalyticAt ℝ f x := by
    rintro x rfl
    have hpoly : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ 1 + (a * y 0) ^ 2) 0 :=
      analyticAt_const.add ((analyticAt_const.mul (pR.analyticAt 0)).pow 2)
    exact ((RCLike.ofRealCLM (K := 𝕜)).analyticAt _).comp (hpoly.inv (by norm_num))
  refine ⟨ofAnalyticOnK f hf_an, ?_⟩
  rintro ⟨g, hg⟩
  have ha_lt : a⁻¹ < ((n + 1 : ℝ)⁻¹) := inv_strictAnti₀ (by positivity) (by dsimp [a]; linarith)
  have hsub : ball (0 : Fin 1 → ℂ) a⁻¹ ⊆ (complexThickening ({0} : Set (Fin 1 → ℝ)) n : Set _) :=
    fun z hz ↦ mem_complexThickening_iff.mpr ⟨0, mem_singleton 0,
      by simpa [ofRealPi_zero] using (mem_ball.mp hz).trans ha_lt⟩
  let F : (Fin 1 → ℂ) → ℂ := fun z ↦ (1 + ((a : ℂ) * z 0) ^ 2)⁻¹
  have hdenom_ne {z : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) a⁻¹) :
      1 + ((a : ℂ) * z 0) ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖((a : ℂ) * z 0) ^ 2‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    have hlt : ‖(a : ℂ) * z 0‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      calc a * ‖z 0‖ < a * a⁻¹ :=
            mul_lt_mul_of_pos_left ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)) ha
        _ = 1 := mul_inv_cancel₀ ha.ne'
    rw [norm_pow] at hsq
    nlinarith [norm_nonneg ((a : ℂ) * z 0)]
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : Fin 1 → ℂ) a⁻¹) := fun z hz ↦
    (analyticAt_const.add ((analyticAt_const.mul (pC.analyticAt z)).pow 2)).inv (hdenom_ne hz)
  have hg_an :=
    (TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend
      g.1).analyticOnNhd_of_finiteDimensional (complexThickening ({0} : Set (Fin 1 → ℝ)) n).isOpen
  have hev_real : ∀ᶠ y in 𝓝 (0 : Fin 1 → ℝ),
      TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y) = F (ofRealPi y) := by
    have h1 := (Filter.Germ.coe_eq.mp (congr_arg Subtype.val hg)).filter_mono
      (nhds_le_nhdsSet (mem_singleton 0))
    have hpre : ofRealPi ⁻¹' (complexThickening ({0} : Set (Fin 1 → ℝ)) n : Set _) ∈
        𝓝 (0 : Fin 1 → ℝ) :=
      (continuous_ofRealPi 1).continuousAt.preimage_mem_nhds
        ((complexThickening ({0} : Set (Fin 1 → ℝ)) n).isOpen.mem_nhds
          (ofRealPi_image_subset_complexThickening _ n ⟨0, mem_singleton 0, rfl⟩))
    filter_upwards [h1, hpre] with y hy hyU
    have him : (RCLike.I : 𝕜) = 0 →
        (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)).im = 0 := fun hI ↦ by
      rw [TauCeti.BoundedHolomorphicFunctions.extend_apply g.1 ⟨ofRealPi y, hyU⟩]
      exact g.2 hI y hyU
    have hy' :
        cplxEmbedSymm 𝕜 (TauCeti.BoundedHolomorphicFunctions.extend g.1 (ofRealPi y)) = f y := hy
    rw [← cplxEmbed_cplxEmbedSymm 𝕜 him, hy']
    simp [f, F, cplxEmbed_ofReal, ofRealPi_apply]
  have hev_c : TauCeti.BoundedHolomorphicFunctions.extend g.1 =ᶠ[𝓝 (0 : Fin 1 → ℂ)] F := by
    rw [← ofRealPi_zero (d := 1)]
    exact (hg_an _ (hsub (mem_ball_self (inv_pos.mpr ha)))).eventuallyEq_of_eventually_real
      (hF_an _ (mem_ball_self (inv_pos.mpr ha))) hev_real
  have heqOn := (hg_an.mono hsub).eqOn_of_preconnected_of_eventuallyEq hF_an
    (convex_ball _ _).isPreconnected (mem_ball_self (inv_pos.mpr ha)) hev_c
  obtain ⟨t, ht0, ht1, htbig⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖g‖ < (1 - t ^ 2)⁻¹ := by
    let M : ℝ := ‖g‖ + 1
    have hM_gt : 1 < M + 1 := by
      have hg0 : 0 ≤ ‖g‖ := norm_nonneg g
      change 1 < ‖g‖ + 1 + 1
      linarith
    have h1 : 0 < 1 - (M + 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hM_gt)
    have h2 : 1 - (M + 1)⁻¹ < 1 := sub_lt_self 1 (by positivity)
    refine ⟨Real.sqrt (1 - (M + 1)⁻¹), Real.sqrt_pos.mpr h1, ?_, ?_⟩
    · rw [Real.sqrt_lt' one_pos]; simpa using h2
    · rw [Real.sq_sqrt h1.le, sub_sub_cancel, inv_inv]
      change ‖g‖ < ‖g‖ + 1 + 1
      linarith
  let zt : Fin 1 → ℂ := fun _ ↦ ((t / a : ℝ) : ℂ) * Complex.I
  have hzt_mem : zt ∈ ball (0 : Fin 1 → ℂ) a⁻¹ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (inv_pos.mpr ha)]
    intro _
    simp only [zt, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (div_nonneg ht0.le ha.le)]
    rw [div_eq_mul_inv]
    exact (mul_lt_mul_of_pos_right ht1 (inv_pos.mpr ha)).trans_eq (one_mul _)
  have hFzt : ‖F zt‖ = (1 - t ^ 2)⁻¹ := by
    have hcalc : (1 : ℂ) + ((a : ℂ) * zt 0) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by
      simp only [zt, ← mul_assoc]
      have ha_cancel : (a : ℂ) * ((t / a : ℝ) : ℂ) = (t : ℂ) := by
        push_cast; field_simp [ha.ne']
      rw [ha_cancel, mul_pow, Complex.I_sq]; push_cast; ring
    rw [show F zt = (1 + ((a : ℂ) * zt 0) ^ 2)⁻¹ from rfl, hcalc, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith)]
  have hle : ‖F zt‖ ≤ ‖g‖ := by
    rw [← heqOn hzt_mem]
    exact (TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le g.1 zt).trans_eq rfl
  linarith

end analyticOnSetGerms

end Witnesses
