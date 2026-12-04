module

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Topology.Compactness.Hemicompact
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Distribution.TestFunction.DualEquiv

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.CompactConvergence

/-!
# Fréchet Structure, Completeness, and Compactly Supported Distribution Duals of `SmoothMap`

This module establishes completeness, hemicompactness, countable seminorm generation,
first-countability, Fréchet structure, and joint continuity of multiplication for the space
`SmoothMap Ω F` of smooth maps on an open subset `Ω` of a real normed space `E`, proves the
infinite-dimensional sharpness counterexample on `E = lp (fun _ : ℕ ↦ ℝ) 2`, and constructs the
canonical linear isomorphism between the strong dual of `SmoothMap Ω F` and compactly supported
`F →L[ℝ] ℝ`-valued distributions on `Ω` (together with its scalar specialization).

## Main declarations

* `SmoothMap.instCompleteSpace`: completeness of `SmoothMap Ω F` under `[LocallyCompactSpace E]`
  and `[CompleteSpace F]`, proved via `HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn` and
  `ContinuousMap` compact-convergence completeness.
* `TopologicalSpace.Opens.instHemicompactSpace`: `[HemicompactSpace Ω]` for every open subset
  `Ω : Opens E` when `[LocallyCompactSpace E]`.
* `SmoothMap.countableSeminormFamily`, `SmoothMap.countableSeminormFamily_apply`,
  `SmoothMap.withSeminorms_countableSeminormFamily`: countable generating seminorm family along
  `compactCofinalSeq Ω`.
* `SmoothMap.instFirstCountableTopology`, `SmoothMap.instIsFrechetSpace`: first-countability and
  Fréchet space structure (`IsFrechetSpace 𝕜 (SmoothMap Ω F)`).
* `SmoothMap.continuous_mulLeftCLM`, `SmoothMap.instContinuousMul`: joint continuity of smooth
  scalar-map multiplication `SmoothMap Ω ℝ × SmoothMap Ω F → SmoothMap Ω F` and topological algebra
  multiplication `ContinuousMul (SmoothMap Ω ℝ)`.
* `SmoothMap.not_firstCountableTopology_of_not_finiteDimensional`,
  `SmoothMap.not_isFrechetSpace_of_not_finiteDimensional`,
  `SmoothMap.not_firstCountableTopology_lp_two`, `SmoothMap.not_isFrechetSpace_lp_two`:
  infinite-dimensional sharpness counterexamples on `lp (fun _ : ℕ ↦ ℝ) 2` via `HasContDiffBump`,
  `FiniteDimensional.of_isCompact_closedBall`, and the Baire category theorem.
* `TestFunction.toSmoothMapCLM`, `TestFunction.toSmoothMapCLM_apply`,
  `TestFunction.toSmoothMapCLM_injective`, `TestFunction.smulSmoothMapCLM`: continuous linear
  inclusion `𝓓(Ω, F) →L[𝕜] SmoothMap Ω F` and smooth cutoff multiplication
  `SmoothMap Ω F →L[ℝ] 𝓓(Ω, F)`.
* `Distribution.compactSupportSubmodule`, `Distribution.compactSupportSubmodule_def`,
  `Distribution.mem_compactSupportSubmodule_iff`: submodule of compactly supported distributions in
  `𝓓'(Ω, G)`.
* `SmoothMap.dualEquivCompactSupportDistribution`,
  `SmoothMap.dualEquivCompactSupportDistributionReal`, `SmoothMap.evalCLM`,
  `SmoothMap.dualEquivCompactSupportDistributionReal_evalCLM`,
  `SmoothMap.exists_nontrivial_dualEquivCompactSupportDistributionReal_delta`: dual equivalence
  with compactly supported distributions and Dirac distribution evaluation.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace WithSeminorms
open scoped ContDiff Distributions NNReal Topology

/-! ### Hemicompactness of open subsets of locally compact normed spaces -/

namespace TopologicalSpace.Opens

/-- Every open subset `Ω` of a locally compact real normed space `E` is hemicompact, via
`ProperSpace.of_locallyCompactSpace` and second-countability. -/
instance instHemicompactSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] (Ω : Opens E) : HemicompactSpace Ω := by
  have : ProperSpace E := .of_locallyCompactSpace ℝ
  have : SecondCountableTopology Ω := inferInstance
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : SigmaCompactSpace Ω := inferInstance
  infer_instance

end TopologicalSpace.Opens

namespace SmoothMap

/-! ### Completeness of `SmoothMap Ω F` -/

section Completeness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

private def iteratedFDerivAddHom (Ω : Opens E) (m : ℕ) :
    SmoothMap Ω F →+ C(Ω, E [×m]→L[ℝ] F) where
  toFun f :=
    ⟨fun x ↦ iteratedFDerivWithin ℝ m f.extend Ω x.1,
      ((f.contDiffOn_extend.continuousOn_iteratedFDerivWithin
        (mod_cast le_top) Ω.isOpen.uniqueDiffOn).comp_continuous
        continuous_subtype_val (fun x ↦ x.2))⟩
  map_zero' := by
    ext x v
    simp only [ContinuousMap.coe_mk, ContinuousMap.zero_apply, zero_apply, extend_zero]
    change (iteratedFDerivWithin ℝ m (0 : E → F) Ω x.1) v = 0
    rw [iteratedFDerivWithin_zero]
    rfl
  map_add' f g := by
    ext x v
    have hf : ContDiffWithinAt ℝ m f.extend Ω x.1 :=
      (f.contDiffOn_extend.of_le (mod_cast le_top)).contDiffWithinAt x.2
    have hg : ContDiffWithinAt ℝ m g.extend Ω x.1 :=
      (g.contDiffOn_extend.of_le (mod_cast le_top)).contDiffWithinAt x.2
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, extend_add]
    rw [iteratedFDerivWithin_add_apply hf hg Ω.isOpen.uniqueDiffOn x.2]

private theorem continuous_iteratedFDerivAddHom (m : ℕ) :
    Continuous (iteratedFDerivAddHom (E := E) (F := F) Ω m) := by
  refine continuous_of_continuousAt_zero (iteratedFDerivAddHom Ω m) ?_
  rw [ContinuousAt, map_zero, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let K' : Compacts Ω := ⟨K, hK⟩
  have hmem : (({(K', m)} : Finset (Compacts Ω × ℕ)).sup
      (SmoothMap.seminormFamily ℝ Ω F)).ball 0 ε ∈ 𝓝 (0 : SmoothMap Ω F) :=
    (SmoothMap.withSeminorms_seminormFamily ℝ).hasBasis_zero_ball.mem_of_mem
      (i := ({(K', m)}, ε)) hε
  filter_upwards [hmem] with f hf x hx
  rw [Seminorm.mem_ball_zero, Finset.sup_singleton, SmoothMap.seminormFamily_apply] at hf
  change dist (0 : E [×m]→L[ℝ] F) (iteratedFDerivWithin ℝ m f.extend Ω x.1) < ε
  rw [dist_zero_left]
  exact (SmoothMap.le_seminorm ℝ K' m f hx).trans_lt hf

/-- When the ambient normed space `E` is locally compact and the codomain `F` is complete,
`SmoothMap Ω F` is complete with respect to its canonical uniform structure
`SmoothMap.instUniformSpace`. -/
instance instCompleteSpace [LocallyCompactSpace E] [CompleteSpace F] :
    CompleteSpace (SmoothMap Ω F) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  refine ⟨fun {𝓕} h𝓕 ↦ ?_⟩
  have := h𝓕.1
  have hconv (m : ℕ) : ∃ g : C(Ω, E [×m]→L[ℝ] F),
      Tendsto (fun f ↦ iteratedFDerivAddHom (E := E) (F := F) Ω m f) 𝓕 (𝓝 g) := by
    have hu : UniformContinuous (iteratedFDerivAddHom (E := E) (F := F) Ω m) :=
      uniformContinuous_addMonoidHom_of_continuous (continuous_iteratedFDerivAddHom m)
    exact CompleteSpace.complete (h𝓕.map hu)
  choose g hg using hconv
  let q : E → FormalMultilinearSeries ℝ E F := fun x m ↦
    Function.extend Subtype.val (g m) (fun _ ↦ 0) x
  have hq (m : ℕ) (x : Ω) : q x.1 m = g m x :=
    Subtype.val_injective.extend_apply (g m) (fun _ ↦ 0) x
  have hqtend (m : ℕ) (_ : (m : WithTop ℕ∞) ≤ ∞) :
      TendstoLocallyUniformlyOn (fun f x ↦ iteratedFDerivWithin ℝ m f.extend Ω x)
        (fun x ↦ q x m) 𝓕 Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have ht := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (hg m)
    convert ht using 1
    · rfl
    · funext x
      exact hq m x
  let h : E → F := fun x ↦ (q x 0).curry0
  have hval (x : E) (hx : x ∈ (Ω : Set E)) :
      Tendsto (fun f : SmoothMap Ω F ↦ f.extend x) 𝓕 (𝓝 (h x)) := by
    have ht := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto (q x 0)).comp
      ((hqtend 0 (by simp)).tendsto_at hx)
    change Tendsto (fun f : SmoothMap Ω F ↦ f.extend x) 𝓕 (𝓝 ((q x 0).curry0))
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
      continuousMultilinearCurryFin0_apply, ContinuousMultilinearMap.curry0_apply,
      continuousMultilinearCurryFin0_symm_apply_apply] using ht
  have hT : HasFTaylorSeriesUpToOn ∞ h q Ω :=
    HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn Ω.isOpen
      (fun f ↦ f.contDiffOn_extend.ftaylorSeriesWithin Ω.isOpen.uniqueDiffOn) hqtend hval
  let f₀ : SmoothMap Ω F := SmoothMap.ofContDiffOn h hT.contDiffOn
  have hf₀_deriv (m : ℕ) : iteratedFDerivAddHom Ω m f₀ = g m := by
    ext x v
    have heq : iteratedFDerivWithin ℝ m f₀.extend Ω x.1 = iteratedFDerivWithin ℝ m h Ω x.1 :=
      f₀.iteratedFDerivWithin_extend_eq_of_eqOn (fun _ ↦ rfl) m x.2
    change (iteratedFDerivWithin ℝ m f₀.extend Ω x.1) v = g m x v
    rw [heq, (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast le_top)
      Ω.isOpen.uniqueDiffOn x.2).symm, hq m x]
  refine ⟨f₀, ((SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).tendsto_nhds id
    f₀).2 fun ⟨K, m⟩ ε hε ↦ ?_⟩
  have hK : TendstoUniformlyOn (fun f (x : Ω) ↦ iteratedFDerivAddHom Ω m f x)
      (iteratedFDerivAddHom Ω m f₀) 𝓕 K :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hf₀_deriv m ▸ hg m))
      K K.isCompact
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK (ε / 2) (half_pos hε)] with f hf
  refine (SmoothMap.seminorm_le_bound ℝ K m (f - f₀) (half_pos hε).le fun x hx ↦ ?_).trans_lt
    (half_lt_self hε)
  have hfx : ContDiffWithinAt ℝ m f.extend Ω x.1 :=
    (f.contDiffOn_extend.of_le (mod_cast le_top)).contDiffWithinAt x.2
  have hf₀x : ContDiffWithinAt ℝ m f₀.extend Ω x.1 :=
    (f₀.contDiffOn_extend.of_le (mod_cast le_top)).contDiffWithinAt x.2
  rw [extend_sub, iteratedFDerivWithin_sub_apply hfx hf₀x Ω.isOpen.uniqueDiffOn x.2, ← dist_eq_norm,
    dist_comm]
  exact (hf x hx).le

end Completeness

/-! ### Countable seminorm family, first-countability, and Fréchet space structure -/

section CountableSeminorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Countable compact-open `C^∞` seminorm family on `SmoothMap Ω F` indexed by `ℕ × ℕ` along the
canonical monotone cofinal compact exhaustion `compactCofinalSeq Ω` of a hemicompact open set `Ω`.
-/
def countableSeminormFamily (𝕜 : Type*) [NormedField 𝕜]
    (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [HemicompactSpace Ω] :
    SeminormFamily 𝕜 (SmoothMap Ω F) (ℕ × ℕ) :=
  fun p ↦ SmoothMap.seminorm 𝕜 ⟨compactCofinalSeq Ω p.1, isCompact_compactCofinalSeq Ω p.1⟩ p.2

@[simp, grind =]
theorem countableSeminormFamily_apply (𝕜 : Type*) [NormedField 𝕜]
    (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [HemicompactSpace Ω] (m n : ℕ) :
    SmoothMap.countableSeminormFamily 𝕜 Ω F (m, n) =
      SmoothMap.seminorm 𝕜 ⟨compactCofinalSeq Ω m, isCompact_compactCofinalSeq Ω m⟩ n :=
  rfl

/-- For any hemicompact open set `Ω`, the topology of `SmoothMap Ω F` is generated by the
countable seminorm family `SmoothMap.countableSeminormFamily 𝕜 Ω F`. -/
theorem withSeminorms_countableSeminormFamily (𝕜 : Type*) [NormedField 𝕜]
    (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [HemicompactSpace Ω] :
    WithSeminorms (SmoothMap.countableSeminormFamily 𝕜 Ω F) := by
  refine (SmoothMap.withSeminorms_seminormFamily 𝕜).congr ?_ ?_
  · rintro ⟨m, n⟩
    let Km : Compacts Ω := ⟨compactCofinalSeq Ω m, isCompact_compactCofinalSeq Ω m⟩
    refine ⟨{(Km, n)}, 1, ?_⟩
    simp only [Finset.sup_singleton, one_smul, SmoothMap.seminormFamily_apply,
      countableSeminormFamily_apply]
    exact le_rfl
  · rintro ⟨K, n⟩
    obtain ⟨m, hm⟩ := exists_subset_compactCofinalSeq K.isCompact
    refine ⟨{(m, n)}, 1, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
      SmoothMap.seminormFamily_apply, countableSeminormFamily_apply]
    exact SmoothMap.seminorm_mono 𝕜 hm n f

/-- Whenever `Ω` is hemicompact (in particular whenever `[LocallyCompactSpace E]`),
`SmoothMap Ω F` is first-countable. -/
instance instFirstCountableTopology {Ω : Opens E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [HemicompactSpace Ω] :
    FirstCountableTopology (SmoothMap Ω F) :=
  (SmoothMap.withSeminorms_countableSeminormFamily ℝ Ω F).firstCountableTopology

/-- When `[LocallyCompactSpace E]` and `[CompleteSpace F]`, `SmoothMap Ω F` is a Fréchet space
(`IsFrechetSpace 𝕜 (SmoothMap Ω F)`). -/
instance instIsFrechetSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace E]
    {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [CompleteSpace F] :
    IsFrechetSpace 𝕜 (SmoothMap Ω F) :=
  IsFrechetSpace.of_withSeminorms (SmoothMap.withSeminorms_countableSeminormFamily 𝕜 Ω F)

/-- `SmoothMap (⊤ : Opens ℝ) ℝ` is a real Fréchet space. -/
theorem isFrechetSpace_top_real : IsFrechetSpace ℝ (SmoothMap (⊤ : Opens ℝ) ℝ) :=
  inferInstance

end CountableSeminorms

/-! ### Joint continuity of multiplication on `SmoothMap` -/

section ContinuousMul

private theorem seminorm_mulLeftCLM_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} (K : Compacts Ω) (n : ℕ)
    (u : SmoothMap Ω ℝ) (v : SmoothMap Ω F) :
    SmoothMap.seminorm ℝ K n (SmoothMap.mulLeftCLM u v) ≤
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * SmoothMap.seminorm ℝ K j u *
          SmoothMap.seminorm ℝ K (n - j) v := by
  have hM0 : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * SmoothMap.seminorm ℝ K j u * SmoothMap.seminorm ℝ K (n - j) v :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)
  refine SmoothMap.seminorm_le_bound ℝ K n (SmoothMap.mulLeftCLM u v) hM0 fun x hx ↦ ?_
  have hcongr : iteratedFDerivWithin ℝ n (SmoothMap.mulLeftCLM u v).extend Ω x.1 =
      iteratedFDerivWithin ℝ n (fun y ↦ u.extend y • v.extend y) Ω x.1 :=
    SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (SmoothMap.mulLeftCLM u v)
      (fun y ↦ by rw [u.extend_coe, v.extend_coe, SmoothMap.mulLeftCLM_apply]) n x.2
  rw [hcongr]
  refine (norm_iteratedFDerivWithin_smul_le u.contDiffOn_extend v.contDiffOn_extend
    Ω.isOpen.uniqueDiffOn x.2 (mod_cast le_top)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hu := SmoothMap.le_seminorm ℝ K j u hx
  have hv := SmoothMap.le_seminorm ℝ K (n - j) v hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hv (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

private theorem continuous_mulLeftCLM_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} (f₀ : SmoothMap Ω F) :
    Continuous (fun u : SmoothMap Ω ℝ ↦ SmoothMap.mulLeftCLM u f₀) := by
  classical
  let L : SmoothMap Ω ℝ →ₗ[ℝ] SmoothMap Ω F :=
    { toFun := fun u ↦ SmoothMap.mulLeftCLM u f₀
      map_add' := fun u₁ u₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun c u ↦ by ext x; simp [mul_smul] }
  change Continuous L
  refine SmoothMap.continuous_linearMap_of_seminorm_bound ℝ L fun K n ↦ ?_
  let s : Finset (Compacts Ω × ℕ) := (Finset.range (n + 1)).image (fun j ↦ (K, j))
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * SmoothMap.seminorm ℝ K (n - j) f₀
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  refine ⟨s, C, hC, fun u x hx ↦ ?_⟩
  calc
    ‖iteratedFDerivWithin ℝ n (L u).extend Ω x.1‖
        ≤ SmoothMap.seminorm ℝ K n (SmoothMap.mulLeftCLM u f₀) :=
          SmoothMap.le_seminorm ℝ K n (SmoothMap.mulLeftCLM u f₀) hx
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * SmoothMap.seminorm ℝ K j u *
            SmoothMap.seminorm ℝ K (n - j) f₀ :=
          seminorm_mulLeftCLM_le K n u f₀
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * SmoothMap.seminorm ℝ K (n - j) f₀) *
            (s.sup (SmoothMap.seminormFamily ℝ Ω ℝ)) u := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hmem : (K, j) ∈ s := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          have hu_le : SmoothMap.seminorm ℝ K j u ≤
              (s.sup (SmoothMap.seminormFamily ℝ Ω ℝ)) u :=
            Seminorm.le_def.mp (Finset.le_sup (f := SmoothMap.seminormFamily ℝ Ω ℝ) hmem) u
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_left hu_le
            (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    _ = C * (s.sup (SmoothMap.seminormFamily ℝ Ω ℝ)) u := by
          rw [← Finset.sum_mul]

/-- Joint continuity of scalar-map multiplication `(g, f) ↦ SmoothMap.mulLeftCLM g f` from
`SmoothMap Ω ℝ × SmoothMap Ω F` into `SmoothMap Ω F` in the compact-open `C^∞` topology. -/
theorem continuous_mulLeftCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} :
    Continuous (fun p : SmoothMap Ω ℝ × SmoothMap Ω F ↦ SmoothMap.mulLeftCLM p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, f₀⟩
  let q₁ : SmoothMap Ω ℝ × SmoothMap Ω F → SmoothMap Ω F :=
    fun p ↦ SmoothMap.mulLeftCLM (p.1 - g₀) (p.2 - f₀)
  let q₂ : SmoothMap Ω ℝ × SmoothMap Ω F → SmoothMap Ω F :=
    fun p ↦ SmoothMap.mulLeftCLM (p.1 - g₀) f₀ + SmoothMap.mulLeftCLM g₀ (p.2 - f₀) +
      SmoothMap.mulLeftCLM g₀ f₀
  have hq₁_zero : q₁ (g₀, f₀) = 0 := by
    ext x
    simp [q₁]
  have hq₁ : ContinuousAt q₁ (g₀, f₀) := by
    rw [ContinuousAt, hq₁_zero]
    refine ((SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).tendsto_nhds
      q₁ 0).2 fun ⟨K, n⟩ ε hε ↦ ?_
    let M : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
    have hM : 0 < M := by linarith
    have hg_ev : ∀ᶠ p : SmoothMap Ω ℝ × SmoothMap Ω F in 𝓝 (g₀, f₀),
        ∀ j ∈ Finset.range (n + 1), SmoothMap.seminorm ℝ K j (p.1 - g₀) < ε / M :=
      (Finset.range (n + 1)).eventually_all.2 fun j _ ↦
        ((SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := ℝ) ℝ).tendsto_nhds
          Prod.fst g₀).1 (continuous_fst.tendsto (g₀, f₀)) (K, j) (ε / M) (div_pos hε hM)
    have hf_ev : ∀ᶠ p : SmoothMap Ω ℝ × SmoothMap Ω F in 𝓝 (g₀, f₀),
        ∀ j ∈ Finset.range (n + 1), SmoothMap.seminorm ℝ K (n - j) (p.2 - f₀) < 1 :=
      (Finset.range (n + 1)).eventually_all.2 fun j _ ↦
        ((SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).tendsto_nhds
          Prod.snd f₀).1 (continuous_snd.tendsto (g₀, f₀)) (K, n - j) 1 zero_lt_one
    filter_upwards [hg_ev, hf_ev] with p hgp hfp
    rw [SmoothMap.seminormFamily_apply, sub_zero]
    calc
      SmoothMap.seminorm ℝ K n (q₁ p)
          ≤ ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * SmoothMap.seminorm ℝ K j (p.1 - g₀) *
                SmoothMap.seminorm ℝ K (n - j) (p.2 - f₀) :=
            seminorm_mulLeftCLM_le K n (p.1 - g₀) (p.2 - f₀)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (ε / M) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h1 : SmoothMap.seminorm ℝ K j (p.1 - g₀) ≤ ε / M := (hgp j hj).le
            have h2 : SmoothMap.seminorm ℝ K (n - j) (p.2 - f₀) ≤ 1 := (hfp j hj).le
            calc
              (n.choose j : ℝ) * SmoothMap.seminorm ℝ K j (p.1 - g₀) *
                  SmoothMap.seminorm ℝ K (n - j) (p.2 - f₀)
                  ≤ (n.choose j : ℝ) * (ε / M) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                      (apply_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (div_pos hε hM).le)
              _ = (n.choose j : ℝ) * (ε / M) := mul_one _
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * (ε / M) := by
            rw [← Finset.sum_mul]
      _ < M * (ε / M) :=
            mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (div_pos hε hM)
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hq₂ : Continuous q₂ :=
    (((continuous_mulLeftCLM_right f₀).comp (continuous_fst.sub continuous_const)).add
      ((SmoothMap.mulLeftCLM g₀).continuous.comp (continuous_snd.sub continuous_const))).add
      continuous_const
  refine (hq₁.add hq₂.continuousAt).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  ext x
  simp only [q₁, q₂, Pi.add_apply, add_apply, sub_apply, SmoothMap.mulLeftCLM_apply]
  rw [← add_assoc, ← add_assoc, ← smul_add, sub_add_cancel, add_assoc, ← smul_add,
    sub_add_cancel, ← add_smul, sub_add_cancel]

/-- Pointwise multiplication on `SmoothMap Ω ℝ` is jointly continuous in the compact-open `C^∞`
topology. -/
instance instContinuousMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} :
    ContinuousMul (SmoothMap Ω ℝ) where
  continuous_mul := by
    refine continuous_mulLeftCLM.congr fun p ↦ ?_
    ext x
    simp

end ContinuousMul

/-! ### Infinite-dimensional sharpness counterexamples -/

section InfiniteDimensionalCounterexample

private theorem isCompact_empty_interior_of_not_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E)
    {K : Set E} (hK : IsCompact K) : interior K = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hcb : Metric.closedBall c (r / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset)
  have hcb_compact : IsCompact (Metric.closedBall c (r / 2)) :=
    hK.of_isClosed_subset Metric.isClosed_closedBall hcb
  exact hinf (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr) hcb_compact)

/-- **Infinite-dimensional sharpness of first-countability**: if `E` is an infinite-dimensional real
Banach space admitting smooth bump functions (`HasContDiffBump E`), `Ω : Opens E` is nonempty, and
`F` is nontrivial, then `SmoothMap Ω F` is not first-countable. -/
theorem not_firstCountableTopology_of_not_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [HasContDiffBump E]
    (hinf : ¬ FiniteDimensional ℝ E) (Ω : Opens E) [Nonempty Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ¬ FirstCountableTopology (SmoothMap Ω F) := by
  intro hfc
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : SmoothMap Ω F))
  choose sr hsr hU_sub using fun m : ℕ ↦
    (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).hasBasis_zero_ball.mem_iff.1
      (hU.mem m)
  let s : ℕ → Finset (Compacts Ω × ℕ) := fun m ↦ (sr m).1
  let r : ℕ → ℝ := fun m ↦ (sr m).2
  let K : ℕ → Set E := fun m ↦ ⋃ p ∈ s m, ((↑) : Ω → E) '' (p.1 : Set Ω)
  have hKc : ∀ m, IsCompact (K m) := fun m ↦
    (s m).finite_toSet.isCompact_biUnion fun p _ ↦ p.1.isCompact.image continuous_subtype_val
  have hK_dense : ∀ m, Dense (K m)ᶜ := fun m ↦ by
    rw [dense_iff_closure_eq, closure_compl,
      isCompact_empty_interior_of_not_finiteDimensional hinf (hKc m), compl_empty]
  have hK_open : ∀ m, IsOpen (K m)ᶜ := fun m ↦ (hKc m).isClosed.isOpen_compl
  have hdense : Dense (⋂ m : ℕ, (K m)ᶜ) := dense_iInter_of_isOpen hK_open hK_dense
  obtain ⟨x₀, hx₀_Ω, hx₀_inter⟩ :=
    hdense.inter_open_nonempty (Ω : Set E) Ω.isOpen Set.Nonempty.of_subtype
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let V : Set (SmoothMap Ω F) :=
    {g : SmoothMap Ω F | SmoothMap.seminorm ℝ {⟨x₀, hx₀_Ω⟩} 0 g < ‖v₀‖}
  have hV_mem : V ∈ 𝓝 (0 : SmoothMap Ω F) := by
    rw [(SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ).mem_nhds_iff]
    refine ⟨{({⟨x₀, hx₀_Ω⟩}, 0)}, ‖v₀‖, norm_pos_iff.mpr hv₀, fun g hg ↦ ?_⟩
    simpa only [V, Seminorm.mem_ball_zero, Finset.sup_singleton, seminormFamily_apply,
      Set.mem_ofPred_eq] using hg
  obtain ⟨m, hmV⟩ := hU.mem_iff.1 hV_mem
  have hx₀_not_Km : x₀ ∉ K m := by
    intro hmem
    exact (Set.mem_iInter.1 hx₀_inter m) hmem
  have hopen_nbhd : IsOpen ((Ω : Set E) ∩ (K m)ᶜ) := Ω.isOpen.inter (hK_open m)
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.1 hopen_nbhd x₀ ⟨hx₀_Ω, hx₀_not_Km⟩
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let f : SmoothMap Ω F := SmoothMap.ofContDiff (fun x ↦ b x • v₀) (b.contDiff.smul contDiff_const)
  have hf_seminorm : ∀ p ∈ s m, SmoothMap.seminorm ℝ p.1 p.2 f = 0 := by
    intro p hp
    refine le_antisymm (SmoothMap.seminorm_le_bound ℝ p.1 p.2 f le_rfl fun x hx ↦ ?_)
      (apply_nonneg _ _)
    have hx_Km : x.1 ∈ K m := Set.mem_biUnion hp ⟨x, hx, rfl⟩
    have hx_dist : b.rOut < dist x.1 x₀ := by
      by_contra hle
      push Not at hle
      have hmem_ball : x.1 ∈ Metric.ball x₀ R :=
        hle.trans_lt (show b.rOut < R by simp [b]; linarith)
      exact (hR_sub hmem_ball).2 hx_Km
    have hnbhd : (Ω : Set E) ∩ (Metric.closedBall x₀ b.rOut)ᶜ ∈ 𝓝 x.1 := by
      refine (Ω.isOpen.inter Metric.isClosed_closedBall.isOpen_compl).mem_nhds ⟨x.2, ?_⟩
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] using hx_dist
    have hev : f.extend =ᶠ[𝓝 x.1] (0 : E → F) := by
      filter_upwards [hnbhd] with y ⟨hyΩ, hy_out⟩
      have hle_dist : b.rOut ≤ dist y x₀ := by
        have hlt : b.rOut < dist y x₀ := by
          simpa only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] using hy_out
        exact hlt.le
      rw [f.extend_apply_of_mem hyΩ, SmoothMap.ofContDiff_apply, b.zero_of_le_dist hle_dist,
        zero_smul, Pi.zero_apply]
    have hderiv : iteratedFDerivWithin ℝ p.2 f.extend Ω x.1 =
        iteratedFDeriv ℝ p.2 (0 : E → F) x.1 := by
      rw [iteratedFDerivWithin_of_isOpen p.2 Ω.isOpen x.2,
        (hev.iteratedFDeriv ℝ p.2).eq_of_nhds]
    rw [hderiv, iteratedFDeriv_zero]
    simp
  have hf_ball : f ∈ ((s m).sup (SmoothMap.seminormFamily ℝ Ω F)).ball 0 (r m) := by
    rw [Seminorm.mem_ball_zero]
    refine (Seminorm.finset_sup_apply_le le_rfl fun p hp ↦ ?_).trans_lt (hsr m)
    rw [seminormFamily_apply, hf_seminorm p hp]
  have hf_V : f ∈ V := hmV (hU_sub m hf_ball)
  have hnorm_v₀ : ‖v₀‖ ≤ SmoothMap.seminorm ℝ {⟨x₀, hx₀_Ω⟩} 0 f := by
    have hpt : f ⟨x₀, hx₀_Ω⟩ = v₀ := by
      rw [SmoothMap.ofContDiff_apply, b.one_of_mem_closedBall (Metric.mem_closedBall_self
        b.rIn_pos.le), one_smul]
    have hmem : (⟨x₀, hx₀_Ω⟩ : Ω) ∈ ({⟨x₀, hx₀_Ω⟩} : Compacts Ω) := by simp
    simpa only [hpt] using SmoothMap.norm_apply_le_seminorm ℝ {⟨x₀, hx₀_Ω⟩} f hmem
  exact lt_irrefl ‖v₀‖ (hnorm_v₀.trans_lt hf_V)

/-- **Infinite-dimensional sharpness of Fréchet structure**: if `E` is an infinite-dimensional real
Banach space admitting smooth bump functions (`HasContDiffBump E`), `Ω : Opens E` is nonempty, and
`F` is nontrivial, then `SmoothMap Ω F` is not a Fréchet space over any nontrivially normed field
`𝕜`. -/
theorem not_isFrechetSpace_of_not_finiteDimensional {E F 𝕜 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [HasContDiffBump E]
    (hinf : ¬ FiniteDimensional ℝ E) (Ω : Opens E) [Nonempty Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    ¬ IsFrechetSpace 𝕜 (SmoothMap Ω F) :=
  fun h ↦ not_firstCountableTopology_of_not_finiteDimensional hinf Ω h.firstCountableTopology

private theorem not_finiteDimensional_lp_two_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Sharpness counterexample: on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`,
`SmoothMap Ω F` fails to be first-countable for every nonempty open set `Ω` and nontrivial real
normed space `F`. -/
theorem not_firstCountableTopology_lp_two (Ω : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) [Nonempty Ω]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ¬ FirstCountableTopology (SmoothMap Ω F) :=
  not_firstCountableTopology_of_not_finiteDimensional not_finiteDimensional_lp_two_real Ω

/-- Sharpness counterexample: on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`,
`SmoothMap Ω F` fails to be a Fréchet space for every nonempty open set `Ω`, nontrivial compatible
normed space `F`, and nontrivially normed field `𝕜`. -/
theorem not_isFrechetSpace_lp_two (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (Ω : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) [Nonempty Ω]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [Nontrivial F] :
    ¬ IsFrechetSpace 𝕜 (SmoothMap Ω F) :=
  not_isFrechetSpace_of_not_finiteDimensional not_finiteDimensional_lp_two_real Ω

/-- `SmoothMap (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ` is nontrivial and not first-countable. -/
theorem nontrivial_and_not_firstCountableTopology_lp_two_top_real :
    Nontrivial (SmoothMap (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ) ∧
      ¬ FirstCountableTopology (SmoothMap (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ) := by
  have : Nonempty (⊤ : Opens (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨⟨0, Set.mem_univ 0⟩⟩
  exact ⟨inferInstance, not_firstCountableTopology_lp_two ⊤ ℝ⟩

end InfiniteDimensionalCounterexample

end SmoothMap

/-! ### Test-function inclusion and cutoff multiplication -/

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- Canonical continuous `𝕜`-linear inclusion `𝓓(Ω, F) →L[𝕜] SmoothMap Ω F` restricting a
compactly supported smooth test function on `Ω` to `SmoothMap Ω F`. -/
def toSmoothMapCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    𝓓(Ω, F) →L[𝕜] SmoothMap Ω F :=
  TestFunction.mkCLM 𝕜 (fun φ ↦ SmoothMap.ofContDiff φ φ.contDiff)
    (fun φ ψ ↦ by ext x; simp) (fun c φ ↦ by ext x; simp)
    (fun K _ ↦ by
      let L : 𝓓_{K}(E, F) →ₗ[𝕜] SmoothMap Ω F :=
        { toFun := fun f ↦ SmoothMap.ofContDiff f f.contDiff
          map_add' := fun f g ↦ by ext x; simp
          map_smul' := fun c f ↦ by ext x; simp }
      change Continuous L
      refine SmoothMap.continuous_of_seminorm_bound 𝕜
        (ContDiffMapSupportedIn.withSeminorms 𝕜 E F ⊤ K) L fun M n ↦ ?_
      refine ⟨{n}, 1, zero_le_one, fun f x _ ↦ ?_⟩
      simp only [Finset.sup_singleton, one_mul]
      have hcongr : iteratedFDerivWithin ℝ n (L f).extend Ω x.1 = iteratedFDeriv ℝ n f x.1 := by
        calc
          iteratedFDerivWithin ℝ n (L f).extend Ω x.1
              = iteratedFDerivWithin ℝ n f Ω x.1 :=
                SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (L f) (fun _ ↦ rfl) n x.2
          _ = iteratedFDeriv ℝ n f x.1 := iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2
      rw [hcongr]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜)

@[simp, grind =]
theorem toSmoothMapCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (φ : 𝓓(Ω, F)) (x : Ω) :
    toSmoothMapCLM 𝕜 φ x = φ x.1 :=
  rfl

/-- The canonical inclusion `TestFunction.toSmoothMapCLM` is injective. -/
theorem toSmoothMapCLM_injective (𝕜 : Type*) [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    Function.Injective (toSmoothMapCLM 𝕜 : 𝓓(Ω, F) → SmoothMap Ω F) := by
  intro φ ψ h
  ext x
  by_cases hx : x ∈ Ω
  · exact DFunLike.congr_fun h ⟨x, hx⟩
  · rw [φ.zero_on_compl hx, ψ.zero_on_compl hx]

/-- Continuous `ℝ`-linear cutoff multiplication `f ↦ (y ↦ χ y • f.extend y)` from `SmoothMap Ω F`
to test functions `𝓓(Ω, F)` for a fixed cutoff `χ : 𝓓(Ω, ℝ)`. -/
def smulSmoothMapCLM (χ : 𝓓(Ω, ℝ)) : SmoothMap Ω F →L[ℝ] 𝓓(Ω, F) :=
  let K : Compacts E := ⟨tsupport χ, χ.hasCompactSupport⟩
  let hKΩ : (K : Set E) ⊆ Ω := χ.tsupport_subset
  let hK_img : ((↑) : Ω → E) '' (((↑) : Ω → E) ⁻¹' (K : Set E)) = K :=
    Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hKΩ)
  let K_Ω : Compacts Ω := ⟨((↑) : Ω → E) ⁻¹' (K : Set E),
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [hK_img]; exact K.isCompact)⟩
  let L : SmoothMap Ω F →ₗ[ℝ] 𝓓_{K}(E, F) :=
    { toFun := fun f ↦
        { toFun := fun y ↦ χ y • f.extend y
          contDiff' := by
            refine contDiff_of_contDiffOn_union_of_isOpen
              (χ.contDiff.contDiffOn.smul f.contDiffOn_extend)
              ((contDiffOn_const (c := (0 : F))).congr fun y hy ↦ ?_) ?_ Ω.isOpen
              (isClosed_tsupport χ).isOpen_compl
            · simp [image_eq_zero_of_notMem_tsupport hy]
            · exact Set.eq_univ_of_forall fun y ↦
                (em (y ∈ tsupport χ)).imp (χ.tsupport_subset ·) id
          zero_on_compl' := fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy] }
      map_add' := fun f g ↦ by
        ext y
        change χ y • (f + g).extend y = χ y • f.extend y + χ y • g.extend y
        rw [SmoothMap.extend_add, Pi.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        ext y
        change χ y • (c • f).extend y = c • (χ y • f.extend y)
        rw [SmoothMap.extend_smul, Pi.smul_apply, smul_comm] }
  let M : SmoothMap Ω F →L[ℝ] 𝓓_{K}(E, F) :=
    { toLinearMap := L
      cont := by
        classical
        refine WithSeminorms.continuous_of_isBounded
          (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ)
          (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K) L fun i ↦ ?_
        have hbdd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ (K : Set E), ‖iteratedFDeriv ℝ j χ y‖ ≤ C := fun j ↦ by
          by_cases hKne : (K : Set E).Nonempty
          · obtain ⟨C, hC⟩ := (K.isCompact.image
              ((χ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm)).bddAbove
            exact ⟨max C 0, le_max_right C 0, fun y hy ↦
              le_trans (hC ⟨y, hy, rfl⟩) (le_max_left C 0)⟩
          · exact ⟨0, le_rfl, fun y hy ↦ False.elim (hKne ⟨y, hy⟩)⟩
        choose C hC0 hC using hbdd
        let s : Finset (Compacts Ω × ℕ) := (Finset.range (i + 1)).image (fun j ↦ (K_Ω, j))
        let B : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * C j
        have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC0 j)
        refine ⟨s, (⟨B, hB0⟩ : ℝ≥0), fun f ↦ ?_⟩
        change N[ℝ]_{K, i} (L f) ≤ B * (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f
        rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (mul_nonneg hB0 (apply_nonneg _ _))]
        intro x hx
        have hxΩ : x ∈ Ω := hKΩ hx
        change ‖iteratedFDeriv ℝ i (fun y ↦ χ y • f.extend y) x‖ ≤
          B * (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f
        rw [← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ]
        calc
          ‖iteratedFDerivWithin ℝ i (fun y ↦ χ y • f.extend y) Ω x‖
              ≤ ∑ j ∈ Finset.range (i + 1),
                  (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j χ Ω x‖ *
                    ‖iteratedFDerivWithin ℝ (i - j) f.extend Ω x‖ :=
                norm_iteratedFDerivWithin_smul_le χ.contDiff.contDiffOn f.contDiffOn_extend
                  Ω.isOpen.uniqueDiffOn hxΩ (mod_cast le_top)
          _ ≤ ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * C j *
                  (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hmem : (K_Ω, i - j) ∈ s := Finset.mem_image.mpr
                  ⟨i - j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le i j)), rfl⟩
                have hf_le : ‖iteratedFDerivWithin ℝ (i - j) f.extend Ω x‖ ≤
                    (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f :=
                  (SmoothMap.le_seminorm ℝ K_Ω (i - j) f (x := ⟨x, hxΩ⟩) hx).trans
                    (Seminorm.le_def.mp
                      (Finset.le_sup (f := SmoothMap.seminormFamily ℝ Ω F) hmem) f)
                have hχ_le : ‖iteratedFDerivWithin ℝ j χ Ω x‖ ≤ C j := by
                  rw [iteratedFDerivWithin_of_isOpen j Ω.isOpen hxΩ]
                  exact hC j x hx
                gcongr
                exact mul_nonneg (Nat.cast_nonneg _) (hC0 j)
          _ = B * (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f := by
                rw [Finset.sum_mul] }
  (TestFunction.ofSupportedInCLM ℝ hKΩ).comp M

@[simp, grind =]
theorem smulSmoothMapCLM_apply (χ : 𝓓(Ω, ℝ)) (f : SmoothMap Ω F) (y : E) :
    smulSmoothMapCLM χ f y = χ y • f.extend y :=
  rfl

private theorem smulSmoothMapCLM_toSmoothMapCLM_postcompCLM
    (χ : 𝓓(Ω, ℝ)) (ψ : 𝓓(Ω, ℝ)) (v : F) :
    smulSmoothMapCLM χ
        (toSmoothMapCLM ℝ (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) (smulLeftCLM χ.contDiff ψ) := by
  ext y
  rw [smulSmoothMapCLM_apply, postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smulLeftCLM_apply, smul_eq_mul, mul_smul]
  by_cases hy : y ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hy, toSmoothMapCLM_apply, postcompCLM_apply,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hy, ψ.zero_on_compl hy, Pi.zero_apply, smul_zero,
      zero_smul, smul_zero]

end TestFunction

/-! ### Submodule of compactly supported distributions -/

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `ℝ`-submodule of `G`-valued distributions `T ∈ 𝓓'(Ω, G)` whose support `dsupport T` is a
compact subset of `Ω`. -/
def compactSupportSubmodule (Ω : Opens E) (G : Type*)
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] :
    Submodule ℝ 𝓓'(Ω, G) where
  carrier := {T : 𝓓'(Ω, G) | IsCompact (Distribution.dsupport T) ∧ Distribution.dsupport T ⊆ Ω}
  zero_mem' := by
    have h0 : Distribution.dsupport (0 : 𝓓'(Ω, G)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      exact (Distribution.mem_dsupport_iff x).1 hx ∅ (fun _ _ ↦ rfl) isClosed_empty
    change IsCompact (Distribution.dsupport (0 : 𝓓'(Ω, G))) ∧
      Distribution.dsupport (0 : 𝓓'(Ω, G)) ⊆ Ω
    rw [h0]
    exact ⟨isCompact_empty, Set.empty_subset _⟩
  add_mem' {T₁ T₂} h₁ h₂ := by
    have hsub : Distribution.dsupport (T₁ + T₂) ⊆
        Distribution.dsupport T₁ ∪ Distribution.dsupport T₂ :=
      Distribution.dsupport_add_subset (⇑T₁) (⇑T₂)
    exact ⟨(h₁.1.union h₂.1).of_isClosed_subset Distribution.isClosed_dsupport hsub,
      hsub.trans (Set.union_subset h₁.2 h₂.2)⟩
  smul_mem' c {T} hT := by
    have hsub : Distribution.dsupport (c • T) ⊆ Distribution.dsupport T := by
      refine Distribution.dsupport_subset_dsupport fun s _ hs φ hφ ↦ ?_
      change c • T φ = 0
      rw [hs φ hφ, smul_zero]
    exact ⟨hT.1.of_isClosed_subset Distribution.isClosed_dsupport hsub, hsub.trans hT.2⟩

theorem compactSupportSubmodule_def (Ω : Opens E) (G : Type*)
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] :
    (compactSupportSubmodule Ω G : Set 𝓓'(Ω, G)) =
      {T : 𝓓'(Ω, G) | IsCompact (Distribution.dsupport T) ∧ Distribution.dsupport T ⊆ Ω} :=
  rfl

@[simp, grind =]
theorem mem_compactSupportSubmodule_iff (Ω : Opens E) (G : Type*)
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] (T : 𝓓'(Ω, G)) :
    T ∈ compactSupportSubmodule Ω G ↔
      IsCompact (Distribution.dsupport T) ∧ Distribution.dsupport T ⊆ Ω :=
  Iff.rfl

/-- Every Dirac distribution `Distribution.delta x` at a point `x ∈ Ω` belongs to
`Distribution.compactSupportSubmodule Ω ℝ`. -/
theorem delta_mem_compactSupportSubmodule [FiniteDimensional ℝ E] {Ω : Opens E}
    {x : E} (hx : x ∈ Ω) :
    (Distribution.delta x : 𝓓'(Ω, ℝ)) ∈ compactSupportSubmodule Ω ℝ := by
  rw [mem_compactSupportSubmodule_iff, Distribution.dsupport_delta x hx]
  exact ⟨isCompact_singleton, Set.singleton_subset_iff.2 hx⟩

end Distribution

/-! ### Dual equivalence with compactly supported distributions -/

namespace SmoothMap

section DualEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def dualToDistribution (L : StrongDual ℝ (SmoothMap Ω F)) : 𝓓'(Ω, F →L[ℝ] ℝ) :=
  TestFunction.dualEquivDistribution
    (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _ (L.comp (TestFunction.toSmoothMapCLM ℝ)))

omit [LocallyCompactSpace E] [FiniteDimensional ℝ F] in
private theorem seminorm_bound_zero_of_isVanishing {L : StrongDual ℝ (SmoothMap Ω F)}
    {s : Finset (Compacts Ω × ℕ)} {C : ℝ≥0}
    (hC : (normSeminorm ℝ ℝ).comp L.toLinearMap ≤ C • s.sup (SmoothMap.seminormFamily ℝ Ω F))
    {f : SmoothMap Ω F} (hf : ∀ p ∈ s, SmoothMap.seminorm ℝ p.1 p.2 f = 0) :
    L f = 0 := by
  have hsup : (s.sup (SmoothMap.seminormFamily ℝ Ω F)) f = 0 :=
    le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun p hp ↦ by
      rw [SmoothMap.seminormFamily_apply, hf p hp]) (apply_nonneg _ _)
  have hCf := hC f
  simp only [Seminorm.comp_apply, coe_normSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul,
    hsup, mul_zero] at hCf
  exact norm_eq_zero.1 (le_antisymm hCf (norm_nonneg _))

omit [LocallyCompactSpace E] in
private theorem dualToDistribution_dsupport_subset_of_bound (L : StrongDual ℝ (SmoothMap Ω F))
    {s : Finset (Compacts Ω × ℕ)} {C : ℝ≥0}
    (hC : (normSeminorm ℝ ℝ).comp L.toLinearMap ≤ C • s.sup (SmoothMap.seminormFamily ℝ Ω F)) :
    Distribution.dsupport (dualToDistribution L) ⊆
      ⋃ p ∈ s, ((↑) : Ω → E) '' (p.1 : Set Ω) := by
  let K_E : Set E := ⋃ p ∈ s, ((↑) : Ω → E) '' (p.1 : Set Ω)
  have hKc : IsCompact K_E :=
    s.finite_toSet.isCompact_biUnion fun p _ ↦ p.1.isCompact.image continuous_subtype_val
  have hvan : Distribution.IsVanishingOn (dualToDistribution L) K_Eᶜ := by
    intro ψ hψ
    ext v
    rw [zero_apply]
    change TestFunction.dualEquivDistribution
      (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
        (L.comp (TestFunction.toSmoothMapCLM ℝ))) ψ v = 0
    rw [TestFunction.dualEquivDistribution_apply_apply,
      ContinuousLinearMap.toUniformConvergenceCLM_apply, ContinuousLinearMap.comp_apply]
    let f : SmoothMap Ω F := TestFunction.toSmoothMapCLM ℝ
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)
    refine seminorm_bound_zero_of_isVanishing hC fun p hp ↦ ?_
    refine le_antisymm (SmoothMap.seminorm_le_bound ℝ p.1 p.2 f le_rfl fun x hx ↦ ?_)
      (apply_nonneg _ _)
    have hxK : x.1 ∈ K_E := Set.mem_biUnion hp ⟨x, hx, rfl⟩
    have hx_not_supp : x.1 ∉ tsupport ψ := fun hmem ↦ hψ hmem hxK
    have hev : f.extend =ᶠ[𝓝 x.1] (0 : E → F) := by
      filter_upwards [(Ω.isOpen.inter (isClosed_tsupport ψ).isOpen_compl).mem_nhds
        ⟨x.2, hx_not_supp⟩] with y ⟨hyΩ, hy_out⟩
      rw [f.extend_apply_of_mem hyΩ, TestFunction.toSmoothMapCLM_apply,
        TestFunction.postcompCLM_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, image_eq_zero_of_notMem_tsupport hy_out,
        zero_smul, Pi.zero_apply]
    have hderiv : iteratedFDerivWithin ℝ p.2 f.extend Ω x.1 =
        iteratedFDeriv ℝ p.2 (0 : E → F) x.1 := by
      rw [iteratedFDerivWithin_of_isOpen p.2 Ω.isOpen x.2,
        (hev.iteratedFDeriv ℝ p.2).eq_of_nhds]
    rw [hderiv, iteratedFDeriv_zero]
    simp
  exact fun x hx ↦ (Distribution.mem_dsupport_iff x).1 hx K_E hvan hKc.isClosed

omit [LocallyCompactSpace E] in
private theorem dualToDistribution_mem (L : StrongDual ℝ (SmoothMap Ω F)) :
    dualToDistribution L ∈ Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ) := by
  rw [Distribution.mem_compactSupportSubmodule_iff]
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ)
    ((normSeminorm ℝ ℝ).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  let K_E : Set E := ⋃ p ∈ s, ((↑) : Ω → E) '' (p.1 : Set Ω)
  have hKc : IsCompact K_E :=
    s.finite_toSet.isCompact_biUnion fun p _ ↦ p.1.isCompact.image continuous_subtype_val
  have hKΩ : K_E ⊆ Ω := Set.iUnion₂_subset fun _ _ ↦ Subtype.coe_image_subset (Ω : Set E) _
  have hsub := dualToDistribution_dsupport_subset_of_bound L hC
  exact ⟨hKc.of_isClosed_subset Distribution.isClosed_dsupport hsub, hsub.trans hKΩ⟩

private theorem dualEquivDistribution_symm_eq_of_eventuallyEq
    (T : 𝓓'(Ω, F →L[ℝ] ℝ)) {φ₁ φ₂ : 𝓓(Ω, F)}
    (h : (φ₁ : E → F) =ᶠ[𝓝ˢ (Distribution.dsupport T)] φ₂) :
    (TestFunction.dualEquivDistribution.symm T) φ₁ =
      (TestFunction.dualEquivDistribution.symm T) φ₂ := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  let b := Module.finBasis ℝ F
  rw [TestFunction.dualEquivDistribution_symm_apply_eq_sum b T φ₁,
    TestFunction.dualEquivDistribution_symm_apply_eq_sum b T φ₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (TestFunction.postcompCLM (b.coord i).toContinuousLinearMap φ₁ : E → ℝ) =ᶠ[
      𝓝ˢ (Distribution.dsupport T)]
      TestFunction.postcompCLM (b.coord i).toContinuousLinearMap φ₂ := by
    filter_upwards [h] with y hy
    simp [hy]
  rw [Distribution.map_eq_map_of_eventuallyEq T hev]

omit [FiniteDimensional ℝ F] in
private def cutoffChoice
    (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) : 𝓓(Ω, ℝ) :=
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  (TestFunction.exists_eventually_eq_one (n := ⊤)
    ((Distribution.mem_compactSupportSubmodule_iff Ω (F →L[ℝ] ℝ) T.1).1 T.2).1
    ((Distribution.mem_compactSupportSubmodule_iff Ω (F →L[ℝ] ℝ) T.1).1 T.2).2).choose

omit [FiniteDimensional ℝ F] in
private theorem cutoffChoice_spec
    (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) :
    ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T.1), cutoffChoice T x = 1 :=
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  (TestFunction.exists_eventually_eq_one (n := ⊤)
    ((Distribution.mem_compactSupportSubmodule_iff Ω (F →L[ℝ] ℝ) T.1).1 T.2).1
    ((Distribution.mem_compactSupportSubmodule_iff Ω (F →L[ℝ] ℝ) T.1).1 T.2).2).choose_spec.1

private def distributionToDual (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) :
    StrongDual ℝ (SmoothMap Ω F) :=
  ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm
    (TestFunction.dualEquivDistribution.symm T.1)).comp
      (TestFunction.smulSmoothMapCLM (cutoffChoice T))

private theorem distributionToDual_eq_of_eventually_eq_one
    (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T.1), χ x = 1) (f : SmoothMap Ω F) :
    distributionToDual T f =
      (TestFunction.dualEquivDistribution.symm T.1) (TestFunction.smulSmoothMapCLM χ f) := by
  refine dualEquivDistribution_symm_eq_of_eventuallyEq T.1 ?_
  filter_upwards [cutoffChoice_spec T, hχ] with y h₁ h₂
  simp [h₁, h₂]

/-- **Compactly supported distribution duality on `SmoothMap Ω F`**: when `E` is locally compact
and `F` is finite-dimensional, the strong dual `StrongDual ℝ (SmoothMap Ω F)` is canonically
`ℝ`-linearly isomorphic to the submodule `Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)` of
compactly supported `F →L[ℝ] ℝ`-valued distributions on `Ω`. -/
@[no_expose]
def dualEquivCompactSupportDistribution :
    StrongDual ℝ (SmoothMap Ω F) ≃ₗ[ℝ]
      Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ) where
  toFun L := ⟨dualToDistribution L, dualToDistribution_mem L⟩
  invFun T := distributionToDual T
  map_add' L₁ L₂ := by
    ext ψ v
    change (dualToDistribution (L₁ + L₂)) ψ v =
      (dualToDistribution L₁) ψ v + (dualToDistribution L₂) ψ v
    simp [dualToDistribution]
  map_smul' c L := by
    ext ψ v
    change (dualToDistribution (c • L)) ψ v = c * (dualToDistribution L) ψ v
    simp [dualToDistribution]
  left_inv L := by
    have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
    ext f
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
      (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ)
      ((normSeminorm ℝ ℝ).comp L.toLinearMap) (continuous_norm.comp L.continuous)
    let K_E : Set E := ⋃ p ∈ s, ((↑) : Ω → E) '' (p.1 : Set Ω)
    have hKc : IsCompact K_E :=
      s.finite_toSet.isCompact_biUnion fun p _ ↦ p.1.isCompact.image continuous_subtype_val
    have hKΩ : K_E ⊆ Ω := Set.iUnion₂_subset fun _ _ ↦ Subtype.coe_image_subset (Ω : Set E) _
    obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hKc hKΩ
    have hsub := dualToDistribution_dsupport_subset_of_bound L hC
    have hχ_supp : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport (dualToDistribution L)), χ x = 1 :=
      hχ.filter_mono (nhdsSet_mono hsub)
    rw [distributionToDual_eq_of_eventually_eq_one ⟨dualToDistribution L, dualToDistribution_mem L⟩
      hχ_supp f]
    have h_symm : (TestFunction.dualEquivDistribution.symm (dualToDistribution L))
        (TestFunction.smulSmoothMapCLM χ f) =
        L (TestFunction.toSmoothMapCLM ℝ (TestFunction.smulSmoothMapCLM χ f)) := by
      simp [dualToDistribution]
    rw [h_symm]
    let d : SmoothMap Ω F := f - TestFunction.toSmoothMapCLM ℝ (TestFunction.smulSmoothMapCLM χ f)
    have hLd : L d = 0 := seminorm_bound_zero_of_isVanishing hC fun p hp ↦ by
      refine le_antisymm (SmoothMap.seminorm_le_bound ℝ p.1 p.2 d le_rfl fun x hx ↦ ?_)
        (apply_nonneg _ _)
      have hxK : x.1 ∈ K_E := Set.mem_biUnion hp ⟨x, hx, rfl⟩
      have hχ_x : ∀ᶠ y in 𝓝 x.1, χ y = 1 := mem_nhdsSet_iff_forall.1 hχ x.1 hxK
      have hev : d.extend =ᶠ[𝓝 x.1] (0 : E → F) := by
        filter_upwards [Ω.isOpen.mem_nhds x.2, hχ_x] with y hyΩ hyχ
        rw [d.extend_apply_of_mem hyΩ]
        change f ⟨y, hyΩ⟩ - (TestFunction.toSmoothMapCLM ℝ
          (TestFunction.smulSmoothMapCLM χ f)) ⟨y, hyΩ⟩ = 0
        rw [TestFunction.toSmoothMapCLM_apply, TestFunction.smulSmoothMapCLM_apply, hyχ, one_smul,
          f.extend_apply_of_mem hyΩ, sub_self]
      have hderiv : iteratedFDerivWithin ℝ p.2 d.extend Ω x.1 =
          iteratedFDeriv ℝ p.2 (0 : E → F) x.1 := by
        rw [iteratedFDerivWithin_of_isOpen p.2 Ω.isOpen x.2,
          (hev.iteratedFDeriv ℝ p.2).eq_of_nhds]
      rw [hderiv, iteratedFDeriv_zero]
      simp
    rw [map_sub, sub_eq_zero] at hLd
    exact hLd.symm
  right_inv T := by
    have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
    ext ψ v
    change (TestFunction.dualEquivDistribution
      (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
        ((distributionToDual T).comp (TestFunction.toSmoothMapCLM ℝ)))) ψ v = T.1 ψ v
    rw [TestFunction.dualEquivDistribution_apply_apply,
      ContinuousLinearMap.toUniformConvergenceCLM_apply, ContinuousLinearMap.comp_apply,
      distributionToDual_eq_of_eventually_eq_one T (cutoffChoice_spec T),
      TestFunction.smulSmoothMapCLM_toSmoothMapCLM_postcompCLM,
      TestFunction.dualEquivDistribution_symm_apply_postcompCLM]
    have hev : (TestFunction.smulLeftCLM (cutoffChoice T).contDiff ψ : E → ℝ) =ᶠ[
        𝓝ˢ (Distribution.dsupport T.1)] ψ := by
      filter_upwards [cutoffChoice_spec T] with y hy
      simp [hy]
    rw [Distribution.map_eq_map_of_eventuallyEq T.1 hev]

@[simp]
theorem dualEquivCompactSupportDistribution_apply_apply
    (L : StrongDual ℝ (SmoothMap Ω F)) (ψ : 𝓓(Ω, ℝ)) (v : F) :
    (dualEquivCompactSupportDistribution L : 𝓓'(Ω, F →L[ℝ] ℝ)) ψ v =
      L (TestFunction.toSmoothMapCLM ℝ
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) := by
  change (dualToDistribution L) ψ v = _
  rw [dualToDistribution, TestFunction.dualEquivDistribution_apply_apply,
    ContinuousLinearMap.toUniformConvergenceCLM_apply, ContinuousLinearMap.comp_apply]

/-- Cutoff characterization of the inverse of `SmoothMap.dualEquivCompactSupportDistribution`:
for any test cutoff `χ : 𝓓(Ω, ℝ)` equal to `1` on a neighborhood of `dsupport T`,
`dualEquivCompactSupportDistribution.symm T f` equals
`(TestFunction.dualEquivDistribution.symm T.1)` paired with `TestFunction.smulSmoothMapCLM χ f`. -/
theorem dualEquivCompactSupportDistribution_symm_apply_eq
    (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T.1), χ x = 1) (f : SmoothMap Ω F) :
    dualEquivCompactSupportDistribution.symm T f =
      (TestFunction.dualEquivDistribution.symm T.1) (TestFunction.smulSmoothMapCLM χ f) :=
  distributionToDual_eq_of_eventually_eq_one T hχ f

@[simp]
theorem dualEquivCompactSupportDistribution_symm_toSmoothMapCLM
    (T : Distribution.compactSupportSubmodule Ω (F →L[ℝ] ℝ)) (φ : 𝓓(Ω, F)) :
    dualEquivCompactSupportDistribution.symm T (TestFunction.toSmoothMapCLM ℝ φ) =
      (TestFunction.dualEquivDistribution.symm T.1) φ := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  rw [dualEquivCompactSupportDistribution_symm_apply_eq T (cutoffChoice_spec T)]
  refine dualEquivDistribution_symm_eq_of_eventuallyEq T.1 ?_
  filter_upwards [cutoffChoice_spec T] with y hy
  rw [TestFunction.smulSmoothMapCLM_apply, hy, one_smul]
  by_cases hyΩ : y ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hyΩ, TestFunction.toSmoothMapCLM_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hyΩ, φ.zero_on_compl hyΩ, Pi.zero_apply]

omit [LocallyCompactSpace E] [FiniteDimensional ℝ F] in
private theorem dsupport_mapCLM_subset {G₁ G₂ : Type*} [AddCommGroup G₁] [Module ℝ G₁]
    [TopologicalSpace G₁] [IsTopologicalAddGroup G₁] [ContinuousSMul ℝ G₁]
    [AddCommGroup G₂] [Module ℝ G₂] [TopologicalSpace G₂] [IsTopologicalAddGroup G₂]
    [ContinuousSMul ℝ G₂] (A : G₁ →L[ℝ] G₂) (T : 𝓓'(Ω, G₁)) :
    Distribution.dsupport (Distribution.mapCLM A T) ⊆ Distribution.dsupport T := by
  refine Set.compl_subset_compl.1 fun x hx ↦ ?_
  obtain ⟨s, hs, hso, hxs⟩ := (Distribution.notMem_dsupport_iff x).1 hx
  exact (Distribution.notMem_dsupport_iff x).2 ⟨s, fun ψ hψ ↦ by
    rw [Distribution.mapCLM_apply, hs ψ hψ, map_zero], hso, hxs⟩

private def compactSupportDualRealEquiv (Ω : Opens E) :
    Distribution.compactSupportSubmodule Ω (ℝ →L[ℝ] ℝ) ≃ₗ[ℝ]
      Distribution.compactSupportSubmodule Ω ℝ where
  toFun T :=
    let A : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).symm.toContinuousLinearMap
    ⟨Distribution.mapCLM A T.1, by
      rw [Distribution.mem_compactSupportSubmodule_iff]
      have hsub := dsupport_mapCLM_subset A T.1
      have hT := (Distribution.mem_compactSupportSubmodule_iff Ω (ℝ →L[ℝ] ℝ) T.1).1 T.2
      exact ⟨hT.1.of_isClosed_subset Distribution.isClosed_dsupport hsub, hsub.trans hT.2⟩⟩
  invFun T :=
    let B : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
    ⟨Distribution.mapCLM B T.1, by
      rw [Distribution.mem_compactSupportSubmodule_iff]
      have hsub := dsupport_mapCLM_subset B T.1
      have hT := (Distribution.mem_compactSupportSubmodule_iff Ω ℝ T.1).1 T.2
      exact ⟨hT.1.of_isClosed_subset Distribution.isClosed_dsupport hsub, hsub.trans hT.2⟩⟩
  map_add' _ _ := by ext ψ; simp
  map_smul' _ _ := by ext ψ; simp
  left_inv T := by
    apply Subtype.ext
    refine DFunLike.ext _ _ fun ψ ↦ ?_
    dsimp only
    rw [Distribution.mapCLM_apply, Distribution.mapCLM_apply]
    exact ContinuousLinearEquiv.apply_symm_apply _ (T.1 ψ)
  right_inv T := by
    apply Subtype.ext
    refine DFunLike.ext _ _ fun ψ ↦ ?_
    dsimp only
    rw [Distribution.mapCLM_apply, Distribution.mapCLM_apply]
    exact ContinuousLinearEquiv.symm_apply_apply _ (T.1 ψ)

/-- **Scalar compactly supported distribution duality**: `StrongDual ℝ (SmoothMap Ω ℝ)` is
canonically `ℝ`-linearly isomorphic to `Distribution.compactSupportSubmodule Ω ℝ`. -/
@[no_expose]
def dualEquivCompactSupportDistributionReal :
    StrongDual ℝ (SmoothMap Ω ℝ) ≃ₗ[ℝ] Distribution.compactSupportSubmodule Ω ℝ :=
  (dualEquivCompactSupportDistribution (Ω := Ω) (F := ℝ)).trans
    (compactSupportDualRealEquiv (Ω := Ω))

@[simp]
theorem dualEquivCompactSupportDistributionReal_apply (L : StrongDual ℝ (SmoothMap Ω ℝ))
    (ψ : 𝓓(Ω, ℝ)) :
    (dualEquivCompactSupportDistributionReal L : 𝓓'(Ω, ℝ)) ψ =
      L (TestFunction.toSmoothMapCLM ℝ ψ) := by
  change (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).symm
    ((dualEquivCompactSupportDistribution L : 𝓓'(Ω, ℝ →L[ℝ] ℝ)) ψ) = _
  rw [ContinuousLinearMap.toSpanSingletonCLE_symm_apply,
    dualEquivCompactSupportDistribution_apply_apply]
  congr 1
  ext x
  simp

theorem dualEquivCompactSupportDistributionReal_symm_apply_eq
    (T : Distribution.compactSupportSubmodule Ω ℝ) {χ : 𝓓(Ω, ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport T.1), χ x = 1) (f : SmoothMap Ω ℝ) :
    dualEquivCompactSupportDistributionReal.symm T f =
      T.1 (TestFunction.smulSmoothMapCLM χ f) := by
  let B : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
  have hχ' : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport
      ((compactSupportDualRealEquiv (Ω := Ω)).symm T).1), χ x = 1 :=
    hχ.filter_mono (nhdsSet_mono (dsupport_mapCLM_subset B T.1))
  change dualEquivCompactSupportDistribution.symm
    ((compactSupportDualRealEquiv (Ω := Ω)).symm T) f = _
  rw [dualEquivCompactSupportDistribution_symm_apply_eq _ hχ' f]
  let φ : 𝓓(Ω, ℝ) := TestFunction.smulSmoothMapCLM χ f
  change (TestFunction.dualEquivDistribution.symm
    ((compactSupportDualRealEquiv (Ω := Ω)).symm T).1) φ = T.1 φ
  have hφ : φ = TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ := by
    ext y
    simp
  conv_lhs => rw [hφ]
  rw [TestFunction.dualEquivDistribution_symm_apply_postcompCLM]
  change (Distribution.mapCLM B T.1) φ 1 = T.1 φ
  rw [Distribution.mapCLM_apply]
  simp [B]

@[simp]
theorem dualEquivCompactSupportDistributionReal_symm_toSmoothMapCLM
    (T : Distribution.compactSupportSubmodule Ω ℝ) (ψ : 𝓓(Ω, ℝ)) :
    dualEquivCompactSupportDistributionReal.symm T (TestFunction.toSmoothMapCLM ℝ ψ) = T.1 ψ := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  have hT := (Distribution.mem_compactSupportSubmodule_iff Ω ℝ T.1).1 T.2
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hT.1 hT.2
  rw [dualEquivCompactSupportDistributionReal_symm_apply_eq T hχ]
  refine Distribution.map_eq_map_of_eventuallyEq T.1 ?_
  filter_upwards [hχ] with y hy
  rw [TestFunction.smulSmoothMapCLM_apply, hy, one_smul]
  by_cases hyΩ : y ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hyΩ, TestFunction.toSmoothMapCLM_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hyΩ, ψ.zero_on_compl hyΩ, Pi.zero_apply]

end DualEquiv

section Witness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- Continuous `ℝ`-linear point evaluation `f ↦ f x` on `SmoothMap Ω F`. -/
def evalCLM (x : Ω) : SmoothMap Ω F →L[ℝ] F :=
  let L : SmoothMap Ω F →ₗ[ℝ] F :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_normedSpace_rng F
        (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := F) ℝ)
        L ⟨{({x}, 0)}, 1, fun f ↦ ?_⟩
      change ‖f x‖ ≤ _
      simpa only [one_smul, Finset.sup_singleton, seminormFamily_apply] using
        SmoothMap.norm_apply_le_seminorm ℝ {x} f (by simp) }

@[simp, grind =]
theorem evalCLM_apply (x : Ω) (f : SmoothMap Ω F) : evalCLM x f = f x :=
  rfl

/-- Under `SmoothMap.dualEquivCompactSupportDistributionReal`, the point evaluation functional
`SmoothMap.evalCLM ⟨x, hx⟩` corresponds to the Dirac distribution `Distribution.delta x`. -/
theorem dualEquivCompactSupportDistributionReal_evalCLM [LocallyCompactSpace E]
    {x : E} (hx : x ∈ Ω) :
    (dualEquivCompactSupportDistributionReal
      (evalCLM (Ω := Ω) (F := ℝ) ⟨x, hx⟩) : 𝓓'(Ω, ℝ)) = Distribution.delta x := by
  ext ψ
  simp

/-- Nontrivial Dirac dual witness: on `(⊤ : Opens ℝ)`, point evaluation at `0` is a nonzero
element of `StrongDual ℝ (SmoothMap (⊤ : Opens ℝ) ℝ)` whose image under
`SmoothMap.dualEquivCompactSupportDistributionReal` is the nonzero compactly supported Dirac
distribution `Distribution.delta 0`. -/
theorem exists_nontrivial_dualEquivCompactSupportDistributionReal_delta :
    ∃ L : StrongDual ℝ (SmoothMap (⊤ : Opens ℝ) ℝ),
      L ≠ 0 ∧ (dualEquivCompactSupportDistributionReal L : 𝓓'((⊤ : Opens ℝ), ℝ)) =
        Distribution.delta 0 := by
  let L : StrongDual ℝ (SmoothMap (⊤ : Opens ℝ) ℝ) := evalCLM ⟨0, Set.mem_univ 0⟩
  refine ⟨L, fun h ↦ ?_, dualEquivCompactSupportDistributionReal_evalCLM (Set.mem_univ 0)⟩
  have h1 := DFunLike.congr_fun h (SmoothMap.const 1)
  simp [L] at h1

end Witness

end SmoothMap
