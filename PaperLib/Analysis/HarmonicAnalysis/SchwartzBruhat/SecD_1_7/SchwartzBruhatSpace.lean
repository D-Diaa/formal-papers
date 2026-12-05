/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.PairTransition
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Convex.Topology

/-!
# General Schwartz–Bruhat Space on Hausdorff Locally Compact Abelian Groups

This module constructs `LCASchwartzBruhatSpace G` on any Hausdorff locally compact abelian group `G`
as the locally convex inductive limit of `ElemSchwartzPair P` over `P : LieStructuralPair G`, and
proves its analytic and LF-space properties.

## Main declarations

- `SchwartzBruhat.lcaSchwartzBruhatSubmodule`, `SchwartzBruhat.schwartzBruhatSubmodule_def`,
  `SchwartzBruhat.mem_schwartzBruhatSubmodule_iff`, `SchwartzBruhat.LCASchwartzBruhatSpace`,
  `SchwartzBruhat.pairIncl`, `SchwartzBruhat.pairIncl_apply`, `SchwartzBruhat.pairIncl_injective`,
  `SchwartzBruhat.pairIncl_transition`, `SchwartzBruhat.LCASchwartzBruhatSpace.exists_pairIncl`
- `SchwartzBruhat.LCASchwartzBruhatSpace.continuous`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.exists_sigmaCompact_support`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.integrable`
- `SchwartzBruhat.LCASchwartzBruhatSpace.instTopologicalSpace`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instLocallyConvexSpaceReal`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instContinuousSMulComplex`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instLocallyConvexSpaceComplex`,
  `SchwartzBruhat.pairInclCLM`, `SchwartzBruhat.coe_pairInclCLM`,
  `SchwartzBruhat.pairInclCLM_apply`
- `SchwartzBruhat.LCASchwartzBruhatSpace.continuous_iff_comp_pairIncl`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.continuous_iff_comp_pairIncl_real`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.liftCLM`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.liftCLM_apply`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.continuous_seminorm_iff`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.evalCLM`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.evalCLM_apply`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instT2Space`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.topologicalSpace_eq_final_of_cofinal`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.toContinuousMap`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.toContinuousMap_apply`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.continuous_toContinuousMap`
- `SchwartzBruhat.ElemLieSchwartz.instWebbedSpaceReal`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instWebbedSpaceReal`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.instWebbedSpaceComplex`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.continuous_of_isClosed_graph_webbed`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.isOpenMap_of_surjective_secondCountable_real`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.isOpenMap_of_surjective_secondCountable`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.isQuotientMap_of_surjective_secondCountable`
- `SchwartzBruhat.LCASchwartzBruhatSpace.elemEquiv`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.elemEquiv_apply`,
  `SchwartzBruhat.LCASchwartzBruhatSpace.elemEquiv_symm_apply`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff ENNReal NNReal Pointwise

namespace SchwartzBruhat

/-! ### 4. The Schwartz–Bruhat space `LCASchwartzBruhatSpace G` and its topology -/

section SchwartzBruhatSpaceDef

/-- The `ℂ`-vector subspace of `G → ℂ` consisting of Schwartz–Bruhat functions. -/
@[expose] def lcaSchwartzBruhatSubmodule (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    Submodule ℂ (G → ℂ) where
  carrier := ⋃ P : LieStructuralPair G, Set.range (pairEmbed P)
  zero_mem' := by
    obtain ⟨P, -, -⟩ := exists_structuralPair_containing (∅ : Set G) isCompact_empty
      Set.univ Filter.univ_mem
    exact Set.mem_iUnion.mpr ⟨P, 0, map_zero _⟩
  add_mem' {x y} hx hy := by
    rw [Set.mem_iUnion] at hx hy; rcases hx with ⟨P₁, f₁, rfl⟩; rcases hy with ⟨P₂, f₂, rfl⟩
    obtain ⟨P₃, h₁, h₂⟩ := LieStructuralPair.exists_upper_bound P₁ P₂
    refine Set.mem_iUnion.mpr ⟨P₃, pairTransitionCLM h₁ f₁ + pairTransitionCLM h₂ f₂, ?_⟩
    rw [map_add, pairTransitionCLM_apply_pairEmbed, pairTransitionCLM_apply_pairEmbed]
  smul_mem' c {x} hx := by
    rw [Set.mem_iUnion] at hx; rcases hx with ⟨P, f, rfl⟩
    exact Set.mem_iUnion.mpr ⟨P, c • f, map_smul _ _ _⟩

/-- The **Schwartz–Bruhat space** $\mathcal{S}(G)$ on a Hausdorff locally compact abelian group
`G`, defined as the union of all elementary Schwartz–Bruhat subspaces `pairEmbed P` and equipped
with the locally convex inductive-limit topology. -/
@[expose] def LCASchwartzBruhatSpace (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] : Type _ :=
  ↥(lcaSchwartzBruhatSubmodule G)

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

theorem schwartzBruhatSubmodule_def :
    (lcaSchwartzBruhatSubmodule G : Set (G → ℂ)) =
      ⋃ P : LieStructuralPair G, Set.range (pairEmbed P) :=
  rfl

@[simp, grind =]
theorem mem_schwartzBruhatSubmodule_iff {ϕ : G → ℂ} :
    ϕ ∈ lcaSchwartzBruhatSubmodule G ↔ ∃ P : LieStructuralPair G, ϕ ∈ Set.range (pairEmbed P) :=
  Set.mem_iUnion

namespace LCASchwartzBruhatSpace

instance instAddCommGroup : AddCommGroup (LCASchwartzBruhatSpace G) :=
  inferInstanceAs (AddCommGroup (lcaSchwartzBruhatSubmodule G))

instance instModuleReal : Module ℝ (LCASchwartzBruhatSpace G) :=
  inferInstanceAs (Module ℝ (lcaSchwartzBruhatSubmodule G))

instance instModuleComplex : Module ℂ (LCASchwartzBruhatSpace G) :=
  inferInstanceAs (Module ℂ (lcaSchwartzBruhatSubmodule G))

instance instIsScalarTower : IsScalarTower ℝ ℂ (LCASchwartzBruhatSpace G) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (lcaSchwartzBruhatSubmodule G))

instance instInhabited : Inhabited (LCASchwartzBruhatSpace G) := ⟨0⟩

instance instFunLike : FunLike (LCASchwartzBruhatSpace G) G ℂ where
  coe f := (f : lcaSchwartzBruhatSubmodule G).1
  coe_injective _ _ h := Subtype.ext h

@[ext]
theorem ext {f g : LCASchwartzBruhatSpace G} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_zero : ((0 : LCASchwartzBruhatSpace G) : G → ℂ) = 0 := rfl

@[simp] theorem zero_apply (g : G) : (0 : LCASchwartzBruhatSpace G) g = 0 := rfl

@[simp] theorem coe_add (f g : LCASchwartzBruhatSpace G) : (⇑(f + g) : G → ℂ) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : LCASchwartzBruhatSpace G) (x : G) : (f + g) x = f x + g x := rfl

@[simp] theorem coe_neg (f : LCASchwartzBruhatSpace G) : (⇑(-f) : G → ℂ) = -⇑f := rfl

@[simp] theorem neg_apply (f : LCASchwartzBruhatSpace G) (x : G) : (-f) x = -(f x) := rfl

@[simp] theorem coe_sub (f g : LCASchwartzBruhatSpace G) : (⇑(f - g) : G → ℂ) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : LCASchwartzBruhatSpace G) (x : G) : (f - g) x = f x - g x := rfl

@[simp] theorem coe_smul (c : ℂ) (f : LCASchwartzBruhatSpace G) : (⇑(c • f) : G → ℂ) = c • ⇑f := rfl

@[simp] theorem smul_apply (c : ℂ) (f : LCASchwartzBruhatSpace G) (x : G) :
    (c • f) x = c * f x := rfl

@[simp] theorem real_smul_apply (c : ℝ) (f : LCASchwartzBruhatSpace G) (x : G) :
    (c • f) x = (c : ℂ) * f x := rfl

end LCASchwartzBruhatSpace

/-- Canonical `ℂ`-linear inclusion of `ElemSchwartzPair P` into `LCASchwartzBruhatSpace G`. -/
@[expose] def pairIncl (P : LieStructuralPair G) :
    ElemSchwartzPair P →ₗ[ℂ] LCASchwartzBruhatSpace G where
  toFun f := ⟨pairEmbed P f, mem_schwartzBruhatSubmodule_iff.mpr ⟨P, f, rfl⟩⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (pairEmbed P) f₁ f₂)
  map_smul' c f := Subtype.ext (map_smul (pairEmbed P) c f)

@[simp]
theorem pairIncl_apply (P : LieStructuralPair G) (f : ElemSchwartzPair P)
    (g : G) : pairIncl P f g = pairEmbed P f g := rfl

theorem pairIncl_injective (P : LieStructuralPair G) :
    Function.Injective (pairIncl P) := fun _ _ h ↦
  pairEmbed_injective P (funext fun g ↦ DFunLike.congr_fun h g)

@[simp]
theorem pairIncl_transition {P₁ P₂ : LieStructuralPair G} (h : P₁ ≤ P₂)
    (f : ElemSchwartzPair P₁) : pairIncl P₂ (pairTransitionCLM h f) = pairIncl P₁ f := by
  ext g; simp [pairTransitionCLM_apply_pairEmbed]

namespace LCASchwartzBruhatSpace

/-- Every element of `LCASchwartzBruhatSpace G` lies in the image of `pairIncl P` for some `P`. -/
theorem exists_pairIncl (ϕ : LCASchwartzBruhatSpace G) :
    ∃ (P : LieStructuralPair G) (f : ElemSchwartzPair P), pairIncl P f = ϕ := by
  obtain ⟨P, f, hf⟩ := mem_schwartzBruhatSubmodule_iff.mp ϕ.2
  exact ⟨P, f, ext fun g ↦ congrFun hf g⟩

/-- Every element of `LCASchwartzBruhatSpace G` is continuous on `G`. -/
@[fun_prop]
theorem continuous (ϕ : LCASchwartzBruhatSpace G) : Continuous ϕ := by
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl; exact pairEmbed_continuous P f

/-- Every element of `LCASchwartzBruhatSpace G` has σ-compact support in `G`. -/
theorem exists_sigmaCompact_support (ϕ : LCASchwartzBruhatSpace G) :
    ∃ S : ℕ → Set G, (∀ n, IsCompact (S n)) ∧ ∀ g, ϕ g ≠ 0 → g ∈ ⋃ n, S n := by
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl; exact pairEmbed_sigmaCompact_support P f

/-- Every element of `LCASchwartzBruhatSpace G` is integrable against any Haar measure on `G`. -/
theorem integrable (ϕ : LCASchwartzBruhatSpace G) [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] : Integrable ϕ μG := by
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl; exact pairEmbed_integrable μG P f

/-! #### Locally convex inductive-limit topology -/

@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (LCASchwartzBruhatSpace G) :=
  TauCeti.finalLocallyConvexTopology fun P : LieStructuralPair G ↦ (pairIncl P).restrictScalars ℝ

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LCASchwartzBruhatSpace G) :=
  inferInstance

instance instContinuousSMulReal : ContinuousSMul ℝ (LCASchwartzBruhatSpace G) := inferInstance

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (LCASchwartzBruhatSpace G) :=
  inferInstance

instance instContinuousSMulComplex : ContinuousSMul ℂ (LCASchwartzBruhatSpace G) := by
  let mulI : LCASchwartzBruhatSpace G →ₗ[ℝ] LCASchwartzBruhatSpace G :=
    { toFun := fun x ↦ Complex.I • x, map_add' := smul_add Complex.I,
      map_smul' := fun r x ↦ by
        ext g; simp only [RingHom.id_apply, smul_apply, real_smul_apply]; ring }
  have hmulI : Continuous mulI := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp _ mulI]; intro P
    simpa [mulI, Function.comp_def, (pairIncl P).map_smul] using
      (TauCeti.FinalLocallyConvexTopology.continuous
        (fun Q : LieStructuralPair G ↦ (pairIncl Q).restrictScalars ℝ) P).comp
        (continuous_const_smul Complex.I)
  refine ⟨?_⟩
  have hdecomp : (fun p : ℂ × LCASchwartzBruhatSpace G ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • mulI p.2 := by
    ext ⟨c, x⟩ g
    change c * x g = (c.re : ℂ) * x g + (c.im : ℂ) * (Complex.I * x g)
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (LCASchwartzBruhatSpace G) :=
  (locallyConvexSpace_iff_exists_convex_subset ℂ (LCASchwartzBruhatSpace G)).mpr fun x U hU ↦
    let ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ (LCASchwartzBruhatSpace G)).mp
        inferInstance x U hU
    ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩

instance instPolynormableSpaceComplex : PolynormableSpace ℂ (LCASchwartzBruhatSpace G) :=
  LocallyConvexSpace.toPolynormableSpace

instance instPolynormableSpaceReal : PolynormableSpace ℝ (LCASchwartzBruhatSpace G) :=
  LocallyConvexSpace.toPolynormableSpace

end LCASchwartzBruhatSpace

/-- Continuous `ℂ`-linear inclusion of `ElemSchwartzPair P` into `LCASchwartzBruhatSpace G`. -/
@[expose] def pairInclCLM (P : LieStructuralPair G) :
    ElemSchwartzPair P →L[ℂ] LCASchwartzBruhatSpace G where
  toLinearMap := pairIncl P
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun Q : LieStructuralPair G ↦ (pairIncl Q).restrictScalars ℝ) P

@[simp]
theorem coe_pairInclCLM (P : LieStructuralPair G) :
    (pairInclCLM P : ElemSchwartzPair P →ₗ[ℂ] LCASchwartzBruhatSpace G) = pairIncl P := rfl

theorem pairInclCLM_apply (P : LieStructuralPair G) (f : ElemSchwartzPair P)
    (g : G) : pairInclCLM P f g = pairEmbed P f g := rfl

namespace LCASchwartzBruhatSpace

/-- Universal continuity criterion for `ℂ`-linear maps out of `LCASchwartzBruhatSpace G`. -/
theorem continuous_iff_comp_pairIncl {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (T : LCASchwartzBruhatSpace G →ₗ[ℂ] E) :
    Continuous T ↔ ∀ P : LieStructuralPair G, Continuous (T ∘ pairIncl P) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp _ T

/-- Universal continuity criterion for `ℝ`-linear maps out of `LCASchwartzBruhatSpace G`. -/
theorem continuous_iff_comp_pairIncl_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (T : LCASchwartzBruhatSpace G →ₗ[ℝ] E) :
    Continuous T ↔ ∀ P : LieStructuralPair G, Continuous (T ∘ pairIncl P) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp _ T

/-- Construct a continuous `ℂ`-linear map out of `LCASchwartzBruhatSpace G` by checking continuity
on every `ElemSchwartzPair P`. -/
def liftCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (T : LCASchwartzBruhatSpace G →ₗ[ℂ] E)
    (hT : ∀ P : LieStructuralPair G, Continuous (T ∘ pairIncl P)) :
    LCASchwartzBruhatSpace G →L[ℂ] E :=
  TauCeti.FinalLocallyConvexTopology.lift _ T hT

@[simp]
theorem liftCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (T : LCASchwartzBruhatSpace G →ₗ[ℂ] E)
    (hT : ∀ P : LieStructuralPair G, Continuous (T ∘ pairIncl P)) (ϕ : LCASchwartzBruhatSpace G) :
    liftCLM T hT ϕ = T ϕ :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ T hT ϕ

/-- Universal continuity criterion for `ℂ`-seminorms on `LCASchwartzBruhatSpace G`. -/
theorem continuous_seminorm_iff (q : Seminorm ℂ (LCASchwartzBruhatSpace G)) :
    Continuous q ↔ ∀ P : LieStructuralPair G, Continuous (q.comp (pairIncl P)) := by
  refine ⟨fun hq P ↦ hq.comp (pairInclCLM P).continuous, fun hq ↦ ?_⟩
  let qFam : SeminormFamily ℂ (LCASchwartzBruhatSpace G) Unit := fun _ ↦ q
  let tq : TopologicalSpace (LCASchwartzBruhatSpace G) := qFam.moduleFilterBasis.topology
  have hw : WithSeminorms (topology := tq) qFam := ⟨rfl⟩
  have : @IsTopologicalAddGroup (LCASchwartzBruhatSpace G) tq _ := hw.isTopologicalAddGroup
  have : @ContinuousSMul ℂ (LCASchwartzBruhatSpace G) _ _ tq := hw.continuousSMul
  have : @ContinuousSMul ℝ (LCASchwartzBruhatSpace G) _ _ tq :=
    ⟨by
      have h : (fun p : ℝ × LCASchwartzBruhatSpace G ↦ p.1 • p.2) = fun p ↦ ((p.1 : ℂ) • p.2) := rfl
      rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  have : @LocallyConvexSpace ℝ (LCASchwartzBruhatSpace G) _ _ _ _ tq := hw.toLocallyConvexSpace
  have hle : (instTopologicalSpace (G := G)) ≤ tq := by
    change TauCeti.finalLocallyConvexTopology _ ≤ tq
    rw [TauCeti.FinalLocallyConvexTopology.le_iff _ tq]; intro P
    refine @continuous_of_continuousAt_zero (ElemSchwartzPair P) _ _ _ (LCASchwartzBruhatSpace G)
      (ElemSchwartzPair P →ₗ[ℝ] LCASchwartzBruhatSpace G) _ tq _ _ _
      ((pairIncl P).restrictScalars ℝ) ?_
    rw [ContinuousAt, map_zero, hw.hasBasis_zero_ball.tendsto_right_iff]
    rintro ⟨s, r⟩ (hr : 0 < r)
    refine Filter.mem_of_superset (Seminorm.ball_mem_nhds (hq P) hr) fun x hx ↦ ?_
    refine (s.sup qFam).mem_ball_zero.mpr ?_
    have hsup : (s.sup qFam) (pairIncl P x) ≤ q (pairIncl P x) :=
      (Finset.sup_le fun (_ : Unit) _ ↦ (le_rfl : qFam () ≤ q)) (pairIncl P x)
    exact hsup.trans_lt ((q.comp (pairIncl P)).mem_ball_zero.mp hx)
  exact continuous_le_dom hle (hw.continuous_seminorm ())

private theorem elemSchwartz_continuous_eval {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (y : ElemLieModel n m r F) : Continuous (fun f : ElemLieSchwartz n m r F ↦ f y) :=
  WithSeminorms.continuous_of_isBounded
    (elemSchwartz_withSeminorms (n := n) (m := m) (r := r) (F := F))
    (norm_withSeminorms ℂ ℂ)
    ({ toFun := fun f ↦ f y, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : ElemLieSchwartz n m r F →ₗ[ℂ] ℂ)
    fun _ ↦ ⟨{(0, 0)}, 1, fun f ↦ by
      change ‖f y‖ ≤ (1 : ℝ) * (({(0, 0)} : Finset (ℕ × ℕ)).sup (elemSchwartzSeminorm n m r F)) f
      rw [one_mul, Finset.sup_singleton]
      have h0 := f.norm_apply_le_seminorm 0 y; rwa [pow_zero, one_mul] at h0⟩

/-- Continuous point evaluation functional `ϕ ↦ ϕ g` on `LCASchwartzBruhatSpace G`. -/
def evalCLM (g : G) : LCASchwartzBruhatSpace G →L[ℂ] ℂ :=
  liftCLM { toFun := fun ϕ ↦ ϕ g, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun P ↦ by
      classical by_cases hg : g ∈ P.openSubgroup
      · exact (elemSchwartz_continuous_eval (P.modelEquiv (QuotientGroup.mk ⟨g, hg⟩)).toAdd).congr
          fun f ↦ (pairEmbed_apply_of_mem P f hg).symm
      · exact continuous_const.congr fun f ↦ (pairEmbed_apply_of_not_mem P f hg).symm

@[simp]
theorem evalCLM_apply (g : G) (ϕ : LCASchwartzBruhatSpace G) : evalCLM g ϕ = ϕ g :=
  liftCLM_apply _ _ ϕ

instance instT2Space : T2Space (LCASchwartzBruhatSpace G) :=
  T2Space.of_injective_continuous (f := fun ϕ : LCASchwartzBruhatSpace G ↦ (ϕ : G → ℂ))
    DFunLike.coe_injective (continuous_pi fun g ↦ (evalCLM g).continuous.congr (evalCLM_apply g))

/-- **Cofinal presentation**: any cofinal family `f : ι → LieStructuralPair G` generates the exact
same locally convex topology on `LCASchwartzBruhatSpace G`. -/
theorem topologicalSpace_eq_final_of_cofinal {ι : Type*} (f : ι → LieStructuralPair G)
    (hf : ∀ Q : LieStructuralPair G, ∃ i : ι, Q ≤ f i) :
    (inferInstance : TopologicalSpace (LCASchwartzBruhatSpace G)) =
      TauCeti.finalLocallyConvexTopology fun i ↦ (pairIncl (f i)).restrictScalars ℝ := by
  classical
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ (fun Q ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨i, hi⟩ := hf Q
    refine ⟨{i}, fun j ↦ if hj : j = i then
        hj ▸ (pairTransitionCLM hi).toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hj]; simp only [↓reduceDIte]
      exact (pairTransitionCLM hi).continuous
    · ext x g; simp only [Finset.sum_singleton, LinearMap.comp_apply, ↓reduceDIte]
      exact DFunLike.congr_fun (pairIncl_transition hi x) g
  · refine ⟨{f i}, fun Q ↦ if hQ : Q = f i then hQ ▸ LinearMap.id else 0,
      fun Q hQ ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hQ]; simp only [↓reduceDIte]; exact continuous_id

/-- Reinterpret `ϕ : LCASchwartzBruhatSpace G` as a continuous map `C(G, ℂ)`. -/
@[expose] def toContinuousMap (ϕ : LCASchwartzBruhatSpace G) : C(G, ℂ) := ⟨ϕ, ϕ.continuous⟩

@[simp]
theorem toContinuousMap_apply (ϕ : LCASchwartzBruhatSpace G) (g : G) :
    ϕ.toContinuousMap g = ϕ g := rfl

/-- The canonical embedding `LCASchwartzBruhatSpace G → C(G, ℂ)` is continuous for the compact-open
topology on `C(G, ℂ)`. -/
theorem continuous_toContinuousMap :
    Continuous (fun ϕ : LCASchwartzBruhatSpace G ↦ ϕ.toContinuousMap) := by
  let T : LCASchwartzBruhatSpace G →ₗ[ℂ] C(G, ℂ) :=
    { toFun := toContinuousMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change Continuous T; rw [continuous_iff_comp_pairIncl T]; intro P
  rw [ContinuousMap.continuous_compactOpen]; intro K hK U hU; rw [isOpen_iff_mem_nhds]; intro f₀ hf₀
  obtain ⟨δ, hδ_pos, hδ_thick⟩ := (hK.image
      (pairEmbed_continuous P f₀)).exists_thickening_subset_open hU fun _ ⟨g, hg, hgx⟩ ↦
    hgx ▸ hf₀ hg
  let W : Set (ElemSchwartzPair P) := (ElemLieSchwartz.cSeminorm 0 0) ⁻¹' Set.Iio δ
  have hW_open : IsOpen W := isOpen_Iio.preimage <|
    (elemSchwartz_withSeminorms (n := P.modelN) (m := P.modelM)
      (r := P.modelR) (F := P.ModelF)).continuous_seminorm (0, 0)
  have hnhds : (f₀ + ·) '' W ∈ 𝓝 f₀ := by
    rw [show (f₀ + ·) '' W = (fun f ↦ f - f₀) ⁻¹' W from
      Set.ext fun f ↦ ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hf ↦ ⟨f - f₀, hf, by simp⟩⟩]
    exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hW_open.mem_nhds (by simpa [W] using hδ_pos))
  refine Filter.mem_of_superset hnhds fun f ⟨w, hw, hfw⟩ g hgK ↦ hδ_thick ?_
  have hdist : dist (pairEmbed P f g) (pairEmbed P f₀ g) < δ := by
    rw [dist_eq_norm, ← hfw, map_add, Pi.add_apply, add_sub_cancel_left]
    by_cases hgP : g ∈ P.openSubgroup
    · rw [pairEmbed_apply_of_mem P w hgP]
      have h1 := w.norm_apply_le_seminorm 0 (P.modelEquiv (QuotientGroup.mk ⟨g, hgP⟩)).toAdd
      rw [pow_zero, one_mul] at h1; exact h1.trans_lt hw
    · rw [pairEmbed_apply_of_not_mem P w hgP, norm_zero]; exact hδ_pos
  exact Metric.mem_thickening_iff.mpr ⟨pairEmbed P f₀ g, ⟨g, hgK, rfl⟩, hdist⟩

/-! #### Second-countable LF-space webbedness, closed graph, and open mapping -/

end LCASchwartzBruhatSpace

instance ElemLieSchwartz.instWebbedSpaceReal {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F] :
    WebbedSpace ℝ (ElemLieSchwartz n m r F) :=
  let _ : PolynormableSpace ℝ (ElemLieSchwartz n m r F) := LocallyConvexSpace.toPolynormableSpace
  WebbedSpace.of_complete_firstCountable_polynormable (𝕜 := ℝ)

namespace LCASchwartzBruhatSpace

instance instWebbedSpaceReal [SecondCountableTopology G] :
    WebbedSpace ℝ (LCASchwartzBruhatSpace G) := by
  obtain ⟨P, -, hP_cof⟩ := LieStructuralPair.exists_cofinal_nat_chain (G := G)
  have hcov : (⋃ n : ℕ, Set.range ((pairIncl (P n)).restrictScalars ℝ)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro ϕ; obtain ⟨Q, f, rfl⟩ := ϕ.exists_pairIncl
    obtain ⟨n, hn⟩ := hP_cof Q
    exact Set.mem_iUnion.mpr ⟨n, pairTransitionCLM hn f, pairIncl_transition hn f⟩
  have ht := topologicalSpace_eq_final_of_cofinal P hP_cof
  change @WebbedSpace ℝ (LCASchwartzBruhatSpace G) _ _ _ _
    (inferInstance : TopologicalSpace (LCASchwartzBruhatSpace G))
  rw [ht]; exact TauCeti.FinalLocallyConvexTopology.webbedSpace_nat _ hcov

instance instWebbedSpaceComplex [SecondCountableTopology G] :
    WebbedSpace ℂ (LCASchwartzBruhatSpace G) := by
  obtain ⟨P, -, hP_cof⟩ := LieStructuralPair.exists_cofinal_nat_chain (G := G)
  refine WebbedSpace.of_iUnion_range_eq_univ (fun n ↦ pairInclCLM (P n)) ?_
  rw [Set.eq_univ_iff_forall]; intro ϕ; obtain ⟨Q, f, rfl⟩ := ϕ.exists_pairIncl
  obtain ⟨n, hn⟩ := hP_cof Q
  exact Set.mem_iUnion.mpr ⟨n, pairTransitionCLM hn f, pairIncl_transition hn f⟩

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {A : Set F} (hA_abs : AbsConvex ℝ A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : F) := by
  have hne : (interior (closure A)).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  exact mem_interior_iff_mem_nhds.mp (hA_abs.2.closure.zero_mem_interior_of_symmetric
    (fun _ hx ↦ by simpa using hA_abs.1.closure.smul_mem (a := (-1 : ℝ)) (by simp) hx) hne)

private lemma sum_mem_of_dyadic_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {U : Set E}
    (hUc : Convex ℝ U) (hU0 : (0 : E) ∈ U) {z : ℕ → E}
    (hz : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) • z j ∈ U) (N : ℕ) :
    ∑ j ∈ Finset.range N, z j ∈ U := by
  have haux : ∀ n m : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ m • z (m + j) ∈ U := fun n ↦ by
    induction n with
    | zero => intro _; simpa using hU0
    | succ n ih =>
      intro m; rw [Finset.sum_range_succ']
      convert hUc (hz m) (ih (m + 1)) (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
      rw [Finset.smul_sum, add_comm]; congr 1
      · rw [smul_smul, pow_succ]; ring_nf
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : m + (j + 1) = m + 1 + j := by omega
        rw [smul_smul, pow_succ, hidx]; ring_nf
  simpa using haux N 0

private lemma exists_nonmeagre_strand {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [BaireSpace F] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (W : CompletingWeb ℝ E) (T : F →ₗ[ℝ] E) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, ¬ IsMeagre (T ⁻¹' W.strand s k) := by
  classical
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (T ⁻¹' W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall; have : Nonempty F := ⟨0⟩
    refine not_isMeagre_of_isOpen (isOpen_univ (X := F)) univ_nonempty ?_
    have hcov : (⋃ n₀ : ℕ, T ⁻¹' W.sets 0 (fun _ ↦ n₀)) = univ := by
      rw [← preimage_iUnion, W.iUnion_zero, preimage_univ]
    exact hcov ▸ isMeagre_iUnion hall
  have hstep (k : ℕ) (t : Fin (k + 1) → ℕ) (hnm : ¬ IsMeagre (T ⁻¹' W.sets k t)) :
      ∃ n : ℕ, ¬ IsMeagre (T ⁻¹' W.sets (k + 1) (Fin.snoc t n)) := by
    by_contra! hall; rw [← W.iUnion_succ, preimage_iUnion] at hnm; exact hnm (isMeagre_iUnion hall)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (T ⁻¹' W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.1 (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).1 (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).1 i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).1 _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ ?_⟩
  rw [W.strand_apply, show (fun i : Fin (k + 1) ↦ s i) = (build k).1 from
    funext fun i ↦ (hbuild_eq k i).symm]
  exact (build k).2

private lemma linearMap_continuous_of_isClosed_graph_webbed {F E : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [FirstCountableTopology F] [BaireSpace F]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [WebbedSpace ℝ E]
    (T : F →ₗ[ℝ] E) (hT_closed : IsClosed (T.graph : Set (F × E))) : Continuous T := by
  classical
  obtain ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := ℝ) (E := E)
  obtain ⟨s, hs_nm⟩ := exists_nonmeagre_strand W T
  let A : ℕ → Set F := fun k ↦ T ⁻¹' W.strand s k
  have hA_abs (k : ℕ) : AbsConvex ℝ (A k) :=
    ⟨((W.absConvex k (fun i ↦ s i)).1).mulActionHom_preimage T.toMulActionHom,
      ((W.absConvex k (fun i ↦ s i)).2).linear_preimage T⟩
  have hW_zero (k : ℕ) : (0 : E) ∈ W.sets k (fun i ↦ s i) := by
    obtain ⟨x, hx⟩ : (A k).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
      have h' : T ⁻¹' W.strand s k = ∅ := h; exact hs_nm k (h' ▸ IsMeagre.empty)
    exact (W.absConvex k _).1.zero_mem ⟨T x, (W.strand_apply s k) ▸ hx⟩
  obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
  obtain ⟨B, hB_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  refine continuous_of_continuousAt_zero T ?_; rw [ContinuousAt, T.map_zero]
  refine (nhds_hasBasis_absConvex_closed ℝ E).tendsto_right_iff.mpr ?_
  rintro U ⟨hU_nhds, hU_closed, hU_abs⟩
  have hK_ex : ∃ K : ℕ, ∀ k ≥ K, lam k • W.sets k (fun i ↦ s i) ⊆ U := by
    by_contra! hbad
    have hex (k : ℕ) : ∃ y ∈ W.sets k (fun i ↦ s i),
        ¬ lam k • W.sets k (fun i ↦ s i) ⊆ U → lam k • y ∉ U := by
      by_cases hk : ¬ lam k • W.sets k (fun i ↦ s i) ⊆ U
      · obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := not_subset.mp hk; exact ⟨u, hu, fun _ ↦ hw⟩
      · exact ⟨0, hW_zero k, fun h ↦ absurd h hk⟩
    choose y hy_mem hy_out using hex
    obtain ⟨_, hv⟩ := hlam_sum y lam hy_mem fun k ↦ by rw [Real.norm_of_nonneg (hlam_pos k).le]
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hv.summable.tendsto_atTop_zero.eventually_mem hU_nhds)
    obtain ⟨k, hkK, hk_bad⟩ := hbad K; exact hy_out k hk_bad (hK k hkK)
  obtain ⟨K, hK_sub⟩ := hK_ex
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k - K + 1) * lam k
  have hα_pos (k : ℕ) : 0 < α k := mul_pos (by positivity) (hlam_pos k)
  let M : ℕ → Set F := fun k ↦ α k • A k
  have hclM_nhds (k : ℕ) : closure (M k) ∈ 𝓝 (0 : F) :=
    mem_of_superset ((set_smul_mem_nhds_zero_iff (hα_pos k).ne').mpr
      (closure_mem_nhds_zero_of_absConvex_not_isMeagre (hA_abs k) (hs_nm k)))
      ((Homeomorph.smulOfNeZero (α k) (hα_pos k).ne').image_closure (A k)).subset
  refine mem_of_superset (hclM_nhds K) fun x hx ↦ ?_
  have hstep_choice (j : ℕ) (r : F) (hr : r ∈ closure (M (K + j))) :
      ∃ u ∈ A (K + j), r - α (K + j) • u ∈ closure (M (K + j + 1)) ∩ B j := by
    have hW_nhds : (fun z ↦ r - z) ⁻¹' (closure (M (K + j + 1)) ∩ B j) ∈ 𝓝 r :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using inter_mem (hclM_nhds (K + j + 1)) (hB_basis.mem_of_mem trivial))
    obtain ⟨_, hw_in, u, huA, rfl⟩ := mem_closure_iff_nhds.mp hr _ hW_nhds; exact ⟨u, huA, hw_in⟩
  let stepRec : ∀ j : ℕ, {r : F // r ∈ closure (M (K + j))} :=
    Nat.rec ⟨x, by simpa using hx⟩ fun j prev ↦
      ⟨prev.1 - α (K + j) • (hstep_choice j prev.1 prev.2).choose,
       (hstep_choice j prev.1 prev.2).choose_spec.2.1⟩
  let useq : ℕ → F := fun j ↦ (hstep_choice j (stepRec j).1 (stepRec j).2).choose
  have huseq_A (j : ℕ) : useq j ∈ A (K + j) :=
    (hstep_choice j (stepRec j).1 (stepRec j).2).choose_spec.1
  have htele : ∀ n : ℕ, x - ∑ j ∈ Finset.range n, α (K + j) • useq j = (stepRec n).1 :=
    Nat.rec (by simp [stepRec]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
  have hconv_F : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, α (K + j) • useq j) atTop (𝓝 x) := by
    have hdiff : Tendsto (fun j ↦ x - ∑ i ∈ Finset.range (j + 1), α (K + i) • useq i)
        atTop (𝓝 0) := by
      simp_rw [htele]
      exact hB_basis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ eventually_atTop.mpr ⟨i, fun j hj ↦
        hB_basis.antitone hj (hstep_choice j (stepRec j).1 (stepRec j).2).choose_spec.2.2⟩
    have h1 := tendsto_const_nhds (x := x) |>.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at h1; exact (tendsto_add_atTop_iff_nat 1).mp h1
  let yfull : ℕ → E := fun k ↦ if K ≤ k then T (useq (k - K)) else 0
  let αfull : ℕ → ℝ := fun k ↦ if K ≤ k then α k else 0
  have hyfull_mem (k : ℕ) : yfull k ∈ W.sets k (fun i ↦ s i) := by
    by_cases hk : K ≤ k
    · simp only [yfull, hk, ↓reduceIte]
      have h1 : T (useq (k - K)) ∈ W.sets (K + (k - K)) (fun i ↦ s i) :=
        (W.strand_apply s (K + (k - K))) ▸ huseq_A (k - K)
      rwa [show K + (k - K) = k by omega] at h1
    · simp [yfull, hk, hW_zero k]
  have hαfull_le (k : ℕ) : ‖αfull k‖ ≤ lam k := by
    by_cases hk : K ≤ k
    · simp only [αfull, hk, ↓reduceIte, Real.norm_of_nonneg (hα_pos k).le, α]
      exact mul_le_of_le_one_left (hlam_pos k).le (pow_le_one₀ (by positivity) (by norm_num))
    · simp [αfull, hk, (hlam_pos k).le]
  obtain ⟨y, hy_sum⟩ := hlam_sum yfull αfull hyfull_mem hαfull_le
  have hy_tail : HasSum (fun j ↦ αfull (j + K) • yfull (j + K)) y := by
    have hzero_init : ∑ i ∈ Finset.range K, αfull i • yfull i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [αfull, not_le.mpr (Finset.mem_range.mp hi)]
    simpa [hzero_init] using (hasSum_nat_add_iff' K).mpr hy_sum
  have hy_conv : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, α (K + j) • T (useq j)) atTop (𝓝 y) :=
    hy_tail.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [αfull, yfull, Nat.le_add_left K j, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_comm K j]
  have hy_in_U : y ∈ U := by
    refine hU_closed.mem_of_tendsto hy_conv (Eventually.of_forall fun n ↦ ?_)
    refine sum_mem_of_dyadic_mem hU_abs.2 (mem_of_mem_nhds hU_nhds) (fun j ↦ ?_) n
    have h1 : lam (K + j) • T (useq j) ∈ U := hK_sub (K + j) (Nat.le_add_right K j)
      (smul_mem_smul_set ((W.strand_apply s (K + j)) ▸ show T (useq j) ∈ W.strand s (K + j) from
        huseq_A j))
    have hsc : (2 : ℝ) ^ (j + 1) • (α (K + j) • T (useq j)) = lam (K + j) • T (useq j) := by
      rw [smul_smul]; congr 1; simp only [α, Nat.add_sub_cancel_left, one_div, inv_pow]
      exact mul_inv_cancel_left₀ (by positivity) (lam (K + j))
    rwa [hsc]
  have hxy : (x, y) ∈ (T.graph : Set (F × E)) :=
    hT_closed.mem_of_tendsto (hconv_F.prodMk_nhds hy_conv) (Eventually.of_forall fun n ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff]; simp [map_sum])
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hxy; change T x ∈ U; rwa [← hxy]

/-- **De Wilde's Closed Graph Theorem for `LCASchwartzBruhatSpace G`**: every `ℝ`-linear map with
closed graph from `LCASchwartzBruhatSpace G` into a webbed locally convex space is continuous. -/
theorem continuous_of_isClosed_graph_webbed
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [WebbedSpace ℝ E]
    (T : LCASchwartzBruhatSpace G →ₗ[ℝ] E)
    (hT_closed : IsClosed (T.graph : Set (LCASchwartzBruhatSpace G × E))) : Continuous T := by
  rw [continuous_iff_comp_pairIncl_real T]; intro P
  refine linearMap_continuous_of_isClosed_graph_webbed (T.comp ((pairIncl P).restrictScalars ℝ)) ?_
  have hpre : ((T.comp ((pairIncl P).restrictScalars ℝ)).graph : Set (ElemSchwartzPair P × E)) =
      (fun p : ElemSchwartzPair P × E ↦ (pairIncl P p.1, p.2)) ⁻¹'
        (T.graph : Set (LCASchwartzBruhatSpace G × E)) := by
    ext ⟨x, y⟩; simp [LinearMap.mem_graph_iff]
  rw [hpre]
  exact hT_closed.preimage (((pairInclCLM P).continuous.comp continuous_fst).prodMk continuous_snd)

private lemma locallyConvexSpace_quotient_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule ℝ E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (N.mkQ '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image N.mkQ
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

/-- **LF-space Open Mapping Theorem** (real-linear form): every continuous surjective `ℝ`-linear
map from the Schwartz–Bruhat space of a second-countable Hausdorff LCA group `G` onto the
Schwartz–Bruhat space of a Hausdorff LCA group `H` is an open map. -/
theorem isOpenMap_of_surjective_secondCountable_real [SecondCountableTopology G]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (T : LCASchwartzBruhatSpace G →L[ℝ] LCASchwartzBruhatSpace H)
    (hT_surj : Function.Surjective T) :
    IsOpenMap T := by
  let N : Submodule ℝ (LCASchwartzBruhatSpace G) := LinearMap.ker T.toLinearMap
  have : LocallyConvexSpace ℝ (LCASchwartzBruhatSpace G ⧸ N) := locallyConvexSpace_quotient_real N
  have : WebbedSpace ℝ (LCASchwartzBruhatSpace G ⧸ N) :=
    WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective
  let e : (LCASchwartzBruhatSpace G ⧸ N) ≃ₗ[ℝ] LCASchwartzBruhatSpace H :=
    LinearEquiv.ofBijective (N.liftQ T.toLinearMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N T.toLinearMap le_rfl le_rfl),
       fun y ↦ let ⟨x, hx⟩ := hT_surj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr T.continuous
  have hgraph_closed : IsClosed (e.symm.toLinearMap.graph :
      Set (LCASchwartzBruhatSpace H × (LCASchwartzBruhatSpace G ⧸ N))) := by
    have heq : (e.symm.toLinearMap.graph :
        Set (LCASchwartzBruhatSpace H × (LCASchwartzBruhatSpace G ⧸ N))) = {p | e p.2 = p.1} := by
      ext ⟨y, q⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_coe,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    exact heq ▸ isClosed_eq (he_cont.comp continuous_snd) continuous_fst
  exact (Homeomorph.mk e.toEquiv he_cont
    (continuous_of_isClosed_graph_webbed e.symm.toLinearMap hgraph_closed)).isOpenMap.comp
    N.isOpenMap_mkQ

/-- **LF-space Open Mapping Theorem**: every continuous surjective `ℂ`-linear map from the
Schwartz–Bruhat space of a second-countable Hausdorff LCA group `G` onto the Schwartz–Bruhat space
of a Hausdorff LCA group `H` is an open map. -/
theorem isOpenMap_of_surjective_secondCountable [SecondCountableTopology G]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (T : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace H)
    (hT_surj : Function.Surjective T) :
    IsOpenMap T :=
  isOpenMap_of_surjective_secondCountable_real (T.restrictScalars ℝ) hT_surj

/-- Every continuous surjective `ℂ`-linear map from the Schwartz–Bruhat space of a second-countable
Hausdorff LCA group `G` onto the Schwartz–Bruhat space of a Hausdorff LCA group `H` is a
topological quotient map. -/
theorem isQuotientMap_of_surjective_secondCountable [SecondCountableTopology G]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (T : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace H)
    (hT_surj : Function.Surjective T) :
    Topology.IsQuotientMap T :=
  (isOpenMap_of_surjective_secondCountable T hT_surj).isQuotientMap T.continuous hT_surj

/-! #### Specialization to elementary abelian Lie groups -/

private lemma isCompactlyGenerated_elemAbelianModel (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] :
    TopologicalGroup.IsCompactlyGenerated (Multiplicative (ElemLieModel n m r F)) := by
  let K_E : Set (ElemLieModel n m r F) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ (Set.univ : Set (UnitAddTorus (Fin m))) ×ˢ
      (Set.range (fun i : Fin r ↦ Pi.single i (1 : ℤ)) ∪ {0}) ×ˢ (Set.univ : Set F)
  have hK_E_comp : IsCompact K_E := (isCompact_closedBall _ _).prod (isCompact_univ.prod
    (((Set.finite_range _).union (Set.finite_singleton _)).isCompact.prod
      Set.finite_univ.isCompact))
  refine ⟨Multiplicative.ofAdd '' K_E, hK_E_comp.image continuous_ofAdd, ?_⟩
  rw [eq_top_iff]; rintro g -
  let A : AddSubgroup (ElemLieModel n m r F) := AddSubgroup.closure K_E
  have hgen : ∀ y : ElemLieModel n m r F, y ∈ A := fun ⟨x, t, z, a⟩ ↦ by
    have hx : (x, (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F)) ∈ A := by
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      cases k with
      | zero =>
        rw [norm_eq_zero.mp (le_antisymm (by simpa using hk) (norm_nonneg x))]
        exact AddSubgroup.subset_closure
          ⟨by simp [Metric.mem_closedBall], trivial, Or.inr rfl, trivial⟩
      | succ k' =>
        have hk_pos : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
        have hu_mem : (((((k' + 1 : ℕ) : ℝ)⁻¹ • x), (0 : UnitAddTorus (Fin m)),
            (0 : Fin r → ℤ), (0 : F))) ∈ K_E := ⟨by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), ← div_eq_inv_mul, div_le_one hk_pos]
          exact_mod_cast hk, trivial, Or.inr rfl, trivial⟩
        have hnsmul : (k' + 1 : ℕ) • (((((k' + 1 : ℕ) : ℝ)⁻¹ • x),
            (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F))) =
            (x, (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F)) := by
          ext i <;> [change ((k' + 1 : ℕ) • (((k' + 1 : ℕ) : ℝ)⁻¹ • x)) i = x i;
            simp; simp; simp]
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
        exact hnsmul ▸ A.nsmul_mem (AddSubgroup.subset_closure hu_mem) (k' + 1)
    have hz : ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)), z, (0 : F)) ∈ A := by
      have hz_sum : ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)), z, (0 : F)) =
          ∑ i : Fin r, z i • ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)),
            Pi.single i (1 : ℤ), (0 : F)) := by
        ext i <;> [simp [Prod.fst_sum]; simp [Prod.fst_sum, Prod.snd_sum];
          simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]; simp [Prod.snd_sum]]
      rw [hz_sum]; refine A.sum_mem fun i _ ↦ A.zsmul_mem (AddSubgroup.subset_closure ?_) (z i)
      exact ⟨by simp [Metric.mem_closedBall], trivial, Or.inl ⟨i, rfl⟩, trivial⟩
    have hta : ((0 : EuclideanSpace ℝ (Fin n)), t, (0 : Fin r → ℤ), a) ∈ A :=
      AddSubgroup.subset_closure ⟨by simp [Metric.mem_closedBall], trivial, Or.inr rfl, trivial⟩
    rw [show (x, t, z, a) = (x, 0, 0, 0) + (0, 0, z, 0) + (0, t, 0, a) by ext <;> simp]
    exact A.add_mem (A.add_mem hx hz) hta
  let S : AddSubgroup (ElemLieModel n m r F) :=
    (Subgroup.closure (Multiplicative.ofAdd '' K_E)).toAddSubgroup
  have hS_le : A ≤ S := (AddSubgroup.closure_le S).mpr fun y hy ↦
    Subgroup.subset_closure (G := Multiplicative (ElemLieModel n m r F)) ⟨y, hy, rfl⟩
  exact hS_le (hgen g.toAdd)

private lemma isFiniteDimRealLieGroup_pi_circle :
    ∀ m : ℕ, TopologicalGroup.IsFiniteDimRealLieGroup (Fin m → Circle)
  | 0 => TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology _
  | m + 1 => by
    let e : (Fin (m + 1) → Circle) ≃ₜ* Circle × (Fin m → Circle) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
        map_mul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi (Fin.cases continuous_fst
          fun i ↦ (continuous_apply i).comp continuous_snd) }
    exact (TopologicalGroup.isFiniteDimRealLieGroup_circle.prod
      (isFiniteDimRealLieGroup_pi_circle m)).of_continuousMulEquiv e

private lemma isFiniteDimRealLieGroup_elemAbelianModel (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F] :
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative (ElemLieModel n m r F)) := by
  let _ := Fintype.ofFinite F
  exact ((TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_euclideanSpace n).prod
    ((isFiniteDimRealLieGroup_pi_circle m).prod
      (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology
        (Multiplicative (Fin r → ℤ) × Multiplicative F)))).of_continuousMulEquiv
    elemAbelianModelMulEquiv

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private def topPairEquiv :
    ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)) ≃ₜ* G :=
  let toFunHom : ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)) →* G :=
    QuotientGroup.lift ((⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G))
      (⊤ : Subgroup G).subtype fun _ hx ↦ hx
  { toFun := toFunHom
    invFun := fun g ↦ QuotientGroup.mk ⟨g, trivial⟩
    left_inv := fun q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
    right_inv := fun _ ↦ rfl
    map_mul' := toFunHom.map_mul
    continuous_toFun :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_subtype_val
    continuous_invFun := QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _) }

private def topStructuralPair {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F)) : LieStructuralPair G :=
  let toTop : Multiplicative (ElemLieModel n m r F) →* (⊤ : Subgroup G) :=
    { toFun := fun y ↦ ⟨e.symm y, trivial⟩, map_one' := Subtype.ext (map_one e.symm),
      map_mul' := fun x y ↦ Subtype.ext (map_mul e.symm x y) }
  { compactSubgroup := ⊥, openSubgroup := ⊤
    isCompact_compactSubgroup := by
      change IsCompact ({(1 : G)} : Set G); exact isCompact_singleton
    isOpen_openSubgroup := isOpen_univ
    isCompactlyGenerated_openSubgroup :=
      (isCompactlyGenerated_elemAbelianModel n m r F).of_surjective (f := toTop)
        (e.symm.continuous.subtype_mk _) fun ⟨g, _⟩ ↦ ⟨e g, Subtype.ext (e.symm_apply_apply g)⟩
    le := bot_le
    isFiniteDimRealLieGroup_quotient :=
      (isFiniteDimRealLieGroup_elemAbelianModel n m r F).of_continuousMulEquiv
        ((topPairEquiv (G := G)).trans e) }

private def topPairModelEquiv {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F)) :
    ElemLieModel n m r F ≃ₜ+
      ElemLieModel (topStructuralPair e).modelN (topStructuralPair e).modelM
        (topStructuralPair e).modelR (topStructuralPair e).ModelF :=
  let Ptop := topStructuralPair e
  let toModel := (topPairEquiv (G := G)).symm.trans Ptop.modelEquiv
  { toFun := fun x ↦ (toModel (e.symm (Multiplicative.ofAdd x))).toAdd
    invFun := fun y ↦ (e (toModel.symm (Multiplicative.ofAdd y))).toAdd
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    map_add' := fun x₁ x₂ ↦ by simp [ofAdd_add, map_mul, toAdd_mul]
    continuous_toFun := continuous_toAdd.comp
      (toModel.continuous.comp (e.symm.continuous.comp continuous_ofAdd))
    continuous_invFun := continuous_toAdd.comp
      (e.continuous.comp (toModel.symm.continuous.comp continuous_ofAdd)) }

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
private lemma topPairModelEquiv_symm_apply {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F)) (g : G) :
    (topPairModelEquiv e).symm ((topStructuralPair e).modelEquiv
      (QuotientGroup.mk ⟨g, trivial⟩)).toAdd = (e g).toAdd := by
  apply (topPairModelEquiv e).injective; rw [(topPairModelEquiv e).apply_symm_apply]
  change _ = ((((topPairEquiv (G := G)).symm.trans (topStructuralPair e).modelEquiv)
    (e.symm (Multiplicative.ofAdd (e g).toAdd))).toAdd)
  rw [ofAdd_toAdd, e.symm_apply_apply]; rfl

/-- For an elementary abelian Lie group `G ≃ₜ* Multiplicative (ElemLieModel n m r F)`,
`LCASchwartzBruhatSpace G` is canonically topologically `ℂ`-linearly equivalent to
`ElemLieSchwartz n m r F`. -/
def elemEquiv {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F)) :
    ElemLieSchwartz n m r F ≃L[ℂ] LCASchwartzBruhatSpace G :=
  let Ptop := topStructuralPair e
  let eSch : ElemLieSchwartz n m r F ≃L[ℂ] ElemSchwartzPair Ptop :=
    elemSchwartzCongrCLE (topPairModelEquiv e)
  let hsurj : Function.Surjective (pairIncl Ptop) := fun ϕ ↦ by
    obtain ⟨Q, f, rfl⟩ := ϕ.exists_pairIncl
    have hQ : Q ≤ Ptop := ⟨le_top, bot_le⟩
    exact ⟨pairTransitionCLM hQ f, pairIncl_transition hQ f⟩
  let linEquiv : ElemSchwartzPair Ptop ≃ₗ[ℂ] LCASchwartzBruhatSpace G :=
    LinearEquiv.ofBijective (pairIncl Ptop) ⟨pairIncl_injective Ptop, hsurj⟩
  let pairCLE : ElemSchwartzPair Ptop ≃L[ℂ] LCASchwartzBruhatSpace G :=
    { toLinearEquiv := linEquiv
      continuous_toFun := (pairInclCLM Ptop).continuous
      continuous_invFun := by
        change Continuous linEquiv.symm.toLinearMap
        rw [continuous_iff_comp_pairIncl linEquiv.symm.toLinearMap]; intro Q
        have hQ : Q ≤ Ptop := ⟨le_top, bot_le⟩
        have heq : (linEquiv.symm.toLinearMap ∘ pairIncl Q) = pairTransitionCLM hQ :=
          funext fun f ↦ linEquiv.symm_apply_eq.mpr (pairIncl_transition hQ f).symm
        rw [heq]; exact (pairTransitionCLM hQ).continuous }
  eSch.trans pairCLE

@[simp]
theorem elemEquiv_apply {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F))
    (f : ElemLieSchwartz n m r F) (g : G) : elemEquiv e f g = f (e g).toAdd := by
  dsimp only [elemEquiv, ContinuousLinearEquiv.trans_apply]
  change pairIncl (topStructuralPair e) (elemSchwartzCongrCLE _ f) g = _
  have hg : g ∈ (topStructuralPair e).openSubgroup := trivial
  rw [pairIncl_apply, pairEmbed_apply_of_mem (topStructuralPair e) _ hg,
    elemSchwartzCongrCLE_apply, topPairModelEquiv_symm_apply]

@[simp]
theorem elemEquiv_symm_apply {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : G ≃ₜ* Multiplicative (ElemLieModel n m r F))
    (ϕ : LCASchwartzBruhatSpace G) (x : ElemLieModel n m r F) :
    (elemEquiv e).symm ϕ x = ϕ (e.symm (Multiplicative.ofAdd x)) := by
  have h := elemEquiv_apply e ((elemEquiv e).symm ϕ) (e.symm (Multiplicative.ofAdd x))
  rw [(elemEquiv e).apply_symm_apply, e.apply_symm_apply, toAdd_ofAdd] at h
  exact h.symm

end LCASchwartzBruhatSpace

end SchwartzBruhatSpaceDef

end SchwartzBruhat
