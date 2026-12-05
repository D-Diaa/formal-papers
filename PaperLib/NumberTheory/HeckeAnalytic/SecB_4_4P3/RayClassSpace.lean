module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.FrechetMontel
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.HeckeZeroDensity
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.MellinDecay
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.StrongDualConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Analysis.Distribution.TestFunction.Frechet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Ray-Class Test Function Spaces on Modulated Idele Class Quotients

Constructs the fixed-modulus ray-class stage Fréchet spaces `RayClassStage K 𝔪 R` and their
countable strict locally convex inductive limit `RayClassTestSpace K 𝔪 = 𝓓(C_K / (U_𝔪 ∩ C_K¹))`
over a number field `K`.

## Main declarations

* `NumberTheory.HeckeAnalytic.closedIccCompacts`,
  `NumberTheory.HeckeAnalytic.mem_closedIccCompacts_iff`,
  `NumberTheory.HeckeAnalytic.closedIccCompacts_mono`.
* `NumberTheory.HeckeAnalytic.RayClassStage`, `NumberTheory.HeckeAnalytic.liftStage`,
  `NumberTheory.HeckeAnalytic.isEmbedding_liftStage`, `NumberTheory.HeckeAnalytic.stageEval`,
  `NumberTheory.HeckeAnalytic.stageEval_injective`.
* `NumberTheory.HeckeAnalytic.continuous_on_rayClassStage_of_single`,
  `NumberTheory.HeckeAnalytic.continuous_on_rayClassStage_of_seminorm_bound`.
* `NumberTheory.HeckeAnalytic.RayClassTestSpace`,
  `NumberTheory.HeckeAnalytic.rayClassStageIncl`,
  `NumberTheory.HeckeAnalytic.RayClassTestSpace.evalCLM`,
  `NumberTheory.HeckeAnalytic.RayClassTestSpace.stageInclCLM`.
* `NumberTheory.HeckeAnalytic.radiusBump`,
  `NumberTheory.HeckeAnalytic.isEmbedding_rayClassStageIncl`,
  `NumberTheory.HeckeAnalytic.instSemiMontelSpace_rayClassTestSpace`,
  `NumberTheory.HeckeAnalytic.instCompleteSpace_rayClassTestSpace`.
-/

public section
noncomputable section

open Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions NNReal ENNReal
  NumberField

namespace NumberTheory.HeckeAnalytic

/-! ### 1. Ray-Class Stage Spaces and `RayClassTestSpace` -/

section RayClassTestSpaceSection

/-- The symmetric compact interval `[-R, R] ⊆ ℝ` as a `TopologicalSpace.Compacts ℝ`. -/
@[expose] def closedIccCompacts (R : ℕ) : TopologicalSpace.Compacts ℝ :=
  ⟨Set.Icc (-(R : ℝ)) (R : ℝ), isCompact_Icc⟩

@[simp] theorem mem_closedIccCompacts_iff (R : ℕ) (u : ℝ) :
    u ∈ closedIccCompacts R ↔ -(R : ℝ) ≤ u ∧ u ≤ (R : ℝ) :=
  Iff.rfl

theorem closedIccCompacts_mono {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    closedIccCompacts R₁ ≤ closedIccCompacts R₂ := by
  intro u hu
  have hle : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem not_mem_closedIccCompacts_iff_abs_gt (R : ℕ) (u : ℝ) :
    u ∉ (closedIccCompacts R : Set ℝ) ↔ (R : ℝ) < |u| := by
  rw [SetLike.mem_coe, mem_closedIccCompacts_iff, not_and_or, not_le, not_le]
  rcases lt_or_ge u 0 with hneg | hnn
  · rw [abs_of_neg hneg]; constructor
    · rintro (h | h) <;> linarith
    · intro h; left; linarith
  · rw [abs_of_nonneg hnn]; constructor
    · rintro (h | h) <;> linarith
    · intro h; right; linarith

/-- The stage Fréchet space `RayClassGroup 𝔪 → 𝓓_{[-R, R]}(ℝ, ℂ)` of smooth functions on
`C_K / (U_𝔪 ∩ C_K¹)` with log-norm support in `[-R, R]`. -/
abbrev RayClassStage (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) : Type _ :=
  RayClassGroup 𝔪 → 𝓓_{closedIccCompacts R}(ℝ, ℂ)

/-- Canonical continuous `ℂ`-linear transition map between ray-class stages when `𝔪 ∣ 𝔫` and
`R₁ ≤ R₂`. -/
def liftStage {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    {R₁ R₂ : ℕ} (_hR : R₁ ≤ R₂) :
    RayClassStage K 𝔪 R₁ →L[ℂ] RayClassStage K 𝔫 R₂ :=
  ContinuousLinearMap.pi fun r ↦
    (ContDiffMapSupportedIn.monoCLM ℂ
      (K₁ := closedIccCompacts R₁) (K₂ := closedIccCompacts R₂)).comp
      (ContinuousLinearMap.proj (R := ℂ) (classMap h r))

@[simp] theorem liftStage_apply {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}
    (h : 𝔪 ∣ 𝔫) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (ψ : RayClassStage K 𝔪 R₁) (r : RayClassGroup 𝔫)
    (u : ℝ) :
    liftStage h hR ψ r u = ψ (classMap h r) u := by
  simp [liftStage, ContDiffMapSupportedIn.monoCLM_apply, closedIccCompacts_mono hR]

/-- Every transition map `liftStage h hR` between ray-class stages is a topological embedding. -/
theorem isEmbedding_liftStage {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    Topology.IsEmbedding (liftStage (K := K) h hR) := by
  let sec : RayClassGroup 𝔪 → RayClassGroup 𝔫 := fun r ↦ (classMap_surjective h r).choose
  have hsec : ∀ r : RayClassGroup 𝔪, classMap h (sec r) = r :=
    fun r ↦ (classMap_surjective h r).choose_spec
  let projSec :
      RayClassStage K 𝔫 R₂ →L[ℂ] (RayClassGroup 𝔪 → 𝓓_{closedIccCompacts R₂}(ℝ, ℂ)) :=
    ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.proj (R := ℂ) (sec r)
  let diagMono :
      RayClassStage K 𝔪 R₁ →L[ℂ] (RayClassGroup 𝔪 → 𝓓_{closedIccCompacts R₂}(ℝ, ℂ)) :=
    ContinuousLinearMap.pi fun r ↦
      (ContDiffMapSupportedIn.monoCLM ℂ (K₁ := closedIccCompacts R₁)
        (K₂ := closedIccCompacts R₂)).comp (ContinuousLinearMap.proj (R := ℂ) r)
  have hdiag_emb : Topology.IsEmbedding diagMono := by
    have heq :
        (diagMono : RayClassStage K 𝔪 R₁ →
          (RayClassGroup 𝔪 → 𝓓_{closedIccCompacts R₂}(ℝ, ℂ))) =
        Pi.map fun (_ : RayClassGroup 𝔪) ↦
          (ContDiffMapSupportedIn.monoCLM ℂ (K₁ := closedIccCompacts R₁)
            (K₂ := closedIccCompacts R₂) : 𝓓_{closedIccCompacts R₁}(ℝ, ℂ) →
              𝓓_{closedIccCompacts R₂}(ℝ, ℂ)) := by
      ext ψ r u
      rfl
    rw [heq]
    exact Topology.IsEmbedding.piMap fun _ ↦
      isEmbedding_monoCLM (𝕜 := ℂ) rfl (closedIccCompacts_mono hR)
  refine isEmbedding_of_continuous_comp_eq (liftStage h hR) projSec hdiag_emb ?_
  ext ψ r u
  simp [projSec, diagMono, liftStage_apply h hR, hsec r, ContDiffMapSupportedIn.monoCLM_apply,
    closedIccCompacts_mono hR]

/-- Evaluation of a ray-class stage element as a function on `IdeleClassGroup (𝓞 K) K`. -/
@[expose] def stageEval (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →ₗ[ℂ] (IdeleClassGroup (𝓞 K) K → ℂ) where
  toFun ψ c := ψ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem stageEval_apply {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) (c : IdeleClassGroup (𝓞 K) K) :
    stageEval K 𝔪 R ψ c = ψ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c)) :=
  rfl

theorem stageEval_liftStage {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (ψ : RayClassStage K 𝔪 R₁) :
    stageEval K 𝔫 R₂ (liftStage h hR ψ) = stageEval K 𝔪 R₁ ψ := by
  ext c
  simp [liftStage_apply h hR, classMap_rayClassQuotient h c]

/-- Norm-one idele class representative of a ray class `r : RayClassGroup 𝔪`. -/
def rayClassNormOneRep {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (r : RayClassGroup 𝔪) : IdeleClassGroup.normOne K :=
  (IdeleClassGroup.rayClassQuotient_domRestrict_normOne_surjective 𝔪 r).choose

@[simp] theorem rayClassQuotient_rayClassNormOneRep {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (r : RayClassGroup 𝔪) :
    rayClassQuotient 𝔪 (rayClassNormOneRep 𝔪 r) = r :=
  (IdeleClassGroup.rayClassQuotient_domRestrict_normOne_surjective 𝔪 r).choose_spec

theorem stageEval_injective (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    Function.Injective (stageEval K 𝔪 R) := by
  intro ψ₁ ψ₂ h
  ext r u
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let c : IdeleClassGroup (𝓞 K) K :=
    (rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)
  have hsec : rayClassQuotient 𝔪 (ideleClassNormSection K w (expPosReal u)) = 1 :=
    MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪).symm ▸
      ideleClassNormSection_mem_raySubgroup K 𝔪 w (expPosReal u))
  have hr : rayClassQuotient 𝔪 c = r := by
    rw [map_mul, rayClassQuotient_rayClassNormOneRep 𝔪 r, hsec, mul_one]
  have hnorm : logPosReal (ideleClassNorm c) = u := by
    simp [c, IdeleClassGroup.mem_normOne_iff.mp (rayClassNormOneRep 𝔪 r).2]
  simpa [stageEval_apply, hr, hnorm] using congrFun h c

/-- Continuity of a `ℂ`-linear map out of `RayClassStage K 𝔪 R` from continuity on each
coordinate `Pi.single r`. -/
theorem continuous_on_rayClassStage_of_single {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [ContinuousAdd G] (L : RayClassStage K 𝔪 R →ₗ[ℂ] G)
    (h : ∀ r : RayClassGroup 𝔪,
      Continuous (fun f : 𝓓_{closedIccCompacts R}(ℝ, ℂ) ↦
        (let _ := Classical.propDecidable; L (Pi.single r f) : G))) :
    Continuous L := by
  classical
  let _ := Fintype.ofFinite (RayClassGroup 𝔪)
  have hsum : (L : RayClassStage K 𝔪 R → G) =
      fun ψ ↦ ∑ r : RayClassGroup 𝔪, L (Pi.single r (ψ r)) := by
    ext ψ
    have hψ : ψ = ∑ r : RayClassGroup 𝔪, Pi.single r (ψ r) := by
      ext r'
      simp [Finset.sum_apply]
    conv_lhs => rw [hψ, map_sum]
  rw [hsum]
  refine continuous_finsetSum Finset.univ fun r _ ↦ ?_
  have hcomp := (h r).comp
    (continuous_apply (A := fun _ : RayClassGroup 𝔪 ↦ 𝓓_{closedIccCompacts R}(ℝ, ℂ)) r)
  refine hcomp.congr fun ψ ↦ congrArg L (funext fun r' ↦ ?_)
  by_cases hrr : r' = r <;> simp [hrr]

/-- Continuity of a `ℂ`-linear functional `RayClassStage K 𝔪 R →ₗ[ℂ] ℂ` from a uniform
`s.sup`-seminorm bound on each coordinate `r : RayClassGroup 𝔪`. -/
theorem continuous_on_rayClassStage_of_seminorm_bound {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) (L : RayClassStage K 𝔪 R →ₗ[ℂ] ℂ)
    (h : ∀ r : RayClassGroup 𝔪, ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : 𝓓_{closedIccCompacts R}(ℝ, ℂ),
        ‖(let _ := Classical.propDecidable; L (Pi.single r f) : ℂ)‖ ≤
          C * (s.sup (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ (closedIccCompacts R))) f) :
    Continuous L := by
  classical
  refine continuous_on_rayClassStage_of_single 𝔪 R L fun r ↦ ?_
  obtain ⟨s, C, hC, hbd⟩ := h r
  let fCLM := ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ
    (fun f : 𝓓_{closedIccCompacts R}(ℝ, ℂ) ↦ L (Pi.single r f))
    (fun f g ↦ by rw [Pi.single_add, map_add])
    (fun c f ↦ by rw [Pi.single_smul, map_smul])
    ⟨s, C, hC, fun f ↦ le_trans (le_of_eq (congrArg (fun x ↦ ‖L x‖) (funext fun r' ↦ by
      by_cases hrr : r' = r <;> simp [hrr]))) (hbd f)⟩
  exact fCLM.continuous

/-- The ray-class test function space `𝓓(C_K / (U_𝔪 ∩ C_K¹))` as the countable strict
locally convex inductive limit of `RayClassStage K 𝔪 R` over `R : ℕ`. -/
inductive RayClassTestSpace (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) : Type _
  | mk (toFun : RayClassGroup 𝔪 → ℝ → ℂ)
      (exists_radius : ∃ (R : ℕ) (ψ : RayClassStage K 𝔪 R), ∀ r u, ψ r u = toFun r u)

namespace RayClassTestSpace

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Underlying function of an element of `RayClassTestSpace K 𝔪`. -/
@[expose] def toFun (φ : RayClassTestSpace K 𝔪) : RayClassGroup 𝔪 → ℝ → ℂ :=
  match φ with | .mk f _ => f

instance : FunLike (RayClassTestSpace K 𝔪) (RayClassGroup 𝔪) (ℝ → ℂ) where
  coe := RayClassTestSpace.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : RayClassTestSpace K 𝔪} (h : ∀ r u, φ r u = ψ r u) : φ = ψ :=
  DFunLike.ext _ _ fun r ↦ funext (h r)

@[simp] theorem coe_mk (f : RayClassGroup 𝔪 → ℝ → ℂ)
    (hf : ∃ (R : ℕ) (ψ : RayClassStage K 𝔪 R), ∀ r u, ψ r u = f r u) :
    ⇑(RayClassTestSpace.mk f hf) = f :=
  rfl

theorem exists_radius (φ : RayClassTestSpace K 𝔪) :
    ∃ (R : ℕ) (ψ : RayClassStage K 𝔪 R), ∀ r u, ψ r u = φ r u := by
  cases φ with | mk _ h => exact h

instance : Zero (RayClassTestSpace K 𝔪) where
  zero := .mk 0 ⟨0, 0, fun _ _ ↦ rfl⟩

instance : Add (RayClassTestSpace K 𝔪) where
  add φ₁ φ₂ := .mk (φ₁ + φ₂) <| by
    obtain ⟨R₁, ψ₁, h₁⟩ := φ₁.exists_radius
    obtain ⟨R₂, ψ₂, h₂⟩ := φ₂.exists_radius
    refine ⟨max R₁ R₂,
      liftStage (Modulus.dvd_refl 𝔪) (le_max_left R₁ R₂) ψ₁ +
        liftStage (Modulus.dvd_refl 𝔪) (le_max_right R₁ R₂) ψ₂,
      fun r u ↦ ?_⟩
    change (liftStage (Modulus.dvd_refl 𝔪) (le_max_left R₁ R₂) ψ₁ r u +
        liftStage (Modulus.dvd_refl 𝔪) (le_max_right R₁ R₂) ψ₂ r u) = φ₁ r u + φ₂ r u
    simp only [liftStage_apply, classMap_refl, MonoidHom.id_apply]
    rw [h₁ r u, h₂ r u]

instance : Neg (RayClassTestSpace K 𝔪) where
  neg φ := .mk (-φ) <| by
    obtain ⟨R, ψ, h⟩ := φ.exists_radius
    exact ⟨R, -ψ, fun r u ↦ by simp [h r u]⟩

instance : Sub (RayClassTestSpace K 𝔪) where
  sub φ₁ φ₂ := .mk (φ₁ - φ₂) <| by
    obtain ⟨R₁, ψ₁, h₁⟩ := φ₁.exists_radius
    obtain ⟨R₂, ψ₂, h₂⟩ := φ₂.exists_radius
    refine ⟨max R₁ R₂,
      liftStage (Modulus.dvd_refl 𝔪) (le_max_left R₁ R₂) ψ₁ -
        liftStage (Modulus.dvd_refl 𝔪) (le_max_right R₁ R₂) ψ₂,
      fun r u ↦ ?_⟩
    change (liftStage (Modulus.dvd_refl 𝔪) (le_max_left R₁ R₂) ψ₁ r u -
        liftStage (Modulus.dvd_refl 𝔪) (le_max_right R₁ R₂) ψ₂ r u) = φ₁ r u - φ₂ r u
    simp only [liftStage_apply, classMap_refl, MonoidHom.id_apply]
    rw [h₁ r u, h₂ r u]

instance instSMulComplex : SMul ℂ (RayClassTestSpace K 𝔪) where
  smul c φ := .mk (c • ⇑φ) <| by
    obtain ⟨R, ψ, h⟩ := φ.exists_radius
    exact ⟨R, c • ψ, fun r u ↦ by simp [h r u]⟩

instance instSMulReal : SMul ℝ (RayClassTestSpace K 𝔪) where
  smul c φ := .mk (c • ⇑φ) <| by
    obtain ⟨R, ψ, h⟩ := φ.exists_radius
    exact ⟨R, c • ψ, fun r u ↦ by simp [h r u]⟩

instance instSMulNat : SMul ℕ (RayClassTestSpace K 𝔪) where
  smul n φ := .mk (n • ⇑φ) <| by
    obtain ⟨R, ψ, h⟩ := φ.exists_radius
    exact ⟨R, (n : ℂ) • ψ, fun r u ↦ by
      simp [h r u, nsmul_eq_mul]⟩

instance instSMulInt : SMul ℤ (RayClassTestSpace K 𝔪) where
  smul n φ := .mk (n • ⇑φ) <| by
    obtain ⟨R, ψ, h⟩ := φ.exists_radius
    exact ⟨R, (n : ℂ) • ψ, fun r u ↦ by
      simp [h r u, zsmul_eq_mul]⟩

@[simp] theorem zero_apply (r : RayClassGroup 𝔪) (u : ℝ) :
    (0 : RayClassTestSpace K 𝔪) r u = 0 := rfl

@[simp] theorem add_apply (φ₁ φ₂ : RayClassTestSpace K 𝔪) (r : RayClassGroup 𝔪) (u : ℝ) :
    (φ₁ + φ₂) r u = φ₁ r u + φ₂ r u := rfl

@[simp] theorem neg_apply (φ : RayClassTestSpace K 𝔪) (r : RayClassGroup 𝔪) (u : ℝ) :
    (-φ) r u = -φ r u := rfl

@[simp] theorem sub_apply (φ₁ φ₂ : RayClassTestSpace K 𝔪) (r : RayClassGroup 𝔪) (u : ℝ) :
    (φ₁ - φ₂) r u = φ₁ r u - φ₂ r u := rfl

@[simp] theorem smul_apply (c : ℂ) (φ : RayClassTestSpace K 𝔪) (r : RayClassGroup 𝔪) (u : ℝ) :
    (c • φ) r u = c * φ r u := rfl

@[simp] theorem real_smul_apply (c : ℝ) (φ : RayClassTestSpace K 𝔪) (r : RayClassGroup 𝔪)
    (u : ℝ) : (c • φ) r u = (c : ℂ) * φ r u := rfl

instance : AddCommGroup (RayClassTestSpace K 𝔪) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (RayClassTestSpace K 𝔪) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun φ ↦ (φ : RayClassGroup 𝔪 → ℝ → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance : Module ℝ (RayClassTestSpace K 𝔪) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun φ ↦ (φ : RayClassGroup 𝔪 → ℝ → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance : IsScalarTower ℝ ℂ (RayClassTestSpace K 𝔪) where
  smul_assoc r c φ := by ext r' u; simp [mul_assoc]

end RayClassTestSpace

/-- Canonical `ℂ`-linear inclusion `RayClassStage K 𝔪 R →ₗ[ℂ] RayClassTestSpace K 𝔪`. -/
@[expose] def rayClassStageIncl (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →ₗ[ℂ] RayClassTestSpace K 𝔪 where
  toFun ψ := .mk (fun r u ↦ ψ r u) ⟨R, ψ, fun _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rayClassStageIncl_apply {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R) (r : RayClassGroup 𝔪) (u : ℝ) :
    rayClassStageIncl K 𝔪 R ψ r u = ψ r u :=
  rfl

namespace RayClassTestSpace

section Topology

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

@[instance_reducible] instance instTopologicalSpace : TopologicalSpace (RayClassTestSpace K 𝔪) :=
  TauCeti.finalLocallyConvexTopology fun R : ℕ ↦ (rayClassStageIncl K 𝔪 R).restrictScalars ℝ

instance : IsTopologicalAddGroup (RayClassTestSpace K 𝔪) :=
  inferInstanceAs (@IsTopologicalAddGroup (RayClassTestSpace K 𝔪)
    (TauCeti.finalLocallyConvexTopology fun R : ℕ ↦ (rayClassStageIncl K 𝔪 R).restrictScalars ℝ) _)

instance : UniformSpace (RayClassTestSpace K 𝔪) :=
  IsTopologicalAddGroup.rightUniformSpace (RayClassTestSpace K 𝔪)

instance : IsUniformAddGroup (RayClassTestSpace K 𝔪) := isUniformAddGroup_of_addCommGroup

instance : ContinuousSMul ℝ (RayClassTestSpace K 𝔪) :=
  inferInstanceAs (@ContinuousSMul ℝ (RayClassTestSpace K 𝔪) _ _
    (TauCeti.finalLocallyConvexTopology fun R : ℕ ↦ (rayClassStageIncl K 𝔪 R).restrictScalars ℝ))

instance : ContinuousSMul ℂ (RayClassTestSpace K 𝔪) :=
  finalLocallyConvexTopology_continuousSMul (𝕜 := ℂ) (rayClassStageIncl K 𝔪)

instance : LocallyConvexSpace ℝ (RayClassTestSpace K 𝔪) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (RayClassTestSpace K 𝔪) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun R : ℕ ↦ (rayClassStageIncl K 𝔪 R).restrictScalars ℝ))

section ComplexOrder
open scoped ComplexOrder
instance : LocallyConvexSpace ℂ (RayClassTestSpace K 𝔪) :=
  finalLocallyConvexTopology_locallyConvexSpace (𝕜 := ℂ) (rayClassStageIncl K 𝔪)
end ComplexOrder

instance : PolynormableSpace ℂ (RayClassTestSpace K 𝔪) :=
  finalLocallyConvexTopology_polynormableSpace (𝕜 := ℂ) (rayClassStageIncl K 𝔪)

instance : BarrelledSpace ℂ (RayClassTestSpace K 𝔪) :=
  barrelledSpace_finalLocallyConvexTopology (𝕜 := ℂ) (rayClassStageIncl K 𝔪)

/-- Point evaluation on `RayClassTestSpace K 𝔪` as a continuous `ℂ`-linear functional. -/
def evalCLM (r : RayClassGroup 𝔪) (u : ℝ) : RayClassTestSpace K 𝔪 →L[ℂ] ℂ :=
    TauCeti.FinalLocallyConvexTopology.lift _
      ({ toFun := fun φ ↦ φ r u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        RayClassTestSpace K 𝔪 →ₗ[ℂ] ℂ)
      fun R ↦ ((BoundedContinuousFunction.evalCLM ℂ u).continuous.comp
        ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ).continuous.comp
          (continuous_apply (A := fun _ : RayClassGroup 𝔪 ↦ 𝓓_{closedIccCompacts R}(ℝ, ℂ)) r)))

@[simp] theorem evalCLM_apply (r : RayClassGroup 𝔪) (u : ℝ) (φ : RayClassTestSpace K 𝔪) :
    evalCLM r u φ = φ r u :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ

instance : T2Space (RayClassTestSpace K 𝔪) := by
  refine T2Space.of_injective_continuous (Y := RayClassGroup 𝔪 → ℝ → ℂ)
    (f := fun φ r u ↦ φ r u) (fun φ ψ h ↦ ext fun r u ↦ congrFun (congrFun h r) u) ?_
  exact continuous_pi fun r ↦ continuous_pi fun u ↦ (evalCLM r u).continuous.congr
    fun φ ↦ evalCLM_apply r u φ

end Topology

/-- Continuous `ℂ`-linear stage inclusion `RayClassStage K 𝔪 R →L[ℂ] RayClassTestSpace K 𝔪`. -/
@[expose] def stageInclCLM (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →L[ℂ] RayClassTestSpace K 𝔪 where
  toLinearMap := rayClassStageIncl K 𝔪 R
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun R' ↦ (rayClassStageIncl K 𝔪 R').restrictScalars ℝ) R

@[simp] theorem stageInclCLM_apply (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) : stageInclCLM K 𝔪 R ψ = rayClassStageIncl K 𝔪 R ψ := rfl

end RayClassTestSpace

end RayClassTestSpaceSection

/-! ### 2. Smooth Cutoff Retractions, Completeness, and Semi-Montel on `RayClassTestSpace` -/

section RayClassSemiMontel

/-- Smooth bump cutoff `χ_N : ℝ → ℝ` equal to `1` on `[-N, N]` and supported in `[-(N+1), N+1]`. -/
@[expose] def radiusBump (N : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (N : ℝ) + 1 / 2
  rOut := (N : ℝ) + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem radiusBump_eq_one {N : ℕ} {u : ℝ} (hu : u ∈ closedIccCompacts N) :
    (radiusBump N : ℝ → ℝ) u = 1 := by
  refine ContDiffBump.one_of_mem_closedBall (radiusBump N) ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  dsimp [radiusBump]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem radiusBump_zero_of_notMem {N : ℕ} {u : ℝ}
    (hu : u ∉ (closedIccCompacts (N + 1) : Set ℝ)) :
    (radiusBump N : ℝ → ℝ) u = 0 := by
  refine ContDiffBump.zero_of_le_dist (radiusBump N) ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  have hgt : ((N + 1 : ℕ) : ℝ) < |u| := (not_mem_closedIccCompacts_iff_abs_gt (N + 1) u).mp hu
  push_cast at hgt
  exact (by dsimp [radiusBump]; linarith : (radiusBump N).rOut ≤ |u|)

/-- Continuous `ℂ`-linear multiplication by `(radiusBump N : ℝ → ℂ)`, shrinking or cutting off
support into `closedIccCompacts (N + 1)`. -/
@[expose] def mulRadiusBumpCLM (N R : ℕ) :
    𝓓_{closedIccCompacts R}(ℝ, ℂ) →L[ℂ] 𝓓_{closedIccCompacts (N + 1)}(ℝ, ℂ) :=
  let g : ℝ → ℂ := fun u ↦ ((radiusBump N : ℝ → ℝ) u : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (radiusBump N).contDiff
  let clm := ContDiffMapSupportedIn.mkCLM ℂ (fun f u ↦ f u * g u)
    (fun f₁ f₂ u ↦ by simp [add_mul])
    (fun c f u ↦ by simp [mul_assoc])
    (fun f ↦ f.contDiff.mul hg)
    (fun f u hu ↦ by simp [g, radiusBump_zero_of_notMem hu])
    (fun k _ ↦ by
      have hcont : Continuous fun x : ℝ ↦
          (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
            (fun i ↦ ‖iteratedFDeriv ℝ i g x‖) :=
        Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun i _ ↦
          (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm
      obtain ⟨C₀, hC₀⟩ := (closedIccCompacts (N + 1)).isCompact.exists_bound_of_continuousOn
        hcont.continuousOn
      have hgC₀ : ∀ i ≤ k, ∀ x ∈ (closedIccCompacts (N + 1) : Set ℝ),
          ‖iteratedFDeriv ℝ i g x‖ ≤ ‖C₀‖ := fun i hi x hx ↦
        (Finset.le_sup' _ (Finset.mem_range_succ_iff.2 hi)).trans
          ((Real.le_norm_self _).trans ((hC₀ x hx).trans (Real.le_norm_self C₀)))
      let B := ContinuousLinearMap.mul ℝ ℂ
      refine ⟨Finset.Iic k, ‖B‖ * 2 ^ k * ‖C₀‖, by positivity, fun f x hx ↦ ?_⟩
      calc ‖iteratedFDeriv ℝ k (fun y ↦ f y * g y) x‖
          ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
              ‖iteratedFDeriv ℝ (k - i) g x‖ := by
            simpa [B] using B.norm_iteratedFDeriv_le_of_bilinear f.contDiff hg x (mod_cast le_top)
        _ ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ((Finset.Iic k).sup fun m ↦ N[ℂ]_{closedIccCompacts R, m}) f * ‖C₀‖ := by
            gcongr with i hi
            · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
                (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (Finset.mem_range_succ_iff.mp hi)))
            · exact hgC₀ (k - i) (Nat.sub_le k i) x hx
        _ = ‖B‖ * 2 ^ k * ‖C₀‖ * ((Finset.Iic k).sup fun m ↦ N[ℂ]_{closedIccCompacts R, m}) f := by
            simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast; ring)
  { toFun := fun f ↦
      ⟨fun u ↦ f u * g u, f.contDiff.mul hg,
        fun u hu ↦ by simp [g, radiusBump_zero_of_notMem hu]⟩
    map_add' := fun f₁ f₂ ↦ by
      ext u
      change (f₁ + f₂) u * g u = f₁ u * g u + f₂ u * g u
      simp [add_mul]
    map_smul' := fun c f ↦ by
      ext u
      change (c • f) u * g u = c * (f u * g u)
      simp [mul_assoc]
    cont := clm.continuous }

@[simp] theorem mulRadiusBumpCLM_apply (N R : ℕ) (f : 𝓓_{closedIccCompacts R}(ℝ, ℂ))
    (u : ℝ) :
    mulRadiusBumpCLM N R f u = f u * ((radiusBump N : ℝ → ℝ) u : ℂ) :=
  rfl

private def rayClassRetractionLM (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (N : ℕ) :
    RayClassTestSpace K 𝔪 →ₗ[ℂ] RayClassStage K 𝔪 (N + 1) where
  toFun φ r :=
    ⟨fun u ↦ φ r u * ((radiusBump N : ℝ → ℝ) u : ℂ),
      (by
        let _ := φ.exists_radius.choose
        let ψ := φ.exists_radius.choose_spec.choose
        have hψ : ∀ r' u, ψ r' u = φ r' u := φ.exists_radius.choose_spec.choose_spec
        have hcd_base : ContDiff ℝ ∞ (fun u ↦ φ r u) := by
          rw [show (fun u ↦ φ r u) = fun u ↦ ψ r u from funext fun u ↦ (hψ r u).symm]
          exact (ψ r).contDiff
        exact hcd_base.mul (Complex.ofRealCLM.contDiff.comp (radiusBump N).contDiff)),
      fun u hu ↦ by simp [radiusBump_zero_of_notMem hu]⟩
  map_add' φ₁ φ₂ := by
    ext r u
    change (φ₁ + φ₂) r u * ((radiusBump N : ℝ → ℝ) u : ℂ) =
      φ₁ r u * ((radiusBump N : ℝ → ℝ) u : ℂ) + φ₂ r u * ((radiusBump N : ℝ → ℝ) u : ℂ)
    simp [add_mul]
  map_smul' c φ := by
    ext r u
    change (c • φ) r u * ((radiusBump N : ℝ → ℝ) u : ℂ) =
      c * (φ r u * ((radiusBump N : ℝ → ℝ) u : ℂ))
    simp [mul_assoc]

private lemma continuous_rayClassRetractionLM_comp (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (N R : ℕ) :
    Continuous (⇑(rayClassRetractionLM K 𝔪 N) ∘
      ⇑((rayClassStageIncl K 𝔪 R).restrictScalars ℝ)) := by
  refine continuous_pi fun r ↦ ?_
  refine ((mulRadiusBumpCLM N R).continuous.comp (continuous_apply r)).congr fun ψ ↦ ?_
  ext u
  rfl

private def rayClassRetraction (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (N : ℕ) :
    RayClassTestSpace K 𝔪 →L[ℂ] RayClassStage K 𝔪 (N + 1) :=
  TauCeti.FinalLocallyConvexTopology.lift _ (rayClassRetractionLM K 𝔪 N)
    (continuous_rayClassRetractionLM_comp K 𝔪 N)

private lemma rayClassRetraction_stageIncl {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (N : ℕ) (y : RayClassStage K 𝔪 N) :
    rayClassRetraction K 𝔪 N (rayClassStageIncl K 𝔪 N y) =
      liftStage (Modulus.dvd_refl 𝔪) (Nat.le_succ N) y := by
  ext r u
  have hlift : (rayClassRetraction K 𝔪 N (rayClassStageIncl K 𝔪 N y)) r u =
      (rayClassRetractionLM K 𝔪 N (rayClassStageIncl K 𝔪 N y)) r u :=
    congrArg (fun f : RayClassStage K 𝔪 (N + 1) ↦ f r u)
      (TauCeti.FinalLocallyConvexTopology.lift_apply
        (fun R : ℕ ↦ (rayClassStageIncl K 𝔪 R).restrictScalars ℝ)
        (rayClassRetractionLM K 𝔪 N) (continuous_rayClassRetractionLM_comp K 𝔪 N)
        (rayClassStageIncl K 𝔪 N y))
  have hmul : (rayClassRetractionLM K 𝔪 N (rayClassStageIncl K 𝔪 N y) r) u =
      y r u * ((radiusBump N : ℝ → ℝ) u : ℂ) := rfl
  rw [hlift, hmul, liftStage_apply, classMap_refl, MonoidHom.id_apply]
  by_cases hu : u ∈ (closedIccCompacts N : Set ℝ)
  · rw [radiusBump_eq_one hu, Complex.ofReal_one, mul_one]
  · have h0 : y r u = 0 := (y r).zero_on_compl hu
    rw [h0, zero_mul]

/-- Every stage inclusion `RayClassTestSpace.stageInclCLM K 𝔪 N` is a topological embedding. -/
theorem isEmbedding_rayClassStageIncl (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (N : ℕ) :
    Topology.IsEmbedding (RayClassTestSpace.stageInclCLM K 𝔪 N) :=
  isEmbedding_of_continuous_comp_eq (RayClassTestSpace.stageInclCLM K 𝔪 N)
    (rayClassRetraction K 𝔪 N)
    (isEmbedding_liftStage (Modulus.dvd_refl 𝔪) (Nat.le_succ N))
    (ContinuousLinearMap.ext fun y ↦ rayClassRetraction_stageIncl 𝔪 N y)

/-- Every `RayClassTestSpace K 𝔪` is semi-Montel over `ℂ`. -/
instance instSemiMontelSpace_rayClassTestSpace (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    SemiMontelSpace ℂ (RayClassTestSpace K 𝔪) := by
  refine semiMontelSpace_finalLocallyConvexTopology (rayClassStageIncl K 𝔪)
    inferInstance fun B hB ↦ ?_
  have hcover : ∀ φ : RayClassTestSpace K 𝔪, ∃ m, φ ∈ Set.range (rayClassStageIncl K 𝔪 m) := by
    intro φ
    obtain ⟨R, ψ, hψ⟩ := φ.exists_radius
    exact ⟨R, ψ, RayClassTestSpace.ext hψ⟩
  have hsep : ∀ x : ℕ → RayClassTestSpace K 𝔪,
      (∀ n, x n ∈ B ∧ x n ∉ Set.range (rayClassStageIncl K 𝔪 n)) →
      ∃ q : ℕ → Seminorm ℂ (RayClassTestSpace K 𝔪),
        (∀ m, ∀ᶠ n in Filter.atTop, ∀ y : RayClassStage K 𝔪 m,
          q n (rayClassStageIncl K 𝔪 m y) = 0) ∧
        (∀ n m, Continuous ((q n).comp (rayClassStageIncl K 𝔪 m))) ∧
        (∀ n, 1 ≤ q n (x n)) := by
    intro x hx
    have hex : ∀ n : ℕ, ∃ r : RayClassGroup 𝔪, ∃ u : ℝ,
        (n : ℝ) < |u| ∧ x n r u ≠ 0 := by
      intro n
      by_contra hnot
      push Not at hnot
      obtain ⟨R, ψ₀, hψ₀⟩ := (x n).exists_radius
      have hcd : ∀ r, ContDiff ℝ ∞ (fun u ↦ x n r u) := fun r ↦ by
        rw [show (fun u ↦ x n r u) = ψ₀ r from funext (fun u ↦ (hψ₀ r u).symm)]
        exact (ψ₀ r).contDiff
      have hsupp : ∀ r, Function.support (fun u ↦ x n r u) ⊆ closedIccCompacts n := by
        intro r u hu
        by_contra hnotu
        exact hu (hnot r u ((not_mem_closedIccCompacts_iff_abs_gt n u).mp hnotu))
      refine (hx n).2 ⟨fun r ↦ .of_support_subset (hcd r) (hsupp r), ?_⟩
      ext r u; rfl
    choose r u hu_gt hu_ne using hex
    refine ⟨fun n ↦ (normSeminorm ℂ ℂ).comp
      ((((‖x n (r n) (u n)‖ : ℝ)⁻¹ : ℝ) : ℂ) • (RayClassTestSpace.evalCLM (r n) (u n)).toLinearMap),
      fun m ↦ Filter.eventually_atTop.mpr ⟨m, fun n hmn y ↦ ?_⟩,
      fun n m ↦ ?_,
      fun n ↦ ?_⟩
    · have hgt : (m : ℝ) < |u n| := (by exact_mod_cast hmn : (m : ℝ) ≤ n).trans_lt (hu_gt n)
      have hnot : u n ∉ (closedIccCompacts m : Set ℝ) :=
        (not_mem_closedIccCompacts_iff_abs_gt m (u n)).mpr hgt
      simp [((y (r n)).zero_on_compl hnot : y (r n) (u n) = 0)]
    · change Continuous fun y : RayClassStage K 𝔪 m ↦
        ‖(((‖x n (r n) (u n)‖ : ℝ)⁻¹ : ℝ) : ℂ) * RayClassTestSpace.evalCLM (r n) (u n)
          (rayClassStageIncl K 𝔪 m y)‖
      exact (continuous_const.mul ((RayClassTestSpace.evalCLM (r n) (u n)).continuous.comp
        (RayClassTestSpace.stageInclCLM K 𝔪 m).continuous)).norm
    · simp only [Seminorm.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        RayClassTestSpace.evalCLM_apply, coe_normSeminorm, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]
  obtain ⟨N, hBN⟩ := exists_subset_range_of_isVonNBounded_of_seminorm_sep
    (rayClassStageIncl K 𝔪) hcover hB hsep
  refine ⟨N + 1, rayClassRetraction K 𝔪 N '' B, hB.image (rayClassRetraction K 𝔪 N), ?_⟩
  intro φ hφ
  obtain ⟨y, rfl⟩ := hBN hφ
  refine ⟨rayClassRetraction K 𝔪 N (rayClassStageIncl K 𝔪 N y), ⟨_, hφ, rfl⟩, ?_⟩
  rw [rayClassRetraction_stageIncl]
  ext r u
  simp [liftStage_apply]

/-- Every `RayClassTestSpace K 𝔪` is complete as a countable strict LF-space (`Schaefer II.6.6`).
-/
instance instCompleteSpace_rayClassTestSpace (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    CompleteSpace (RayClassTestSpace K 𝔪) := by
  refine completeSpace_finalLocallyConvexTopology_rclike (𝕜 := ℂ) (rayClassStageIncl K 𝔪)
    (fun φ ↦ ?_) (fun {m n} hmn ↦ ?_) (fun n ↦ isEmbedding_rayClassStageIncl K 𝔪 n) rfl
  · obtain ⟨R, ψ, hψ⟩ := φ.exists_radius
    exact ⟨R, ψ, RayClassTestSpace.ext hψ⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨liftStage (Modulus.dvd_refl 𝔪) hmn y, by ext r u; simp [liftStage_apply]⟩

end RayClassSemiMontel

end NumberTheory.HeckeAnalytic
