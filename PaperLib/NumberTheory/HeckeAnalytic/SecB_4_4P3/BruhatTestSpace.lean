module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.RayClassSpace

/-!
# Bruhat–Schwartz Test Function Space on the Idele Class Group

Constructs the **Bruhat–Schwartz test function space** `IdelicBruhatSpace K` on the idele class
group `C_K = 𝕀_K / Kˣ` of a number field `K`, equipped with the countable strict locally convex
inductive-limit topology `lim_{→} 𝓓(C_K / (U_𝔪 ∩ C_K¹))`, and proves that `IdelicBruhatSpace K` is
a Hausdorff, locally convex, polynormable, barrelled, complete, and semi-Montel space over `ℂ` (via
countable cofinal exhaustion of `Modulus K`, Haar-averaged smooth cutoff retractions, diagonal
seminorm separation, and `Schaefer II.6.6` / `Schaefer II.7.2 Cor. 1`).

## Main declarations

* `NumberTheory.HeckeAnalytic.IdelicBruhatSpace`, `NumberTheory.HeckeAnalytic.stageIncl`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.evalCLM`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.rayClassToBruhat`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.bruhatStageInclCLM`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.bruhatStageInclCLM_eq_comp_rayClassStageInclCLM`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.stageInclCLM`.
* `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.normBandCompact`,
  `NumberTheory.HeckeAnalytic.IdelicBruhatSpace.isCompact_normBandCompact`,
  `NumberTheory.HeckeAnalytic.countable_modulus`.
* `NumberTheory.HeckeAnalytic.isEmbedding_stageIncl`,
  `NumberTheory.HeckeAnalytic.instSemiMontelSpace_idelicBruhatSpace`,
  `NumberTheory.HeckeAnalytic.instCompleteSpace_idelicBruhatSpace`.
-/

public section
noncomputable section

open Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions NNReal ENNReal
  NumberField

namespace NumberTheory.HeckeAnalytic

/-! ### 1. `IdelicBruhatSpace` Construction, Topology, and Support Properties -/

section BruhatSpace

/-- The **Bruhat–Schwartz test function space** `𝓓(C_K)` on the idele class group
`IdeleClassGroup (𝓞 K) K` of a number field `K`: smooth compactly supported functions locally
constant along a compact open subgroup `U_𝔪 ∩ C_K¹`, endowed with the countable strict locally
convex inductive-limit topology `lim_{→} 𝓓(C_K / (U_𝔪 ∩ C_K¹))`. -/
inductive IdelicBruhatSpace (K : Type*) [Field K] [NumberField K] : Type _
  | mk (toFun : IdeleClassGroup (𝓞 K) K → ℂ)
      (exists_stage : ∃ (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R),
        stageEval K 𝔪 R ψ = toFun)

namespace IdelicBruhatSpace

variable {K : Type*} [Field K] [NumberField K]

/-- Underlying function on `IdeleClassGroup (𝓞 K) K` of a Bruhat–Schwartz test function. -/
@[expose] def toFun (φ : IdelicBruhatSpace K) : IdeleClassGroup (𝓞 K) K → ℂ :=
  match φ with | .mk f _ => f

instance : FunLike (IdelicBruhatSpace K) (IdeleClassGroup (𝓞 K) K) ℂ where
  coe := IdelicBruhatSpace.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : IdelicBruhatSpace K} (h : ∀ c, φ c = ψ c) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : IdeleClassGroup (𝓞 K) K → ℂ)
    (hf : ∃ (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R), stageEval K 𝔪 R ψ = f) :
    ⇑(IdelicBruhatSpace.mk f hf) = f := rfl

theorem exists_stage (φ : IdelicBruhatSpace K) :
    ∃ (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R), stageEval K 𝔪 R ψ = ⇑φ := by
  cases φ with | mk _ h => exact h

instance : Zero (IdelicBruhatSpace K) where
  zero := .mk 0 ⟨Modulus.one K, 0, 0, by ext; simp⟩

instance : Add (IdelicBruhatSpace K) where
  add φ₁ φ₂ := .mk (φ₁ + φ₂) <| by
    obtain ⟨𝔪₁, R₁, ψ₁, h₁⟩ := φ₁.exists_stage
    obtain ⟨𝔪₂, R₂, ψ₂, h₂⟩ := φ₂.exists_stage
    refine ⟨𝔪₁.lcm 𝔪₂, max R₁ R₂,
      liftStage (Modulus.dvd_lcm_left 𝔪₁ 𝔪₂) (le_max_left R₁ R₂) ψ₁ +
        liftStage (Modulus.dvd_lcm_right 𝔪₁ 𝔪₂) (le_max_right R₁ R₂) ψ₂, ?_⟩
    rw [map_add, stageEval_liftStage, stageEval_liftStage, h₁, h₂]

instance : Neg (IdelicBruhatSpace K) where
  neg φ := .mk (-φ) <| by
    obtain ⟨𝔪, R, ψ, h⟩ := φ.exists_stage
    exact ⟨𝔪, R, -ψ, by rw [map_neg, h]⟩

instance : Sub (IdelicBruhatSpace K) where
  sub φ₁ φ₂ := .mk (φ₁ - φ₂) <| by
    obtain ⟨𝔪₁, R₁, ψ₁, h₁⟩ := φ₁.exists_stage
    obtain ⟨𝔪₂, R₂, ψ₂, h₂⟩ := φ₂.exists_stage
    refine ⟨𝔪₁.lcm 𝔪₂, max R₁ R₂,
      liftStage (Modulus.dvd_lcm_left 𝔪₁ 𝔪₂) (le_max_left R₁ R₂) ψ₁ -
        liftStage (Modulus.dvd_lcm_right 𝔪₁ 𝔪₂) (le_max_right R₁ R₂) ψ₂, ?_⟩
    rw [map_sub, stageEval_liftStage, stageEval_liftStage, h₁, h₂]

instance instSMulComplex : SMul ℂ (IdelicBruhatSpace K) where
  smul c φ := .mk (c • ⇑φ) <| by
    obtain ⟨𝔪, R, ψ, h⟩ := φ.exists_stage
    exact ⟨𝔪, R, c • ψ, by rw [map_smul, h]⟩

instance instSMulReal : SMul ℝ (IdelicBruhatSpace K) where
  smul c φ := .mk (c • ⇑φ) <| by
    obtain ⟨𝔪, R, ψ, h⟩ := φ.exists_stage
    exact ⟨𝔪, R, c • ψ, by rw [LinearMap.map_smul_of_tower, h]⟩

instance instSMulNat : SMul ℕ (IdelicBruhatSpace K) where
  smul n φ := .mk (n • ⇑φ) <| by
    obtain ⟨𝔪, R, ψ, h⟩ := φ.exists_stage
    exact ⟨𝔪, R, (n : ℂ) • ψ, by rw [map_smul, h]; ext c; simp [nsmul_eq_mul]⟩

instance instSMulInt : SMul ℤ (IdelicBruhatSpace K) where
  smul n φ := .mk (n • ⇑φ) <| by
    obtain ⟨𝔪, R, ψ, h⟩ := φ.exists_stage
    exact ⟨𝔪, R, (n : ℂ) • ψ, by rw [map_smul, h]; ext c; simp [zsmul_eq_mul]⟩

@[simp] theorem zero_apply (c : IdeleClassGroup (𝓞 K) K) : (0 : IdelicBruhatSpace K) c = 0 := rfl

@[simp] theorem add_apply (φ₁ φ₂ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    (φ₁ + φ₂) c = φ₁ c + φ₂ c := rfl

@[simp] theorem neg_apply (φ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    (-φ) c = -φ c := rfl

@[simp] theorem sub_apply (φ₁ φ₂ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    (φ₁ - φ₂) c = φ₁ c - φ₂ c := rfl

@[simp] theorem smul_apply (a : ℂ) (φ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    (a • φ) c = a * φ c := rfl

@[simp] theorem real_smul_apply (a : ℝ) (φ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    (a • φ) c = (a : ℂ) * φ c := rfl

instance : AddCommGroup (IdelicBruhatSpace K) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (IdelicBruhatSpace K) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun φ ↦ (φ : IdeleClassGroup (𝓞 K) K → ℂ)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance : Module ℝ (IdelicBruhatSpace K) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun φ ↦ (φ : IdeleClassGroup (𝓞 K) K → ℂ)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance : IsScalarTower ℝ ℂ (IdelicBruhatSpace K) where
  smul_assoc r c φ := by ext x; simp [mul_assoc]

end IdelicBruhatSpace

/-- Canonical `ℂ`-linear stage inclusion `RayClassStage K 𝔪 R →ₗ[ℂ] IdelicBruhatSpace K`. -/
@[expose] def stageIncl (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →ₗ[ℂ] IdelicBruhatSpace K where
  toFun ψ := .mk (stageEval K 𝔪 R ψ) ⟨𝔪, R, ψ, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem stageIncl_apply {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) (c : IdeleClassGroup (𝓞 K) K) :
    stageIncl K 𝔪 R ψ c = ψ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c)) :=
  rfl

theorem stageIncl_liftStage {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (ψ : RayClassStage K 𝔪 R₁) :
    stageIncl K 𝔫 R₂ (liftStage h hR ψ) = stageIncl K 𝔪 R₁ ψ := by
  ext c
  simp [liftStage_apply h hR, classMap_rayClassQuotient h c]

theorem stageIncl_injective (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    Function.Injective (stageIncl K 𝔪 R) := fun _ _ h ↦
  stageEval_injective K 𝔪 R (by ext c; exact DFunLike.congr_fun h c)

namespace IdelicBruhatSpace

section Topology

variable {K : Type*} [Field K] [NumberField K]

@[instance_reducible] instance instTopologicalSpace : TopologicalSpace (IdelicBruhatSpace K) :=
  TauCeti.finalLocallyConvexTopology fun p : Modulus K × ℕ ↦
    (stageIncl K p.1 p.2).restrictScalars ℝ

instance : IsTopologicalAddGroup (IdelicBruhatSpace K) :=
  inferInstanceAs (@IsTopologicalAddGroup (IdelicBruhatSpace K)
    (TauCeti.finalLocallyConvexTopology fun p : Modulus K × ℕ ↦
      (stageIncl K p.1 p.2).restrictScalars ℝ) _)

instance : UniformSpace (IdelicBruhatSpace K) :=
  IsTopologicalAddGroup.rightUniformSpace (IdelicBruhatSpace K)

instance : IsUniformAddGroup (IdelicBruhatSpace K) := isUniformAddGroup_of_addCommGroup

instance : ContinuousSMul ℝ (IdelicBruhatSpace K) :=
  inferInstanceAs (@ContinuousSMul ℝ (IdelicBruhatSpace K) _ _
    (TauCeti.finalLocallyConvexTopology fun p : Modulus K × ℕ ↦
      (stageIncl K p.1 p.2).restrictScalars ℝ))

instance : ContinuousSMul ℂ (IdelicBruhatSpace K) :=
  finalLocallyConvexTopology_continuousSMul (𝕜 := ℂ)
    (fun p : Modulus K × ℕ ↦ stageIncl K p.1 p.2)

instance : LocallyConvexSpace ℝ (IdelicBruhatSpace K) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (IdelicBruhatSpace K) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun p : Modulus K × ℕ ↦
      (stageIncl K p.1 p.2).restrictScalars ℝ))

section ComplexOrder
open scoped ComplexOrder
instance : LocallyConvexSpace ℂ (IdelicBruhatSpace K) :=
  finalLocallyConvexTopology_locallyConvexSpace (𝕜 := ℂ)
    (fun p : Modulus K × ℕ ↦ stageIncl K p.1 p.2)
end ComplexOrder

instance : PolynormableSpace ℂ (IdelicBruhatSpace K) :=
  finalLocallyConvexTopology_polynormableSpace (𝕜 := ℂ)
    (fun p : Modulus K × ℕ ↦ stageIncl K p.1 p.2)

instance : BarrelledSpace ℂ (IdelicBruhatSpace K) :=
  barrelledSpace_finalLocallyConvexTopology (𝕜 := ℂ)
    (fun p : Modulus K × ℕ ↦ stageIncl K p.1 p.2)

/-- Point evaluation on `IdelicBruhatSpace K` as a continuous `ℂ`-linear functional. -/
def evalCLM (c : IdeleClassGroup (𝓞 K) K) : IdelicBruhatSpace K →L[ℂ] ℂ :=
  TauCeti.FinalLocallyConvexTopology.lift _
    ({ toFun := fun φ ↦ φ c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      IdelicBruhatSpace K →ₗ[ℂ] ℂ)
    fun p ↦ (BoundedContinuousFunction.evalCLM ℂ (logPosReal (ideleClassNorm c))).continuous.comp
      ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ).continuous.comp
        (continuous_apply (A := fun _ : RayClassGroup p.1 ↦ 𝓓_{closedIccCompacts p.2}(ℝ, ℂ))
          (rayClassQuotient p.1 c)))

@[simp] theorem evalCLM_apply (c : IdeleClassGroup (𝓞 K) K) (φ : IdelicBruhatSpace K) :
    evalCLM c φ = φ c :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ

instance : T2Space (IdelicBruhatSpace K) := by
  refine T2Space.of_injective_continuous (Y := IdeleClassGroup (𝓞 K) K → ℂ)
    (f := fun φ c ↦ φ c) (fun φ ψ h ↦ ext fun c ↦ congrFun h c) ?_
  exact continuous_pi fun c ↦ (evalCLM c).continuous.congr fun φ ↦ evalCLM_apply c φ

end Topology

/-- Canonical continuous `ℂ`-linear embedding `RayClassTestSpace K 𝔪 →L[ℂ] IdelicBruhatSpace K`. -/
def rayClassToBruhat (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) :
    RayClassTestSpace K 𝔪 →L[ℂ] IdelicBruhatSpace K :=
  TauCeti.FinalLocallyConvexTopology.lift _
    ({ toFun := fun φ ↦ .mk
        (fun c ↦ φ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c))) <| by
          obtain ⟨R, ψ, hψ⟩ := φ.exists_radius
          exact ⟨𝔪, R, ψ, by ext c; exact hψ _ _⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      RayClassTestSpace K 𝔪 →ₗ[ℂ] IdelicBruhatSpace K)
    fun R ↦ TauCeti.FinalLocallyConvexTopology.continuous
      (fun p : Modulus K × ℕ ↦ (stageIncl K p.1 p.2).restrictScalars ℝ) (𝔪, R)

@[simp] theorem rayClassToBruhat_apply (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K)
    (φ : RayClassTestSpace K 𝔪) (c : IdeleClassGroup (𝓞 K) K) :
    rayClassToBruhat K 𝔪 φ c = φ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c)) :=
  congrArg (fun ψ : IdelicBruhatSpace K ↦ ψ c)
    (TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ)

/-- Continuous `ℂ`-linear stage inclusion `RayClassStage K 𝔪 R →L[ℂ] IdelicBruhatSpace K`.
Unlike `RayClassTestSpace.stageInclCLM` (which targets the fixed-modulus space
`RayClassTestSpace K 𝔪`), this targets the full Bruhat–Schwartz space `IdelicBruhatSpace K` and
factors through `RayClassTestSpace.stageInclCLM` via `rayClassToBruhat` (see
`bruhatStageInclCLM_eq_comp_rayClassStageInclCLM`). -/
@[expose] def bruhatStageInclCLM (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →L[ℂ] IdelicBruhatSpace K where
  toLinearMap := stageIncl K 𝔪 R
  cont := ((rayClassToBruhat K 𝔪).comp
    (RayClassTestSpace.stageInclCLM K 𝔪 R)).continuous.congr fun ψ ↦
      IdelicBruhatSpace.ext fun c ↦ by simp [rayClassToBruhat_apply]

@[simp] theorem bruhatStageInclCLM_apply (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K)
    (R : ℕ) (ψ : RayClassStage K 𝔪 R) :
    bruhatStageInclCLM K 𝔪 R ψ = stageIncl K 𝔪 R ψ :=
  rfl

/-- Canonical factorization of the Bruhat–Schwartz stage inclusion through the fixed-modulus
ray-class stage inclusion `RayClassTestSpace.stageInclCLM` and `rayClassToBruhat`. -/
theorem bruhatStageInclCLM_eq_comp_rayClassStageInclCLM (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) :
    bruhatStageInclCLM K 𝔪 R =
      (rayClassToBruhat K 𝔪).comp (RayClassTestSpace.stageInclCLM K 𝔪 R) := by
  ext ψ c
  simp [rayClassToBruhat_apply]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `IdelicBruhatSpace.bruhatStageInclCLM`, preserved for downstream
callers while distinct from `RayClassTestSpace.stageInclCLM`. -/
abbrev stageInclCLM (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ) :
    RayClassStage K 𝔪 R →L[ℂ] IdelicBruhatSpace K :=
  bruhatStageInclCLM K 𝔪 R

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `IdelicBruhatSpace.bruhatStageInclCLM_apply`. -/
theorem stageInclCLM_apply (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) :
    stageInclCLM K 𝔪 R ψ = stageIncl K 𝔪 R ψ :=
  rfl

/-- Compact norm-band subset `{c ∈ C_K | |log ‖c‖| ≤ R}` containing the support of stage `R`. -/
def normBandCompact (K : Type*) [Field K] [NumberField K] (R : ℕ) :
    Set (IdeleClassGroup (𝓞 K) K) :=
  ideleClassNorm ⁻¹' (expPosReal '' Set.Icc (-(R : ℝ)) (R : ℝ))

theorem isCompact_normBandCompact (K : Type*) [Field K] [NumberField K] (R : ℕ) :
    IsCompact (normBandCompact K R) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hK : IsCompact (expPosReal '' Set.Icc (-(R : ℝ)) (R : ℝ)) :=
    isCompact_Icc.image (expPosRealHomeomorph.continuous.congr fun u ↦ expPosRealHomeomorph_apply u)
  have hpre : normBandCompact K R =
      (ModulatedLCAGroup.ideleClassGroup K w).norm ⁻¹'
        (expPosReal '' Set.Icc (-(R : ℝ)) (R : ℝ)) := by
    ext c
    simp [normBandCompact]
  rw [hpre]
  exact (ModulatedLCAGroup.ideleClassGroup K w).isProperMap_norm.isCompact_preimage hK

section SupportAndContinuity

variable {K : Type*} [Field K] [NumberField K]

/-- Every `φ : IdelicBruhatSpace K` comes from some stage `(𝔪, R)` and `ψ : RayClassStage K 𝔪 R`. -/
theorem exists_stageIncl_eq (φ : IdelicBruhatSpace K) :
    ∃ (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R), stageIncl K 𝔪 R ψ = φ := by
  obtain ⟨𝔪, R, ψ, hψ⟩ := φ.exists_stage
  exact ⟨𝔪, R, ψ, ext fun c ↦ congrFun hψ c⟩

/-- Any element coming from `stageIncl K 𝔪 R` is invariant under `rayClassCompactSubgroup K 𝔪`. -/
theorem stageIncl_invariant (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R)
    (c : IdeleClassGroup (𝓞 K) K) {k : IdeleClassGroup (𝓞 K) K}
    (hk : k ∈ rayClassCompactSubgroup K 𝔪) :
    stageIncl K 𝔪 R ψ (c * k) = stageIncl K 𝔪 R ψ c := by
  obtain ⟨hray, hnorm⟩ := (mem_rayClassCompactSubgroup_iff 𝔪).mp hk
  have hq : rayClassQuotient 𝔪 k = 1 := by rwa [← MonoidHom.mem_ker, ker_rayClassQuotient]
  simp [stageIncl_apply, hq, hnorm]

/-- Every `φ : IdelicBruhatSpace K` is continuous on `IdeleClassGroup (𝓞 K) K`. -/
@[continuity, fun_prop] theorem continuous_coe (φ : IdelicBruhatSpace K) :
    Continuous (φ : IdeleClassGroup (𝓞 K) K → ℂ) := by
  obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
  let _ : TopologicalSpace (RayClassGroup 𝔪) := ⊥
  let _ : DiscreteTopology (RayClassGroup 𝔪) := ⟨rfl⟩
  have hq : Continuous (rayClassQuotient (K := K) 𝔪) :=
    MonoidHom.continuous_of_isOpen_ker _ (by rw [ker_rayClassQuotient]; exact isOpen_raySubgroup 𝔪)
  have hlog : Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ logPosReal (ideleClassNorm c) :=
    (expPosRealHomeomorph.symm.continuous.congr
      fun t ↦ expPosRealHomeomorph_symm_apply t).comp continuous_ideleClassNorm
  refine continuous_iff_continuousAt.mpr fun c₀ ↦ ?_
  have hnhds : {c | rayClassQuotient 𝔪 c = rayClassQuotient 𝔪 c₀} ∈ 𝓝 c₀ :=
    ((isOpen_discrete {rayClassQuotient 𝔪 c₀}).preimage hq).mem_nhds rfl
  exact ((ψ (rayClassQuotient 𝔪 c₀)).continuous.continuousAt.comp hlog.continuousAt).congr
    (Filter.eventuallyEq_of_mem hnhds fun c hc ↦ by
      change (ψ (rayClassQuotient 𝔪 c₀)) (logPosReal (ideleClassNorm c)) =
        (ψ (rayClassQuotient 𝔪 c)) (logPosReal (ideleClassNorm c))
      rw [Set.mem_ofPred_eq.mp hc])

theorem tsupport_stageIncl_subset (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R) :
    tsupport (stageIncl K 𝔪 R ψ : IdeleClassGroup (𝓞 K) K → ℂ) ⊆ normBandCompact K R := by
  refine closure_minimal (fun c hc ↦ ?_) (isCompact_normBandCompact K R).isClosed
  refine ⟨logPosReal (ideleClassNorm c), ?_, expPosReal_logPosReal _⟩
  by_contra hnot
  exact hc ((ψ (rayClassQuotient 𝔪 c)).zero_on_compl hnot)

/-- Every `φ : IdelicBruhatSpace K` has compact support in `IdeleClassGroup (𝓞 K) K`. -/
theorem hasCompactSupport_coe (φ : IdelicBruhatSpace K) :
    HasCompactSupport (φ : IdeleClassGroup (𝓞 K) K → ℂ) := by
  obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
  exact HasCompactSupport.intro' (isCompact_normBandCompact K R)
    (isCompact_normBandCompact K R).isClosed fun c hc ↦ by
      by_contra hne
      exact hc (tsupport_stageIncl_subset 𝔪 R ψ (subset_tsupport _ hne))

end SupportAndContinuity

end IdelicBruhatSpace

end BruhatSpace

/-! ### 2. Countable Exhaustion, Smooth Cutoff Retractions, Completeness, Semi-Montel -/

section CountableExhaustionAndSemiMontel

/-- The set of moduli of a number field `K` is countable. -/
theorem countable_modulus (K : Type*) [Field K] [NumberField K] : Countable (Modulus K) := by
  classical
  have : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hsurj : Function.Surjective (fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) :=
    fun I ↦ IsNoetherian.noetherian I
  have : Countable (Ideal (𝓞 K)) := hsurj.countable
  have : Countable (Finset {w : InfinitePlace K // w.IsReal}) := inferInstance
  exact Function.Injective.countable
    (f := fun 𝔪 : Modulus K ↦ (𝔪.finitePart, 𝔪.infinitePart))
    fun _ _ h ↦ Modulus.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

private def cofinalModulusEnum (K : Type*) [Field K] [NumberField K] : ℕ → Modulus K :=
  let _ : Countable (Modulus K) := countable_modulus K
  let _ := Encodable.ofCountable (Modulus K)
  fun n ↦ (Encodable.decode n).getD (Modulus.one K)

private lemma cofinalModulusEnum_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (cofinalModulusEnum K) := fun 𝔪 ↦ by
  let _ : Countable (Modulus K) := countable_modulus K
  let _ := Encodable.ofCountable (Modulus K)
  exact ⟨Encodable.encode 𝔪, by simp [cofinalModulusEnum]⟩

private def cofinalModulusSeq (K : Type*) [Field K] [NumberField K] : ℕ → Modulus K
  | 0 => cofinalModulusEnum K 0
  | n + 1 => (cofinalModulusSeq K n).lcm (cofinalModulusEnum K (n + 1))

private lemma cofinalModulusSeq_step_dvd (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    cofinalModulusSeq K n ∣ cofinalModulusSeq K (n + 1) :=
  Modulus.dvd_lcm_left _ _

private lemma cofinalModulusSeq_mono (K : Type*) [Field K] [NumberField K] {m n : ℕ}
    (hmn : m ≤ n) : cofinalModulusSeq K m ∣ cofinalModulusSeq K n := by
  induction hmn with
  | refl => exact Modulus.dvd_refl _
  | @step _ _ ih => exact Modulus.dvd_trans ih (cofinalModulusSeq_step_dvd K _)

private lemma exists_dvd_cofinalModulusSeq (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) : ∃ n : ℕ, 𝔪 ∣ cofinalModulusSeq K n := by
  obtain ⟨n, rfl⟩ := cofinalModulusEnum_surjective K 𝔪
  cases n with
  | zero => exact ⟨0, Modulus.dvd_refl _⟩
  | succ k => exact ⟨k + 1, Modulus.dvd_lcm_right _ _⟩

/-- Sequential presentation of the locally convex topology on `IdelicBruhatSpace K`. -/
private theorem topologicalSpace_idelicBruhatSpace_eq_seq (K : Type*) [Field K] [NumberField K] :
    (inferInstance : TopologicalSpace (IdelicBruhatSpace K)) =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ (stageIncl K (cofinalModulusSeq K n) n).restrictScalars ℝ) := by
  classical
  let f := fun p : Modulus K × ℕ ↦ (stageIncl K p.1 p.2).restrictScalars ℝ
  let g := fun n : ℕ ↦ (stageIncl K (cofinalModulusSeq K n) n).restrictScalars ℝ
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor f g (fun ⟨𝔪, R⟩ ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨n₀, hn₀⟩ := exists_dvd_cofinalModulusSeq K 𝔪
    let n := max n₀ R
    have hmod : 𝔪 ∣ cofinalModulusSeq K n :=
      Modulus.dvd_trans hn₀ (cofinalModulusSeq_mono K (le_max_left _ _))
    have hrad : R ≤ n := le_max_right _ _
    let L : RayClassStage K 𝔪 R →ₗ[ℝ] RayClassStage K (cofinalModulusSeq K n) n :=
      (liftStage hmod hrad).toLinearMap.restrictScalars ℝ
    let a : ∀ m : ℕ, RayClassStage K 𝔪 R →ₗ[ℝ] RayClassStage K (cofinalModulusSeq K m) m :=
      fun m ↦ if hm : m = n then hm ▸ L else 0
    refine ⟨{n}, a, fun m hm ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hm
      subst hm
      have ha : (a n : RayClassStage K 𝔪 R → RayClassStage K (cofinalModulusSeq K n) n) =
          liftStage hmod hrad := by
        ext ψ r u; simp [a, L]
      rw [ha]
      exact (liftStage hmod hrad).continuous
    · simp only [Finset.sum_singleton]
      refine LinearMap.ext fun (ψ : RayClassStage K 𝔪 R) ↦ ?_
      have ha : a n ψ = liftStage hmod hrad ψ := by
        ext r u; simp [a, L]
      change g n (a n ψ) = f (𝔪, R) ψ
      rw [ha]
      exact stageIncl_liftStage hmod hrad ψ
  · let a : ∀ p : Modulus K × ℕ, RayClassStage K (cofinalModulusSeq K n) n →ₗ[ℝ]
        RayClassStage K p.1 p.2 :=
      fun p ↦ if hp : p = (cofinalModulusSeq K n, n) then hp ▸ LinearMap.id else 0
    refine ⟨{(cofinalModulusSeq K n, n)}, a, fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hp
      subst hp
      have ha : (a (cofinalModulusSeq K n, n) :
          RayClassStage K (cofinalModulusSeq K n) n →
            RayClassStage K (cofinalModulusSeq K n, n).1 (cofinalModulusSeq K n, n).2) = id := by
        ext ψ r u; simp [a]
      rw [ha]
      exact continuous_id
    · simp only [Finset.sum_singleton]
      refine LinearMap.ext fun (ψ : RayClassStage K (cofinalModulusSeq K n) n) ↦ ?_
      have ha : a (cofinalModulusSeq K n, n) ψ = ψ := by
        ext r u; simp [a]
      change f (cofinalModulusSeq K n, n) (a (cofinalModulusSeq K n, n) ψ) = g n ψ
      rw [ha]

/-- Criterion characterizing when `φ : IdelicBruhatSpace K` lies in the range of `stageIncl K 𝔪 R`.
-/
private theorem mem_range_stageIncl_iff {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) (φ : IdelicBruhatSpace K) :
    φ ∈ Set.range (stageIncl K 𝔪 R) ↔
      (∀ c : IdeleClassGroup (𝓞 K) K,
        (R : ℝ) < |logPosReal (ideleClassNorm c)| → φ c = 0) ∧
      (∀ c : IdeleClassGroup (𝓞 K) K, ∀ k ∈ rayClassCompactSubgroup K 𝔪, φ (c * k) = φ c) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨fun c hc ↦ ?_, fun c k hk ↦ IdelicBruhatSpace.stageIncl_invariant 𝔪 R ψ c hk⟩
    have hnot : logPosReal (ideleClassNorm c) ∉ (closedIccCompacts R : Set ℝ) :=
      (not_mem_closedIccCompacts_iff_abs_gt R _).mpr hc
    exact (ψ (rayClassQuotient 𝔪 c)).zero_on_compl hnot
  · rintro ⟨hsupp, hinv⟩
    obtain ⟨𝔪₀, R₀, ψ₀, hψ₀⟩ := φ.exists_stageIncl_eq
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let rep := rayClassNormOneRep 𝔪
    let fn : RayClassGroup 𝔪 → ℝ → ℂ := fun r u ↦
      φ ((rep r : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))
    have hfn_eq (r : RayClassGroup 𝔪) (u : ℝ) :
        fn r u = ψ₀ (rayClassQuotient 𝔪₀ (rep r)) u := by
      have hsec : rayClassQuotient 𝔪₀ (ideleClassNormSection K w (expPosReal u)) = 1 :=
        MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪₀).symm ▸
          ideleClassNormSection_mem_raySubgroup K 𝔪₀ w (expPosReal u))
      have hnorm : ideleClassNorm (rep r : IdeleClassGroup (𝓞 K) K) = 1 :=
        IdeleClassGroup.mem_normOne_iff.mp (rep r).2
      dsimp only [fn]
      rw [← hψ₀, stageIncl_apply, map_mul, hsec, mul_one, map_mul, hnorm, one_mul,
        ideleClassNorm_ideleClassNormSection, logPosReal_expPosReal]
    have hfn_cd (r : RayClassGroup 𝔪) : ContDiff ℝ ∞ (fn r) := by
      rw [show fn r = fun u ↦ ψ₀ (rayClassQuotient 𝔪₀ (rep r)) u from funext (hfn_eq r)]
      exact (ψ₀ _).contDiff
    have hfn_supp (r : RayClassGroup 𝔪) : Function.support (fn r) ⊆ closedIccCompacts R := by
      intro u hu
      by_contra hnot
      have hnorm : ideleClassNorm ((rep r : IdeleClassGroup (𝓞 K) K) *
          ideleClassNormSection K w (expPosReal u)) = expPosReal u := by
        rw [map_mul, IdeleClassGroup.mem_normOne_iff.mp (rep r).2, one_mul,
          ideleClassNorm_ideleClassNormSection]
      exact hu (hsupp _ (by simpa [hnorm] using (not_mem_closedIccCompacts_iff_abs_gt R u).mp hnot))
    let ψ : RayClassStage K 𝔪 R := fun r ↦
      ContDiffMapSupportedIn.of_support_subset (hfn_cd r) (hfn_supp r)
    refine ⟨ψ, IdelicBruhatSpace.ext fun c ↦ ?_⟩
    let r := rayClassQuotient 𝔪 c
    let c' : IdeleClassGroup (𝓞 K) K :=
      (rep r : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (ideleClassNorm c)
    let k : IdeleClassGroup (𝓞 K) K := c'⁻¹ * c
    have hk_mem : k ∈ rayClassCompactSubgroup K 𝔪 := by
      rw [mem_rayClassCompactSubgroup_iff]
      have hsec_ker : rayClassQuotient 𝔪 (ideleClassNormSection K w (ideleClassNorm c)) = 1 :=
        MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪).symm ▸
          ideleClassNormSection_mem_raySubgroup K 𝔪 w (ideleClassNorm c))
      have hq' : rayClassQuotient 𝔪 c' = r := by
        simp [c', rep, rayClassQuotient_rayClassNormOneRep 𝔪 r, hsec_ker]
      have hqk : rayClassQuotient 𝔪 k = 1 := by simp [k, hq', r]
      have hn' : ideleClassNorm c' = ideleClassNorm c := by
        simp [c', IdeleClassGroup.mem_normOne_iff.mp (rep r).2]
      exact ⟨(ker_rayClassQuotient 𝔪).symm ▸ MonoidHom.mem_ker.mpr hqk, by simp [k, hn']⟩
    calc stageIncl K 𝔪 R ψ c
        = fn r (logPosReal (ideleClassNorm c)) := rfl
      _ = φ c' := by simp [fn, c', r]
      _ = φ (c' * k) := (hinv c' k hk_mem).symm
      _ = φ c := by rw [mul_inv_cancel_left]

private def rayClassCompactMeasure (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K)
    [MeasurableSpace (rayClassCompactSubgroup K 𝔪)]
    [BorelSpace (rayClassCompactSubgroup K 𝔪)] :
    Measure (rayClassCompactSubgroup K 𝔪) :=
  let _ : CompactSpace (rayClassCompactSubgroup K 𝔪) :=
    isCompact_iff_compactSpace.mp (isCompact_rayClassCompactSubgroup K 𝔪)
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private lemma isFiniteMeasure_rayClassCompact (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K)
    [MeasurableSpace (rayClassCompactSubgroup K 𝔪)]
    [BorelSpace (rayClassCompactSubgroup K 𝔪)] :
    IsProbabilityMeasure (rayClassCompactMeasure K 𝔪) :=
  let _ : CompactSpace (rayClassCompactSubgroup K 𝔪) :=
    isCompact_iff_compactSpace.mp (isCompact_rayClassCompactSubgroup K 𝔪)
  ⟨Measure.haarMeasure_self⟩

private def bruhatFiber {K : Type*} [Field K] [NumberField K] (𝔪 𝔫 : Modulus K)
    (r : RayClassGroup 𝔪) (s : RayClassGroup 𝔫) : Set (rayClassCompactSubgroup K 𝔪) :=
  {k | rayClassQuotient 𝔫
    ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) * (k : IdeleClassGroup (𝓞 K) K)) = s}

private lemma measurableSet_bruhatFiber {K : Type*} [Field K] [NumberField K] (𝔪 𝔫 : Modulus K)
    [MeasurableSpace (rayClassCompactSubgroup K 𝔪)]
    [BorelSpace (rayClassCompactSubgroup K 𝔪)]
    (r : RayClassGroup 𝔪) (s : RayClassGroup 𝔫) :
    MeasurableSet (bruhatFiber 𝔪 𝔫 r s) := by
  let _ : TopologicalSpace (RayClassGroup 𝔫) := ⊥
  let _ : DiscreteTopology (RayClassGroup 𝔫) := ⟨rfl⟩
  have hq_cont : Continuous (rayClassQuotient (K := K) 𝔫) :=
    MonoidHom.continuous_of_isOpen_ker _
      (by rw [ker_rayClassQuotient]; exact isOpen_raySubgroup 𝔫)
  exact ((isOpen_discrete {s}).preimage
    (hq_cont.comp (continuous_const.mul continuous_subtype_val))).measurableSet

private lemma bruhatAvg_stageIncl_eq {K : Type*} [Field K] [NumberField K]
    (𝔪 𝔪₀ : Modulus K)
    [MeasurableSpace (rayClassCompactSubgroup K 𝔪)]
    [BorelSpace (rayClassCompactSubgroup K 𝔪)]
    (R : ℕ) (ψ₀ : RayClassStage K 𝔪₀ R)
    (r : RayClassGroup 𝔪) (w : InfinitePlace K) (u : ℝ) :
    let 𝔫 := 𝔪.lcm 𝔪₀
    let _ := Fintype.ofFinite (RayClassGroup 𝔫)
    (∫ k : rayClassCompactSubgroup K 𝔪,
      stageIncl K 𝔪₀ R ψ₀ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))
        ∂rayClassCompactMeasure K 𝔪) =
      ∑ s : RayClassGroup 𝔫,
        ((rayClassCompactMeasure K 𝔪).real (bruhatFiber 𝔪 𝔫 r s) : ℂ) *
          liftStage (Modulus.dvd_lcm_right 𝔪 𝔪₀) le_rfl ψ₀ s u := by
  let _ : IsProbabilityMeasure (rayClassCompactMeasure K 𝔪) :=
    isFiniteMeasure_rayClassCompact K 𝔪
  let 𝔫 := 𝔪.lcm 𝔪₀
  let _ := Fintype.ofFinite (RayClassGroup 𝔫)
  let h₀ : 𝔪₀ ∣ 𝔫 := Modulus.dvd_lcm_right 𝔪 𝔪₀
  let ψ : RayClassStage K 𝔫 R := liftStage h₀ le_rfl ψ₀
  have hsec : rayClassQuotient 𝔫 (ideleClassNormSection K w (expPosReal u)) = 1 :=
    MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔫).symm ▸
      ideleClassNormSection_mem_raySubgroup K 𝔫 w (expPosReal u))
  have heq_sum : (fun k : rayClassCompactSubgroup K 𝔪 ↦
      stageIncl K 𝔪₀ R ψ₀ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) =
      fun k ↦ ∑ s : RayClassGroup 𝔫, (bruhatFiber 𝔪 𝔫 r s).indicator (fun _ ↦ ψ s u) k := by
    ext k
    have hk_norm : ideleClassNorm (k : IdeleClassGroup (𝓞 K) K) = 1 :=
      ((mem_rayClassCompactSubgroup_iff 𝔪).mp k.2).2
    have hrep_norm : ideleClassNorm (rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) = 1 :=
      IdeleClassGroup.mem_normOne_iff.mp (rayClassNormOneRep 𝔪 r).2
    have hφ_eq : stageIncl K 𝔪₀ R ψ₀ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) =
        ψ (rayClassQuotient 𝔫 ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
          (k : IdeleClassGroup (𝓞 K) K))) u := by
      rw [← stageIncl_liftStage h₀ le_rfl ψ₀]
      change (liftStage h₀ le_rfl ψ₀) _ (logPosReal _) = _
      simp [ψ, hsec, hrep_norm, hk_norm]
    rw [hφ_eq, Finset.sum_eq_single
      (rayClassQuotient 𝔫 ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K)))]
    · simp [bruhatFiber]
    · intro s _ hne
      exact Set.indicator_of_notMem (fun (hm : rayClassQuotient 𝔫 _ = s) ↦ hne hm.symm) _
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [heq_sum, integral_finsetSum _ fun s _ ↦
    (integrable_const (ψ s u)).indicator (measurableSet_bruhatFiber 𝔪 𝔫 r s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_bruhatFiber 𝔪 𝔫 r s), Complex.real_smul]

private def bruhatRetractionLM (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (N : ℕ) :
    IdelicBruhatSpace K →ₗ[ℂ] RayClassStage K 𝔪 (N + 1) :=
  let _ : MeasurableSpace (rayClassCompactSubgroup K 𝔪) := borel (rayClassCompactSubgroup K 𝔪)
  let _ : BorelSpace (rayClassCompactSubgroup K 𝔪) := ⟨rfl⟩
  let _ : CompactSpace (rayClassCompactSubgroup K 𝔪) :=
    isCompact_iff_compactSpace.mp (isCompact_rayClassCompactSubgroup K 𝔪)
  let μₘ := rayClassCompactMeasure K 𝔪
  let _ : IsProbabilityMeasure μₘ := isFiniteMeasure_rayClassCompact K 𝔪
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let avgFun (φ : IdelicBruhatSpace K) (r : RayClassGroup 𝔪) (u : ℝ) : ℂ :=
    ∫ k : rayClassCompactSubgroup K 𝔪,
      φ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) ∂μₘ
  have havg_cd (φ : IdelicBruhatSpace K) (r : RayClassGroup 𝔪) : ContDiff ℝ ∞ (avgFun φ r) := by
    obtain ⟨𝔪₀, R, ψ₀, hψ₀⟩ := φ.exists_stageIncl_eq
    let 𝔫 := 𝔪.lcm 𝔪₀
    let _ := Fintype.ofFinite (RayClassGroup 𝔫)
    have h : ∀ u : ℝ, avgFun φ r u =
        ∑ s : RayClassGroup 𝔫, (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ) *
          liftStage (Modulus.dvd_lcm_right 𝔪 𝔪₀) le_rfl ψ₀ s u := fun u ↦ by
      have harg : (fun k : rayClassCompactSubgroup K 𝔪 ↦
          φ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
            (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) =
          fun k : rayClassCompactSubgroup K 𝔪 ↦ stageIncl K 𝔪₀ R ψ₀
            ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) := by
        ext k; rw [hψ₀]
      change (∫ k : rayClassCompactSubgroup K 𝔪, φ _ ∂μₘ) = _
      rw [harg]
      exact bruhatAvg_stageIncl_eq 𝔪 𝔪₀ R ψ₀ r w u
    rw [show avgFun φ r = fun u ↦ ∑ s : RayClassGroup 𝔫,
        (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ) *
          liftStage (Modulus.dvd_lcm_right 𝔪 𝔪₀) le_rfl ψ₀ s u from funext h]
    exact ContDiff.sum fun s _ ↦
      contDiff_const.mul (liftStage (Modulus.dvd_lcm_right 𝔪 𝔪₀) le_rfl ψ₀ s).contDiff
  { toFun := fun φ r ↦ ContDiffMapSupportedIn.of_support_subset
      ((havg_cd φ r).mul (Complex.ofRealCLM.contDiff.comp (radiusBump N).contDiff))
      (fun u hu ↦ by
        by_contra hnot
        exact hu (by simp [radiusBump_zero_of_notMem hnot]))
    map_add' := fun φ₁ φ₂ ↦ by
      ext r u
      have hint (φ : IdelicBruhatSpace K) :
          Integrable (fun k : rayClassCompactSubgroup K 𝔪 ↦
            φ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) μₘ :=
        (φ.continuous_coe.comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const)
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [ContDiffMapSupportedIn.coe_of_support_subset, Pi.add_apply,
        FunLike.coe_add]
      have harg : (fun k : rayClassCompactSubgroup K 𝔪 ↦ (φ₁ + φ₂)
            ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) =
          (fun k : rayClassCompactSubgroup K 𝔪 ↦
            φ₁ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) +
            φ₂ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) := rfl
      change avgFun (φ₁ + φ₂) r u * ((radiusBump N : ℝ → ℝ) u : ℂ) =
        avgFun φ₁ r u * ((radiusBump N : ℝ → ℝ) u : ℂ) +
          avgFun φ₂ r u * ((radiusBump N : ℝ → ℝ) u : ℂ)
      dsimp only [avgFun]
      rw [harg, integral_add (hint φ₁) (hint φ₂), add_mul]
    map_smul' := fun a φ ↦ by
      ext r u
      have harg : (fun k : rayClassCompactSubgroup K 𝔪 ↦ (a • φ)
            ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) =
          (fun k : rayClassCompactSubgroup K 𝔪 ↦
            a * φ ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
              (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u))) := rfl
      change avgFun (a • φ) r u * ((radiusBump N : ℝ → ℝ) u : ℂ) =
        a • (avgFun φ r u * ((radiusBump N : ℝ → ℝ) u : ℂ))
      dsimp only [avgFun]
      rw [harg, integral_const_mul, smul_eq_mul, mul_assoc] }

private lemma continuous_bruhatRetractionLM_comp (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (N : ℕ) (p : Modulus K × ℕ) :
    Continuous (⇑(bruhatRetractionLM K 𝔪 N) ∘ ⇑((stageIncl K p.1 p.2).restrictScalars ℝ)) := by
  let _ : MeasurableSpace (rayClassCompactSubgroup K 𝔪) := borel (rayClassCompactSubgroup K 𝔪)
  let _ : BorelSpace (rayClassCompactSubgroup K 𝔪) := ⟨rfl⟩
  let μₘ := rayClassCompactMeasure K 𝔪
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let 𝔫 := 𝔪.lcm p.1
  let _ := Fintype.ofFinite (RayClassGroup 𝔫)
  let h₀ : p.1 ∣ 𝔫 := Modulus.dvd_lcm_right 𝔪 p.1
  refine continuous_pi fun r ↦ ?_
  have hstage : (fun ψ₀ : RayClassStage K p.1 p.2 ↦
        bruhatRetractionLM K 𝔪 N (stageIncl K p.1 p.2 ψ₀) r) =
      fun ψ₀ ↦ ∑ s : RayClassGroup 𝔫,
        (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ) •
          mulRadiusBumpCLM N p.2 (liftStage h₀ le_rfl ψ₀ s) := by
    ext ψ₀ u
    have hlhs : (bruhatRetractionLM K 𝔪 N (stageIncl K p.1 p.2 ψ₀) r) u =
        (∫ k : rayClassCompactSubgroup K 𝔪, stageIncl K p.1 p.2 ψ₀
          ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
            (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) ∂μₘ) *
          ((radiusBump N : ℝ → ℝ) u : ℂ) := rfl
    have hrhs : (∑ s : RayClassGroup 𝔫,
        (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ) •
          mulRadiusBumpCLM N p.2 (liftStage h₀ le_rfl ψ₀ s)) u =
        ∑ s : RayClassGroup 𝔫, (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ) *
          (liftStage h₀ le_rfl ψ₀ s u * ((radiusBump N : ℝ → ℝ) u : ℂ)) := by
      simp [mulRadiusBumpCLM_apply]
    rw [hlhs, hrhs, bruhatAvg_stageIncl_eq 𝔪 p.1 p.2 ψ₀ r w u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  change Continuous (fun ψ₀ : RayClassStage K p.1 p.2 ↦
    bruhatRetractionLM K 𝔪 N (stageIncl K p.1 p.2 ψ₀) r)
  rw [hstage]
  refine continuous_finsetSum Finset.univ fun s _ ↦ ?_
  exact (continuous_const : Continuous fun _ : RayClassStage K p.1 p.2 ↦
      (μₘ.real (bruhatFiber 𝔪 𝔫 r s) : ℂ)).smul
    ((mulRadiusBumpCLM N p.2).continuous.comp
      ((continuous_apply s).comp (liftStage h₀ le_rfl).continuous))

private def bruhatRetraction (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (N : ℕ) :
    IdelicBruhatSpace K →L[ℂ] RayClassStage K 𝔪 (N + 1) :=
  TauCeti.FinalLocallyConvexTopology.lift _ (bruhatRetractionLM K 𝔪 N)
    (continuous_bruhatRetractionLM_comp K 𝔪 N)

private lemma bruhatRetraction_stageIncl {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (N : ℕ) (y : RayClassStage K 𝔪 N) :
    bruhatRetraction K 𝔪 N (stageIncl K 𝔪 N y) =
      liftStage (Modulus.dvd_refl 𝔪) (Nat.le_succ N) y := by
  classical
  let _ : CompactSpace (rayClassCompactSubgroup K 𝔪) :=
    isCompact_iff_compactSpace.mp (isCompact_rayClassCompactSubgroup K 𝔪)
  let _ : MeasurableSpace (rayClassCompactSubgroup K 𝔪) := borel (rayClassCompactSubgroup K 𝔪)
  let _ : BorelSpace (rayClassCompactSubgroup K 𝔪) := ⟨rfl⟩
  let μₘ := rayClassCompactMeasure K 𝔪
  let _ : IsProbabilityMeasure μₘ := isFiniteMeasure_rayClassCompact K 𝔪
  let w : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  ext r u
  have hconst : ∀ k : rayClassCompactSubgroup K 𝔪,
      stageIncl K 𝔪 N y ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
        (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) = y r u := by
    intro k
    have hk_mem := (mem_rayClassCompactSubgroup_iff 𝔪).mp k.2
    have hqk : rayClassQuotient 𝔪 (k : IdeleClassGroup (𝓞 K) K) = 1 :=
      MonoidHom.mem_ker.mp (by rw [ker_rayClassQuotient]; exact hk_mem.1)
    have hsec : rayClassQuotient 𝔪 (ideleClassNormSection K w (expPosReal u)) = 1 :=
      MonoidHom.mem_ker.mp (by
        rw [ker_rayClassQuotient]; exact ideleClassNormSection_mem_raySubgroup K 𝔪 w (expPosReal u))
    have hrep_norm : ideleClassNorm (rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) = 1 :=
      IdeleClassGroup.mem_normOne_iff.mp (rayClassNormOneRep 𝔪 r).2
    simp [stageIncl_apply, rayClassQuotient_rayClassNormOneRep 𝔪 r, hqk, hsec, hrep_norm, hk_mem.2]
  have hint :
      (∫ k : rayClassCompactSubgroup K 𝔪, stageIncl K 𝔪 N y
        ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
          (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) ∂μₘ) =
      y r u := by
    simp only [hconst, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hlift : (bruhatRetraction K 𝔪 N (stageIncl K 𝔪 N y)) r u =
      (bruhatRetractionLM K 𝔪 N (stageIncl K 𝔪 N y)) r u :=
    congrArg (fun f : RayClassStage K 𝔪 (N + 1) ↦ f r u)
      (TauCeti.FinalLocallyConvexTopology.lift_apply
        (fun p : Modulus K × ℕ ↦ (stageIncl K p.1 p.2).restrictScalars ℝ)
        (bruhatRetractionLM K 𝔪 N) (continuous_bruhatRetractionLM_comp K 𝔪 N) (stageIncl K 𝔪 N y))
  have hmul : (bruhatRetractionLM K 𝔪 N (stageIncl K 𝔪 N y) r) u =
      (∫ k : rayClassCompactSubgroup K 𝔪, stageIncl K 𝔪 N y
        ((rayClassNormOneRep 𝔪 r : IdeleClassGroup (𝓞 K) K) *
          (k : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w (expPosReal u)) ∂μₘ) *
        ((radiusBump N : ℝ → ℝ) u : ℂ) := rfl
  rw [hlift, hmul, hint, liftStage_apply, classMap_refl, MonoidHom.id_apply]
  by_cases hu : u ∈ (closedIccCompacts N : Set ℝ)
  · rw [radiusBump_eq_one hu, Complex.ofReal_one, mul_one]
  · have h0 : y r u = 0 := (y r).zero_on_compl hu
    rw [h0, zero_mul]

/-- Every stage inclusion `IdelicBruhatSpace.bruhatStageInclCLM K 𝔪 N` is a topological
embedding. -/
theorem isEmbedding_stageIncl (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (N : ℕ) :
    Topology.IsEmbedding (IdelicBruhatSpace.bruhatStageInclCLM K 𝔪 N) :=
  isEmbedding_of_continuous_comp_eq (IdelicBruhatSpace.bruhatStageInclCLM K 𝔪 N)
    (bruhatRetraction K 𝔪 N)
    (isEmbedding_liftStage (Modulus.dvd_refl 𝔪) (Nat.le_succ N))
    (ContinuousLinearMap.ext fun y ↦ bruhatRetraction_stageIncl 𝔪 N y)

@[instance_reducible] private def seqBruhatTopology (K : Type*) [Field K] [NumberField K] :
    TopologicalSpace (IdelicBruhatSpace K) :=
  TauCeti.finalLocallyConvexTopology
    (fun n : ℕ ↦ (stageIncl K (cofinalModulusSeq K n) n).restrictScalars ℝ)

/-- The Bruhat–Schwartz test function space `IdelicBruhatSpace K` is semi-Montel over `ℂ`. -/
instance instSemiMontelSpace_idelicBruhatSpace (K : Type*) [Field K] [NumberField K] :
    SemiMontelSpace ℂ (IdelicBruhatSpace K) := by
  have ht_eq : IdelicBruhatSpace.instTopologicalSpace (K := K) = seqBruhatTopology K :=
    topologicalSpace_idelicBruhatSpace_eq_seq K
  let M := cofinalModulusSeq K
  let g := fun n : ℕ ↦ stageIncl K (M n) n
  have hT2 : @T2Space (IdelicBruhatSpace K) (seqBruhatTopology K) :=
    (congrArg (fun t ↦ @T2Space (IdelicBruhatSpace K) t) ht_eq).mp inferInstance
  have hreg : ∀ B : Set (IdelicBruhatSpace K),
      @Bornology.IsVonNBounded ℂ (IdelicBruhatSpace K) _ _ _ (seqBruhatTopology K) B →
      ∃ (n : ℕ) (B₀ : Set (RayClassStage K (M n) n)),
        Bornology.IsVonNBounded ℂ B₀ ∧ B ⊆ g n '' B₀ := by
    intro B hB
    have hcover : ∀ φ : IdelicBruhatSpace K, ∃ m, φ ∈ Set.range (g m) := by
      intro φ
      obtain ⟨𝔪, R, ψ, hψ⟩ := φ.exists_stageIncl_eq
      obtain ⟨n₀, hn₀⟩ := exists_dvd_cofinalModulusSeq K 𝔪
      let m := max n₀ R
      have hmod : 𝔪 ∣ M m := Modulus.dvd_trans hn₀ (cofinalModulusSeq_mono K (le_max_left _ _))
      exact ⟨m, liftStage hmod (le_max_right _ _) ψ,
        by rw [← hψ]; exact stageIncl_liftStage hmod (le_max_right _ _) ψ⟩
    have hsep : ∀ x : ℕ → IdelicBruhatSpace K,
        (∀ n, x n ∈ B ∧ x n ∉ Set.range (g n)) →
        ∃ q : ℕ → Seminorm ℂ (IdelicBruhatSpace K),
          (∀ m, ∀ᶠ n in Filter.atTop, ∀ y : RayClassStage K (M m) m, q n (g m y) = 0) ∧
          (∀ n m, @Continuous (RayClassStage K (M m) m) ℝ _ _ ((q n).comp (g m))) ∧
          (∀ n, 1 ≤ q n (x n)) := by
      intro x hx
      have hcase : ∀ n : ℕ, ∃ q₀ : Seminorm ℂ (IdelicBruhatSpace K),
          (∀ m ≤ n, ∀ y : RayClassStage K (M m) m, q₀ (g m y) = 0) ∧
          (∀ m, @Continuous (RayClassStage K (M m) m) ℝ _ _ (q₀.comp (g m))) ∧
          1 ≤ q₀ (x n) := by
        intro n
        have hnot : ¬ ((∀ c : IdeleClassGroup (𝓞 K) K,
            (n : ℝ) < |logPosReal (ideleClassNorm c)| → x n c = 0) ∧
            (∀ c : IdeleClassGroup (𝓞 K) K, ∀ k ∈ rayClassCompactSubgroup K (M n),
              x n (c * k) = x n c)) := fun h ↦
          (hx n).2 ((mem_range_stageIncl_iff (M n) n (x n)).mpr h)
        rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · push Not at h1
          obtain ⟨c, hgt, hne⟩ := h1
          let evL : IdelicBruhatSpace K →ₗ[ℂ] ℂ :=
            { toFun := fun φ ↦ φ c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          let q₀ : Seminorm ℂ (IdelicBruhatSpace K) :=
            (normSeminorm ℂ ℂ).comp ((((‖x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) • evL)
          have hq₀_cont : ∀ m, @Continuous (RayClassStage K (M m) m) ℝ _ _ (q₀.comp (g m)) :=
            fun m ↦ by
              have hfun : ((q₀.comp (g m) : RayClassStage K (M m) m → ℝ)) = fun y ↦
                  ‖(((‖x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) * IdelicBruhatSpace.evalCLM c (g m y)‖ := by
                ext y
                change ‖(((‖x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) * g m y c‖ = _
                rw [IdelicBruhatSpace.evalCLM_apply]
              rw [hfun]
              exact (continuous_const.mul ((IdelicBruhatSpace.evalCLM c).continuous.comp
                (IdelicBruhatSpace.bruhatStageInclCLM K (M m) m).continuous)).norm
          refine ⟨q₀, fun m hmn y ↦ ?_, hq₀_cont, ?_⟩
          · have hgt' : (m : ℝ) < |logPosReal (ideleClassNorm c)| :=
              (by exact_mod_cast hmn : (m : ℝ) ≤ n).trans_lt hgt
            have hzero : g m y c = 0 := by
              by_contra hne'
              have hmem := (mem_range_stageIncl_iff (M m) m (g m y)).mp ⟨y, rfl⟩
              exact hne' (hmem.1 c hgt')
            change ‖(((‖x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) * g m y c‖ = 0
            simp [hzero]
          · change 1 ≤ ‖(((‖x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) * x n c‖
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        · push Not at h2
          obtain ⟨c, k, hk, hne⟩ := h2
          let Ldiff : IdelicBruhatSpace K →ₗ[ℂ] ℂ :=
            { toFun := fun φ ↦ φ (c * k) - φ c
              map_add' := fun φ₁ φ₂ ↦ by simp; ring
              map_smul' := fun a φ ↦ by simp; ring }
          let q₀ : Seminorm ℂ (IdelicBruhatSpace K) :=
            (normSeminorm ℂ ℂ).comp ((((‖x n (c * k) - x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) • Ldiff)
          have hq₀_cont : ∀ m, @Continuous (RayClassStage K (M m) m) ℝ _ _ (q₀.comp (g m)) :=
            fun m ↦ by
              have hfun : ((q₀.comp (g m) : RayClassStage K (M m) m → ℝ)) = fun y ↦
                  ‖(((‖x n (c * k) - x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) *
                    (IdelicBruhatSpace.evalCLM (c * k) (g m y) -
                      IdelicBruhatSpace.evalCLM c (g m y))‖ := by
                ext y
                change ‖(((‖x n (c * k) - x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) *
                    (g m y (c * k) - g m y c)‖ = _
                rw [IdelicBruhatSpace.evalCLM_apply, IdelicBruhatSpace.evalCLM_apply]
              rw [hfun]
              exact (continuous_const.mul
                (((IdelicBruhatSpace.evalCLM (c * k)).continuous.sub
                  (IdelicBruhatSpace.evalCLM c).continuous).comp
                  (IdelicBruhatSpace.bruhatStageInclCLM K (M m) m).continuous)).norm
          refine ⟨q₀, fun m hmn y ↦ ?_, hq₀_cont, ?_⟩
          · have hsub : rayClassCompactSubgroup K (M n) ≤ rayClassCompactSubgroup K (M m) := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := (mem_rayClassCompactSubgroup_iff (M n)).mp hz
              exact (mem_rayClassCompactSubgroup_iff (M m)).mpr
                ⟨raySubgroup_antitone (cofinalModulusSeq_mono K hmn) hz1, hz2⟩
            have heq := IdelicBruhatSpace.stageIncl_invariant (M m) m y c (hsub hk)
            change ‖(((‖x n (c * k) - x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) * (g m y (c * k) - g m y c)‖ = 0
            rw [heq, sub_self, mul_zero, norm_zero]
          · change 1 ≤ ‖(((‖x n (c * k) - x n c‖ : ℝ)⁻¹ : ℝ) : ℂ) *
              (x n (c * k) - x n c)‖
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
      choose q hq_zero hq_cont hq_one using hcase
      exact ⟨q, fun m ↦ Filter.eventually_atTop.mpr ⟨m, fun n hmn y ↦ hq_zero n m hmn y⟩,
        fun n m ↦ hq_cont n m, hq_one⟩
    have hcover_seq : ∀ φ : IdelicBruhatSpace K, ∃ m, φ ∈ Set.range (g m) := hcover
    obtain ⟨N, hBN⟩ := @exists_subset_range_of_isVonNBounded_of_seminorm_sep ℂ _
      (fun n ↦ RayClassStage K (M n) n) (IdelicBruhatSpace K) _ _ _ _ _ _ _ _ _ _
      g hcover_seq B hB hsep
    let ret := bruhatRetraction K (M N) N
    let lift1 : RayClassStage K (M N) (N + 1) →L[ℂ] RayClassStage K (M (N + 1)) (N + 1) :=
      liftStage (cofinalModulusSeq_step_dvd K N) le_rfl
    let ret' := lift1.comp ret
    have hB' : @Bornology.IsVonNBounded ℂ (IdelicBruhatSpace K) _ _ _
        (IdelicBruhatSpace.instTopologicalSpace (K := K)) B :=
      (congrArg (fun t ↦ @Bornology.IsVonNBounded ℂ (IdelicBruhatSpace K) _ _ _ t B)
        ht_eq.symm).mp hB
    refine ⟨N + 1, ret' '' B, hB'.image ret', fun φ hφ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hBN hφ
    refine ⟨ret' (g N y), ⟨g N y, hφ, rfl⟩, ?_⟩
    have h1 : ret (g N y) = liftStage (Modulus.dvd_refl (M N)) (Nat.le_succ N) y :=
      bruhatRetraction_stageIncl (M N) N y
    have heq_ret' : ret' (g N y) = lift1 (ret (g N y)) :=
      ContinuousLinearMap.comp_apply lift1 ret (g N y)
    rw [heq_ret', h1]
    ext c
    simp only [g, lift1, stageIncl_apply, liftStage_apply]
    rw [classMap_rayClassQuotient, classMap_rayClassQuotient]
  have hSM := semiMontelSpace_finalLocallyConvexTopology (𝕜 := ℂ) g hT2 hreg
  exact (congrArg (fun t ↦ @SemiMontelSpace ℂ (IdelicBruhatSpace K) _ _ _ t) ht_eq.symm).mp hSM

/-- The Bruhat–Schwartz test function space `IdelicBruhatSpace K` is complete as a countable
strict LF-space (`Schaefer II.6.6`). -/
instance instCompleteSpace_idelicBruhatSpace (K : Type*) [Field K] [NumberField K] :
    CompleteSpace (IdelicBruhatSpace K) := by
  have ht_eq : IdelicBruhatSpace.instTopologicalSpace (K := K) = seqBruhatTopology K :=
    topologicalSpace_idelicBruhatSpace_eq_seq K
  let M := cofinalModulusSeq K
  let g := fun n : ℕ ↦ stageIncl K (M n) n
  refine completeSpace_finalLocallyConvexTopology_rclike (𝕜 := ℂ) g
    (fun φ ↦ ?_) (fun {m n} hmn ↦ ?_) (fun n ↦ ?_) ht_eq
  · obtain ⟨𝔪, R, ψ, hψ⟩ := φ.exists_stageIncl_eq
    obtain ⟨n₀, hn₀⟩ := exists_dvd_cofinalModulusSeq K 𝔪
    let m := max n₀ R
    have hmod : 𝔪 ∣ M m := Modulus.dvd_trans hn₀ (cofinalModulusSeq_mono K (le_max_left _ _))
    exact ⟨m, liftStage hmod (le_max_right _ _) ψ,
      by rw [← hψ]; exact stageIncl_liftStage hmod (le_max_right _ _) ψ⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨liftStage (cofinalModulusSeq_mono K hmn) hmn y,
      stageIncl_liftStage (cofinalModulusSeq_mono K hmn) hmn y⟩
  · exact (congrArg (fun t ↦ @Topology.IsEmbedding (RayClassStage K (M n) n)
      (IdelicBruhatSpace K) _ t (g n)) ht_eq).mp (isEmbedding_stageIncl K (M n) n)

end CountableExhaustionAndSemiMontel

end NumberTheory.HeckeAnalytic
