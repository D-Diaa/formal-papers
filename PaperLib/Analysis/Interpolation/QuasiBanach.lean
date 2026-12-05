module

public import PaperLib.Analysis.Interpolation.MixedLp
public import PaperLib.Analysis.NormedSpace.QuasiBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Quasi-Banach Interpolation, Non-Interpolation Obstructions, and Structured Banach Spaces

This module develops quasi-Banach compatible couples, categorical and set-theoretical interpolation
spaces, universal non-interpolation obstructions, and Kunstmann's structured Banach space
`ℓ^q`-interpolation method:

1. **Quasi-Banach spaces and extended quasi-norms**: induced uniformity and bornology
   (`IsQuasiNorm.toUniformSpace`, `.toBornology`), uniform completeness from sequential
   quasi-completeness, bundled `QuasiBanachObj` (`.ofBanach`, `.ofQuasiNorm`, `.ellHalfTwo`), and
   `IsExtendedQuasiNorm` with finite locus `enormFiniteSubmodule`.
2. **Compatible couples and admissible operators**: `QuasiBanachCouple`, intersection/sum
   submodules with `max K₀ K₁`-quasi-norms (`interQuasiNorm`, `sumQuasiNorm`), and
   `QuasiBanachCouple.AdmissibleHom` with automatic quasi-boundedness and ambient restriction.
3. **Interpolation functors and obstructions**: `QuasiBanachInterpolationFunctor` (`map_id`,
   `map_comp`, `leftProj`, `rightProj`), `EmbeddedQuasiBanach` (`.couple`, `.ofBanach`, `.ofENorm`),
   `IsCategoricalInterpolationSpaceFrom`, `IsSetTheoreticalInterpolationSpace`,
   `IsSetTheoreticalInterpolationSpaceFrom`, categorical-to-set-theoretical implication, universal
   non-interpolation obstructions, and concrete witnesses (including diagonal vs. axes in `ℂ × ℂ`).
4. **Banach function norms and structured Banach spaces**: `BanachFunctionNorm` (`.lp`, `.mixedLp`),
   `StructuredBanachSpace` (`.ofLp`, `.ofLpRealTwo`), `IsEllQBoundedWith`, `IsEllQBounded`.
5. **`ℓ^q`-interpolation and Kunstmann's theorem**: `ellQInterpENorm`, `MemEllQInterp`,
   `ellQInterpSubmodule`, `kunstmann_ellQInterpENorm_le_of_with`, `kunstmann_ellQInterpENorm_le`,
   `kunstmann_memEllQInterp`, `kunstmann_ambient_memEllQInterp`, and
   `memEllQInterp_ofLpRealTwo_refl`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Uniformity

namespace NormedSpace

universe u

/-! ### Section 1: Induced uniformity/bornology, `QuasiBanachObj`, and extended quasi-norms -/

section InducedUniformity
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X] {K : ℝ}

/-- Basis characterization of the quasi-norm entourage filter. -/
theorem IsQuasiNorm.quasiUniform_hasBasis (_h : IsQuasiNorm 𝕜 X K) :
    (⨅ ε ∈ Set.Ioi (0 : ℝ), 𝓟 {p : X × X | ‖p.1 - p.2‖ < ε}).HasBasis
      (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {p : X × X | ‖p.1 - p.2‖ < ε}) :=
  Filter.hasBasis_biInf_principal (fun ε₁ h₁ ε₂ h₂ ↦ ⟨min ε₁ ε₂, lt_min h₁ h₂,
    fun _ hp ↦ lt_of_lt_of_le (show ‖_‖ < _ from hp) (min_le_left _ _),
    fun _ hp ↦ lt_of_lt_of_le (show ‖_‖ < _ from hp) (min_le_right _ _)⟩) ⟨1, zero_lt_one⟩

/-- The translation-invariant uniformity induced by a `K`-quasi-norm. -/
@[instance_reducible]
noncomputable def IsQuasiNorm.toUniformSpace (h : IsQuasiNorm 𝕜 X K) : UniformSpace X :=
  UniformSpace.ofCore
    { uniformity := ⨅ ε ∈ Set.Ioi (0 : ℝ), 𝓟 {p : X × X | ‖p.1 - p.2‖ < ε}
      refl := le_iInf₂ fun ε hε ↦ principal_mono.mpr fun ⟨x, y⟩ hxy ↦ by
        simp only [SetRel.mem_id] at hxy; subst hxy; simpa [sub_self, h.norm_zero] using hε
      symm := (h.quasiUniform_hasBasis.tendsto_iff h.quasiUniform_hasBasis).mpr fun ε hε ↦
        ⟨ε, hε, fun _ hp ↦ by simpa [h.norm_sub_rev] using hp⟩
      comp := fun s hs ↦ by
        obtain ⟨ε, hε, hsub⟩ := h.quasiUniform_hasBasis.mem_iff.mp hs
        let δ : ℝ := ε / (2 * K)
        have hδ : 0 < δ := div_pos hε (mul_pos two_pos h.pos)
        refine Filter.mem_of_superset (Filter.mem_lift' (h.quasiUniform_hasBasis.mem_of_mem hδ)) ?_
        rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩; refine hsub ?_
        calc ‖x - z‖ ≤ K * (‖x - y‖ + ‖y - z‖) := h.norm_sub_le_sub_add_sub x y z
          _ < K * (δ + δ) := mul_lt_mul_of_pos_left (add_lt_add hxy hyz) h.pos
          _ = ε := by dsimp [δ]; field_simp [h.pos.ne']; ring }

/-- The bornology of quasi-norm-bounded sets induced by a `K`-quasi-norm. -/
@[instance_reducible]
def IsQuasiNorm.toBornology (_h : IsQuasiNorm 𝕜 X K) : Bornology X :=
  Bornology.ofBounded {s : Set X | ∃ R : ℝ, ∀ x ∈ s, ‖x‖ ≤ R} ⟨0, fun _ hx ↦ hx.elim⟩
    (fun _ ⟨R, hR⟩ _ hsub ↦ ⟨R, fun x hx ↦ hR x (hsub hx)⟩)
    (fun _ ⟨R₁, hR₁⟩ _ ⟨R₂, hR₂⟩ ↦ ⟨max R₁ R₂, fun x hx ↦
      hx.elim (fun h1 ↦ (hR₁ x h1).trans (le_max_left _ _))
        (fun h2 ↦ (hR₂ x h2).trans (le_max_right _ _))⟩)
    (fun x ↦ ⟨‖x‖, fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩)

/-- Equipped with `h.toUniformSpace` and `h.toBornology`, `h` satisfies `IsQuasiNormedSpace`. -/
theorem IsQuasiNorm.isQuasiNormedSpace_toUniformSpace (h : IsQuasiNorm 𝕜 X K) :
    @IsQuasiNormedSpace 𝕜 X _ _ _ _ h.toUniformSpace h.toBornology K := by
  let _ : UniformSpace X := h.toUniformSpace; let _ : Bornology X := h.toBornology
  rw [isQuasiNormedSpace_iff]
  refine ⟨h.one_le, h.norm_nonneg, h.norm_eq_zero, h.norm_smul, h.norm_add_le,
    h.quasiUniform_hasBasis, fun s ↦ ?_⟩
  change sᶜ ∈ Filter.comk (fun t : Set X ↦ ∃ R : ℝ, ∀ x ∈ t, ‖x‖ ≤ R) _ _ _ ↔ _
  simp [Filter.mem_comk]

/-- Sequential quasi-completeness implies uniform completeness in `h.toUniformSpace`. -/
theorem IsQuasiNorm.completeSpace_of_isQuasiComplete (h : IsQuasiNorm 𝕜 X K)
    (hcomp : IsQuasiComplete X) : @CompleteSpace X h.toUniformSpace := by
  let _ : UniformSpace X := h.toUniformSpace; let _ : Bornology X := h.toBornology
  have hqn : IsQuasiNormedSpace 𝕜 X K := h.isQuasiNormedSpace_toUniformSpace
  have hcb : (𝓤 X).HasCountableBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ {p : X × X | ‖p.1 - p.2‖ < 1 / (n + 1 : ℝ)}) :=
    ⟨h.quasiUniform_hasBasis.to_hasBasis (fun ε hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε
      ⟨n, trivial, fun _ hp ↦ hp.trans hn⟩) (fun n _ ↦ ⟨1 / (n + 1 : ℝ), by positivity, .rfl⟩),
      Set.to_countable _⟩
  have : (𝓤 X).IsCountablyGenerated := hcb.isCountablyGenerated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨l, hl⟩ := hcomp u (hqn.isQuasiCauchy_iff_cauchySeq.mpr hu)
  exact ⟨l, hqn.quasiTendsto_iff_tendsto.mp hl⟩
end InducedUniformity

section QuasiBanachObjDefs
/-- A bundled complete `K`-quasi-normed vector space over `𝕜 ∈ {ℝ, ℂ}` (a quasi-Banach space). -/
structure QuasiBanachObj (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Additive commutative group structure. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `𝕜`-module structure. -/
  [module : Module 𝕜 carrier]
  /-- Quasi-norm function. -/
  [norm : Norm carrier]
  /-- Quasi-norm uniformity. -/
  [uniformSpace : UniformSpace carrier]
  /-- Quasi-norm bornology. -/
  [bornology : Bornology carrier]
  /-- Completeness of `carrier`. -/
  [completeSpace : CompleteSpace carrier]
  /-- Quasi-triangle modulus `K ≥ 1`. -/
  quasiConst : ℝ
  /-- Quasi-normed space structure on `carrier`. -/
  isQuasiNormed : IsQuasiNormedSpace 𝕜 carrier quasiConst

attribute [instance] QuasiBanachObj.addCommGroup QuasiBanachObj.module QuasiBanachObj.norm
  QuasiBanachObj.uniformSpace QuasiBanachObj.bornology QuasiBanachObj.completeSpace

/-- Coercion from a bundled quasi-Banach space to its carrier type. -/
instance {𝕜 : Type*} [RCLike 𝕜] : CoeSort (QuasiBanachObj.{u} 𝕜) (Type u) :=
  ⟨QuasiBanachObj.carrier⟩

/-- Every Banach space over `𝕜 ∈ {ℝ, ℂ}` is a quasi-Banach space with modulus `K = 1`. -/
abbrev QuasiBanachObj.ofBanach (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] : QuasiBanachObj.{u} 𝕜 where
  carrier := X; quasiConst := 1; isQuasiNormed := IsQuasiNormedSpace.ofNormedSpace 𝕜 X

/-- Construct a bundled quasi-Banach space from a sequentially quasi-complete `K`-quasi-norm. -/
noncomputable def QuasiBanachObj.ofQuasiNorm (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [AddCommGroup X] [Module 𝕜 X] [Norm X] {K : ℝ} (h : IsQuasiNorm 𝕜 X K)
    (hcomp : IsQuasiComplete X) : QuasiBanachObj.{u} 𝕜 where
  carrier := X; uniformSpace := h.toUniformSpace; bornology := h.toBornology
  completeSpace := h.completeSpace_of_isQuasiComplete hcomp; quasiConst := K
  isQuasiNormed := h.isQuasiNormedSpace_toUniformSpace

/-- Concrete non-normable `K = 2` quasi-Banach space witness `ℓ^{1/2}_2` (`EllHalfTwo`). -/
noncomputable def QuasiBanachObj.ellHalfTwo : QuasiBanachObj.{0} ℝ :=
  QuasiBanachObj.ofQuasiNorm ℝ EllHalfTwo isQuasiNorm_ellHalfTwo isQuasiComplete_ellHalfTwo

@[simp, grind =]
theorem QuasiBanachObj.ellHalfTwo_quasiConst : QuasiBanachObj.ellHalfTwo.quasiConst = 2 := rfl
end QuasiBanachObjDefs

section ExtendedQuasiNorm
variable (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Predicate asserting that `N : V → ℝ≥0∞` is an extended `K`-quasi-norm on `V`. -/
def IsExtendedQuasiNorm (K : ℝ) (N : V → ℝ≥0∞) : Prop :=
  1 ≤ K ∧ (∀ v : V, N v = 0 ↔ v = 0) ∧ (∀ (c : 𝕜) (v : V), N (c • v) = ‖c‖ₑ * N v) ∧
    (∀ u v : V, N (u + v) ≤ ENNReal.ofReal K * (N u + N v))

@[simp, grind =]
theorem isExtendedQuasiNorm_iff (K : ℝ) (N : V → ℝ≥0∞) :
    IsExtendedQuasiNorm 𝕜 K N ↔
      1 ≤ K ∧ (∀ v : V, N v = 0 ↔ v = 0) ∧ (∀ (c : 𝕜) (v : V), N (c • v) = ‖c‖ₑ * N v) ∧
        (∀ u v : V, N (u + v) ≤ ENNReal.ofReal K * (N u + N v)) := Iff.rfl

variable {𝕜} {K : ℝ} {N : V → ℝ≥0∞}

/-- The finite locus `{v : V | N v < ⊤}` of an extended `K`-quasi-norm as a `𝕜`-submodule. -/
def enormFiniteSubmodule (hN : IsExtendedQuasiNorm 𝕜 K N) : Submodule 𝕜 V where
  carrier := {v : V | N v < ⊤}
  zero_mem' := by simp [(hN.2.1 0).mpr rfl]
  add_mem' {u v} hu hv :=
    (hN.2.2.2 u v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hu, hv⟩))
  smul_mem' c {v} hv := by
    change N (c • v) < ⊤; rw [hN.2.2.1 c v]; exact ENNReal.mul_lt_top eNorm_lt_top hv

@[simp, grind =]
theorem mem_enormFiniteSubmodule_iff (hN : IsExtendedQuasiNorm 𝕜 K N) {v : V} :
    v ∈ enormFiniteSubmodule hN ↔ N v < ⊤ := Iff.rfl

/-- The functional `x ↦ (N x.1).toReal` on `enormFiniteSubmodule hN` is a `K`-quasi-norm. -/
theorem isQuasiNormFun_enormFiniteSubmodule (hN : IsExtendedQuasiNorm 𝕜 K N) :
    IsQuasiNormFun 𝕜 K (fun x : enormFiniteSubmodule hN ↦ (N x.1).toReal) := by
  refine ⟨hN.1, fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · rw [ENNReal.toReal_eq_zero_iff, or_iff_left x.2.ne, hN.2.1, Submodule.coe_eq_zero]
  · change (N (c • x.1)).toReal = ‖c‖ * (N x.1).toReal
    rw [hN.2.2.1, ENNReal.toReal_mul, toReal_eNorm]
  · change (N (x.1 + y.1)).toReal ≤ K * ((N x.1).toReal + (N y.1).toReal)
    have hfin : ENNReal.ofReal K * (N x.1 + N y.1) ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨x.2, y.2⟩)).ne
    have hle := ENNReal.toReal_mono hfin (hN.2.2.2 x.1 y.1)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one hN.1),
      ENNReal.toReal_add x.2.ne y.2.ne] at hle
end ExtendedQuasiNorm

/-! ### Section 2: Compatible couples of quasi-Banach spaces and admissible operators -/

section QuasiBanachCoupleDefs
/-- A compatible couple `(X₀, X₁)` of quasi-Banach spaces embedded in a Hausdorff TVS `ambient`. -/
structure QuasiBanachCouple (𝕜 : Type*) [RCLike 𝕜] where
  /-- Ambient Hausdorff topological vector space. -/
  ambient : Type u
  /-- Additive group structure on `ambient`. -/
  [ambientAddCommGroup : AddCommGroup ambient]
  /-- `𝕜`-module structure on `ambient`. -/
  [ambientModule : Module 𝕜 ambient]
  /-- Topology on `ambient`. -/
  [ambientTopologicalSpace : TopologicalSpace ambient]
  /-- Hausdorff separation of `ambient`. -/
  [ambientT2Space : T2Space ambient]
  /-- Topological additive group structure on `ambient`. -/
  [ambientIsTopologicalAddGroup : IsTopologicalAddGroup ambient]
  /-- Continuous scalar multiplication on `ambient`. -/
  [ambientContinuousSMul : ContinuousSMul 𝕜 ambient]
  /-- Left endpoint quasi-Banach space `X₀`. -/
  left : QuasiBanachObj.{u} 𝕜
  /-- Right endpoint quasi-Banach space `X₁`. -/
  right : QuasiBanachObj.{u} 𝕜
  /-- Continuous linear embedding `X₀ ↪ ambient`. -/
  embedLeft : left →L[𝕜] ambient
  /-- Continuous linear embedding `X₁ ↪ ambient`. -/
  embedRight : right →L[𝕜] ambient
  /-- Injectivity of `embedLeft`. -/
  embedLeft_injective : Function.Injective embedLeft
  /-- Injectivity of `embedRight`. -/
  embedRight_injective : Function.Injective embedRight

attribute [instance] QuasiBanachCouple.ambientAddCommGroup QuasiBanachCouple.ambientModule
  QuasiBanachCouple.ambientTopologicalSpace QuasiBanachCouple.ambientT2Space
  QuasiBanachCouple.ambientIsTopologicalAddGroup QuasiBanachCouple.ambientContinuousSMul

namespace QuasiBanachCouple
variable {𝕜 : Type*} [RCLike 𝕜] (C : QuasiBanachCouple.{u} 𝕜)

/-- The intersection submodule `X₀ ∩ X₁` inside `C.ambient`. -/
def interSubmodule : Submodule 𝕜 C.ambient :=
  LinearMap.range C.embedLeft.toLinearMap ⊓ LinearMap.range C.embedRight.toLinearMap

/-- The sum submodule `X₀ + X₁` inside `C.ambient`. -/
def sumSubmodule : Submodule 𝕜 C.ambient :=
  LinearMap.range C.embedLeft.toLinearMap ⊔ LinearMap.range C.embedRight.toLinearMap

@[simp, grind =]
theorem mem_interSubmodule_iff {v : C.ambient} :
    v ∈ C.interSubmodule ↔ (∃ x₀ : C.left, C.embedLeft x₀ = v) ∧
      (∃ x₁ : C.right, C.embedRight x₁ = v) := Iff.rfl

@[simp, grind =]
theorem mem_sumSubmodule_iff {v : C.ambient} :
    v ∈ C.sumSubmodule ↔ ∃ (x₀ : C.left) (x₁ : C.right), C.embedLeft x₀ + C.embedRight x₁ = v := by
  rw [sumSubmodule, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x₀, rfl⟩, _, ⟨x₁, rfl⟩, rfl⟩; exact ⟨x₀, x₁, rfl⟩
  · rintro ⟨x₀, x₁, rfl⟩; exact ⟨_, ⟨x₀, rfl⟩, _, ⟨x₁, rfl⟩, rfl⟩

/-- Every element of `C.left` embeds into `C.sumSubmodule`. -/
theorem mem_sumSubmodule_left (x₀ : C.left) : C.embedLeft x₀ ∈ C.sumSubmodule :=
  C.mem_sumSubmodule_iff.mpr ⟨x₀, 0, by simp⟩

/-- Every element of `C.right` embeds into `C.sumSubmodule`. -/
theorem mem_sumSubmodule_right (x₁ : C.right) : C.embedRight x₁ ∈ C.sumSubmodule :=
  C.mem_sumSubmodule_iff.mpr ⟨0, x₁, by simp⟩

/-- Unique representative in `C.left` of `v ∈ C.interSubmodule`. -/
noncomputable def interLeft (v : C.interSubmodule) : C.left := Classical.choose v.2.1

/-- Unique representative in `C.right` of `v ∈ C.interSubmodule`. -/
noncomputable def interRight (v : C.interSubmodule) : C.right := Classical.choose v.2.2

@[simp, grind =]
theorem embedLeft_interLeft (v : C.interSubmodule) : C.embedLeft (C.interLeft v) = v.1 :=
  Classical.choose_spec v.2.1

@[simp, grind =]
theorem embedRight_interRight (v : C.interSubmodule) : C.embedRight (C.interRight v) = v.1 :=
  Classical.choose_spec v.2.2

theorem interLeft_eq_iff {v : C.interSubmodule} {x₀ : C.left} :
    C.interLeft v = x₀ ↔ C.embedLeft x₀ = v.1 :=
  ⟨fun h ↦ h ▸ C.embedLeft_interLeft v,
    fun h ↦ C.embedLeft_injective ((C.embedLeft_interLeft v).trans h.symm)⟩

theorem interRight_eq_iff {v : C.interSubmodule} {x₁ : C.right} :
    C.interRight v = x₁ ↔ C.embedRight x₁ = v.1 :=
  ⟨fun h ↦ h ▸ C.embedRight_interRight v,
    fun h ↦ C.embedRight_injective ((C.embedRight_interRight v).trans h.symm)⟩

/-- Canonical intersection quasi-norm `max ‖x₀‖ ‖x₁‖` on `C.interSubmodule`. -/
noncomputable def interQuasiNorm (v : C.interSubmodule) : ℝ :=
  max ‖C.interLeft v‖ ‖C.interRight v‖

theorem interQuasiNorm_def (v : C.interSubmodule) :
    C.interQuasiNorm v = max ‖C.interLeft v‖ ‖C.interRight v‖ := rfl

/-- Evaluation of `C.interQuasiNorm` from any left/right representatives. -/
theorem interQuasiNorm_eq {v : C.interSubmodule} {x₀ : C.left} {x₁ : C.right}
    (h₀ : C.embedLeft x₀ = v.1) (h₁ : C.embedRight x₁ = v.1) :
    C.interQuasiNorm v = max ‖x₀‖ ‖x₁‖ := by
  rw [interQuasiNorm_def, C.interLeft_eq_iff.mpr h₀, C.interRight_eq_iff.mpr h₁]

/-- `C.interQuasiNorm` is a `max C.left.quasiConst C.right.quasiConst`-quasi-norm. -/
theorem isQuasiNormFun_interQuasiNorm :
    IsQuasiNormFun 𝕜 (max C.left.quasiConst C.right.quasiConst) C.interQuasiNorm := by
  have hL := C.left.isQuasiNormed; have hR := C.right.isQuasiNormed
  have hK1 : 1 ≤ max C.left.quasiConst C.right.quasiConst := hL.one_le.trans (le_max_left _ _)
  have hK0 : 0 ≤ max C.left.quasiConst C.right.quasiConst := zero_le_one.trans hK1
  refine ⟨hK1, fun _ ↦ (hL.norm_nonneg _).trans (le_max_left _ _), fun v ↦ ?_,
    fun c v ↦ ?_, fun u v ↦ ?_⟩
  · rw [interQuasiNorm_def, max_eq_iff]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro (⟨h0, _⟩ | ⟨h0, _⟩)
      · exact Subtype.ext <| by
          rw [← C.embedLeft_interLeft v, (hL.norm_eq_zero _).mp h0, map_zero]; rfl
      · exact Subtype.ext <| by
          rw [← C.embedRight_interRight v, (hR.norm_eq_zero _).mp h0, map_zero]; rfl
    · subst hv
      have h0L : C.interLeft 0 = 0 := C.interLeft_eq_iff.mpr (map_zero _)
      have h0R : C.interRight 0 = 0 := C.interRight_eq_iff.mpr (map_zero _)
      exact Or.inl ⟨by rw [h0L, hL.norm_zero], by rw [h0L, h0R, hL.norm_zero, hR.norm_zero]⟩
  · have hcL : C.interLeft (c • v) = c • C.interLeft v :=
      C.interLeft_eq_iff.mpr (by rw [map_smul, C.embedLeft_interLeft]; rfl)
    have hcR : C.interRight (c • v) = c • C.interRight v :=
      C.interRight_eq_iff.mpr (by rw [map_smul, C.embedRight_interRight]; rfl)
    rw [interQuasiNorm_def, interQuasiNorm_def, hcL, hcR, hL.norm_smul, hR.norm_smul,
      mul_max_of_nonneg _ _ (_root_.norm_nonneg c)]
  · have haL : C.interLeft (u + v) = C.interLeft u + C.interLeft v :=
      C.interLeft_eq_iff.mpr (by rw [map_add, C.embedLeft_interLeft, C.embedLeft_interLeft]; rfl)
    have haR : C.interRight (u + v) = C.interRight u + C.interRight v :=
      C.interRight_eq_iff.mpr (by
        rw [map_add, C.embedRight_interRight, C.embedRight_interRight]; rfl)
    rw [interQuasiNorm_def, haL, haR]
    exact max_le
      ((hL.norm_add_le _ _).trans (mul_le_mul (le_max_left _ _)
        (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (hL.norm_nonneg _) (hL.norm_nonneg _)) hK0))
      ((hR.norm_add_le _ _).trans (mul_le_mul (le_max_right _ _)
        (add_le_add (le_max_right _ _) (le_max_right _ _))
        (add_nonneg (hR.norm_nonneg _) (hR.norm_nonneg _)) hK0))

/-- Canonical infimum sum quasi-norm `inf {‖x₀‖ + ‖x₁‖ | x₀ + x₁ = v}` on `C.sumSubmodule`. -/
noncomputable def sumQuasiNorm (v : C.sumSubmodule) : ℝ :=
  sInf {r : ℝ | ∃ (x₀ : C.left) (x₁ : C.right),
    C.embedLeft x₀ + C.embedRight x₁ = v.1 ∧ r = ‖x₀‖ + ‖x₁‖}

private lemma sumQuasiNorm_set_nonempty (v : C.sumSubmodule) :
    {r : ℝ | ∃ (x₀ : C.left) (x₁ : C.right),
      C.embedLeft x₀ + C.embedRight x₁ = v.1 ∧ r = ‖x₀‖ + ‖x₁‖}.Nonempty := by
  obtain ⟨x₀, x₁, h⟩ := C.mem_sumSubmodule_iff.mp v.2; exact ⟨‖x₀‖ + ‖x₁‖, x₀, x₁, h, rfl⟩

private lemma sumQuasiNorm_set_bddBelow (v : C.sumSubmodule) :
    BddBelow {r : ℝ | ∃ (x₀ : C.left) (x₁ : C.right),
      C.embedLeft x₀ + C.embedRight x₁ = v.1 ∧ r = ‖x₀‖ + ‖x₁‖} :=
  ⟨0, by
    rintro r ⟨x₀, x₁, -, rfl⟩
    exact add_nonneg (C.left.isQuasiNormed.norm_nonneg x₀) (C.right.isQuasiNormed.norm_nonneg x₁)⟩

/-- Upper bound on `C.sumQuasiNorm v` from any decomposition `v = x₀ + x₁`. -/
theorem sumQuasiNorm_le_add {v : C.sumSubmodule} (x₀ : C.left) (x₁ : C.right)
    (h : C.embedLeft x₀ + C.embedRight x₁ = v.1) : C.sumQuasiNorm v ≤ ‖x₀‖ + ‖x₁‖ :=
  csInf_le (C.sumQuasiNorm_set_bddBelow v) ⟨x₀, x₁, h, rfl⟩

/-- `C.sumQuasiNorm` is a `max C.left.quasiConst C.right.quasiConst`-quasi-norm (faithful via
Hausdorff separation of `C.ambient`). -/
theorem isQuasiNormFun_sumQuasiNorm :
    IsQuasiNormFun 𝕜 (max C.left.quasiConst C.right.quasiConst) C.sumQuasiNorm := by
  have hL := C.left.isQuasiNormed; have hR := C.right.isQuasiNormed
  set K : ℝ := max C.left.quasiConst C.right.quasiConst
  have hK1 : 1 ≤ K := hL.one_le.trans (le_max_left _ _)
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hnn : ∀ v : C.sumSubmodule, 0 ≤ C.sumQuasiNorm v := fun v ↦
    Real.sInf_nonneg fun r ⟨x₀, x₁, _, hr⟩ ↦
      hr ▸ add_nonneg (hL.norm_nonneg x₀) (hR.norm_nonneg x₁)
  have hzero : C.sumQuasiNorm 0 = 0 := by
    have hle : C.sumQuasiNorm 0 ≤ 0 := by
      have := C.sumQuasiNorm_le_add (v := 0) 0 0 (by simp)
      rwa [hL.norm_zero, hR.norm_zero, add_zero] at this
    exact le_antisymm hle (hnn 0)
  refine ⟨hK1, hnn, fun v ↦ ?_, fun c v ↦ ?_, fun u v ↦ ?_⟩
  · refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hzero⟩
    have hex : ∀ n : ℕ, ∃ p : C.left × C.right,
        C.embedLeft p.1 + C.embedRight p.2 = v.1 ∧ ‖p.1‖ + ‖p.2‖ < 1 / (n + 1 : ℝ) := fun n ↦ by
      have hlt : C.sumQuasiNorm v < 1 / (n + 1 : ℝ) := by rw [hv]; positivity
      obtain ⟨r, ⟨x₀, x₁, hsum, rfl⟩, hr⟩ :=
        (csInf_lt_iff (C.sumQuasiNorm_set_bddBelow v) (C.sumQuasiNorm_set_nonempty v)).mp hlt
      exact ⟨(x₀, x₁), hsum, hr⟩
    choose p hp_sum hp_lt using hex
    have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 (0 : C.left)) := by
      rw [hL.tendsto_iff_norm_sub_tendsto]
      refine squeeze_zero (fun n ↦ hL.norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (le_add_of_nonneg_right (hR.norm_nonneg (p n).2)).trans (hp_lt n).le
    have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 (0 : C.right)) := by
      rw [hR.tendsto_iff_norm_sub_tendsto]
      refine squeeze_zero (fun n ↦ hR.norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (le_add_of_nonneg_left (hL.norm_nonneg (p n).1)).trans (hp_lt n).le
    have ht0 : Tendsto (fun n ↦ C.embedLeft (p n).1 + C.embedRight (p n).2) atTop
        (𝓝 (0 : C.ambient)) := by
      have h1 : Tendsto (fun n ↦ C.embedLeft (p n).1) atTop (𝓝 (0 : C.ambient)) :=
        Tendsto.comp (by simpa only [map_zero] using C.embedLeft.continuous.tendsto 0) hp1
      have h2 : Tendsto (fun n ↦ C.embedRight (p n).2) atTop (𝓝 (0 : C.ambient)) :=
        Tendsto.comp (by simpa only [map_zero] using C.embedRight.continuous.tendsto 0) hp2
      simpa only [add_zero] using h1.add h2
    have htv : Tendsto (fun n ↦ C.embedLeft (p n).1 + C.embedRight (p n).2) atTop (𝓝 v.1) := by
      simp_rw [hp_sum]; exact tendsto_const_nhds
    exact Subtype.ext (tendsto_nhds_unique htv ht0)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [hzero]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf (C.sumQuasiNorm_set_nonempty v) fun r ⟨x₀, x₁, hsum, hr⟩ ↦ ?_
      rw [hr, div_le_iff₀' hc_pos]
      have hdec : C.embedLeft (c • x₀) + C.embedRight (c • x₁) = (c • v).1 := by
        rw [map_smul, map_smul, ← smul_add, hsum]; rfl
      exact (C.sumQuasiNorm_le_add (c • x₀) (c • x₁) hdec).trans_eq
        (by rw [hL.norm_smul, hR.norm_smul, ← mul_add])
    · refine le_csInf (C.sumQuasiNorm_set_nonempty (c • v)) fun r ⟨x₀, x₁, hsum, hr⟩ ↦ ?_
      have hdec : C.embedLeft (c⁻¹ • x₀) + C.embedRight (c⁻¹ • x₁) = v.1 := by
        rw [map_smul, map_smul, ← smul_add, hsum]; change c⁻¹ • (c • v.1) = v.1
        rw [inv_smul_smul₀ hc]
      exact (mul_le_mul_of_nonneg_left
        (C.sumQuasiNorm_le_add (c⁻¹ • x₀) (c⁻¹ • x₁) hdec) hc_pos.le).trans_eq (by
        rw [hr, hL.norm_smul, hR.norm_smul, norm_inv, ← mul_add, ← mul_assoc,
          mul_inv_cancel₀ hc_pos.ne', one_mul])
  · have hdiv : C.sumQuasiNorm (u + v) / K - C.sumQuasiNorm v ≤ C.sumQuasiNorm u := by
      refine le_csInf (C.sumQuasiNorm_set_nonempty u) fun ru ⟨u₀, u₁, hu, hru⟩ ↦ ?_
      rw [hru, sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_csInf (C.sumQuasiNorm_set_nonempty v) fun rv ⟨v₀, v₁, hv, hrv⟩ ↦ ?_
      rw [hrv, sub_le_iff_le_add', div_le_iff₀' hKpos]
      have hdec : C.embedLeft (u₀ + v₀) + C.embedRight (u₁ + v₁) = (u + v).1 := by
        rw [map_add, map_add, add_add_add_comm, hu, hv]; rfl
      calc C.sumQuasiNorm (u + v) ≤ ‖u₀ + v₀‖ + ‖u₁ + v₁‖ := C.sumQuasiNorm_le_add _ _ hdec
        _ ≤ C.left.quasiConst * (‖u₀‖ + ‖v₀‖) + C.right.quasiConst * (‖u₁‖ + ‖v₁‖) :=
            add_le_add (hL.norm_add_le u₀ v₀) (hR.norm_add_le u₁ v₁)
        _ ≤ K * (‖u₀‖ + ‖v₀‖) + K * (‖u₁‖ + ‖v₁‖) := add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (add_nonneg (hL.norm_nonneg u₀) (hL.norm_nonneg v₀)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (add_nonneg (hR.norm_nonneg u₁) (hR.norm_nonneg v₁)))
        _ = K * ((‖u₀‖ + ‖u₁‖) + (‖v₀‖ + ‖v₁‖)) := by ring
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hdiv) hKpos.le
    rwa [mul_div_cancel₀ _ hKpos.ne'] at hmul

/-- An admissible operator `T : C → D` between compatible couples of quasi-Banach spaces. -/
@[ext]
structure AdmissibleHom (C D : QuasiBanachCouple.{u} 𝕜) where
  /-- Underlying linear map on the sum submodules. -/
  toLinearMap : C.sumSubmodule →ₗ[𝕜] D.sumSubmodule
  /-- Continuous linear restriction to the left endpoint spaces. -/
  mapLeft : C.left →L[𝕜] D.left
  /-- Continuous linear restriction to the right endpoint spaces. -/
  mapRight : C.right →L[𝕜] D.right
  /-- Compatibility with the left embeddings. -/
  map_embedLeft : ∀ x : C.left,
    (toLinearMap ⟨C.embedLeft x, C.mem_sumSubmodule_left x⟩ : D.ambient) = D.embedLeft (mapLeft x)
  /-- Compatibility with the right embeddings. -/
  map_embedRight : ∀ x : C.right,
    (toLinearMap ⟨C.embedRight x, C.mem_sumSubmodule_right x⟩ : D.ambient) =
      D.embedRight (mapRight x)

variable {C} {D E : QuasiBanachCouple.{u} 𝕜}

/-- Two admissible operators with the same action on `C.sumSubmodule` are equal. -/
theorem AdmissibleHom.ext_toLinearMap {S T : AdmissibleHom C D}
    (h : S.toLinearMap = T.toLinearMap) : S = T := by
  ext v
  · exact congrArg (fun f ↦ (f v).1) h
  · exact D.embedLeft_injective (by rw [← S.map_embedLeft, ← T.map_embedLeft, h])
  · exact D.embedRight_injective (by rw [← S.map_embedRight, ← T.map_embedRight, h])

/-- The identity admissible operator on a compatible couple `C`. -/
def AdmissibleHom.id (C : QuasiBanachCouple.{u} 𝕜) : AdmissibleHom C C where
  toLinearMap := LinearMap.id; mapLeft := ContinuousLinearMap.id 𝕜 C.left
  mapRight := ContinuousLinearMap.id 𝕜 C.right; map_embedLeft _ := rfl; map_embedRight _ := rfl

/-- Composition of admissible operators between compatible couples. -/
def AdmissibleHom.comp (S : AdmissibleHom D E) (T : AdmissibleHom C D) : AdmissibleHom C E where
  toLinearMap := S.toLinearMap.comp T.toLinearMap
  mapLeft := S.mapLeft.comp T.mapLeft; mapRight := S.mapRight.comp T.mapRight
  map_embedLeft x := by
    have hx : T.toLinearMap ⟨C.embedLeft x, C.mem_sumSubmodule_left x⟩ =
        ⟨D.embedLeft (T.mapLeft x), D.mem_sumSubmodule_left (T.mapLeft x)⟩ :=
      Subtype.ext (T.map_embedLeft x)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx, S.map_embedLeft]
  map_embedRight x := by
    have hx : T.toLinearMap ⟨C.embedRight x, C.mem_sumSubmodule_right x⟩ =
        ⟨D.embedRight (T.mapRight x), D.mem_sumSubmodule_right (T.mapRight x)⟩ :=
      Subtype.ext (T.map_embedRight x)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx, S.map_embedRight]

/-- Every admissible operator is automatically quasi-bounded between the sum quasi-norms. -/
theorem AdmissibleHom.exists_sumQuasiNorm_bound (T : AdmissibleHom C D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : C.sumSubmodule,
      D.sumQuasiNorm (T.toLinearMap v) ≤ M * C.sumQuasiNorm v := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    C.left.isQuasiNormed.exists_pos_hasQuasiOpBound D.left.isQuasiNormed T.mapLeft
  obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
    C.right.isQuasiNormed.exists_pos_hasQuasiOpBound D.right.isQuasiNormed T.mapRight
  rw [hasQuasiOpBound_iff] at hM₀ hM₁
  set M : ℝ := max M₀ M₁
  have hM_pos : 0 < M := hM₀_pos.trans_le (le_max_left _ _)
  refine ⟨M, hM_pos.le, fun v ↦ ?_⟩
  rw [← div_le_iff₀' hM_pos]
  refine le_csInf (C.sumQuasiNorm_set_nonempty v) fun r ⟨x₀, x₁, hsum, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀' hM_pos]
  have hv_eq : v = ⟨C.embedLeft x₀, C.mem_sumSubmodule_left x₀⟩ +
      ⟨C.embedRight x₁, C.mem_sumSubmodule_right x₁⟩ := Subtype.ext hsum.symm
  have hTv : D.embedLeft (T.mapLeft x₀) + D.embedRight (T.mapRight x₁) = (T.toLinearMap v).1 := by
    rw [hv_eq, map_add, Submodule.coe_add, T.map_embedLeft, T.map_embedRight]
  calc D.sumQuasiNorm (T.toLinearMap v) ≤ ‖T.mapLeft x₀‖ + ‖T.mapRight x₁‖ :=
        D.sumQuasiNorm_le_add _ _ hTv
    _ ≤ M₀ * ‖x₀‖ + M₁ * ‖x₁‖ := add_le_add (hM₀.2 x₀) (hM₁.2 x₁)
    _ ≤ M * ‖x₀‖ + M * ‖x₁‖ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (C.left.isQuasiNormed.norm_nonneg x₀))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (C.right.isQuasiNormed.norm_nonneg x₁))
    _ = M * (‖x₀‖ + ‖x₁‖) := by ring

/-- Restrict an ambient linear map preserving both endpoints continuously to an `AdmissibleHom`. -/
def admissibleHomOfAmbient (T : C.ambient →ₗ[𝕜] D.ambient)
    (mapLeft : C.left →L[𝕜] D.left) (mapRight : C.right →L[𝕜] D.right)
    (hL : ∀ x : C.left, D.embedLeft (mapLeft x) = T (C.embedLeft x))
    (hR : ∀ x : C.right, D.embedRight (mapRight x) = T (C.embedRight x)) :
    AdmissibleHom C D where
  toLinearMap :=
    { toFun := fun v ↦ ⟨T v.1, by
        obtain ⟨x₀, x₁, hsum⟩ := C.mem_sumSubmodule_iff.mp v.2
        exact D.mem_sumSubmodule_iff.mpr ⟨mapLeft x₀, mapRight x₁, by rw [hL, hR, ← map_add, hsum]⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add T u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul T c v.1) }
  mapLeft := mapLeft; mapRight := mapRight
  map_embedLeft x := (hL x).symm; map_embedRight x := (hR x).symm

@[simp, grind =]
theorem admissibleHomOfAmbient_apply (T : C.ambient →ₗ[𝕜] D.ambient)
    (mapLeft : C.left →L[𝕜] D.left) (mapRight : C.right →L[𝕜] D.right)
    (hL : ∀ x : C.left, D.embedLeft (mapLeft x) = T (C.embedLeft x))
    (hR : ∀ x : C.right, D.embedRight (mapRight x) = T (C.embedRight x)) (v : C.sumSubmodule) :
    ((admissibleHomOfAmbient T mapLeft mapRight hL hR).toLinearMap v : D.ambient) = T v.1 := rfl
end QuasiBanachCouple
end QuasiBanachCoupleDefs

/-! ### Section 3: Interpolation functors, embedded spaces, and non-interpolation obstructions -/

section InterpolationFunctors

/-- A categorical interpolation functor `𝔉` from compatible couples to quasi-Banach spaces. -/
structure QuasiBanachInterpolationFunctor (𝕜 : Type*) [RCLike 𝕜] where
  /-- Interpolated quasi-Banach space assigned to a compatible couple. -/
  obj : QuasiBanachCouple.{u} 𝕜 → QuasiBanachObj.{u} 𝕜
  /-- Continuous linear embedding into the ambient space. -/
  embed (C : QuasiBanachCouple.{u} 𝕜) : obj C →L[𝕜] C.ambient
  /-- Injectivity of `embed C`. -/
  embed_injective (C : QuasiBanachCouple.{u} 𝕜) : Function.Injective (embed C)
  /-- Inclusion `X₀ ∩ X₁ ⊆ obj C`. -/
  inter_le_range (C : QuasiBanachCouple.{u} 𝕜) :
    C.interSubmodule ≤ LinearMap.range (embed C).toLinearMap
  /-- Inclusion `obj C ⊆ X₀ + X₁`. -/
  range_le_sum (C : QuasiBanachCouple.{u} 𝕜) :
    LinearMap.range (embed C).toLinearMap ≤ C.sumSubmodule
  /-- Boundedness of `X₀ ∩ X₁ ↪ obj C`. -/
  inter_bounded (C : QuasiBanachCouple.{u} 𝕜) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : C.interSubmodule) (x : obj C),
      embed C x = v.1 → ‖x‖ ≤ M * C.interQuasiNorm v
  /-- Boundedness of `obj C ↪ X₀ + X₁`. -/
  sum_bounded (C : QuasiBanachCouple.{u} 𝕜) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : obj C,
      C.sumQuasiNorm ⟨embed C x, range_le_sum C ⟨x, rfl⟩⟩ ≤ M * ‖x‖
  /-- Functorial action on admissible operators. -/
  map {C D : QuasiBanachCouple.{u} 𝕜} (T : QuasiBanachCouple.AdmissibleHom C D) :
    obj C →L[𝕜] obj D
  /-- Restriction property `embed D (map T x) = T (embed C x)`. -/
  embed_map {C D : QuasiBanachCouple.{u} 𝕜} (T : QuasiBanachCouple.AdmissibleHom C D)
      (x : obj C) :
    embed D (map T x) = (T.toLinearMap ⟨embed C x, range_le_sum C ⟨x, rfl⟩⟩).1

namespace QuasiBanachInterpolationFunctor
/-- Automatic preservation of identity morphisms by any interpolation functor. -/
theorem map_id {𝕜 : Type*} [RCLike 𝕜] (𝔉 : QuasiBanachInterpolationFunctor.{u} 𝕜)
    (C : QuasiBanachCouple.{u} 𝕜) :
    𝔉.map (QuasiBanachCouple.AdmissibleHom.id C) = ContinuousLinearMap.id 𝕜 (𝔉.obj C) := by
  ext x; exact 𝔉.embed_injective C (by rw [𝔉.embed_map]; rfl)

/-- Automatic preservation of composition of admissible morphisms by any interpolation functor. -/
theorem map_comp {𝕜 : Type*} [RCLike 𝕜] (𝔉 : QuasiBanachInterpolationFunctor.{u} 𝕜)
    {C D E : QuasiBanachCouple.{u} 𝕜}
    (S : QuasiBanachCouple.AdmissibleHom D E) (T : QuasiBanachCouple.AdmissibleHom C D) :
    𝔉.map (S.comp T) = (𝔉.map S).comp (𝔉.map T) := by
  ext x; apply 𝔉.embed_injective E
  rw [𝔉.embed_map, ContinuousLinearMap.comp_apply, 𝔉.embed_map]
  have hsub : (⟨𝔉.embed D (𝔉.map T x), 𝔉.range_le_sum D ⟨𝔉.map T x, rfl⟩⟩ : D.sumSubmodule) =
      T.toLinearMap ⟨𝔉.embed C x, 𝔉.range_le_sum C ⟨x, rfl⟩⟩ := Subtype.ext (𝔉.embed_map T x)
  rw [hsub]; rfl

/-- Left-endpoint projection interpolation functor `𝔉(X₀, X₁) = X₀`. -/
abbrev leftProj (𝕜 : Type*) [RCLike 𝕜] : QuasiBanachInterpolationFunctor.{u} 𝕜 where
  obj C := C.left; embed C := C.embedLeft; embed_injective C := C.embedLeft_injective
  inter_le_range _ := inf_le_left; range_le_sum _ := le_sup_left
  inter_bounded C := ⟨1, zero_le_one, fun v x hx ↦ by
    rw [one_mul, C.interQuasiNorm_def, C.interLeft_eq_iff.mpr hx]; exact le_max_left _ _⟩
  sum_bounded C := ⟨1, zero_le_one, fun x ↦
    (C.sumQuasiNorm_le_add x 0 (by simp)).trans_eq (by simp [C.right.isQuasiNormed.norm_zero])⟩
  map T := T.mapLeft; embed_map T x := (T.map_embedLeft x).symm

/-- Right-endpoint projection interpolation functor `𝔉(X₀, X₁) = X₁`. -/
abbrev rightProj (𝕜 : Type*) [RCLike 𝕜] : QuasiBanachInterpolationFunctor.{u} 𝕜 where
  obj C := C.right; embed C := C.embedRight; embed_injective C := C.embedRight_injective
  inter_le_range _ := inf_le_right; range_le_sum _ := le_sup_right
  inter_bounded C := ⟨1, zero_le_one, fun v x hx ↦ by
    rw [one_mul, C.interQuasiNorm_def, C.interRight_eq_iff.mpr hx]; exact le_max_right _ _⟩
  sum_bounded C := ⟨1, zero_le_one, fun x ↦
    (C.sumQuasiNorm_le_add 0 x (by simp)).trans_eq (by simp [C.left.isQuasiNormed.norm_zero])⟩
  map T := T.mapRight; embed_map T x := (T.map_embedRight x).symm
end QuasiBanachInterpolationFunctor

/-- A quasi-Banach space continuously and injectively embedded into a fixed Hausdorff TVS `V`. -/
structure EmbeddedQuasiBanach (𝕜 : Type*) [RCLike 𝕜] (V : Type u)
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [T2Space V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] where
  /-- Underlying bundled quasi-Banach space. -/
  obj : QuasiBanachObj.{u} 𝕜
  /-- Continuous linear embedding into `V`. -/
  embed : obj →L[𝕜] V
  /-- Injectivity of `embed`. -/
  embed_injective : Function.Injective embed

section EmbeddedSpaceAPI
variable {𝕜 : Type*} [RCLike 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]

/-- The image of an embedded quasi-Banach space as a `𝕜`-submodule of `V`. -/
def EmbeddedQuasiBanach.range (X : EmbeddedQuasiBanach.{u} 𝕜 V) : Submodule 𝕜 V :=
  LinearMap.range X.embed.toLinearMap

@[simp, grind =]
theorem EmbeddedQuasiBanach.mem_range_iff (X : EmbeddedQuasiBanach.{u} 𝕜 V) {v : V} :
    v ∈ X.range ↔ ∃ x : X.obj, X.embed x = v := Iff.rfl

/-- Form the compatible couple `(X₀, X₁)` in `V` from two embedded quasi-Banach spaces. -/
abbrev EmbeddedQuasiBanach.couple (X₀ X₁ : EmbeddedQuasiBanach.{u} 𝕜 V) :
    QuasiBanachCouple.{u} 𝕜 where
  ambient := V; left := X₀.obj; right := X₁.obj; embedLeft := X₀.embed; embedRight := X₁.embed
  embedLeft_injective := X₀.embed_injective; embedRight_injective := X₁.embed_injective

/-- Embed a Banach space `X` into `V` along a continuous injective linear map. -/
abbrev EmbeddedQuasiBanach.ofBanach {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (embed : X →L[𝕜] V) (hinj : Function.Injective embed) :
    EmbeddedQuasiBanach.{u} 𝕜 V where
  obj := QuasiBanachObj.ofBanach 𝕜 X; embed := embed; embed_injective := hinj

/-- Build an embedded quasi-Banach space in `V` from an extended `K`-quasi-norm `N : V → ℝ≥0∞`
whose finite locus `{v | N v < ⊤}` is sequentially quasi-complete and continuous at `0`. -/
noncomputable def EmbeddedQuasiBanach.ofENorm {K : ℝ} {N : V → ℝ≥0∞}
    (hN : IsExtendedQuasiNorm 𝕜 K N)
    (hcomp : ∀ u : ℕ → V, (∀ n, N (u n) < ⊤) →
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ENNReal.ofReal ε) →
      ∃ l : V, N l < ⊤ ∧ ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, N (u n - l) < ENNReal.ofReal ε)
    (hcont : ∀ U ∈ 𝓝 (0 : V), ∃ ε > 0, ∀ v : V, N v < ENNReal.ofReal ε → v ∈ U) :
    EmbeddedQuasiBanach.{u} 𝕜 V := by
  let S := enormFiniteSubmodule hN
  let instNorm : Norm S := ⟨fun x ↦ (N x.1).toReal⟩
  have hqn : @IsQuasiNorm 𝕜 S _ _ _ instNorm K := isQuasiNormFun_enormFiniteSubmodule hN
  have hlt_iff : ∀ {a : ℝ≥0∞} {ε : ℝ}, a ≠ ⊤ → 0 < ε → (a.toReal < ε ↔ a < ENNReal.ofReal ε) :=
    fun ha hε ↦ ⟨fun h ↦ by
        rw [← ENNReal.ofReal_toReal ha]; exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr h,
      fun h ↦ by
        simpa [ENNReal.toReal_ofReal hε.le] using
          (ENNReal.toReal_lt_toReal ha ENNReal.ofReal_ne_top).mpr h⟩
  have hqcomp : @IsQuasiComplete S _ instNorm := fun u hu ↦ by
    have hcauchy : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
        N ((u m).1 - (u n).1) < ENNReal.ofReal ε := by
      intro ε hε; obtain ⟨M, hM⟩ := hu ε hε
      exact ⟨M, fun m hm n hn ↦ (hlt_iff (u m - u n).2.ne hε).mp (hM m hm n hn)⟩
    obtain ⟨l, hl_fin, hl_tend⟩ := hcomp (fun n ↦ (u n).1) (fun n ↦ (u n).2) hcauchy
    refine ⟨⟨l, hl_fin⟩, hqn.quasiTendsto_iff_forall_lt.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := hl_tend ε hε
    exact ⟨M, fun n hn ↦ (hlt_iff (u n - ⟨l, hl_fin⟩).2.ne hε).mpr (hM n hn)⟩
  let obj : QuasiBanachObj.{u} 𝕜 := @QuasiBanachObj.ofQuasiNorm 𝕜 _ S _ _ instNorm K hqn hqcomp
  have hcont_sub : @Continuous obj V _ _ (fun x : obj ↦ x.1) := by
    rw [continuous_iff_continuousAt]
    intro x₀; rw [ContinuousAt, Filter.tendsto_def]; intro U hU
    have hU0 : (fun v : V ↦ v + x₀.1) ⁻¹' U ∈ 𝓝 (0 : V) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨ε, hε, hεU⟩ := hcont _ hU0
    refine Filter.mem_of_superset ((obj.isQuasiNormed.nhds_hasBasis x₀).mem_of_mem hε) fun x hx ↦ ?_
    simpa [sub_add_cancel] using hεU (x.1 - x₀.1) ((hlt_iff (x - x₀).2.ne hε).mp hx)
  exact { obj := obj, embed := ⟨S.subtype, hcont_sub⟩, embed_injective := Subtype.val_injective }

/-- The range of `EmbeddedQuasiBanach.ofENorm` is precisely `{v | N v < ⊤}`. -/
@[simp, grind =]
theorem EmbeddedQuasiBanach.ofENorm_range {K : ℝ} {N : V → ℝ≥0∞}
    (hN : IsExtendedQuasiNorm 𝕜 K N)
    (hcomp : ∀ u : ℕ → V, (∀ n, N (u n) < ⊤) →
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, N (u m - u n) < ENNReal.ofReal ε) →
      ∃ l : V, N l < ⊤ ∧ ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, N (u n - l) < ENNReal.ofReal ε)
    (hcont : ∀ U ∈ 𝓝 (0 : V), ∃ ε > 0, ∀ v : V, N v < ENNReal.ofReal ε → v ∈ U) :
    (EmbeddedQuasiBanach.ofENorm hN hcomp hcont).range = enormFiniteSubmodule hN := by
  ext v; simp only [range, LinearMap.mem_range, mem_enormFiniteSubmodule_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Categorical interpolation space `Y` from a family `𝔖` of embedded quasi-Banach spaces in `V`. -/
def IsCategoricalInterpolationSpaceFrom (𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V))
    (Y : EmbeddedQuasiBanach.{u} 𝕜 V) : Prop :=
  ∃ X₀ ∈ 𝔖, ∃ X₁ ∈ 𝔖, ∃ 𝔉 : QuasiBanachInterpolationFunctor.{u} 𝕜,
    ∃ e : 𝔉.obj (X₀.couple X₁) ≃L[𝕜] Y.obj,
      ∀ x : 𝔉.obj (X₀.couple X₁), Y.embed (e x) = 𝔉.embed (X₀.couple X₁) x

/-- Set-theoretical interpolation space `Y` of a compatible couple `C`. -/
def IsSetTheoreticalInterpolationSpace (C : QuasiBanachCouple.{u} 𝕜)
    (Y : EmbeddedQuasiBanach.{u} 𝕜 C.ambient) : Prop :=
  C.interSubmodule ≤ Y.range ∧ Y.range ≤ C.sumSubmodule ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (v : C.interSubmodule) (y : Y.obj),
      Y.embed y = v.1 → ‖y‖ ≤ M * C.interQuasiNorm v) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (y : Y.obj) (hy : Y.embed y ∈ C.sumSubmodule),
      C.sumQuasiNorm ⟨Y.embed y, hy⟩ ≤ M * ‖y‖) ∧
    ∀ T : QuasiBanachCouple.AdmissibleHom C C,
      ∃ S : Y.obj →L[𝕜] Y.obj,
        ∀ (y : Y.obj) (hy : Y.embed y ∈ C.sumSubmodule),
          Y.embed (S y) = (T.toLinearMap ⟨Y.embed y, hy⟩).1

/-- Set-theoretical interpolation space `Y` from a family `𝔖` in `V`. -/
def IsSetTheoreticalInterpolationSpaceFrom (𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V))
    (Y : EmbeddedQuasiBanach.{u} 𝕜 V) : Prop :=
  ∃ X₀ ∈ 𝔖, ∃ X₁ ∈ 𝔖, IsSetTheoreticalInterpolationSpace (X₀.couple X₁) Y

/-- Every categorical interpolation space from `𝔖` is a set-theoretical interpolation space. -/
theorem IsCategoricalInterpolationSpaceFrom.isSetTheoreticalInterpolationSpaceFrom
    {𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V)} {Y : EmbeddedQuasiBanach.{u} 𝕜 V}
    (h : IsCategoricalInterpolationSpaceFrom 𝔖 Y) :
    IsSetTheoreticalInterpolationSpaceFrom 𝔖 Y := by
  obtain ⟨X₀, hX₀, X₁, hX₁, 𝔉, e, he⟩ := h
  have hrange : LinearMap.range (𝔉.embed (X₀.couple X₁)).toLinearMap = Y.range := by
    ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, (he x).trans hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨e.symm y,
        ((he (e.symm y)).symm.trans (congrArg Y.embed (e.apply_symm_apply y))).trans hy⟩⟩
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := 𝔉.inter_bounded (X₀.couple X₁)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := 𝔉.sum_bounded (X₀.couple X₁)
  obtain ⟨A, hA_pos, hA⟩ := (𝔉.obj (X₀.couple X₁)).isQuasiNormed.exists_pos_hasQuasiOpBound
    Y.obj.isQuasiNormed e.toContinuousLinearMap
  obtain ⟨B, hB_pos, hB⟩ := Y.obj.isQuasiNormed.exists_pos_hasQuasiOpBound
    (𝔉.obj (X₀.couple X₁)).isQuasiNormed e.symm.toContinuousLinearMap
  rw [hasQuasiOpBound_iff] at hA hB
  refine ⟨X₀, hX₀, X₁, hX₁, hrange ▸ 𝔉.inter_le_range (X₀.couple X₁),
    hrange ▸ 𝔉.range_le_sum (X₀.couple X₁),
    ⟨A * M₁, mul_nonneg hA_pos.le hM₁_nn, fun v y hy ↦ ?_⟩,
    ⟨M₂ * B, mul_nonneg hM₂_nn hB_pos.le, fun y hy ↦ ?_⟩, fun T ↦ ?_⟩
  · have hxe : 𝔉.embed (X₀.couple X₁) (e.symm y) = v.1 :=
      ((he (e.symm y)).symm.trans (by rw [e.apply_symm_apply])).trans hy
    calc ‖y‖ = ‖e (e.symm y)‖ := by rw [e.apply_symm_apply]
      _ ≤ A * ‖e.symm y‖ := hA.2 (e.symm y)
      _ ≤ A * (M₁ * (X₀.couple X₁).interQuasiNorm v) :=
          mul_le_mul_of_nonneg_left (hM₁ v _ hxe) hA_pos.le
      _ = (A * M₁) * (X₀.couple X₁).interQuasiNorm v := (mul_assoc _ _ _).symm
  · have hye : 𝔉.embed (X₀.couple X₁) (e.symm y) = Y.embed y :=
      (he (e.symm y)).symm.trans (by rw [e.apply_symm_apply])
    calc (X₀.couple X₁).sumQuasiNorm ⟨Y.embed y, hy⟩
        = (X₀.couple X₁).sumQuasiNorm
            ⟨𝔉.embed (X₀.couple X₁) (e.symm y),
              𝔉.range_le_sum (X₀.couple X₁) ⟨e.symm y, rfl⟩⟩ := by
          congr 1; exact Subtype.ext hye.symm
      _ ≤ M₂ * ‖e.symm y‖ := hM₂ (e.symm y)
      _ ≤ M₂ * (B * ‖y‖) := mul_le_mul_of_nonneg_left (hB.2 y) hM₂_nn
      _ = (M₂ * B) * ‖y‖ := (mul_assoc _ _ _).symm
  · refine ⟨(e.toContinuousLinearMap.comp (𝔉.map T)).comp e.symm.toContinuousLinearMap,
      fun y hy ↦ ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [he, 𝔉.embed_map]
    have hye : 𝔉.embed (X₀.couple X₁) (e.symm y) = Y.embed y :=
      (he (e.symm y)).symm.trans (by rw [e.apply_symm_apply])
    exact congrArg (fun z : (X₀.couple X₁).sumSubmodule ↦ (T.toLinearMap z).1) (Subtype.ext hye)

/-- Obstruction for a single couple: an admissible endomorphism sending some `y ∈ Y` outside `Y`
rules out `IsSetTheoreticalInterpolationSpace C Y`. -/
theorem not_isSetTheoreticalInterpolationSpace_of_exists_admissible_not_mem
    {C : QuasiBanachCouple.{u} 𝕜} {Y : EmbeddedQuasiBanach.{u} 𝕜 C.ambient}
    (T : QuasiBanachCouple.AdmissibleHom C C) {y : Y.obj} (hy : Y.embed y ∈ C.sumSubmodule)
    (hnot : (T.toLinearMap ⟨Y.embed y, hy⟩ : C.ambient) ∉ Y.range) :
    ¬ IsSetTheoreticalInterpolationSpace C Y := fun hY ↦
  let ⟨S, hS⟩ := hY.2.2.2.2 T; hnot ⟨S y, hS y hy⟩

/-- Strongest range-level non-interpolation obstruction from an ambient operator `T : V →ₗ[𝕜] V`. -/
theorem not_exists_interpolationFunctor_range_eq_of_operator
    {𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V)} {Y : EmbeddedQuasiBanach.{u} 𝕜 V}
    (T : V →ₗ[𝕜] V)
    (h𝔖 : ∀ X ∈ 𝔖, ∃ S : X.obj →L[𝕜] X.obj, ∀ x : X.obj, X.embed (S x) = T (X.embed x))
    {y : Y.obj} (hy : T (Y.embed y) ∉ Y.range) :
    ¬ ∃ X₀ ∈ 𝔖, ∃ X₁ ∈ 𝔖, ∃ 𝔉 : QuasiBanachInterpolationFunctor.{u} 𝕜,
        LinearMap.range (𝔉.embed (X₀.couple X₁)).toLinearMap = Y.range := by
  rintro ⟨X₀, hX₀, X₁, hX₁, 𝔉, hrange⟩
  obtain ⟨S₀, hS₀⟩ := h𝔖 X₀ hX₀; obtain ⟨S₁, hS₁⟩ := h𝔖 X₁ hX₁
  let T_adm := QuasiBanachCouple.admissibleHomOfAmbient (C := X₀.couple X₁) (D := X₀.couple X₁)
    T S₀ S₁ hS₀ hS₁
  obtain ⟨z, hz⟩ : Y.embed y ∈ LinearMap.range (𝔉.embed (X₀.couple X₁)).toLinearMap := by
    rw [hrange]; exact ⟨y, rfl⟩
  have himg : 𝔉.embed (X₀.couple X₁) (𝔉.map T_adm z) = T (Y.embed y) := by
    rw [𝔉.embed_map T_adm z]; exact congrArg T hz
  exact hy (hrange ▸ ⟨𝔉.map T_adm z, himg⟩)

/-- Universal categorical non-interpolation obstruction from an ambient operator `T : V →ₗ[𝕜] V`. -/
theorem not_isCategoricalInterpolationSpaceFrom_of_operator
    {𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V)} {Y : EmbeddedQuasiBanach.{u} 𝕜 V}
    (T : V →ₗ[𝕜] V)
    (h𝔖 : ∀ X ∈ 𝔖, ∃ S : X.obj →L[𝕜] X.obj, ∀ x : X.obj, X.embed (S x) = T (X.embed x))
    {y : Y.obj} (hy : T (Y.embed y) ∉ Y.range) :
    ¬ IsCategoricalInterpolationSpaceFrom 𝔖 Y := by
  rintro ⟨X₀, hX₀, X₁, hX₁, 𝔉, e, he⟩
  refine not_exists_interpolationFunctor_range_eq_of_operator T h𝔖 hy ⟨X₀, hX₀, X₁, hX₁, 𝔉, ?_⟩
  ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, (he x).trans hx⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w,
      ((he (e.symm w)).symm.trans (congrArg Y.embed (e.apply_symm_apply w))).trans hw⟩⟩

/-- Universal set-theoretical non-interpolation obstruction from `T : V →ₗ[𝕜] V`. -/
theorem not_isSetTheoreticalInterpolationSpaceFrom_of_operator
    {𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V)} {Y : EmbeddedQuasiBanach.{u} 𝕜 V}
    (T : V →ₗ[𝕜] V)
    (h𝔖 : ∀ X ∈ 𝔖, ∃ S : X.obj →L[𝕜] X.obj, ∀ x : X.obj, X.embed (S x) = T (X.embed x))
    {y : Y.obj} (hy : T (Y.embed y) ∉ Y.range) :
    ¬ IsSetTheoreticalInterpolationSpaceFrom 𝔖 Y := by
  rintro ⟨X₀, hX₀, X₁, hX₁, hY⟩
  obtain ⟨S₀, hS₀⟩ := h𝔖 X₀ hX₀; obtain ⟨S₁, hS₁⟩ := h𝔖 X₁ hX₁
  let T_adm := QuasiBanachCouple.admissibleHomOfAmbient (C := X₀.couple X₁) (D := X₀.couple X₁)
    T S₀ S₁ hS₀ hS₁
  exact not_isSetTheoreticalInterpolationSpace_of_exists_admissible_not_mem T_adm
    (hY.2.1 ⟨y, rfl⟩) hy hY

/-- Positive witness: every `X ∈ 𝔖` is a categorical interpolation space from `𝔖`. -/
theorem EmbeddedQuasiBanach.isCategoricalInterpolationSpaceFrom_of_mem
    {𝔖 : Set (EmbeddedQuasiBanach.{u} 𝕜 V)} {X : EmbeddedQuasiBanach.{u} 𝕜 V} (hX : X ∈ 𝔖) :
    IsCategoricalInterpolationSpaceFrom 𝔖 X :=
  ⟨X, hX, X, hX, QuasiBanachInterpolationFunctor.leftProj 𝕜,
    ContinuousLinearEquiv.refl 𝕜 X.obj, fun _ ↦ rfl⟩

/-- Concrete positive witness on `ℂ`: `ℂ` is a categorical interpolation space from `{ℂ}`. -/
theorem isCategoricalInterpolationSpaceFrom_complex_self :
    let C0 : EmbeddedQuasiBanach.{0} ℂ ℂ :=
      EmbeddedQuasiBanach.ofBanach (ContinuousLinearMap.id ℂ ℂ) Function.injective_id
    IsCategoricalInterpolationSpaceFrom ({C0} : Set (EmbeddedQuasiBanach.{0} ℂ ℂ)) C0 :=
  EmbeddedQuasiBanach.isCategoricalInterpolationSpaceFrom_of_mem rfl

/-- Concrete negative witness in `ℂ × ℂ`: the diagonal `Δ = {(z, z)}` lies between `X₀ ∩ X₁` and
`X₀ + X₁` for the coordinate axes `X₀ = ℂ × {0}` and `X₁ = {0} × ℂ`, yet is neither a categorical
nor a set-theoretical interpolation space from `{X₀, X₁}`. -/
theorem not_interpolation_diag_from_axes :
    let X₀ : EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ) :=
      EmbeddedQuasiBanach.ofBanach (ContinuousLinearMap.inl ℂ ℂ ℂ)
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    let X₁ : EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ) :=
      EmbeddedQuasiBanach.ofBanach (ContinuousLinearMap.inr ℂ ℂ ℂ)
        (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    let Y : EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ) :=
      EmbeddedQuasiBanach.ofBanach
        ((ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    ¬ IsCategoricalInterpolationSpaceFrom ({X₀, X₁} : Set (EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ))) Y ∧
      ¬ IsSetTheoreticalInterpolationSpaceFrom
          ({X₀, X₁} : Set (EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ))) Y := by
  intro X₀ X₁ Y
  let T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) := (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hS : ∀ X ∈ ({X₀, X₁} : Set (EmbeddedQuasiBanach.{0} ℂ (ℂ × ℂ))),
      ∃ S : X.obj →L[ℂ] X.obj, ∀ x : X.obj, X.embed (S x) = T (X.embed x) := by
    rintro X (rfl | rfl)
    · exact ⟨ContinuousLinearMap.id ℂ ℂ, fun _ ↦ rfl⟩
    · exact ⟨0, fun _ ↦ rfl⟩
  have hnot : T (Y.embed (1 : ℂ)) ∉ Y.range := by
    rintro ⟨z, hz⟩
    have h1 : z = 1 := (Prod.ext_iff.mp hz).1
    have h2 : z = 0 := (Prod.ext_iff.mp hz).2
    exact one_ne_zero (h1.symm.trans h2)
  exact ⟨not_isCategoricalInterpolationSpaceFrom_of_operator T hS hnot,
    not_isSetTheoreticalInterpolationSpaceFrom_of_operator T hS hnot⟩
end EmbeddedSpaceAPI
end InterpolationFunctors

/-! ### Section 4: Banach function norms and Kunstmann's structured Banach spaces -/

section BanachFunctionNorms
/-- A Banach function norm `ρ` on `(Ω, μ)`: an extended nonnegative functional vanishing at `0`
that is faithful, positively homogeneous, subadditive, and monotone on a.e. measurable functions. -/
structure BanachFunctionNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Underlying extended functional. -/
  toFun : (Ω → ℝ≥0∞) → ℝ≥0∞
  /-- Value at `0`. -/
  map_zero : toFun 0 = 0
  /-- Faithfulness on a.e. measurable functions. -/
  eq_zero_iff : ∀ {f : Ω → ℝ≥0∞}, AEMeasurable f μ → (toFun f = 0 ↔ f =ᵐ[μ] 0)
  /-- Positive homogeneity for `c : ℝ≥0`. -/
  smul : ∀ (c : ℝ≥0) {f : Ω → ℝ≥0∞}, AEMeasurable f μ →
    toFun (fun ω ↦ (c : ℝ≥0∞) * f ω) = (c : ℝ≥0∞) * toFun f
  /-- Subadditivity on a.e. measurable functions. -/
  add_le : ∀ {f g : Ω → ℝ≥0∞}, AEMeasurable f μ → AEMeasurable g μ →
    toFun (f + g) ≤ toFun f + toFun g
  /-- Monotonicity for `f ≤ᵐ[μ] g`. -/
  mono : ∀ {f g : Ω → ℝ≥0∞}, AEMeasurable f μ → f ≤ᵐ[μ] g → toFun f ≤ toFun g

/-- Function coercion for `BanachFunctionNorm`. -/
instance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    CoeFun (BanachFunctionNorm μ) (fun _ ↦ (Ω → ℝ≥0∞) → ℝ≥0∞) := ⟨BanachFunctionNorm.toFun⟩

/-- Congruence under a.e. equality for a Banach function norm. -/
theorem BanachFunctionNorm.congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : BanachFunctionNorm μ) {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : f =ᵐ[μ] g) : ρ f = ρ g := le_antisymm (ρ.mono hf hfg.le) (ρ.mono hg hfg.symm.le)

/-- The Lebesgue `L^p(μ)` norm (`1 ≤ p ≤ ∞`) as a `BanachFunctionNorm μ`. -/
noncomputable def BanachFunctionNorm.lp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : BanachFunctionNorm μ where
  toFun f := eLpNorm f p μ
  map_zero := eLpNorm_zero
  eq_zero_iff _ := eLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp.out).ne'
  smul _ _ hf := eLpNorm_const_mul_ennreal hf.aestronglyMeasurable
  add_le _ _ := eLpNorm_add_le hp.out
  mono hf h := eLpNorm_mono_eNorm_ae hf.aestronglyMeasurable
    (h.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)

@[simp, grind =]
theorem BanachFunctionNorm.lp_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Ω → ℝ≥0∞) :
    BanachFunctionNorm.lp μ p f = eLpNorm f p μ := rfl

/-- The mixed-norm `L^q(ν₁; L^p(ν₂))` functional (`1 ≤ q, p ≤ ∞`, `ν₂` s-finite) as a
`BanachFunctionNorm (ν₁.prod ν₂)`. -/
noncomputable def BanachFunctionNorm.mixedLp {β₁ β₂ : Type*}
    [MeasurableSpace β₁] [MeasurableSpace β₂] (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SFinite ν₂]
    (q p : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)] :
    BanachFunctionNorm (ν₁.prod ν₂) where
  toFun f := eProdLpNorm f q p ν₁ ν₂
  map_zero := eProdLpNorm_zero q p ν₁ ν₂
  eq_zero_iff hf := eProdLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hq.out).ne'
    (lt_of_lt_of_le zero_lt_one hp.out).ne' hf.aestronglyMeasurable
  smul c _ hf := eProdLpNorm_const_smul_ennreal (c : ℝ≥0∞) hf
  add_le {f g} hf hg := by
    have hfg : AEStronglyMeasurable (f + g) (ν₁.prod ν₂) := (hf.add hg).aestronglyMeasurable
    rw [eProdLpNorm_def, eProdLpNorm_def, eProdLpNorm_def]
    refine (eLpNorm_mono_eNorm hfg.eLpNorm_prod_right fun x ↦ ?_).trans (eLpNorm_add_le hq.out)
    change eLpNorm ((fun y ↦ f (x, y)) + fun y ↦ g (x, y)) p ν₂ ≤
      eLpNorm (fun y ↦ f (x, y)) p ν₂ + eLpNorm (fun y ↦ g (x, y)) p ν₂
    exact eLpNorm_add_le hp.out
  mono hf h := eProdLpNorm_mono_enorm_ae hf.aestronglyMeasurable
    (h.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)

@[simp, grind =]
theorem BanachFunctionNorm.mixedLp_apply {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) [SFinite ν₂] (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (f : β₁ × β₂ → ℝ≥0∞) :
    BanachFunctionNorm.mixedLp ν₁ ν₂ q p f = eProdLpNorm f q p ν₁ ν₂ := rfl

/-- Kunstmann's structured Banach space `𝒳 = (X, J, E)` over `(Ω, μ)`. -/
structure StructuredBanachSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Banach function norm over `(Ω, μ)`. -/
  bfNorm : BanachFunctionNorm μ
  /-- Isometric linear embedding `J : X → Ω → ℂ`. -/
  embed : X →ₗ[ℂ] (Ω → ℂ)
  /-- Measurability of `embed x`. -/
  aestronglyMeasurable_embed : ∀ x : X, AEStronglyMeasurable (embed x) μ
  /-- Isometry `bfNorm (‖embed x ·‖ₑ) = ‖x‖ₑ`. -/
  isometry_embed : ∀ x : X, bfNorm (fun ω ↦ ‖embed x ω‖ₑ) = ‖x‖ₑ
end BanachFunctionNorms
end NormedSpace
end

public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal
namespace NormedSpace
private noncomputable def lpLinearRep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) : Lp ℂ p μ →ₗ[ℂ] (Ω → ℂ) :=
  let B := Module.Basis.ofVectorSpace ℂ (Lp ℂ p μ)
  B.constr ℂ (fun i ↦ ((B i : Lp ℂ p μ) : Ω → ℂ))

private lemma lpLinearRep_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) (f : Lp ℂ p μ) :
    lpLinearRep μ p f =ᵐ[μ] (f : Ω → ℂ) := by
  let B := Module.Basis.ofVectorSpace ℂ (Lp ℂ p μ)
  have hrepr : (B.repr f).sum (fun i c ↦ c • B i) = f := B.linearCombination_repr f
  have hJsum : lpLinearRep μ p f =
      ∑ i ∈ (B.repr f).support, (B.repr f i) • ((B i : Lp ℂ p μ) : Ω → ℂ) := by
    conv_lhs => rw [← hrepr]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul]; exact congrArg ((B.repr f i) • ·) (B.constr_basis ℂ _ i)
  have hfsum : (f : Ω → ℂ) =ᵐ[μ]
      ∑ i ∈ (B.repr f).support, (B.repr f i) • ((B i : Lp ℂ p μ) : Ω → ℂ) := by
    conv_lhs => rw [← hrepr]
    rw [Finsupp.sum]
    exact (Lp.coeFn_finsetSum _ _).trans <|
      eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul (B.repr f i) (B i)
  exact (Filter.EventuallyEq.of_eq hJsum).trans hfsum.symm

/-- Canonical structured Banach space structure on `Lp ℂ p μ` (`1 ≤ p ≤ ∞`). -/
noncomputable def StructuredBanachSpace.ofLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] : StructuredBanachSpace (Lp ℂ p μ) μ where
  bfNorm := BanachFunctionNorm.lp μ p
  embed := lpLinearRep μ p
  aestronglyMeasurable_embed f := (Lp.aestronglyMeasurable f).congr (lpLinearRep_ae_eq μ p f).symm
  isometry_embed f := by
    rw [BanachFunctionNorm.lp_apply,
      eLpNorm_congr_ae (g := fun ω ↦ ‖(f : Ω → ℂ) ω‖ₑ)
        ((lpLinearRep_ae_eq μ p f).mono fun ω hω ↦ by simp [hω]),
      eLpNorm_eNorm _ (Lp.aestronglyMeasurable f), Lp.eNorm_def]

/-- Defining formula for `(StructuredBanachSpace.ofLp μ p).bfNorm`. -/
@[simp, grind =]
theorem StructuredBanachSpace.ofLp_bfNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (StructuredBanachSpace.ofLp μ p).bfNorm = BanachFunctionNorm.lp μ p := by rfl

/-- Almost-everywhere equality `(StructuredBanachSpace.ofLp μ p).embed f =ᵐ[μ] f`. -/
theorem StructuredBanachSpace.ofLp_embed_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    (StructuredBanachSpace.ofLp μ p).embed f =ᵐ[μ] (f : Ω → ℂ) :=
  lpLinearRep_ae_eq μ p f

/-- Concrete structured Banach space witness on `L^2(ℝ; ℂ)` with Lebesgue measure. -/
noncomputable def StructuredBanachSpace.ofLpRealTwo :
    StructuredBanachSpace (Lp ℂ 2 (volume : Measure ℝ)) (volume : Measure ℝ) :=
  StructuredBanachSpace.ofLp (volume : Measure ℝ) 2
end NormedSpace
end

@[expose] public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal
namespace NormedSpace

/-! ### Section 5: `ℓ^q`-boundedness, `ℓ^q`-interpolation, and Kunstmann's theorem -/

section EllQInterpolation
private lemma aemeasurable_eLpNorm_count_weighted {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → Ω → ℝ≥0∞} (hg : ∀ j, AEMeasurable (g j) μ) (q : ℝ≥0∞) :
    AEMeasurable (fun ω ↦ eLpNorm (fun j : ι ↦ g j ω) q Measure.count) μ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 : (fun ω ↦ eLpNorm (fun j : ι ↦ g j ω) 0 Measure.count) = 0 := by
      ext ω; exact eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable
    rw [h0]; exact aemeasurable_const
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · have htop : (fun ω ↦ eLpNorm (fun j : ι ↦ g j ω) ⊤ Measure.count) =
        fun ω ↦ ⨆ j : ι, g j ω := by
      ext ω
      rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      simp only [eNorm_eq_self]
      refine le_antisymm
        (essSup_le_of_ae_le _ (Eventually.of_forall fun j ↦ le_iSup (fun j ↦ g j ω) j))
        (iSup_le fun j ↦ by_contra fun hlt ↦ ?_)
      push Not at hlt
      have hae := ae_iff.mp (ENNReal.ae_le_essSup (μ := Measure.count) fun k ↦ g k ω)
      have hsub : ({j} : Set ι) ⊆ {k | ¬ g k ω ≤ essSup (fun k ↦ g k ω) Measure.count} :=
        Set.singleton_subset_iff.mpr hlt.not_ge
      exact (ne_of_gt (lt_of_lt_of_le (by simp) (measure_mono hsub))) hae
    rw [htop]; exact AEMeasurable.iSup hg
  · have hfin : (fun ω ↦ eLpNorm (fun j : ι ↦ g j ω) q Measure.count) =
        fun ω ↦ (⨆ s : Finset ι, (∑ j ∈ s, fun x ↦ g j x ^ q.toReal) ω) ^ q.toReal⁻¹ := by
      ext ω
      rw [eLpNorm_eq_eLpNorm' hq0 hqtop Measurable.of_discrete.aestronglyMeasurable, eLpNorm']
      simp only [eNorm_eq_self, one_div, lintegral_count, tsum_eq_iSup_sum, Finset.sum_apply]
    rw [hfin]
    exact (AEMeasurable.iSup fun s : Finset ι ↦
      Finset.aemeasurable_sum s fun j _ ↦ (hg j).pow_const q.toReal).pow_const q.toReal⁻¹

private lemma eLpNorm_comp_equiv_count {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (e : α ≃ β) (h : β → ℝ≥0∞) (q : ℝ≥0∞) :
    eLpNorm (h ∘ e) q Measure.count = eLpNorm h q Measure.count := by
  refine eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable
    ⟨Measurable.of_discrete, ?_⟩
  ext s _
  have hpre : e ⁻¹' s = e.symm '' s := by ext x; simp
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete,
    hpre, e.symm.injective.encard_image]

private lemma eLpNorm_single_zero_count {ι : Type*} [Zero ι] [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (a : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm (fun k : ι ↦ if k = 0 then a else 0) q Measure.count = a := by
  have hind : (fun k : ι ↦ if k = 0 then a else 0) = ({0} : Set ι).indicator (fun _ ↦ a) := by
    ext k; simp [Set.indicator]
  rw [hind, eLpNorm_indicator_const' MeasurableSet.of_discrete.nullMeasurableSet (by simp) hq]
  simp

private lemma bfNorm_ellQ_zero {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    (𝒳 : StructuredBanachSpace X μ) (w : ℤ → ℝ≥0∞) (q : ℝ≥0∞) :
    𝒳.bfNorm (fun _ ↦ eLpNorm (fun j : ℤ ↦ w j * ‖(0 : ℂ)‖ₑ) q Measure.count) = 0 := by
  have hfun : (fun _ : Ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖(0 : ℂ)‖ₑ) q Measure.count) = 0 := by
    ext _; simp
  rw [hfun, 𝒳.bfNorm.map_zero]

private lemma bfNorm_ellQ_smul {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    (𝒳 : StructuredBanachSpace X μ) {q : ℝ≥0∞} (hq : 0 < q)
    (a : ℂ) (w : ℤ → ℝ≥0∞) (g : ℤ → X) :
    𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (a • g j) ω‖ₑ) q Measure.count) =
      ‖a‖ₑ * 𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (g j) ω‖ₑ) q Measure.count) := by
  have hfun : (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (a • g j) ω‖ₑ) q Measure.count) =
      fun ω ↦ (‖a‖₊ : ℝ≥0∞) * eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (g j) ω‖ₑ) q Measure.count := by
    ext ω
    have hmul : (fun j : ℤ ↦ w j * ‖𝒳.embed (a • g j) ω‖ₑ) =
        fun j : ℤ ↦ ‖a‖ₑ * (w j * ‖𝒳.embed (g j) ω‖ₑ) := by
      ext j; rw [map_smul, Pi.smul_apply, eNorm_smul]; ring
    rw [hmul, eLpNorm_const_mul_ennreal_of_pos hq, eNorm_eq_nnNorm]
  have hae : AEMeasurable
      (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (g j) ω‖ₑ) q Measure.count) μ :=
    aemeasurable_eLpNorm_count_weighted
      (fun j ↦ aemeasurable_const.mul (𝒳.aestronglyMeasurable_embed (g j)).eNorm) q
  rw [hfun, 𝒳.bfNorm.smul ‖a‖₊ hae, eNorm_eq_nnNorm]

private lemma bfNorm_ellQ_add_le {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    (𝒳 : StructuredBanachSpace X μ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (w : ℤ → ℝ≥0∞) (f g : ℤ → X) :
    𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (f j + g j) ω‖ₑ) q Measure.count) ≤
      𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (f j) ω‖ₑ) q Measure.count) +
      𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (g j) ω‖ₑ) q Measure.count) := by
  have hae : ∀ h : ℤ → X, AEMeasurable
      (fun ω ↦ eLpNorm (fun j : ℤ ↦ w j * ‖𝒳.embed (h j) ω‖ₑ) q Measure.count) μ := fun h ↦
    aemeasurable_eLpNorm_count_weighted
      (fun j ↦ aemeasurable_const.mul (𝒳.aestronglyMeasurable_embed (h j)).eNorm) q
  refine (𝒳.bfNorm.mono (hae (fun j ↦ f j + g j)) (Eventually.of_forall fun ω ↦ ?_)).trans
    (𝒳.bfNorm.add_le (hae f) (hae g))
  refine (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ ?_).trans
    (eLpNorm_add_le hq)
  simp only [eNorm_eq_self, map_add, Pi.add_apply]
  exact (mul_le_mul_right (eNorm_add_le _ _) (w j)).trans_eq (mul_add _ _ _)

section EllQBoundedDefs
variable {X Y Z ΩX ΩY ΩZ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
  {μX : Measure ΩX} {μY : Measure ΩY} {μZ : Measure ΩZ}

/-- Quantitative `ℓ^q`-boundedness with constant `C : ℝ≥0` of `S : X →L[ℂ] Y`. -/
def IsEllQBoundedWith (𝒳 : StructuredBanachSpace X μX) (𝒴 : StructuredBanachSpace Y μY)
    (q : ℝ≥0∞) (S : X →L[ℂ] Y) (C : ℝ≥0) : Prop :=
  ∀ f : ℕ → X,
    𝒴.bfNorm (fun ω ↦ eLpNorm (fun k : ℕ ↦ ‖𝒴.embed (S (f k)) ω‖ₑ) q Measure.count) ≤
      (C : ℝ≥0∞) *
        𝒳.bfNorm (fun ω ↦ eLpNorm (fun k : ℕ ↦ ‖𝒳.embed (f k) ω‖ₑ) q Measure.count)

/-- Qualitative `ℓ^q`-boundedness of `S : X →L[ℂ] Y` between structured Banach spaces `𝒳, 𝒴`. -/
def IsEllQBounded (𝒳 : StructuredBanachSpace X μX) (𝒴 : StructuredBanachSpace Y μY)
    (q : ℝ≥0∞) (S : X →L[ℂ] Y) : Prop := ∃ C : ℝ≥0, IsEllQBoundedWith 𝒳 𝒴 q S C

@[simp, grind =]
theorem isEllQBounded_iff (𝒳 : StructuredBanachSpace X μX) (𝒴 : StructuredBanachSpace Y μY)
    (q : ℝ≥0∞) (S : X →L[ℂ] Y) :
    IsEllQBounded 𝒳 𝒴 q S ↔ ∃ C : ℝ≥0, IsEllQBoundedWith 𝒳 𝒴 q S C := Iff.rfl

/-- The identity operator is `ℓ^q`-bounded with constant `1`. -/
theorem IsEllQBoundedWith.id (𝒳 : StructuredBanachSpace X μX) (q : ℝ≥0∞) :
    IsEllQBoundedWith 𝒳 𝒳 q (ContinuousLinearMap.id ℂ X) 1 := fun _ ↦ by simp

/-- The identity operator is `ℓ^q`-bounded. -/
theorem IsEllQBounded.id (𝒳 : StructuredBanachSpace X μX) (q : ℝ≥0∞) :
    IsEllQBounded 𝒳 𝒳 q (ContinuousLinearMap.id ℂ X) := ⟨1, .id 𝒳 q⟩

/-- Composition of `ℓ^q`-bounded operators is `ℓ^q`-bounded with the product of constants. -/
theorem IsEllQBoundedWith.comp {𝒳 : StructuredBanachSpace X μX} {𝒴 : StructuredBanachSpace Y μY}
    {𝒵 : StructuredBanachSpace Z μZ} {q : ℝ≥0∞} {T : Y →L[ℂ] Z} {S : X →L[ℂ] Y}
    {CT CS : ℝ≥0} (hT : IsEllQBoundedWith 𝒴 𝒵 q T CT) (hS : IsEllQBoundedWith 𝒳 𝒴 q S CS) :
    IsEllQBoundedWith 𝒳 𝒵 q (T.comp S) (CT * CS) := fun f ↦
  (hT (fun k ↦ S (f k))).trans <|
    (mul_le_mul_right (hS f) (CT : ℝ≥0∞)).trans_eq (by rw [ENNReal.coe_mul, mul_assoc])

/-- For `q ≠ 0`, an `ℓ^q`-bounded operator with constant `C` satisfies `‖S x‖ₑ ≤ C * ‖x‖ₑ`. -/
theorem IsEllQBoundedWith.enorm_le {𝒳 : StructuredBanachSpace X μX}
    {𝒴 : StructuredBanachSpace Y μY} {q : ℝ≥0∞} (hq : q ≠ 0) {S : X →L[ℂ] Y} {C : ℝ≥0}
    (hS : IsEllQBoundedWith 𝒳 𝒴 q S C) (x : X) : ‖S x‖ₑ ≤ (C : ℝ≥0∞) * ‖x‖ₑ := by
  have hspec := hS (fun k : ℕ ↦ if k = 0 then x else 0)
  have hY : (fun ω ↦ eLpNorm (fun k : ℕ ↦ ‖𝒴.embed (S (if k = 0 then x else 0)) ω‖ₑ) q
      Measure.count) = fun ω ↦ ‖𝒴.embed (S x) ω‖ₑ := by
    ext ω
    have hfun : (fun k : ℕ ↦ ‖𝒴.embed (S (if k = 0 then x else 0)) ω‖ₑ) =
        fun k : ℕ ↦ if k = 0 then ‖𝒴.embed (S x) ω‖ₑ else 0 := by ext k; split_ifs <;> simp
    rw [hfun, eLpNorm_single_zero_count (ι := ℕ) _ hq]
  have hX : (fun ω ↦ eLpNorm (fun k : ℕ ↦ ‖𝒳.embed (if k = 0 then x else 0) ω‖ₑ) q
      Measure.count) = fun ω ↦ ‖𝒳.embed x ω‖ₑ := by
    ext ω
    have hfun : (fun k : ℕ ↦ ‖𝒳.embed (if k = 0 then x else 0) ω‖ₑ) =
        fun k : ℕ ↦ if k = 0 then ‖𝒳.embed x ω‖ₑ else 0 := by ext k; split_ifs <;> simp
    rw [hfun, eLpNorm_single_zero_count (ι := ℕ) _ hq]
  rwa [hY, hX, 𝒴.isometry_embed, 𝒳.isometry_embed] at hspec

/-- Weighted `ℤ`-indexed form of `IsEllQBoundedWith` via `ℕ ≃ ℤ` and `ℂ`-linearity. -/
theorem IsEllQBoundedWith.weighted_int {𝒳 : StructuredBanachSpace X μX}
    {𝒴 : StructuredBanachSpace Y μY} {q : ℝ≥0∞} {S : X →L[ℂ] Y} {C : ℝ≥0}
    (hS : IsEllQBoundedWith 𝒳 𝒴 q S C) (w : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j) (f : ℤ → X) :
    𝒴.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒴.embed (S (f j)) ω‖ₑ)
        q Measure.count) ≤
      (C : ℝ≥0∞) *
        𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒳.embed (f j) ω‖ₑ)
          q Measure.count) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hspec := hS (fun k : ℕ ↦ ((w (e k) : ℝ) : ℂ) • f (e k))
  have hL : (fun ω ↦ eLpNorm (fun k : ℕ ↦
        ‖𝒴.embed (S (((w (e k) : ℝ) : ℂ) • f (e k))) ω‖ₑ) q Measure.count) =
      fun ω ↦ eLpNorm (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒴.embed (S (f j)) ω‖ₑ)
        q Measure.count := by
    ext ω
    have hcomp : (fun k : ℕ ↦ ‖𝒴.embed (S (((w (e k) : ℝ) : ℂ) • f (e k))) ω‖ₑ) =
        (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒴.embed (S (f j)) ω‖ₑ) ∘ e := by
      ext k; rw [comp_apply, map_smul, map_smul, Pi.smul_apply, eNorm_smul, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (hw (e k))]
    rw [hcomp, eLpNorm_comp_equiv_count e _ q]
  have hR : (fun ω ↦ eLpNorm (fun k : ℕ ↦
        ‖𝒳.embed (((w (e k) : ℝ) : ℂ) • f (e k)) ω‖ₑ) q Measure.count) =
      fun ω ↦ eLpNorm (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒳.embed (f j) ω‖ₑ)
        q Measure.count := by
    ext ω
    have hcomp : (fun k : ℕ ↦ ‖𝒳.embed (((w (e k) : ℝ) : ℂ) • f (e k)) ω‖ₑ) =
        (fun j : ℤ ↦ ENNReal.ofReal (w j) * ‖𝒳.embed (f j) ω‖ₑ) ∘ e := by
      ext k; rw [comp_apply, map_smul, Pi.smul_apply, eNorm_smul, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (hw (e k))]
    rw [hcomp, eLpNorm_comp_equiv_count e _ q]
  rwa [hL, hR] at hspec
end EllQBoundedDefs

section KunstmannInterpolation
variable {X₀ X₁ V Y₀ Y₁ W ΩX₀ ΩX₁ ΩY₀ ΩY₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [MeasurableSpace ΩX₀] [MeasurableSpace ΩX₁] [MeasurableSpace ΩY₀] [MeasurableSpace ΩY₁]
  {μX₀ : Measure ΩX₀} {μX₁ : Measure ΩX₁} {μY₀ : Measure ΩY₀} {μY₁ : Measure ΩY₁}

section SingleCouple
variable (𝒳₀ : StructuredBanachSpace X₀ μX₀) (𝒳₁ : StructuredBanachSpace X₁ μX₁)
  (C : TauCeti.CompatibleCouple ℂ X₀ X₁ V) (θ : ℝ)

/-- Extended `ℓ^q`-interpolation norm of `v : C.SumSpace` for structured couple `(𝒳₀, 𝒳₁)`. -/
noncomputable def ellQInterpENorm (q : ℝ≥0∞) (v : C.SumSpace) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ f : ℤ → C.inter,
    HasSum (fun j : ℤ ↦ C.fstToSum (C.interFst (f j))) v ∧
    r = 𝒳₀.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-θ * (j : ℝ))) * ‖𝒳₀.embed (C.interFst (f j)) ω‖ₑ)
        q Measure.count) +
      𝒳₁.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦
          ENNReal.ofReal ((2 : ℝ) ^ ((1 - θ) * (j : ℝ))) * ‖𝒳₁.embed (C.interSnd (f j)) ω‖ₑ)
        q Measure.count)}

/-- Membership predicate for the `ℓ^q`-interpolation space `(𝒳₀, 𝒳₁)_{θ, ℓ^q}`. -/
def MemEllQInterp (q : ℝ≥0∞) (v : C.SumSpace) : Prop := ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v < ⊤

@[simp, grind =]
theorem memEllQInterp_iff (q : ℝ≥0∞) (v : C.SumSpace) :
    MemEllQInterp 𝒳₀ 𝒳₁ C θ q v ↔ ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v < ⊤ := Iff.rfl

/-- Upper bound on `ellQInterpENorm` from any `HasSum` decomposition in `C.inter`. -/
theorem ellQInterpENorm_le_of_hasSum (q : ℝ≥0∞) {v : C.SumSpace} (f : ℤ → C.inter)
    (hf : HasSum (fun j : ℤ ↦ C.fstToSum (C.interFst (f j))) v) :
    ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v ≤
      𝒳₀.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-θ * (j : ℝ))) * ‖𝒳₀.embed (C.interFst (f j)) ω‖ₑ)
        q Measure.count) +
      𝒳₁.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦
          ENNReal.ofReal ((2 : ℝ) ^ ((1 - θ) * (j : ℝ))) * ‖𝒳₁.embed (C.interSnd (f j)) ω‖ₑ)
        q Measure.count) :=
  sInf_le ⟨f, hf, rfl⟩

@[simp, grind =]
theorem ellQInterpENorm_zero (q : ℝ≥0∞) : ellQInterpENorm 𝒳₀ 𝒳₁ C θ q 0 = 0 := by
  refine le_antisymm
    ((ellQInterpENorm_le_of_hasSum 𝒳₀ 𝒳₁ C θ q 0
      (by simpa only [Pi.zero_apply, map_zero] using hasSum_zero)).trans_eq ?_) zero_le
  simp only [Pi.zero_apply, map_zero, bfNorm_ellQ_zero, add_zero]

/-- Scalar homogeneity of `ellQInterpENorm` for `0 < q`. -/
theorem ellQInterpENorm_smul {q : ℝ≥0∞} (hq : 0 < q) (c : ℂ) (v : C.SumSpace) :
    ellQInterpENorm 𝒳₀ 𝒳₁ C θ q (c • v) = ‖c‖ₑ * ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc_nz : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.mpr hc
  have hle : ∀ (a : ℂ) (u : C.SumSpace), a ≠ 0 →
      ellQInterpENorm 𝒳₀ 𝒳₁ C θ q (a • u) ≤ ‖a‖ₑ * ellQInterpENorm 𝒳₀ 𝒳₁ C θ q u := by
    intro a u ha
    have ha_nz : ‖a‖ₑ ≠ 0 := eNorm_ne_zero.mpr ha
    rw [mul_comm, ← ENNReal.div_le_iff ha_nz eNorm_ne_top]
    refine le_sInf ?_; rintro r ⟨f, hf_sum, rfl⟩
    rw [ENNReal.div_le_iff ha_nz eNorm_ne_top, mul_comm]
    refine (ellQInterpENorm_le_of_hasSum 𝒳₀ 𝒳₁ C θ q (fun j ↦ a • f j)
      (by simpa only [map_smul] using hf_sum.const_smul a)).trans_eq ?_
    simp_rw [C.interFst.map_smul, C.interSnd.map_smul, bfNorm_ellQ_smul _ hq, ← mul_add]
  refine le_antisymm (hle c v hc) ?_
  have hinv := hle c⁻¹ (c • v) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, eNorm_inv hc] at hinv
  have hmul := mul_le_mul_right hinv ‖c‖ₑ
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hc_nz eNorm_ne_top, one_mul] at hmul

/-- Subadditivity of `ellQInterpENorm` for `1 ≤ q`. -/
theorem ellQInterpENorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : C.SumSpace) :
    ellQInterpENorm 𝒳₀ 𝒳₁ C θ q (u + v) ≤
      ellQInterpENorm 𝒳₀ 𝒳₁ C θ q u + ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v := by
  rw [ellQInterpENorm, ellQInterpENorm, ellQInterpENorm, ENNReal.sInf_add]
  refine le_iInf₂ fun ru hru ↦ ?_; rw [ENNReal.add_sInf]; refine le_iInf₂ fun rv hrv ↦ ?_
  rcases hru with ⟨f, hf_sum, rfl⟩; rcases hrv with ⟨g, hg_sum, rfl⟩
  have hsum : HasSum (fun j : ℤ ↦ C.fstToSum (C.interFst ((f + g) j))) (u + v) := by
    simpa only [Pi.add_apply, map_add] using hf_sum.add hg_sum
  refine (ellQInterpENorm_le_of_hasSum 𝒳₀ 𝒳₁ C θ q (f + g) hsum).trans ?_
  simp_rw [Pi.add_apply, C.interFst.map_add, C.interSnd.map_add]
  have h0 := bfNorm_ellQ_add_le 𝒳₀ hq (fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (-θ * (j : ℝ))))
    (fun j ↦ C.interFst (f j)) (fun j ↦ C.interFst (g j))
  have h1 := bfNorm_ellQ_add_le 𝒳₁ hq (fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ ((1 - θ) * (j : ℝ))))
    (fun j ↦ C.interSnd (f j)) (fun j ↦ C.interSnd (g j))
  exact (add_le_add h0 h1).trans_eq (add_add_add_comm _ _ _ _)

/-- The `ℓ^q`-interpolation space `(𝒳₀, 𝒳₁)_{θ, ℓ^q}` (`1 ≤ q ≤ ∞`) as a `ℂ`-submodule. -/
def ellQInterpSubmodule {q : ℝ≥0∞} (hq : 1 ≤ q) : Submodule ℂ C.SumSpace where
  carrier := {v : C.SumSpace | MemEllQInterp 𝒳₀ 𝒳₁ C θ q v}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    (ellQInterpENorm_add_le 𝒳₀ 𝒳₁ C θ hq u v).trans_lt (ENNReal.add_lt_top.mpr ⟨hu, hv⟩)
  smul_mem' c {v} hv := by
    change ellQInterpENorm 𝒳₀ 𝒳₁ C θ q (c • v) < ⊤
    rw [ellQInterpENorm_smul 𝒳₀ 𝒳₁ C θ (lt_of_lt_of_le zero_lt_one hq)]
    exact ENNReal.mul_lt_top eNorm_lt_top hv
end SingleCouple

section KunstmannTheorems
variable (𝒳₀ : StructuredBanachSpace X₀ μX₀) (𝒳₁ : StructuredBanachSpace X₁ μX₁)
  (𝒴₀ : StructuredBanachSpace Y₀ μY₀) (𝒴₁ : StructuredBanachSpace Y₁ μY₁)
  (C : TauCeti.CompatibleCouple ℂ X₀ X₁ V) (D : TauCeti.CompatibleCouple ℂ Y₀ Y₁ W)
  (θ : ℝ) (S₀ : X₀ →L[ℂ] Y₀) (S₁ : X₁ →L[ℂ] Y₁)
  (hagree : ∀ x : C.inter, D.embed₀ (S₀ (C.interFst x)) = D.embed₁ (S₁ (C.interSnd x)))

/-- **Kunstmann's `ℓ^q`-interpolation theorem** (quantitative form, exact constant `max C₀ C₁`). -/
theorem kunstmann_ellQInterpENorm_le_of_with {q : ℝ≥0∞} (hq : q ≠ 0) {C₀ C₁ : ℝ≥0}
    (hS₀ : IsEllQBoundedWith 𝒳₀ 𝒴₀ q S₀ C₀) (hS₁ : IsEllQBoundedWith 𝒳₁ 𝒴₁ q S₁ C₁)
    (v : C.SumSpace) :
    let hsum : ∀ x : C.inter,
        (D.fstToSum.comp S₀) (C.interFst x) = (D.sndToSum.comp S₁) (C.interSnd x) :=
      fun x ↦ D.sumSpace_ext (by simpa using hagree x)
    ellQInterpENorm 𝒴₀ 𝒴₁ D θ q
      (C.sumLift (D.fstToSum.comp S₀) (D.sndToSum.comp S₁) hsum v) ≤
      ((max C₀ C₁ : ℝ≥0) : ℝ≥0∞) * ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v := by
  intro hsum
  set S_sum := C.sumLift (D.fstToSum.comp S₀) (D.sndToSum.comp S₁) hsum
  set M : ℝ≥0 := max C₀ C₁
  rcases eq_or_ne M 0 with hM0 | hM_ne
  · have hC₀ : C₀ = 0 := le_antisymm (le_trans (le_max_left _ _) hM0.le) zero_le
    have hC₁ : C₁ = 0 := le_antisymm (le_trans (le_max_right _ _) hM0.le) zero_le
    have hS₀0 : S₀ = 0 := ContinuousLinearMap.ext fun x ↦ by
      have h := hS₀.enorm_le hq x
      rw [hC₀, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero] at h
      exact h
    have hS₁0 : S₁ = 0 := ContinuousLinearMap.ext fun x ↦ by
      have h := hS₁.enorm_le hq x
      rw [hC₁, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero] at h
      exact h
    have hS_zero : S_sum = 0 := C.sumSpace_hom_ext (by simp [S_sum, hS₀0]) (by simp [S_sum, hS₁0])
    simp [hS_zero]
  · have hM_nz : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hM_ne
    rw [mul_comm, ← ENNReal.div_le_iff hM_nz ENNReal.coe_ne_top]
    refine le_sInf ?_; rintro r ⟨f, hf_sum, rfl⟩
    rw [ENNReal.div_le_iff hM_nz ENNReal.coe_ne_top, mul_comm]
    let f' : ℤ → D.inter :=
      fun j ↦ ⟨(S₀ (C.interFst (f j)), S₁ (C.interSnd (f j))), D.mem_inter_iff.mpr (hagree (f j))⟩
    have hf'_sum : HasSum (fun j : ℤ ↦ D.fstToSum (D.interFst (f' j))) (S_sum v) := by
      refine (hf_sum.map S_sum.toAddMonoidHom S_sum.continuous).congr_fun fun j ↦ ?_
      change D.fstToSum (D.interFst (f' j)) = S_sum (C.fstToSum (C.interFst (f j)))
      rw [D.interFst_apply, C.sumLift_fstToSum, ContinuousLinearMap.comp_apply]
    refine (ellQInterpENorm_le_of_hasSum 𝒴₀ 𝒴₁ D θ q f' hf'_sum).trans ?_
    simp only [D.interFst_apply, D.interSnd_apply, f']
    have hb₀ := hS₀.weighted_int (fun j : ℤ ↦ (2 : ℝ) ^ (-θ * (j : ℝ))) (fun _ ↦ by positivity)
      (fun j ↦ C.interFst (f j))
    have hb₁ := hS₁.weighted_int (fun j : ℤ ↦ (2 : ℝ) ^ ((1 - θ) * (j : ℝ))) (fun _ ↦ by positivity)
      (fun j ↦ C.interSnd (f j))
    calc _ ≤ (C₀ : ℝ≥0∞) * _ + (C₁ : ℝ≥0∞) * _ := add_le_add hb₀ hb₁
      _ ≤ (M : ℝ≥0∞) * _ + (M : ℝ≥0∞) * _ := add_le_add
          (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _)
          (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _)
      _ = (M : ℝ≥0∞) * (_ + _) := (mul_add _ _ _).symm

/-- **Kunstmann's `ℓ^q`-interpolation theorem**: `ℓ^q`-bounded endpoint operators induce a bounded
operator between the `ℓ^q`-interpolation spaces. -/
theorem kunstmann_ellQInterpENorm_le {q : ℝ≥0∞} (hq : q ≠ 0)
    (hS₀ : IsEllQBounded 𝒳₀ 𝒴₀ q S₀) (hS₁ : IsEllQBounded 𝒳₁ 𝒴₁ q S₁) :
    let hsum : ∀ x : C.inter,
        (D.fstToSum.comp S₀) (C.interFst x) = (D.sndToSum.comp S₁) (C.interSnd x) :=
      fun x ↦ D.sumSpace_ext (by simpa using hagree x)
    ∃ M : ℝ≥0, ∀ v : C.SumSpace,
      ellQInterpENorm 𝒴₀ 𝒴₁ D θ q
        (C.sumLift (D.fstToSum.comp S₀) (D.sndToSum.comp S₁) hsum v) ≤
        (M : ℝ≥0∞) * ellQInterpENorm 𝒳₀ 𝒳₁ C θ q v := by
  obtain ⟨C₀, hC₀⟩ := hS₀; obtain ⟨C₁, hC₁⟩ := hS₁
  exact ⟨max C₀ C₁, fun v ↦
    kunstmann_ellQInterpENorm_le_of_with 𝒳₀ 𝒳₁ 𝒴₀ 𝒴₁ C D θ S₀ S₁ hagree hq hC₀ hC₁ v⟩

/-- Membership form of Kunstmann's theorem. -/
theorem kunstmann_memEllQInterp {q : ℝ≥0∞} (hq : q ≠ 0)
    (hS₀ : IsEllQBounded 𝒳₀ 𝒴₀ q S₀) (hS₁ : IsEllQBounded 𝒳₁ 𝒴₁ q S₁)
    {v : C.SumSpace} (hv : MemEllQInterp 𝒳₀ 𝒳₁ C θ q v) :
    let hsum : ∀ x : C.inter,
        (D.fstToSum.comp S₀) (C.interFst x) = (D.sndToSum.comp S₁) (C.interSnd x) :=
      fun x ↦ D.sumSpace_ext (by simpa using hagree x)
    MemEllQInterp 𝒴₀ 𝒴₁ D θ q
      (C.sumLift (D.fstToSum.comp S₀) (D.sndToSum.comp S₁) hsum v) := by
  obtain ⟨M, hM⟩ := kunstmann_ellQInterpENorm_le 𝒳₀ 𝒳₁ 𝒴₀ 𝒴₁ C D θ S₀ S₁ hagree hq hS₀ hS₁
  exact (hM v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)
end KunstmannTheorems

/-- Ambient invariance corollary of Kunstmann's theorem: an ambient operator restricting to
`ℓ^q`-bounded operators on `𝒳₀` and `𝒳₁` preserves the image of `(𝒳₀, 𝒳₁)_{θ, ℓ^q}` in `V`. -/
theorem kunstmann_ambient_memEllQInterp
    (𝒳₀ : StructuredBanachSpace X₀ μX₀) (𝒳₁ : StructuredBanachSpace X₁ μX₁)
    (C : TauCeti.CompatibleCouple ℂ X₀ X₁ V) (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0)
    (T : V →ₗ[ℂ] V) (S₀ : X₀ →L[ℂ] X₀) (S₁ : X₁ →L[ℂ] X₁)
    (h₀ : ∀ x : X₀, C.embed₀ (S₀ x) = T (C.embed₀ x))
    (h₁ : ∀ x : X₁, C.embed₁ (S₁ x) = T (C.embed₁ x))
    (hS₀ : IsEllQBounded 𝒳₀ 𝒳₀ q S₀) (hS₁ : IsEllQBounded 𝒳₁ 𝒳₁ q S₁)
    {v : C.SumSpace} (hv : MemEllQInterp 𝒳₀ 𝒳₁ C θ q v) :
    ∃ w : C.SumSpace, C.sumSpaceEmbed w = T (C.sumSpaceEmbed v) ∧
      MemEllQInterp 𝒳₀ 𝒳₁ C θ q w := by
  have hagree : ∀ x : C.inter, C.embed₀ (S₀ (C.interFst x)) = C.embed₁ (S₁ (C.interSnd x)) :=
    fun x ↦ by rw [h₀, h₁, C.embed₀_interFst x]
  have hsum : ∀ x : C.inter,
      (C.fstToSum.comp S₀) (C.interFst x) = (C.sndToSum.comp S₁) (C.interSnd x) :=
    fun x ↦ C.sumSpace_ext (by simpa using hagree x)
  let S_sum := C.sumLift (C.fstToSum.comp S₀) (C.sndToSum.comp S₁) hsum
  refine ⟨S_sum v, ?_, kunstmann_memEllQInterp 𝒳₀ 𝒳₁ 𝒳₀ 𝒳₁ C C θ S₀ S₁ hagree hq hS₀ hS₁ hv⟩
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq v
  change C.sumSpaceEmbed (C.sumLift _ _ _ (C.fstToSum x₀ + C.sndToSum x₁)) = _
  rw [map_add, C.sumLift_fstToSum, C.sumLift_sndToSum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_add, map_add, map_add,
    C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum,
    C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum, h₀, h₁]

/-- Concrete nontrivial witness: on the diagonal couple of `L^2(ℝ; ℂ)` with its canonical
`StructuredBanachSpace`, every `x ∈ L^2(ℝ; ℂ)` lies in the `ℓ^2`-interpolation space. -/
theorem memEllQInterp_ofLpRealTwo_refl (θ : ℝ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    let 𝒳 := StructuredBanachSpace.ofLpRealTwo
    let C := TauCeti.CompatibleCouple.refl ℂ (Lp ℂ 2 (volume : Measure ℝ))
    MemEllQInterp 𝒳 𝒳 C θ 2 (C.fstToSum x) := by
  intro 𝒳 C
  let x_inter : C.inter := ⟨(x, x), C.mem_inter_iff.mpr (by simp [C])⟩
  let f : ℤ → C.inter := fun j ↦ if j = 0 then x_inter else 0
  have hf_sum : HasSum (fun j : ℤ ↦ C.fstToSum (C.interFst (f j))) (C.fstToSum x) := by
    have hfun : (fun j : ℤ ↦ C.fstToSum (C.interFst (f j))) =
        fun j : ℤ ↦ if j = 0 then C.fstToSum x else 0 := by
      ext j; dsimp [f, x_inter]; split_ifs <;> simp
    rw [hfun]; simpa using hasSum_ite_eq (0 : ℤ) (C.fstToSum x)
  have hnorm : ∀ (a : ℝ) (g : ℤ → Lp ℂ 2 (volume : Measure ℝ)),
      (∀ j, g j = if j = 0 then x else 0) →
      𝒳.bfNorm (fun ω ↦ eLpNorm (fun j : ℤ ↦
            ENNReal.ofReal ((2 : ℝ) ^ (a * (j : ℝ))) * ‖𝒳.embed (g j) ω‖ₑ) 2 Measure.count) =
        ‖x‖ₑ := by
    intro a g hg
    have hfun : (fun ω ↦ eLpNorm (fun j : ℤ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (a * (j : ℝ))) * ‖𝒳.embed (g j) ω‖ₑ) 2 Measure.count) =
        fun ω ↦ ‖𝒳.embed x ω‖ₑ := by
      ext ω
      have harg : (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (a * (j : ℝ))) * ‖𝒳.embed (g j) ω‖ₑ) =
          fun j : ℤ ↦ if j = 0 then ‖𝒳.embed x ω‖ₑ else 0 := by
        ext j; rw [hg j]; split_ifs with hj <;> simp [hj]
      rw [harg, eLpNorm_single_zero_count (ι := ℤ) _ (by norm_num)]
    rw [hfun, 𝒳.isometry_embed]
  refine (ellQInterpENorm_le_of_hasSum 𝒳 𝒳 C θ 2 f hf_sum).trans_lt ?_
  rw [hnorm (-θ) (fun j ↦ C.interFst (f j)) (fun j ↦ by dsimp [f, x_inter]; split_ifs <;> simp),
    hnorm (1 - θ) (fun j ↦ C.interSnd (f j)) (fun j ↦ by dsimp [f, x_inter]; split_ifs <;> simp)]
  exact ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, eNorm_lt_top⟩
end KunstmannInterpolation
end EllQInterpolation
end NormedSpace
