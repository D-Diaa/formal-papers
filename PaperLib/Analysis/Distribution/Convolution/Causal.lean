module

public import PaperLib.Analysis.Distribution.Convolution.CompactSupport
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.RingTheory.Jacobson.NonUnital
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity

/-!
# Half-Line Causal Distribution Convolution Algebras and Radical Structure

This module constructs the convolution algebra of complex-valued distributions on `ℝ` supported in
the closed half-line `[0, ∞)` (`PaperLib.CausalNonnegDistribution`), the non-unital convolution
radical algebra of distributions supported in `(0, ∞)` (`PaperLib.CausalPosDistribution`), and the
canonical `ℂ`-algebra isomorphism between the external unitization
`Unitization ℂ PaperLib.CausalPosDistribution` and the unital subalgebra
`ℂ • δ_0 + PaperLib.CausalPosDistribution`.

## Main declarations

- `PaperLib.Distribution.exists_pos_dsupport_subset_Ici`: strict positive-support margin lemma
  showing that any `t : 𝓓'((⊤ : Opens ℝ), ℂ)` with `dsupport t ⊆ Set.Ioi 0` satisfies
  `dsupport t ⊆ Set.Ici ε` for some `ε > 0`.
- `PaperLib.Distribution.dsupport_smul_complexDeltaReal`: the distributional support of a nonzero
  scalar multiple of `PaperLib.Distribution.complexDeltaReal a` is `{a}`.
- `PaperLib.CausalNonnegDistribution`: commutative unital `ℂ`-algebra of distributions supported in
  `[0, ∞)` under causal convolution, with
  `PaperLib.CausalNonnegDistribution.mul_apply_of_eventuallyEq_one` and
  `PaperLib.CausalNonnegDistribution.dsupport_mul_subset_Ici`.
- `PaperLib.CausalPosDistribution`: non-unital commutative `ℂ`-algebra of distributions supported
  in `(0, ∞)` with injective inclusion `PaperLib.CausalPosDistribution.toNonneg`, absence of a
  multiplicative identity (`PaperLib.CausalPosDistribution.not_exists_one_mul`), power-support
  shift (`PaperLib.CausalPosDistribution.exists_pos_dsupport_toNonneg_pow_subset_Ici`), locally
  finite Neumann series `PaperLib.CausalPosDistribution.neumannSum`, universal quasiregularity
  (`PaperLib.CausalPosDistribution.isQuasiregular`), and radical identity
  `PaperLib.CausalPosDistribution.nonUnitalJacobson_eq_top`.
- `PaperLib.CausalNonnegDistribution.causalUnitizedSubalgebra`,
  `PaperLib.CausalNonnegDistribution.causalUnitizedAlgEquiv`,
  `PaperLib.CausalNonnegDistribution.causalUnitizedToUnitization`,
  `PaperLib.CausalNonnegDistribution.causalUnitizedScalarHom`: the unital subalgebra
  `ℂ • δ_0 + PaperLib.CausalPosDistribution` inside `PaperLib.CausalNonnegDistribution`, its
  `ℂ`-algebra isomorphism with `Unitization ℂ PaperLib.CausalPosDistribution`, and its scalar
  extraction character.
-/

public section

noncomputable section

open Complex Filter Function Set TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff

namespace PaperLib.Distribution

open _root_.Distribution

/-- **Strict positive-support margin lemma.** Every distribution on `ℝ` whose distributional
support lies in `(0, ∞)` is supported in `[ε, ∞)` for some `ε > 0`, since `dsupport t` is closed
in `ℝ` and misses `0`. -/
theorem exists_pos_dsupport_subset_Ici {t : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (ht : dsupport t ⊆ Set.Ioi 0) :
    ∃ ε : ℝ, 0 < ε ∧ dsupport t ⊆ Set.Ici ε := by
  have h0 : (0 : ℝ) ∈ (dsupport t)ᶜ := fun h ↦ lt_irrefl (0 : ℝ) (ht h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_dsupport.isOpen_compl 0 h0
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have hxpos : 0 < x := ht hx
  have hxnot : x ∉ Metric.ball (0 : ℝ) ε := fun hxb ↦ hball hxb hx
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hxpos, not_lt] at hxnot
  exact hxnot

/-- The distributional support of a nonzero scalar multiple of `complexDeltaReal a` is `{a}`. -/
theorem dsupport_smul_complexDeltaReal {c : ℂ} (hc : c ≠ 0) (a : ℝ) :
    dsupport (c • complexDeltaReal a) = {a} := by
  apply subset_antisymm
  · let ℓ : ℝ →+ ℂ := (c • ofRealCLM).toLinearMap.toAddMonoidHom
    have hcoe : ⇑(c • complexDeltaReal a) = fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦ ℓ (φ a) := by
      ext φ; simp [ℓ]
    rw [hcoe]; exact dsupport_apply_apply_subset ℓ
  · rw [singleton_subset_iff, mem_dsupport_iff_forall_exists_ne]
    intro s has hs
    obtain ⟨φ, hφs, hφa⟩ :=
      TestFunction.exists_tsupport_subset_apply_eq (n := ⊤) (Ω := (⊤ : Opens ℝ))
        (hs.mem_nhds has) (subset_univ s) (1 : ℝ)
    exact ⟨φ, hφs, by simp [hφa, hc]⟩

end PaperLib.Distribution

/-! ### Half-line causal convolution algebra `CausalNonnegDistribution` -/

namespace PaperLib

/-- Complex-valued distributions on `ℝ` whose distributional support lies in `[0, ∞)`. -/
@[ext]
structure CausalNonnegDistribution where
  /-- The underlying complex-valued distribution on `ℝ`. -/
  toDistribution : 𝓓'((⊤ : Opens ℝ), ℂ)
  /-- The distributional support lies in the closed nonnegative half-line `[0, ∞)`. -/
  dsupport_subset : Distribution.dsupport toDistribution ⊆ Set.Ici 0

attribute [coe] CausalNonnegDistribution.toDistribution

end PaperLib

namespace PaperLib.CausalNonnegDistribution

/-- Coercion of a causal distribution to the ambient space `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
instance instCoeOutDistribution : CoeOut CausalNonnegDistribution 𝓓'((⊤ : Opens ℝ), ℂ) :=
  ⟨CausalNonnegDistribution.toDistribution⟩

/-- Evaluation of a causal distribution on real-valued test functions on `ℝ`. -/
instance instFunLike : FunLike CausalNonnegDistribution 𝓓((⊤ : Opens ℝ), ℝ) ℂ where
  coe t := t.toDistribution
  coe_injective _ _ h := CausalNonnegDistribution.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem toDistribution_apply (t : CausalNonnegDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t : 𝓓'((⊤ : Opens ℝ), ℂ)) φ = t φ := by rfl

@[simp]
theorem coe_mk (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : Distribution.dsupport t ⊆ Set.Ici 0) :
    ((⟨t, ht⟩ : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = t := by rfl

@[simp, grind =]
theorem mk_apply (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : Distribution.dsupport t ⊆ Set.Ici 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (⟨t, ht⟩ : CausalNonnegDistribution) φ = t φ := by rfl

/-- The zero distribution supported in `[0, ∞)`. -/
instance instZero : Zero CausalNonnegDistribution :=
  ⟨⟨0, by
    rw [(Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]
    exact empty_subset _⟩⟩

@[simp, grind =]
theorem toDistribution_zero : ((0 : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = 0 := by rfl

@[simp, grind =]
theorem zero_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (0 : CausalNonnegDistribution) φ = 0 := by rfl

/-- Addition of causal distributions on `[0, ∞)`. -/
instance instAdd : Add CausalNonnegDistribution :=
  ⟨fun t s ↦ ⟨t.toDistribution + s.toDistribution, by
    exact (Distribution.dsupport_add_subset _ _).trans
      (union_subset t.dsupport_subset s.dsupport_subset)⟩⟩

@[simp, grind =]
theorem toDistribution_add (t s : CausalNonnegDistribution) :
    ((t + s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) + (s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem add_apply (t s : CausalNonnegDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t + s) φ = t φ + s φ := by rfl

/-- Negation of a causal distribution on `[0, ∞)`. -/
instance instNeg : Neg CausalNonnegDistribution :=
  ⟨fun t ↦ ⟨-t.toDistribution, by
    exact (Distribution.dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]).trans
      t.dsupport_subset⟩⟩

@[simp, grind =]
theorem toDistribution_neg (t : CausalNonnegDistribution) :
    ((-t : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = -(t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem neg_apply (t : CausalNonnegDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-t) φ = -t φ := by rfl

/-- Subtraction of causal distributions on `[0, ∞)`. -/
instance instSub : Sub CausalNonnegDistribution := ⟨fun t s ↦ t + -s⟩

@[simp, grind =]
theorem toDistribution_sub (t s : CausalNonnegDistribution) :
    ((t - s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) - (s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by
  exact (sub_eq_add_neg (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (s : 𝓓'((⊤ : Opens ℝ), ℂ))).symm

@[simp, grind =]
theorem sub_apply (t s : CausalNonnegDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t - s) φ = t φ - s φ := by exact (sub_eq_add_neg (t φ) (s φ)).symm

/-- Scalar multiplication by `M` on `CausalNonnegDistribution` whenever `M` acts continuously on
`ℂ` commuting with `ℝ`. -/
instance instSMul {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] : SMul M CausalNonnegDistribution :=
  ⟨fun c t ↦ ⟨c • t.toDistribution, by
    exact (Distribution.dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]).trans
      t.dsupport_subset⟩⟩

@[simp, grind =]
theorem toDistribution_smul {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] (c : M) (t : CausalNonnegDistribution) :
    ((c • t : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      c • (t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem smul_apply {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] (c : M) (t : CausalNonnegDistribution)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (c • t) φ = c • t φ := by rfl

/-- Additive commutative group structure on `CausalNonnegDistribution`. -/
instance instAddCommGroup : AddCommGroup CausalNonnegDistribution :=
  Function.Injective.addCommGroup toDistribution (fun _ _ h ↦ CausalNonnegDistribution.ext h)
    toDistribution_zero toDistribution_add toDistribution_neg toDistribution_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive monoid homomorphism class instance on `CausalNonnegDistribution`. -/
instance instAddMonoidHomClass :
    AddMonoidHomClass CausalNonnegDistribution 𝓓((⊤ : Opens ℝ), ℝ) ℂ where
  map_add t φ ψ := by exact map_add t.toDistribution φ ψ
  map_zero t := by exact map_zero t.toDistribution

/-- `ℂ`-module structure on `CausalNonnegDistribution`. -/
instance instModuleComplex : Module ℂ CausalNonnegDistribution :=
  Function.Injective.module ℂ
    { toFun := toDistribution, map_zero' := toDistribution_zero, map_add' := toDistribution_add }
    (fun _ _ h ↦ CausalNonnegDistribution.ext h) toDistribution_smul

/-! #### Cutoff-localized convolution construction -/

/-- Inclusion of the top open set of `ℝ × ℝ` into `(⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ)`. -/
theorem top_prod_subset :
    (((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))) ⊆
      (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) :=
  fun _ _ ↦ ⟨trivial, trivial⟩

private theorem prod_subset_top :
    (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) ⊆
      (((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))) := fun _ _ ↦ trivial

private theorem top_eq_prod :
    (((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))) =
      (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) :=
  Subset.antisymm top_prod_subset prod_subset_top

/-- Shear equivalence `(z, y) ↦ (z - y, y)` with inverse `(x, y) ↦ (x + y, y)`. -/
private def addShearRightCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun p ↦ by ext <;> simp)
    (fun p ↦ by ext <;> simp)

@[simp]
private theorem addShearRightCLE_symm_apply (p : ℝ × ℝ) :
    addShearRightCLE.symm p = (p.1 + p.2, p.2) := by
  rfl

/-- Continuous linear map sending `φ` to `(x, y) ↦ χ₂ y * φ (x + y)`. -/
def cutoffTranslateCLM (χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
  addShearRightCLE.transportTestFunction (mapsTo_univ _ _) ∘L
    TestFunction.prodSMulCLM χ₂ prod_subset_top

@[simp, grind =]
theorem cutoffTranslateCLM_apply (χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) (p : ℝ × ℝ) :
    cutoffTranslateCLM χ₂ φ p = χ₂ p.2 * φ (p.1 + p.2) := by
  simp [cutoffTranslateCLM]

/-- Continuous linear map sending `φ` to the complex test function `x ↦ s (χ₂ • φ (x + ·))`. -/
def partialConvCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℂ) :=
  s.partialPairing top_prod_subset ∘L cutoffTranslateCLM χ₂

@[simp, grind =]
theorem partialConvCLM_apply (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    partialConvCLM s χ₂ φ x =
      s (sliceRight (mapsTo_univ Prod.snd _) (cutoffTranslateCLM χ₂ φ) x) := by
  simp [partialConvCLM]

/-- Continuous linear map sending `φ` to `(x, y) ↦ χ₁ x * (χ₂ y * φ (x + y))`. -/
def cutoffAddPullbackCLM (χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
  TestFunction.smulLeftCLM (χ₁.contDiff.comp contDiff_fst) ∘L cutoffTranslateCLM χ₂

@[simp, grind =]
theorem cutoffAddPullbackCLM_apply (χ₁ χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) (p : ℝ × ℝ) :
    cutoffAddPullbackCLM χ₁ χ₂ φ p = χ₁ p.1 * (χ₂ p.2 * φ (p.1 + p.2)) := by
  simp [cutoffAddPullbackCLM]

private theorem smulLeft_complexPairing_partialConvCLM (t s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (χ₁ χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (Distribution.smulLeftCLM χ₁.contDiff t).complexPairing (partialConvCLM s χ₂ φ) =
      (t.tensorProduct s top_prod_subset) (cutoffAddPullbackCLM χ₁ χ₂ φ) := by
  rw [Distribution.complexPairing_smulLeftCLM, Distribution.tensorProduct_apply]
  congr 1
  ext x
  simp only [TestFunction.smulLeftCLM_apply, partialConvCLM_apply,
    Distribution.partialPairing_apply, Complex.real_smul]
  have hsl : χ₁ x • sliceRight (mapsTo_univ Prod.snd _) (cutoffTranslateCLM χ₂ φ) x =
      sliceRight (mapsTo_snd_prod.mono_left top_prod_subset)
        (cutoffAddPullbackCLM χ₁ χ₂ φ) x := by
    ext y
    rw [_root_.smul_apply, TestFunction.sliceRight_apply, TestFunction.sliceRight_apply,
      smul_eq_mul, cutoffTranslateCLM_apply, cutoffAddPullbackCLM_apply]
  rw [← hsl, map_smul, Complex.real_smul]

/-- On a neighborhood of `[0, ∞) × [0, ∞)`, `(x, y) ↦ χ₁ x * (χ₂ y * φ (x + y))` agrees with
`(x, y) ↦ φ (x + y)` whenever `tsupport φ ⊆ [-R, R]` and `χ₁, χ₂ = 1` near `[0, R + 1]`. -/
private theorem cutoffAddPullbackCLM_eventuallyEq {R : ℝ}
    {φ χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R)
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1) :
    (cutoffAddPullbackCLM χ₁ χ₂ φ : ℝ × ℝ → ℝ) =ᶠ[𝓝ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))]
      fun p ↦ φ (p.1 + p.2) := by
  set U₁ := interior {x : ℝ | χ₁ x = 1}
  set U₂ := interior {y : ℝ | χ₂ y = 1}
  have hU₁ : Set.Icc 0 (R + 1) ⊆ U₁ := subset_interior_iff_mem_nhdsSet.2 hχ₁
  have hU₂ : Set.Icc 0 (R + 1) ⊆ U₂ := subset_interior_iff_mem_nhdsSet.2 hχ₂
  set W : Set (ℝ × ℝ) :=
    (U₁ ×ˢ U₂) ∪ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' (tsupport (φ : ℝ → ℝ))ᶜ
  have hWo : IsOpen W :=
    (isOpen_interior.prod isOpen_interior).union
      ((isClosed_tsupport _).isOpen_compl.preimage continuous_add)
  have hsub : Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ⊆ W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x + y ∈ tsupport (φ : ℝ → ℝ)
    · have hxyR : x + y ≤ R := (hφ hxy).2
      exact Or.inl ⟨hU₁ ⟨hx, by linarith [mem_Ici.1 hy]⟩,
        hU₂ ⟨hy, by linarith [mem_Ici.1 hx]⟩⟩
    · exact Or.inr hxy
  filter_upwards [hWo.mem_nhdsSet.2 hsub] with p hp
  rcases hp with ⟨hp₁, hp₂⟩ | hp0
  · have h1 : χ₁ p.1 = 1 := interior_subset hp₁
    have h2 : χ₂ p.2 = 1 := interior_subset hp₂
    simp [h1, h2]
  · have h0 : φ (p.1 + p.2) = 0 := image_eq_zero_of_notMem_tsupport hp0
    simp [h0]

/-- Independence of causal convolution from the radius `R` and smooth cutoffs `χ₁, χ₂`. -/
private theorem tensorProduct_cutoffAddPullback_congr {t s : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (ht : Distribution.dsupport t ⊆ Set.Ici 0) (hs : Distribution.dsupport s ⊆ Set.Ici 0)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {R R' : ℝ}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R)
    (hφ' : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R') R')
    {χ₁ χ₂ χ₁' χ₂' : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1)
    (hχ₁' : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R' + 1)), χ₁' x = 1)
    (hχ₂' : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R' + 1)), χ₂' y = 1) :
    (t.tensorProduct s top_prod_subset) (cutoffAddPullbackCLM χ₁ χ₂ φ) =
      (t.tensorProduct s top_prod_subset) (cutoffAddPullbackCLM χ₁' χ₂' φ) := by
  have hsupp : Distribution.dsupport (t.tensorProduct s top_prod_subset) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    (Distribution.dsupport_tensorProduct_subset t s top_prod_subset).trans (prod_mono ht hs)
  have heq : (cutoffAddPullbackCLM χ₁ χ₂ φ : ℝ × ℝ → ℝ) =ᶠ[
      𝓝ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))] cutoffAddPullbackCLM χ₁' χ₂' φ :=
    (cutoffAddPullbackCLM_eventuallyEq hφ hχ₁ hχ₂).trans
      (cutoffAddPullbackCLM_eventuallyEq hφ' hχ₁' hχ₂').symm
  exact Distribution.map_eq_map_of_eventuallyEq _ (heq.filter_mono (nhdsSet_mono hsupp))

/-- **Independence of causal convolution from the radius and smooth cutoffs.** Whenever
`dsupport t ⊆ [0, ∞)` and `dsupport s ⊆ [0, ∞)`, pairing `χ₁ • t` with `x ↦ s (χ₂ • φ (x + ·))` is
independent of `R` and of the cutoffs `χ₁, χ₂` equal to `1` near `[0, R + 1]`. -/
theorem smulLeft_complexPairing_partialConvCLM_congr {t s : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (ht : Distribution.dsupport t ⊆ Set.Ici 0) (hs : Distribution.dsupport s ⊆ Set.Ici 0)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {R R' : ℝ}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R) (hφ' : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R') R')
    {χ₁ χ₂ χ₁' χ₂' : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1)
    (hχ₁' : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R' + 1)), χ₁' x = 1)
    (hχ₂' : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R' + 1)), χ₂' y = 1) :
    (Distribution.smulLeftCLM χ₁.contDiff t).complexPairing (partialConvCLM s χ₂ φ) =
      (Distribution.smulLeftCLM χ₁'.contDiff t).complexPairing (partialConvCLM s χ₂' φ) := by
  rw [smulLeft_complexPairing_partialConvCLM, smulLeft_complexPairing_partialConvCLM]
  exact tensorProduct_cutoffAddPullback_congr ht hs hφ hφ' hχ₁ hχ₂ hχ₁' hχ₂'

private theorem exists_radius_and_cutoff (K : Set ℝ) (hK : IsCompact K) :
    ∃ (R : ℝ) (χ : 𝓓((⊤ : Opens ℝ), ℝ)),
      0 ≤ R ∧ K ⊆ Set.Icc (-R) R ∧ ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ x = 1 := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R := max r 0
  have hKR : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hxr := Metric.closedBall_subset_closedBall (le_max_left r 0) (hr hx)
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hxr
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens ℝ))
    isCompact_Icc (subset_univ (Set.Icc 0 (R + 1)))
  exact ⟨R, χ, le_max_right r 0, hKR, hχ⟩

private def convEval (t s : CausalNonnegDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℂ :=
  let h := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  let χ := h.choose_spec.choose
  (t.toDistribution.tensorProduct s.toDistribution top_prod_subset) (cutoffAddPullbackCLM χ χ φ)

private theorem convEval_eq (t s : CausalNonnegDistribution) {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    {R : ℝ} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R) {χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1) :
    convEval t s φ =
      (t.toDistribution.tensorProduct s.toDistribution top_prod_subset)
        (cutoffAddPullbackCLM χ₁ χ₂ φ) := by
  let h := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  obtain ⟨_, hφ₀, hχ₀⟩ := h.choose_spec.choose_spec
  exact tensorProduct_cutoffAddPullback_congr t.dsupport_subset s.dsupport_subset
    hφ₀ hφ hχ₀ hχ₀ hχ₁ hχ₂

/-- The causal convolution distribution on `ℝ` of two distributions supported in `[0, ∞)`,
proved LF-continuous via `TestFunction.continuous_iff_continuous_comp`. -/
def convDist (t s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  let L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
    { toFun := convEval t s
      map_add' φ ψ := by
        obtain ⟨R, χ, -, hK, hχ⟩ := exists_radius_and_cutoff
          (tsupport (φ : ℝ → ℝ) ∪ tsupport (ψ : ℝ → ℝ))
          (φ.hasCompactSupport.union ψ.hasCompactSupport)
        rw [convEval_eq t s ((tsupport_add (φ : ℝ → ℝ) (ψ : ℝ → ℝ)).trans hK) hχ hχ,
          convEval_eq t s (subset_union_left.trans hK) hχ hχ,
          convEval_eq t s (subset_union_right.trans hK) hχ hχ, map_add, map_add]
      map_smul' c φ := by
        obtain ⟨R, χ, -, hφ, hχ⟩ :=
          exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
        have hcφ : tsupport ((c • φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆ Set.Icc (-R) R :=
          (closure_mono (Function.support_const_smul_subset c (φ : ℝ → ℝ))).trans hφ
        rw [convEval_eq t s hcφ hχ hχ, convEval_eq t s hφ hχ hχ, map_smul, map_smul]; rfl }
  { toLinearMap := L
    cont := show Continuous ⇑L by
      rw [TestFunction.continuous_iff_continuous_comp]
      intro K hK
      obtain ⟨R, χ, -, hKR, hχ⟩ := exists_radius_and_cutoff K K.isCompact
      have heq : ⇑L ∘ TestFunction.ofSupportedIn hK =
          ⇑((t.toDistribution.tensorProduct s.toDistribution top_prod_subset)
            ∘L cutoffAddPullbackCLM χ χ) ∘ TestFunction.ofSupportedIn hK := by
        ext f; exact convEval_eq t s (f.tsupport_subset.trans hKR) hχ hχ
      rw [heq]
      exact (ContinuousLinearMap.continuous _).comp (TestFunction.continuous_ofSupportedIn hK) }

private theorem dsupport_convDist_subset_Ici {t s : CausalNonnegDistribution} {a b : ℝ}
    (ht : Distribution.dsupport (t : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici a)
    (hs : Distribution.dsupport (s : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici b) :
    Distribution.dsupport (convDist t s) ⊆ Set.Ici (a + b) := by
  refine sInter_subset_of_mem ⟨fun φ hφ ↦ ?_, isClosed_Ici⟩
  rw [compl_Ici] at hφ
  obtain ⟨R, χ, -, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  change convEval t s φ = 0
  rw [convEval_eq t s hφR hχ hχ]
  refine Distribution.map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun p hp hpT ↦ ?_)
  have hp' := Distribution.dsupport_tensorProduct_subset _ _ top_prod_subset hpT
  have hpab : a + b ≤ p.1 + p.2 := add_le_add (ht hp'.1) (hs hp'.2)
  have hpsupp : tsupport (cutoffAddPullbackCLM χ χ φ : ℝ × ℝ → ℝ) ⊆
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' tsupport (φ : ℝ → ℝ) := by
    refine closure_minimal (fun q hq ↦ ?_) ((isClosed_tsupport _).preimage continuous_add)
    rw [Function.mem_support, cutoffAddPullbackCLM_apply] at hq
    exact subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
  have hplt : p.1 + p.2 < a + b := hφ (hpsupp hp)
  linarith

/-- Causal convolution `t * s` on `CausalNonnegDistribution`. -/
instance instMul : Mul CausalNonnegDistribution :=
  ⟨fun t s ↦ ⟨convDist t s, by
    simpa using dsupport_convDist_subset_Ici t.dsupport_subset s.dsupport_subset⟩⟩

@[simp]
theorem toDistribution_mul (t s : CausalNonnegDistribution) :
    ((t * s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = convDist t s := by rfl

private theorem mul_apply_eq_convEval (t s : CausalNonnegDistribution)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (t * s) φ = convEval t s φ := rfl

/-- **Cutoff formula for causal convolution.** For any `φ` supported in `[-R, R]` and any smooth
cutoffs `χ₁, χ₂` equal to `1` on a neighborhood of `[0, R + 1]`, `(t * s) φ` is given by pairing
`χ₁ • t` with the smooth test function `x ↦ s (χ₂ • φ (x + ·))`. -/
theorem mul_apply_of_eventuallyEq_one (t s : CausalNonnegDistribution)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {R : ℝ}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R) {χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1) :
    (t * s) φ =
      (Distribution.smulLeftCLM χ₁.contDiff (t : 𝓓'((⊤ : Opens ℝ), ℂ))).complexPairing
        (partialConvCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ)) χ₂ φ) := by
  rw [smulLeft_complexPairing_partialConvCLM, mul_apply_eq_convEval]
  exact convEval_eq t s hφ hχ₁ hχ₂

/-- Tensor-product cutoff evaluation formula for causal convolution. -/
theorem mul_apply_eq_tensorProduct (t s : CausalNonnegDistribution)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {R : ℝ}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-R) R) {χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1) :
    (t * s) φ =
      ((t : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct (s : 𝓓'((⊤ : Opens ℝ), ℂ)) top_prod_subset)
        (cutoffAddPullbackCLM χ₁ χ₂ φ) := by
  rw [mul_apply_eq_convEval]
  exact convEval_eq t s hφ hχ₁ hχ₂

/-- **Lower-bound additivity of distributional support under causal convolution.** If
`dsupport t ⊆ [a, ∞)` and `dsupport s ⊆ [b, ∞)`, then `dsupport (t * s) ⊆ [a + b, ∞)`. -/
theorem dsupport_mul_subset_Ici {t s : CausalNonnegDistribution} {a b : ℝ}
    (ht : Distribution.dsupport (t : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici a)
    (hs : Distribution.dsupport (s : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici b) :
    Distribution.dsupport ((t * s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆
      Set.Ici (a + b) :=
  dsupport_convDist_subset_Ici ht hs

/-! #### Commutative unital `ℂ`-algebra structure on `CausalNonnegDistribution` -/

/-- The shifted Dirac point mass `δ_a` (`0 ≤ a`) as an element of `CausalNonnegDistribution`. -/
def delta (a : ℝ) (ha : 0 ≤ a) : CausalNonnegDistribution :=
  ⟨Distribution.complexDeltaReal a, by simpa [Distribution.dsupport_complexDeltaReal] using ha⟩

@[simp, grind =]
theorem toDistribution_delta (a : ℝ) (ha : 0 ≤ a) :
    ((delta a ha : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      Distribution.complexDeltaReal a := by rfl

@[simp, grind =]
theorem delta_apply (a : ℝ) (ha : 0 ≤ a) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    delta a ha φ = (φ a : ℂ) := by
  exact Distribution.complexDeltaReal_apply a φ

/-- Multiplicative identity `1 = δ_0` on `CausalNonnegDistribution`. -/
instance instOne : One CausalNonnegDistribution := ⟨delta 0 le_rfl⟩

@[simp, grind =]
theorem toDistribution_one :
    ((1 : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      Distribution.complexDeltaReal 0 := by rfl

@[simp, grind =]
theorem one_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (1 : CausalNonnegDistribution) φ = (φ 0 : ℂ) := by
  exact Distribution.complexDeltaReal_apply 0 φ

/-- The distributional support of `1 = δ_0` in `CausalNonnegDistribution` is `{0}`. -/
theorem dsupport_one :
    Distribution.dsupport ((1 : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = {0} :=
  Distribution.dsupport_complexDeltaReal 0

private theorem tensorProduct_eq_transport_prodComm (T S : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    T.tensorProduct S top_eq_prod.subset =
      Distribution.transportCLM (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (mapsTo_univ _ _)
        (S.tensorProduct T top_eq_prod.subset) := by
  refine Distribution.tensorProduct_eq T S top_eq_prod fun η ψ ↦ ?_
  have hswap : (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).transportTestFunction (mapsTo_univ _ _)
        (prodSMulCLM ψ top_eq_prod.symm.subset η) = prodSMulCLM η top_eq_prod.symm.subset ψ := by
    ext p; simp [mul_comm]
  rw [Distribution.transportCLM_apply, hswap, Distribution.tensorProduct_prodSMulCLM, mul_comm]

private theorem mul_comm' (t s : CausalNonnegDistribution) : t * s = s * t := by
  ext φ
  obtain ⟨R, χ, -, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  rw [toDistribution_apply, toDistribution_apply, mul_apply_eq_convEval, mul_apply_eq_convEval,
    convEval_eq t s hφR hχ hχ, convEval_eq s t hφR hχ hχ]
  have heq := congrArg (fun D : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ) ↦ D (cutoffAddPullbackCLM χ χ φ))
    (tensorProduct_eq_transport_prodComm (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (s : 𝓓'((⊤ : Opens ℝ), ℂ)))
  rw [heq, Distribution.transportCLM_apply]
  congr 1; ext ⟨x, y⟩
  simp only [ContinuousLinearEquiv.transportTestFunction_apply,
    ContinuousLinearEquiv.prodComm_symm, ContinuousLinearEquiv.prodComm_apply,
    Prod.swap_prod_mk, cutoffAddPullbackCLM_apply, add_comm y x]
  ring

private theorem mul_one' (t : CausalNonnegDistribution) : t * 1 = t := by
  ext φ
  obtain ⟨R, χ, hR, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  rw [toDistribution_apply, toDistribution_apply, mul_apply_eq_convEval,
    convEval_eq t 1 hφR hχ hχ, Distribution.tensorProduct_apply]
  have hχ0 : χ 0 = 1 := hχ.self_of_nhdsSet 0 ⟨le_rfl, by linarith⟩
  have hpart : ((1 : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing
        top_prod_subset (cutoffAddPullbackCLM χ χ φ) =
      TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM (TestFunction.smulLeftCLM χ.contDiff φ) := by
    ext x; simp [hχ0]
  rw [hpart, Distribution.complexPairing_postcompCLM_ofRealCLM]
  refine Distribution.map_eq_map_of_eventuallyEq (t : 𝓓'((⊤ : Opens ℝ), ℂ)) ?_
  set U := interior {x : ℝ | χ x = 1}
  have hU : Set.Icc 0 (R + 1) ⊆ U := subset_interior_iff_mem_nhdsSet.2 hχ
  have hWo : IsOpen (U ∪ (tsupport (φ : ℝ → ℝ))ᶜ) :=
    isOpen_interior.union (isClosed_tsupport _).isOpen_compl
  have hsub : Distribution.dsupport (t : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ U ∪ (tsupport (φ : ℝ → ℝ))ᶜ :=
    t.dsupport_subset.trans fun x hx ↦ by
      by_cases hxφ : x ∈ tsupport (φ : ℝ → ℝ)
      · exact Or.inl (hU ⟨hx, by linarith [(hφR hxφ).2]⟩)
      · exact Or.inr hxφ
  filter_upwards [hWo.mem_nhdsSet.2 hsub] with x hx
  rcases hx with hxU | hx0
  · simp [show χ x = 1 from interior_subset hxU]
  · simp [image_eq_zero_of_notMem_tsupport hx0]

private theorem left_distrib' (t s u : CausalNonnegDistribution) : t * (s + u) = t * s + t * u := by
  ext φ
  obtain ⟨R, χ, -, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  rw [toDistribution_apply, toDistribution_apply, add_apply, mul_apply_eq_convEval,
    mul_apply_eq_convEval, mul_apply_eq_convEval, convEval_eq t (s + u) hφR hχ hχ,
    convEval_eq t s hφR hχ hχ, convEval_eq t u hφR hχ hχ, toDistribution_add,
    Distribution.tensorProduct_add, _root_.add_apply]

private theorem smul_mul_assoc' (c : ℂ) (t s : CausalNonnegDistribution) :
    (c • t) * s = c • (t * s) := by
  ext φ
  obtain ⟨R, χ, -, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  rw [toDistribution_apply, toDistribution_apply, smul_apply, mul_apply_eq_convEval,
    mul_apply_eq_convEval, convEval_eq (c • t) s hφR hχ hχ, convEval_eq t s hφR hχ hχ,
    toDistribution_smul, Distribution.smul_tensorProduct, _root_.smul_apply]

private theorem top_eq_prod₂₁ :
    (((⊤ : Opens ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ))) =
      (((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) :=
  Subset.antisymm (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial)

private theorem top_eq_prod₁₂ :
    (((⊤ : Opens (ℝ × (ℝ × ℝ))) : Set (ℝ × (ℝ × ℝ)))) =
      (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))) :=
  Subset.antisymm (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial)

private theorem tensorProduct_assoc (T S U : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    (T.tensorProduct S top_eq_prod.subset).tensorProduct U top_eq_prod₂₁.subset =
      Distribution.transportCLM (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) (mapsTo_univ _ _)
        (T.tensorProduct (S.tensorProduct U top_eq_prod.subset) top_eq_prod₁₂.subset) := by
  refine Distribution.tensorProduct_eq (T.tensorProduct S top_eq_prod.subset) U top_eq_prod₂₁
    fun Φ θ ↦ ?_
  let T₁ : 𝓓'((⊤ : Opens ((ℝ × ℝ) × ℝ)), ℂ) :=
    Distribution.transportCLM (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) (mapsTo_univ _ _)
      (T.tensorProduct (S.tensorProduct U top_eq_prod.subset) top_eq_prod₁₂.subset)
  let T₂ : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ) := T.tensorProduct S top_eq_prod.subset
  let D₁ : 𝓓((⊤ : Opens ((ℝ × ℝ) × ℝ)), ℝ) →L[ℝ] ℂ :=
    { toLinearMap := T₁.toLinearMap, cont := map_continuous T₁ }
  let D₂ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) →L[ℝ] ℂ :=
    { toLinearMap := T₂.toLinearMap, cont := map_continuous T₂ }
  let L₁ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) →L[ℝ] ℂ :=
    D₁ ∘L prodSMulCLM θ top_eq_prod₂₁.symm.subset
  let L₂ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) →L[ℝ] ℂ := U θ • D₂
  have hL : L₁ = L₂ := by
    refine TestFunction.ext_prodSMulCLM top_eq_prod fun ψ η ↦ ?_
    change Distribution.transportCLM (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) (mapsTo_univ _ _)
        (T.tensorProduct (S.tensorProduct U top_eq_prod.subset) top_eq_prod₁₂.subset)
        (prodSMulCLM θ top_eq_prod₂₁.symm.subset (prodSMulCLM ψ top_eq_prod.symm.subset η)) =
      U θ * (T.tensorProduct S top_eq_prod.subset (prodSMulCLM ψ top_eq_prod.symm.subset η))
    rw [Distribution.transportCLM_apply]
    have hassoc : (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).transportTestFunction (mapsTo_univ _ _)
          (prodSMulCLM θ top_eq_prod₂₁.symm.subset (prodSMulCLM ψ top_eq_prod.symm.subset η)) =
        prodSMulCLM (prodSMulCLM θ top_eq_prod.symm.subset ψ) top_eq_prod₁₂.symm.subset η := by
      ext ⟨x, y, z⟩
      simp [mul_assoc]
    rw [hassoc, Distribution.tensorProduct_prodSMulCLM, Distribution.tensorProduct_prodSMulCLM,
      Distribution.tensorProduct_prodSMulCLM]
    ring
  have hΦ : D₁ (prodSMulCLM θ top_eq_prod₂₁.symm.subset Φ) = U θ * D₂ Φ :=
    congrArg (fun f ↦ f Φ) hL
  change T₁ (prodSMulCLM θ top_eq_prod₂₁.symm.subset Φ) = U θ * T₂ Φ at hΦ
  simpa [T₁, T₂, mul_comm (U θ)] using hΦ

private theorem complexPairing_convDist_eq (t s : CausalNonnegDistribution)
    {ψ : 𝓓((⊤ : Opens ℝ), ℂ)} {R : ℝ} (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Set.Icc (-R) R)
    {χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (Set.Icc 0 (R + 1)), χ₂ y = 1) :
    ((t * s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)).complexPairing ψ =
      ((t : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct (s : 𝓓'((⊤ : Opens ℝ), ℂ))
        top_eq_prod.subset).complexPairing
        (postcompCLM (𝕜 := ℝ) ofRealCLM
          (cutoffAddPullbackCLM χ₁ χ₂ (postcompCLM (𝕜 := ℝ) reCLM ψ)) +
          I • postcompCLM (𝕜 := ℝ) ofRealCLM
            (cutoffAddPullbackCLM χ₁ χ₂ (postcompCLM (𝕜 := ℝ) imCLM ψ))) := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      tsupport (postcompCLM (𝕜 := ℝ) L ψ : ℝ → ℝ) ⊆ Set.Icc (-R) R := by
    rw [postcompCLM_apply]
    exact (tsupport_comp_subset (map_zero L) ψ).trans hψ
  rw [Distribution.complexPairing_apply, map_add, map_smul,
    Distribution.complexPairing_postcompCLM_ofRealCLM,
    Distribution.complexPairing_postcompCLM_ofRealCLM, smul_eq_mul,
    toDistribution_apply, toDistribution_apply, mul_apply_eq_convEval, mul_apply_eq_convEval,
    convEval_eq t s (hpart reCLM) hχ₁ hχ₂, convEval_eq t s (hpart imCLM) hχ₁ hχ₂]

private def assocTestLeft (χ' χ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ((ℝ × ℝ) × ℝ)), ℝ) where
  toFun p := χ' p.1.1 * χ' p.1.2 * χ (p.1.1 + p.1.2) * χ p.2 * φ (p.1.1 + p.1.2 + p.2)
  contDiff' := by
    have hχ := χ.contDiff; have hχ' := χ'.contDiff; have hφ := φ.contDiff
    fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((χ'.hasCompactSupport.prod χ'.hasCompactSupport).prod χ.hasCompactSupport) fun p hp ↦ ?_
    rcases not_and_or.1 hp with hp12 | hp3
    · rcases not_and_or.1 hp12 with hp1 | hp2
      · simp [image_eq_zero_of_notMem_tsupport hp1]
      · simp [image_eq_zero_of_notMem_tsupport hp2]
    · simp [image_eq_zero_of_notMem_tsupport hp3]
  tsupport_subset' := subset_univ _

private def assocTestRight (χ' χ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens (ℝ × (ℝ × ℝ))), ℝ) where
  toFun p := χ p.1 * χ' p.2.1 * χ' p.2.2 * χ (p.2.1 + p.2.2) * φ (p.1 + p.2.1 + p.2.2)
  contDiff' := by
    have hχ := χ.contDiff; have hχ' := χ'.contDiff; have hφ := φ.contDiff
    fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      (χ.hasCompactSupport.prod (χ'.hasCompactSupport.prod χ'.hasCompactSupport)) fun p hp ↦ ?_
    rcases not_and_or.1 hp with hp1 | hp23
    · simp [image_eq_zero_of_notMem_tsupport hp1]
    · rcases not_and_or.1 hp23 with hp2 | hp3
      · simp [image_eq_zero_of_notMem_tsupport hp2]
      · simp [image_eq_zero_of_notMem_tsupport hp3]
  tsupport_subset' := subset_univ _

private theorem mul_assoc' (t s u : CausalNonnegDistribution) : t * s * u = t * (s * u) := by
  ext φ
  obtain ⟨R, χ, hR, hφR, hχ⟩ := exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  obtain ⟨R', χ', _, hχR', hχ'⟩ := exists_radius_and_cutoff
    (tsupport (χ : ℝ → ℝ) ∪ Set.Icc (-R) R) (χ.hasCompactSupport.union isCompact_Icc)
  have hRR' : R ≤ R' := (hχR' (Or.inr ⟨by linarith, le_rfl⟩)).2
  have hχ_sub : tsupport (χ : ℝ → ℝ) ⊆ Set.Icc (-R') R' := subset_union_left.trans hχR'
  rw [toDistribution_apply, toDistribution_apply, mul_apply_eq_convEval, mul_apply_eq_convEval,
    convEval_eq (t * s) u hφR hχ hχ, Distribution.tensorProduct_apply]
  set ψL := (u : 𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing top_prod_subset (cutoffAddPullbackCLM χ χ φ)
  have hψL_supp : tsupport (ψL : ℝ → ℂ) ⊆ Set.Icc (-R') R' := by
    refine (Distribution.tsupport_partialPairing_subset _ _).trans ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    refine hχ_sub (closure_minimal (fun p hp ↦ ?_)
      ((isClosed_tsupport _).preimage continuous_fst) hxy)
    rw [Function.mem_support, cutoffAddPullbackCLM_apply] at hp
    exact subset_tsupport _ (left_ne_zero_of_mul hp)
  rw [complexPairing_convDist_eq t s hψL_supp hχ' hχ']
  have hL_eq : postcompCLM (𝕜 := ℝ) ofRealCLM
        (cutoffAddPullbackCLM χ' χ' (postcompCLM (𝕜 := ℝ) reCLM ψL)) +
        I • postcompCLM (𝕜 := ℝ) ofRealCLM
          (cutoffAddPullbackCLM χ' χ' (postcompCLM (𝕜 := ℝ) imCLM ψL)) =
      (u : 𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing top_eq_prod₂₁.subset (assocTestLeft χ' χ φ) := by
    ext ⟨x, y⟩
    simp only [_root_.add_apply, _root_.smul_apply, postcompCLM_apply, Function.comp_apply,
      ofRealCLM_apply, cutoffAddPullbackCLM_apply, reCLM_apply, imCLM_apply, smul_eq_mul,
      ofReal_mul, Distribution.partialPairing_apply, ψL]
    have hsl : sliceRight (mapsTo_snd_prod.mono_left top_eq_prod₂₁.subset)
          (assocTestLeft χ' χ φ) (x, y) = (χ' x * χ' y) •
        sliceRight (mapsTo_snd_prod.mono_left top_prod_subset)
          (cutoffAddPullbackCLM χ χ φ) (x + y) := by
      ext z
      simp only [sliceRight_apply, assocTestLeft, TestFunction.coe_mk, _root_.smul_apply,
        cutoffAddPullbackCLM_apply, smul_eq_mul]; ring
    rw [hsl, map_smul, Complex.real_smul]
    set zc := (u : 𝓓'((⊤ : Opens ℝ), ℂ)) (sliceRight (mapsTo_snd_prod.mono_left top_prod_subset)
      (cutoffAddPullbackCLM χ χ φ) (x + y))
    conv_rhs => rw [← re_add_im zc]
    push_cast; ring
  rw [hL_eq, ← Distribution.tensorProduct_apply,
    tensorProduct_assoc (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (s : 𝓓'((⊤ : Opens ℝ), ℂ))
      (u : 𝓓'((⊤ : Opens ℝ), ℂ)),
    Distribution.transportCLM_apply, convEval_eq t (s * u) hφR hχ hχ]
  have hR_eq : ((s * u : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing
        top_prod_subset (cutoffAddPullbackCLM χ χ φ) =
      (((s : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct (u : 𝓓'((⊤ : Opens ℝ), ℂ))
        top_eq_prod.subset).partialPairing top_eq_prod₁₂.subset (assocTestRight χ' χ φ)) := by
    ext x
    rw [Distribution.partialPairing_apply, Distribution.partialPairing_apply]
    set slx := sliceRight (mapsTo_snd_prod.mono_left top_prod_subset)
      (cutoffAddPullbackCLM χ χ φ) x
    have hslx_supp : tsupport (slx : ℝ → ℝ) ⊆ Set.Icc (-R') R' :=
      (tsupport_sliceRight_subset _ _).trans fun w hw ↦ hχ_sub
        (closure_minimal (fun p hp ↦ by
          rw [Function.mem_support, cutoffAddPullbackCLM_apply] at hp
          exact subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hp)))
          ((isClosed_tsupport _).preimage continuous_snd) hw)
    rw [toDistribution_apply, mul_apply_eq_convEval, convEval_eq s u hslx_supp hχ' hχ']
    congr 1; ext ⟨y, z⟩
    simp only [cutoffAddPullbackCLM_apply, slx, sliceRight_apply, assocTestRight,
      TestFunction.coe_mk, ← add_assoc]; ring
  conv_rhs => rw [Distribution.tensorProduct_apply, hR_eq, ← Distribution.tensorProduct_apply]
  have hsupp3 : Distribution.dsupport ((t : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct
        ((s : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct (u : 𝓓'((⊤ : Opens ℝ), ℂ)) top_eq_prod.subset)
        top_eq_prod₁₂.subset) ⊆ Set.Ici (0 : ℝ) ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    (Distribution.dsupport_tensorProduct_subset _ _ top_eq_prod₁₂.subset).trans <|
      prod_mono t.dsupport_subset <|
        (Distribution.dsupport_tensorProduct_subset _ _ top_eq_prod.subset).trans
          (prod_mono s.dsupport_subset u.dsupport_subset)
  refine Distribution.map_eq_map_of_eventuallyEq _ ?_
  set U := interior {r : ℝ | χ r = 1}; set U' := interior {r : ℝ | χ' r = 1}
  have hU : Set.Icc 0 (R + 1) ⊆ U := subset_interior_iff_mem_nhdsSet.2 hχ
  have hU' : Set.Icc 0 (R + 1) ⊆ U' :=
    (Icc_subset_Icc_right (by linarith)).trans (subset_interior_iff_mem_nhdsSet.2 hχ')
  set W : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ U ∩ U' ∧ p.2.1 ∈ U' ∧ p.2.2 ∈ U ∩ U' ∧ p.1 + p.2.1 ∈ U ∧ p.2.1 + p.2.2 ∈ U} ∪
      (fun p : ℝ × (ℝ × ℝ) ↦ p.1 + p.2.1 + p.2.2) ⁻¹' (tsupport (φ : ℝ → ℝ))ᶜ
  have hWo : IsOpen W := by
    have hUo : IsOpen U := isOpen_interior; have hU'o : IsOpen U' := isOpen_interior
    have hW1 : IsOpen {p : ℝ × (ℝ × ℝ) | p.1 ∈ U ∩ U'} := (hUo.inter hU'o).preimage (by fun_prop)
    have hW2 : IsOpen {p : ℝ × (ℝ × ℝ) | p.2.1 ∈ U'} := hU'o.preimage (by fun_prop)
    have hW3 : IsOpen {p : ℝ × (ℝ × ℝ) | p.2.2 ∈ U ∩ U'} := (hUo.inter hU'o).preimage (by fun_prop)
    have hW4 : IsOpen {p : ℝ × (ℝ × ℝ) | p.1 + p.2.1 ∈ U} := hUo.preimage (by fun_prop)
    have hW5 : IsOpen {p : ℝ × (ℝ × ℝ) | p.2.1 + p.2.2 ∈ U} := hUo.preimage (by fun_prop)
    have hW0 : IsOpen ((fun p : ℝ × (ℝ × ℝ) ↦ p.1 + p.2.1 + p.2.2) ⁻¹' (tsupport (φ : ℝ → ℝ))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage (by fun_prop)
    exact (hW1.inter (hW2.inter (hW3.inter (hW4.inter hW5)))).union hW0
  have hsubW : Set.Ici (0 : ℝ) ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ⊆ W := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    by_cases hxyz : x + y + z ∈ tsupport (φ : ℝ → ℝ)
    · have hle : x + y + z ≤ R := (hφR hxyz).2
      have hxI : x ∈ Set.Icc 0 (R + 1) := ⟨hx, by linarith [mem_Ici.1 hy, mem_Ici.1 hz]⟩
      have hyI : y ∈ Set.Icc 0 (R + 1) := ⟨hy, by linarith [mem_Ici.1 hx, mem_Ici.1 hz]⟩
      have hzI : z ∈ Set.Icc 0 (R + 1) := ⟨hz, by linarith [mem_Ici.1 hx, mem_Ici.1 hy]⟩
      have hxyI : x + y ∈ Set.Icc 0 (R + 1) := ⟨add_nonneg hx hy, by linarith [mem_Ici.1 hz]⟩
      have hyzI : y + z ∈ Set.Icc 0 (R + 1) := ⟨add_nonneg hy hz, by linarith [mem_Ici.1 hx]⟩
      exact Or.inl ⟨⟨hU hxI, hU' hxI⟩, hU' hyI, ⟨hU hzI, hU' hzI⟩, hU hxyI, hU hyzI⟩
    · exact Or.inr hxyz
  filter_upwards [hWo.mem_nhdsSet.2 (hsupp3.trans hsubW)] with ⟨x, y, z⟩ hp
  simp only [ContinuousLinearEquiv.transportTestFunction_apply,
    ContinuousLinearEquiv.prodAssoc_symm_apply, assocTestLeft, assocTestRight, TestFunction.coe_mk]
  rcases hp with ⟨⟨hxU, hxU'⟩, hyU', ⟨hzU, hzU'⟩, hxyU, hyzU⟩ | hp0
  · simp [show χ x = 1 from interior_subset hxU, show χ' x = 1 from interior_subset hxU',
      show χ' y = 1 from interior_subset hyU', show χ z = 1 from interior_subset hzU,
      show χ' z = 1 from interior_subset hzU', show χ (x + y) = 1 from interior_subset hxyU,
      show χ (y + z) = 1 from interior_subset hyzU]
  · simp [image_eq_zero_of_notMem_tsupport hp0]

/-- Commutative unital ring structure on `CausalNonnegDistribution` under causal convolution. -/
instance instCommRing : CommRing CausalNonnegDistribution where
  toAddCommGroup := instAddCommGroup
  left_distrib := by exact left_distrib'
  right_distrib t s u := by
    rw [mul_comm' (t + s) u, left_distrib', mul_comm' u t, mul_comm' u s]
  zero_mul t := by simpa using smul_mul_assoc' 0 1 t
  mul_zero t := by
    rw [mul_comm', show (0 : CausalNonnegDistribution) * t = 0 by
      simpa using smul_mul_assoc' 0 1 t]
  mul_assoc := by exact mul_assoc'
  one_mul t := by exact (mul_comm' 1 t).trans (mul_one' t)
  mul_one := by exact mul_one'
  mul_comm := by exact mul_comm'

/-- `ℂ`-algebra structure on `CausalNonnegDistribution` with unit `δ_0`. -/
instance instAlgebraComplex : Algebra ℂ CausalNonnegDistribution :=
  Algebra.ofModule
    (by exact smul_mul_assoc')
    (fun c t s ↦ by rw [mul_comm' t (c • s), smul_mul_assoc', mul_comm' s t])

@[simp, grind =]
theorem toDistribution_algebraMap (c : ℂ) :
    ((algebraMap ℂ CausalNonnegDistribution c : CausalNonnegDistribution) :
      𝓓'((⊤ : Opens ℝ), ℂ)) = c • Distribution.complexDeltaReal 0 := by
  rw [Algebra.algebraMap_eq_smul_one, toDistribution_smul, toDistribution_one]

@[simp, grind =]
theorem algebraMap_apply (c : ℂ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    algebraMap ℂ CausalNonnegDistribution c φ = c * (φ 0 : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, smul_eq_mul]

/-- For `c ≠ 0`, the scalar multiple `algebraMap ℂ CausalNonnegDistribution c = c • δ_0` has
distributional support `{0}`. -/
theorem dsupport_algebraMap {c : ℂ} (hc : c ≠ 0) :
    Distribution.dsupport
      ((algebraMap ℂ CausalNonnegDistribution c : CausalNonnegDistribution) :
        𝓓'((⊤ : Opens ℝ), ℂ)) = {0} := by
  rw [toDistribution_algebraMap]
  exact Distribution.dsupport_smul_complexDeltaReal hc 0

/-- `CausalNonnegDistribution` is nontrivial (`1 ≠ 0`, witnessed by `δ_0`). -/
instance instNontrivial : Nontrivial CausalNonnegDistribution :=
  ⟨⟨1, 0, fun h ↦ by
    have hsupp := congrArg
      (fun u : CausalNonnegDistribution ↦ Distribution.dsupport (u : 𝓓'((⊤ : Opens ℝ), ℂ))) h
    rw [dsupport_one, toDistribution_zero,
      (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl] at hsupp
    exact singleton_ne_empty (0 : ℝ) hsupp⟩⟩

end PaperLib.CausalNonnegDistribution

/-! ### Strictly positive-half-line radical algebra `CausalPosDistribution` -/

namespace PaperLib

/-- Complex-valued distributions on `ℝ` whose distributional support lies in `(0, ∞)`. -/
@[ext]
structure CausalPosDistribution where
  /-- The underlying complex-valued distribution on `ℝ`. -/
  toDistribution : 𝓓'((⊤ : Opens ℝ), ℂ)
  /-- The distributional support lies in the strictly positive open half-line `(0, ∞)`. -/
  dsupport_subset : Distribution.dsupport toDistribution ⊆ Set.Ioi 0

attribute [coe] CausalPosDistribution.toDistribution

end PaperLib

namespace PaperLib.CausalPosDistribution

/-- Coercion of an element of `CausalPosDistribution` to `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
instance instCoeOutDistribution : CoeOut CausalPosDistribution 𝓓'((⊤ : Opens ℝ), ℂ) :=
  ⟨CausalPosDistribution.toDistribution⟩

/-- Evaluation of an element of `CausalPosDistribution` on real-valued test functions on `ℝ`. -/
instance instFunLike : FunLike CausalPosDistribution 𝓓((⊤ : Opens ℝ), ℝ) ℂ where
  coe t := t.toDistribution
  coe_injective _ _ h := CausalPosDistribution.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem toDistribution_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t : 𝓓'((⊤ : Opens ℝ), ℂ)) φ = t φ := by rfl

/-- Canonical inclusion of `CausalPosDistribution` into `CausalNonnegDistribution` as a bare
function. -/
def toNonnegFun (t : CausalPosDistribution) : CausalNonnegDistribution :=
  ⟨t.toDistribution, by exact t.dsupport_subset.trans Set.Ioi_subset_Ici_self⟩

@[simp]
theorem toDistribution_toNonnegFun (t : CausalPosDistribution) :
    ((toNonnegFun t : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by simp [toNonnegFun]

private theorem toNonnegFun_injective : Function.Injective toNonnegFun :=
  fun _ _ h ↦ CausalPosDistribution.ext (by
    simpa only [toDistribution_toNonnegFun] using
      congrArg CausalNonnegDistribution.toDistribution h)

/-- Zero element of `CausalPosDistribution`. -/
instance instZero : Zero CausalPosDistribution :=
  ⟨⟨0, by
    rw [(Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]
    exact empty_subset _⟩⟩

@[simp, grind =]
theorem toDistribution_zero : ((0 : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = 0 := by rfl

@[simp, grind =]
theorem zero_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (0 : CausalPosDistribution) φ = 0 := by rfl

/-- Addition on `CausalPosDistribution`. -/
instance instAdd : Add CausalPosDistribution :=
  ⟨fun t s ↦ ⟨t.toDistribution + s.toDistribution, by
    exact (Distribution.dsupport_add_subset _ _).trans
      (union_subset t.dsupport_subset s.dsupport_subset)⟩⟩

@[simp, grind =]
theorem toDistribution_add (t s : CausalPosDistribution) :
    ((t + s : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) + (s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem add_apply (t s : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t + s) φ = t φ + s φ := by rfl

/-- Negation on `CausalPosDistribution`. -/
instance instNeg : Neg CausalPosDistribution :=
  ⟨fun t ↦ ⟨-t.toDistribution, by
    exact (Distribution.dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]).trans
      t.dsupport_subset⟩⟩

@[simp, grind =]
theorem toDistribution_neg (t : CausalPosDistribution) :
    ((-t : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = -(t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem neg_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-t) φ = -t φ := by rfl

/-- Subtraction on `CausalPosDistribution`. -/
instance instSub : Sub CausalPosDistribution := ⟨fun t s ↦ t + -s⟩

@[simp, grind =]
theorem toDistribution_sub (t s : CausalPosDistribution) :
    ((t - s : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) - (s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by
  exact (sub_eq_add_neg (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (s : 𝓓'((⊤ : Opens ℝ), ℂ))).symm

@[simp, grind =]
theorem sub_apply (t s : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t - s) φ = t φ - s φ := by exact (sub_eq_add_neg (t φ) (s φ)).symm

/-- Scalar multiplication on `CausalPosDistribution`. -/
instance instSMul {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] : SMul M CausalPosDistribution :=
  ⟨fun c t ↦ ⟨c • t.toDistribution, by
    exact (Distribution.dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]).trans
      t.dsupport_subset⟩⟩

@[simp, grind =]
theorem toDistribution_smul {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] (c : M) (t : CausalPosDistribution) :
    ((c • t : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      c • (t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp, grind =]
theorem smul_apply {M : Type*} [Monoid M] [DistribMulAction M ℂ] [SMulCommClass ℝ M ℂ]
    [ContinuousConstSMul M ℂ] (c : M) (t : CausalPosDistribution)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (c • t) φ = c • t φ := by rfl

/-- Additive commutative group structure on `CausalPosDistribution`. -/
instance instAddCommGroup : AddCommGroup CausalPosDistribution :=
  Function.Injective.addCommGroup toDistribution (fun _ _ h ↦ CausalPosDistribution.ext h)
    toDistribution_zero toDistribution_add toDistribution_neg toDistribution_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `ℂ`-module structure on `CausalPosDistribution`. -/
instance instModuleComplex : Module ℂ CausalPosDistribution :=
  Function.Injective.module ℂ
    { toFun := toDistribution, map_zero' := toDistribution_zero, map_add' := toDistribution_add }
    (fun _ _ h ↦ CausalPosDistribution.ext h) toDistribution_smul

/-- Causal convolution on `CausalPosDistribution`, closed on `(0, ∞)` by the positive-margin and
support-additivity lemmas. -/
instance instMul : Mul CausalPosDistribution :=
  ⟨fun t s ↦ ⟨((toNonnegFun t * toNonnegFun s : CausalNonnegDistribution) :
      𝓓'((⊤ : Opens ℝ), ℂ)), by
    obtain ⟨ε₁, hε₁, ht⟩ := Distribution.exists_pos_dsupport_subset_Ici t.dsupport_subset
    obtain ⟨ε₂, hε₂, hs⟩ := Distribution.exists_pos_dsupport_subset_Ici s.dsupport_subset
    exact (CausalNonnegDistribution.dsupport_mul_subset_Ici
      (by simpa [toDistribution_toNonnegFun] using ht)
      (by simpa [toDistribution_toNonnegFun] using hs)).trans
      fun x hx ↦ lt_of_lt_of_le (add_pos hε₁ hε₂) hx⟩⟩

@[simp]
theorem toDistribution_mul (t s : CausalPosDistribution) :
    ((t * s : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      ((toNonnegFun t * toNonnegFun s : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) := by rfl

@[simp] private theorem toNonnegFun_zero : toNonnegFun 0 = 0 := by ext; rfl

@[simp] private theorem toNonnegFun_add (t s : CausalPosDistribution) :
    toNonnegFun (t + s) = toNonnegFun t + toNonnegFun s := by ext; rfl

@[simp] private theorem toNonnegFun_smul (c : ℂ) (t : CausalPosDistribution) :
    toNonnegFun (c • t) = c • toNonnegFun t := by ext; rfl

@[simp] private theorem toNonnegFun_mul (t s : CausalPosDistribution) :
    toNonnegFun (t * s) = toNonnegFun t * toNonnegFun s := by
  apply CausalNonnegDistribution.ext; simp [toNonnegFun]

/-- Non-unital commutative ring structure on `CausalPosDistribution`. -/
instance instNonUnitalCommRing : NonUnitalCommRing CausalPosDistribution where
  toAddCommGroup := instAddCommGroup
  left_distrib t s u := by exact toNonnegFun_injective (by simp [mul_add])
  right_distrib t s u := by exact toNonnegFun_injective (by simp [add_mul])
  zero_mul t := by exact toNonnegFun_injective (by simp)
  mul_zero t := by exact toNonnegFun_injective (by simp)
  mul_assoc t s u := by exact toNonnegFun_injective (by simp [mul_assoc])
  mul_comm t s := by exact toNonnegFun_injective (by simp [mul_comm])

/-- `IsScalarTower` instance for `ℂ` acting on `CausalPosDistribution`. -/
instance instIsScalarTowerComplex :
    IsScalarTower ℂ CausalPosDistribution CausalPosDistribution where
  smul_assoc c t s := by exact toNonnegFun_injective (by simp)

/-- `SMulCommClass` instance for `ℂ` acting on `CausalPosDistribution`. -/
instance instSMulCommClassComplex :
    SMulCommClass ℂ CausalPosDistribution CausalPosDistribution where
  smul_comm c t s := by exact toNonnegFun_injective (by simp)

/-- Canonical injective non-unital `ℂ`-algebra inclusion
`CausalPosDistribution →ₙₐ[ℂ] CausalNonnegDistribution`. -/
def toNonneg : CausalPosDistribution →ₙₐ[ℂ] CausalNonnegDistribution where
  toFun := toNonnegFun
  map_smul' c t := by exact toNonnegFun_smul c t
  map_zero' := by exact toNonnegFun_zero
  map_add' t s := by exact toNonnegFun_add t s
  map_mul' t s := by exact toNonnegFun_mul t s

theorem toNonneg_def (t : CausalPosDistribution) : toNonneg t = toNonnegFun t := by
  simp [toNonneg]

/-- The inclusion `toNonneg` is injective. -/
theorem toNonneg_injective : Function.Injective toNonneg := fun _ _ h ↦
  toNonnegFun_injective (by simpa [toNonneg_def] using h)

@[simp, grind =]
theorem toDistribution_toNonneg (t : CausalPosDistribution) :
    ((toNonneg t : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      (t : 𝓓'((⊤ : Opens ℝ), ℂ)) := by simp [toNonneg_def]

@[simp, grind =]
theorem toNonneg_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    toNonneg t φ = t φ := by
  rw [← CausalNonnegDistribution.toDistribution_apply, toDistribution_toNonneg,
    toDistribution_apply]

/-- The shifted Dirac point mass `δ_a` (`0 < a`) in `CausalPosDistribution`. -/
def delta (a : ℝ) (ha : 0 < a) : CausalPosDistribution :=
  ⟨Distribution.complexDeltaReal a, by simpa [Distribution.dsupport_complexDeltaReal] using ha⟩

@[simp, grind =]
theorem toDistribution_delta (a : ℝ) (ha : 0 < a) :
    ((delta a ha : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      Distribution.complexDeltaReal a := by rfl

@[simp, grind =]
theorem delta_apply (a : ℝ) (ha : 0 < a) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    delta a ha φ = (φ a : ℂ) := by
  exact Distribution.complexDeltaReal_apply a φ

/-- The distributional support of `delta a ha` in `CausalPosDistribution` is `{a}`. -/
theorem dsupport_delta (a : ℝ) (ha : 0 < a) :
    Distribution.dsupport ((delta a ha : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = {a} :=
  Distribution.dsupport_complexDeltaReal a

/-- `CausalPosDistribution` is nontrivial (witnessed by `δ_1` at `1 > 0`). -/
instance instNontrivial : Nontrivial CausalPosDistribution :=
  ⟨⟨delta 1 one_pos, 0, fun h ↦ by
    have hsupp := congrArg
      (fun u : CausalPosDistribution ↦ Distribution.dsupport (u : 𝓓'((⊤ : Opens ℝ), ℂ))) h
    rw [dsupport_delta 1 one_pos, toDistribution_zero,
      (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl] at hsupp
    exact singleton_ne_empty (1 : ℝ) hsupp⟩⟩

/-- **`CausalPosDistribution` has no left multiplicative identity.** Any candidate `e` has support
in `[ε, ∞)` for some `ε > 0`, so `e * δ_{ε / 2}` is supported in `[3ε / 2, ∞)` and cannot equal
`δ_{ε / 2}`. -/
theorem not_exists_one_mul :
    ¬ ∃ e : CausalPosDistribution, ∀ s : CausalPosDistribution, e * s = s := by
  rintro ⟨e, he⟩
  obtain ⟨ε, hε, hsupp⟩ := Distribution.exists_pos_dsupport_subset_Ici e.dsupport_subset
  let s := delta (ε / 2) (half_pos hε)
  have hs : Distribution.dsupport (toNonneg s).toDistribution ⊆ Set.Ici (ε / 2) := by
    simp [s]
  have he' : Distribution.dsupport (toNonneg e).toDistribution ⊆ Set.Ici ε := by simpa using hsupp
  have hmul : Distribution.dsupport (e * s).toDistribution ⊆ Set.Ici (ε + ε / 2) := by
    rw [← toDistribution_toNonneg, map_mul]
    exact CausalNonnegDistribution.dsupport_mul_subset_Ici he' hs
  rw [he s, show (s : 𝓓'((⊤ : Opens ℝ), ℂ)) = (delta (ε / 2) (half_pos hε) : 𝓓'((⊤ : Opens ℝ), ℂ))
    from rfl, dsupport_delta _ (half_pos hε), singleton_subset_iff, mem_Ici] at hmul
  linarith

/-! #### Power-support shift, local finiteness, and the Neumann series -/

private theorem dsupport_toNonneg_pow_subset_Ici_of_subset {t : CausalPosDistribution} {ε : ℝ}
    (ht : Distribution.dsupport (t : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici ε) :
    ∀ n : ℕ, Distribution.dsupport
      ((toNonneg t ^ n : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆ Set.Ici ((n : ℝ) * ε)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have ht' : Distribution.dsupport (toNonneg t).toDistribution ⊆ Set.Ici ε := by simpa using ht
    refine (CausalNonnegDistribution.dsupport_mul_subset_Ici
      (dsupport_toNonneg_pow_subset_Ici_of_subset ht n) ht').trans ?_
    have heq : (n : ℝ) * ε + ε = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring
    rw [heq]

/-- **Power-support shift.** For every `t : CausalPosDistribution`, there exists `ε > 0` such that
`dsupport (toNonneg t ^ n) ⊆ [n * ε, ∞)` for all `n ≥ 1`. -/
theorem exists_pos_dsupport_toNonneg_pow_subset_Ici (t : CausalPosDistribution) :
    ∃ ε > 0, ∀ n : ℕ, 1 ≤ n →
      Distribution.dsupport
        ((toNonneg t ^ n : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) ⊆
          Set.Ici ((n : ℝ) * ε) := by
  obtain ⟨ε, hε, ht⟩ := Distribution.exists_pos_dsupport_subset_Ici t.dsupport_subset
  exact ⟨ε, hε, fun n _ ↦ dsupport_toNonneg_pow_subset_Ici_of_subset ht n⟩

/-- Uniform vanishing of high convolution powers on tests supported in any fixed compact set. -/
theorem exists_nat_toNonneg_pow_apply_eq_zero_of_isCompact (t : CausalPosDistribution)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ K →
      ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ = 0 := by
  obtain ⟨ε, hε, ht⟩ := Distribution.exists_pos_dsupport_subset_Ici t.dsupport_subset
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R := max r 0
  obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
  refine ⟨N, fun n hn φ hφK ↦ ?_⟩
  have hRn : R < ((n + 1 : ℕ) : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn))
  refine Distribution.map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun x hxφ hxt ↦ ?_)
  have hxr : x ∈ Metric.closedBall (0 : ℝ) R :=
    Metric.closedBall_subset_closedBall (le_max_left r 0) (hr (hφK hxφ))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hxr
  have hxge : ((n + 1 : ℕ) : ℝ) * ε ≤ x :=
    dsupport_toNonneg_pow_subset_Ici_of_subset ht (n + 1) hxt
  linarith [hxr.2]

/-- For every test function `φ`, only finitely many convolution powers `toNonneg t ^ (n + 1)` are
nonzero at `φ`. -/
theorem finite_toNonneg_pow_apply_ne_zero (t : CausalPosDistribution)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    {n : ℕ |
      ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_toNonneg_pow_apply_eq_zero_of_isCompact t φ.hasCompactSupport
  refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ Finset.mem_range.2 ?_
  by_contra hge; exact hn (hN n (not_lt.mp hge) φ Subset.rfl)

/-- For every test function `φ`, the Neumann series `n ↦ (toNonneg t ^ (n + 1)) φ` is summable. -/
theorem summable_toNonneg_pow_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Summable
      (fun n : ℕ ↦ ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ) :=
  summable_of_ne_finset_zero (s := (finite_toNonneg_pow_apply_ne_zero t φ).toFinset)
    fun n hn ↦ by simpa using hn

/-- Pointwise convergence `(toNonneg t ^ (n + 1)) φ → 0` as `n → ∞` for every test function
`φ`. -/
theorem tendsto_toNonneg_pow_apply_zero (t : CausalPosDistribution)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ)
      Filter.atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_toNonneg_pow_apply_eq_zero_of_isCompact t φ.hasCompactSupport
  exact tendsto_atTop_of_eventually_const fun n hn ↦ hN n hn φ Subset.rfl

/-- On every compact set `K : Compacts ℝ`, the Neumann series `∑' n, (toNonneg t ^ (n + 1)) φ`
reduces uniformly to a finite sum for all `φ` supported in `K`. -/
theorem exists_tsum_toNonneg_pow_eq_sum_of_compacts (t : CausalPosDistribution) (K : Compacts ℝ) :
    ∃ N : ℕ, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ K →
      (∑' n : ℕ,
        ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ) =
      ∑ n ∈ Finset.range N,
        ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ := by
  obtain ⟨N, hN⟩ := exists_nat_toNonneg_pow_apply_eq_zero_of_isCompact t K.isCompact
  exact ⟨N, fun φ hφ ↦ tsum_eq_sum fun n hn ↦
    hN n (not_lt.mp (Finset.mem_range.not.mp hn)) φ hφ⟩

/-- Underlying distribution of the locally finite Neumann series `∑' n, toNonneg t ^ (n + 1)`,
proved LF-continuous via `TestFunction.continuous_iff_continuous_comp`. -/
def neumannDist (t : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  let L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun φ ↦
        ∑' n : ℕ, ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ
      map_add' φ ψ := by
        obtain ⟨N, hN⟩ := exists_tsum_toNonneg_pow_eq_sum_of_compacts t
          ⟨_, φ.hasCompactSupport.union ψ.hasCompactSupport⟩
        rw [hN (φ + ψ) (tsupport_add (φ : ℝ → ℝ) (ψ : ℝ → ℝ)), hN φ subset_union_left,
          hN ψ subset_union_right, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ map_add _ φ ψ
      map_smul' c φ := by
        obtain ⟨N, hN⟩ := exists_tsum_toNonneg_pow_eq_sum_of_compacts t ⟨_, φ.hasCompactSupport⟩
        rw [hN (c • φ) (closure_mono (Function.support_const_smul_subset c (φ : ℝ → ℝ))),
          hN φ Subset.rfl, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ map_smul _ c φ }
  { toLinearMap := L
    cont := show Continuous ⇑L by
      rw [TestFunction.continuous_iff_continuous_comp]
      intro K hK
      obtain ⟨N, hN⟩ := exists_tsum_toNonneg_pow_eq_sum_of_compacts t K
      let S : 𝓓'((⊤ : Opens ℝ), ℂ) :=
        ∑ n ∈ Finset.range N,
          ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ))
      have heq : ⇑L ∘ TestFunction.ofSupportedIn hK = ⇑S ∘ TestFunction.ofSupportedIn hK := by
        ext f
        simpa [L, S, _root_.sum_apply] using hN (TestFunction.ofSupportedIn hK f) f.tsupport_subset
      rw [heq]
      exact (map_continuous S).comp (TestFunction.continuous_ofSupportedIn hK) }

@[simp, grind =]
theorem neumannDist_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    neumannDist t φ =
      ∑' n : ℕ, ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ := by
  rfl

/-- The distributional support of `neumannDist t` lies in `(0, ∞)`. -/
theorem dsupport_neumannDist_subset_Ioi (t : CausalPosDistribution) :
    Distribution.dsupport (neumannDist t) ⊆ Set.Ioi 0 := by
  obtain ⟨ε, hε, ht⟩ := Distribution.exists_pos_dsupport_subset_Ici t.dsupport_subset
  have hsub : Distribution.dsupport (neumannDist t) ⊆ Set.Ici ε := by
    refine sInter_subset_of_mem ⟨fun φ hφ ↦ ?_, isClosed_Ici⟩
    rw [compl_Ici] at hφ
    rw [neumannDist_apply]
    have hzero (n : ℕ) :
        ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ = 0 := by
      refine Distribution.map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun x hxφ hxt ↦ ?_)
      have hxlt : x < ε := hφ hxφ
      have hxge : ((n + 1 : ℕ) : ℝ) * ε ≤ x :=
        dsupport_toNonneg_pow_subset_Ici_of_subset ht (n + 1) hxt
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    simp [hzero]
  exact hsub.trans fun x hx ↦ lt_of_lt_of_le hε hx

/-- **Exact distributional Neumann series** `∑' n : ℕ, t ^ (n + 1)` on `CausalPosDistribution`. -/
def neumannSum (t : CausalPosDistribution) : CausalPosDistribution :=
  ⟨neumannDist t, by exact dsupport_neumannDist_subset_Ioi t⟩

theorem neumannSum_def (t : CausalPosDistribution) :
    neumannSum t = ⟨neumannDist t, dsupport_neumannDist_subset_Ioi t⟩ := by rfl

@[simp, grind =]
theorem toDistribution_neumannSum (t : CausalPosDistribution) :
    ((neumannSum t : CausalPosDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) = neumannDist t := by rfl

@[simp, grind =]
theorem neumannSum_apply (t : CausalPosDistribution) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    neumannSum t φ =
      ∑' n : ℕ, ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ := by
  rfl

/-- **Left Neumann resolvent identity**: `neumannSum t - t - t * neumannSum t = 0`. -/
theorem neumannSum_sub_sub_mul_eq_zero (t : CausalPosDistribution) :
    neumannSum t - t - t * neumannSum t = 0 := by
  ext φ
  rw [toDistribution_apply, toDistribution_apply, zero_apply, sub_apply, sub_apply]
  obtain ⟨R, χ, -, hφR, hχ⟩ :=
    CausalNonnegDistribution.exists_radius_and_cutoff (tsupport (φ : ℝ → ℝ)) φ.hasCompactSupport
  obtain ⟨N, hN⟩ := exists_nat_toNonneg_pow_apply_eq_zero_of_isCompact t
    (χ.hasCompactSupport.union φ.hasCompactSupport)
  have hmul : (t * neumannSum t) φ =
      ∑ n ∈ Finset.range N,
        ((toNonneg t ^ (n + 2) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ := by
    rw [← toNonneg_apply, map_mul,
      CausalNonnegDistribution.mul_apply_eq_tensorProduct _ _ hφR hχ hχ,
      Distribution.tensorProduct_apply]
    set Φ := CausalNonnegDistribution.cutoffAddPullbackCLM χ χ φ
    have hpart : ((toNonneg (neumannSum t) : CausalNonnegDistribution) :
          𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing CausalNonnegDistribution.top_prod_subset Φ =
        ∑ n ∈ Finset.range N,
          ((toNonneg t ^ (n + 1) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)).partialPairing
            CausalNonnegDistribution.top_prod_subset Φ := by
      ext x
      rw [Distribution.partialPairing_apply, toDistribution_toNonneg, toDistribution_neumannSum,
        neumannDist_apply, _root_.sum_apply]
      have hsl_supp : tsupport
          (sliceRight (mapsTo_snd_prod.mono_left CausalNonnegDistribution.top_prod_subset)
            Φ x : ℝ → ℝ) ⊆ tsupport (χ : ℝ → ℝ) ∪ tsupport (φ : ℝ → ℝ) := by
        refine (tsupport_sliceRight_subset _ _).trans fun y hy ↦ subset_union_left ?_
        have hsupp : tsupport (Φ : ℝ × ℝ → ℝ) ⊆ Prod.snd ⁻¹' tsupport (χ : ℝ → ℝ) := by
          refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport _).preimage continuous_snd)
          rw [Function.mem_support, CausalNonnegDistribution.cutoffAddPullbackCLM_apply] at hp
          exact subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hp))
        exact hsupp hy
      rw [tsum_eq_sum fun n hn ↦ hN n (not_lt.mp (Finset.mem_range.not.mp hn)) _ hsl_supp]
      exact Finset.sum_congr rfl fun n _ ↦ (Distribution.partialPairing_apply _ _ _).symm
    rw [hpart, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Distribution.tensorProduct_apply,
      ← CausalNonnegDistribution.mul_apply_eq_tensorProduct (toNonneg t) (toNonneg t ^ (n + 1))
        hφR hχ hχ,
      ← pow_succ' (toNonneg t) (n + 1), CausalNonnegDistribution.toDistribution_apply]
  have hsum : neumannSum t φ =
      (∑ n ∈ Finset.range N,
        ((toNonneg t ^ (n + 2) : CausalNonnegDistribution) : 𝓓'((⊤ : Opens ℝ), ℂ)) φ) + t φ := by
    rw [neumannSum_apply,
      tsum_eq_sum (s := Finset.range (N + 1)) fun m hm ↦
        hN m (by have hge := not_lt.mp (Finset.mem_range.not.mp hm); omega) φ subset_union_right,
      Finset.sum_range_succ']
    simp [pow_one]
  rw [hmul, hsum]; ring

/-- **Right Neumann resolvent identity**: `neumannSum t - t - neumannSum t * t = 0`. -/
theorem neumannSum_sub_sub_mul_right_eq_zero (t : CausalPosDistribution) :
    neumannSum t - t - neumannSum t * t = 0 := by
  rw [mul_comm (neumannSum t) t, neumannSum_sub_sub_mul_eq_zero]

/-- **Every element of `CausalPosDistribution` is quasiregular.** -/
theorem isQuasiregular (t : CausalPosDistribution) : IsQuasiregular t := by
  rw [isQuasiregular_iff]
  refine ⟨neumannSum (-t), ?_, ?_⟩
  · have h := neumannSum_sub_sub_mul_eq_zero (-t)
    rwa [sub_neg_eq_add, neg_mul, sub_neg_eq_add] at h
  · have h := neumannSum_sub_sub_mul_right_eq_zero (-t)
    rwa [sub_neg_eq_add, mul_neg, sub_neg_eq_add, add_comm (neumannSum (-t)) t] at h

/-- **`CausalPosDistribution` is a Jacobson radical non-unital `ℂ`-algebra.** -/
@[simp]
theorem nonUnitalJacobson_eq_top : TauCeti.nonUnitalJacobson ℂ CausalPosDistribution = ⊤ := by
  rw [eq_top_iff]; intro t _
  rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
  exact fun r b ↦ isQuasiregular (r • t + b * t)

/-- **Direct-sum uniqueness** of `ℂ • δ_0` and `CausalPosDistribution` inside
`CausalNonnegDistribution`, since `0 ∉ (0, ∞)` whereas `dsupport (c • δ_0) = {0}` for `c ≠ 0`. -/
@[simp]
theorem algebraMap_add_toNonneg_eq_zero_iff (c : ℂ) (t : CausalPosDistribution) :
    algebraMap ℂ CausalNonnegDistribution c + toNonneg t = 0 ↔ c = 0 ∧ t = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, ht⟩ ↦ by simp [hc, ht]⟩
  have hc : c = 0 := by
    by_contra hc
    have heq : algebraMap ℂ CausalNonnegDistribution c = toNonneg (-t) := by
      rw [map_neg, eq_neg_iff_add_eq_zero]; exact h
    have hsupp := congrArg
      (fun u : CausalNonnegDistribution ↦ Distribution.dsupport (u : 𝓓'((⊤ : Opens ℝ), ℂ))) heq
    rw [CausalNonnegDistribution.dsupport_algebraMap hc, toDistribution_toNonneg] at hsupp
    exact lt_irrefl (0 : ℝ) ((-t).dsupport_subset (hsupp ▸ mem_singleton 0))
  rw [hc, map_zero, zero_add] at h
  exact ⟨hc, toNonneg_injective (h.trans (map_zero toNonneg).symm)⟩

end PaperLib.CausalPosDistribution

namespace PaperLib.CausalNonnegDistribution

/-! ### Unital subalgebra `ℂ • δ_0 + CausalPosDistribution` and isomorphism with `Unitization` -/

/-- The unital `ℂ`-subalgebra `ℂ • δ_0 + CausalPosDistribution` of `CausalNonnegDistribution`. -/
def causalUnitizedSubalgebra : Subalgebra ℂ CausalNonnegDistribution where
  carrier := {u | ∃ (c : ℂ) (t : CausalPosDistribution),
    u = algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t}
  mul_mem' := by
    rintro _ _ ⟨c₁, t₁, rfl⟩ ⟨c₂, t₂, rfl⟩
    let Φ := CausalPosDistribution.toNonneg.toAlgHom
    have h1 : algebraMap ℂ CausalNonnegDistribution c₁ + CausalPosDistribution.toNonneg t₁ =
        Φ (.mk (c₁, t₁)) := by simp [Φ]
    have h2 : algebraMap ℂ CausalNonnegDistribution c₂ + CausalPosDistribution.toNonneg t₂ =
        Φ (.mk (c₂, t₂)) := by simp [Φ]
    refine ⟨(Unitization.mk (c₁, t₁) * Unitization.mk (c₂, t₂)).fst,
      (Unitization.mk (c₁, t₁) * Unitization.mk (c₂, t₂)).snd, ?_⟩
    rw [h1, h2, ← map_mul]; simp [Φ]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, t₁, rfl⟩ ⟨c₂, t₂, rfl⟩
    exact ⟨c₁ + c₂, t₁ + t₂, by simp only [map_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, by simp⟩

@[simp, grind =]
theorem mem_causalUnitizedSubalgebra {u : CausalNonnegDistribution} :
    u ∈ causalUnitizedSubalgebra ↔
      ∃ (c : ℂ) (t : CausalPosDistribution),
        u = algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t := by rfl

private theorem toNonneg_toAlgHom_injective :
    Function.Injective CausalPosDistribution.toNonneg.toAlgHom := by
  intro x y h
  have h0 : CausalPosDistribution.toNonneg.toAlgHom (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨hfst, hsnd⟩ :=
    (CausalPosDistribution.algebraMap_add_toNonneg_eq_zero_iff (x - y).fst (x - y).snd).mp
      (by simpa using h0)
  exact sub_eq_zero.mp (Unitization.ext hfst hsnd)

private def causalUnitizedHom :
    Unitization ℂ CausalPosDistribution →ₐ[ℂ] causalUnitizedSubalgebra where
  toFun x := ⟨CausalPosDistribution.toNonneg.toAlgHom x, ⟨x.fst, x.snd, by simp⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' c := Subtype.ext (AlgHomClass.commutes _ c)

/-- Canonical `ℂ`-algebra isomorphism from `Unitization ℂ CausalPosDistribution` onto the unital
subalgebra `causalUnitizedSubalgebra` (`(c, t) ↦ c • δ_0 + t`). -/
def causalUnitizedAlgEquiv :
    Unitization ℂ CausalPosDistribution ≃ₐ[ℂ] causalUnitizedSubalgebra :=
  AlgEquiv.ofBijective causalUnitizedHom
    ⟨fun _ _ h ↦ toNonneg_toAlgHom_injective (congrArg Subtype.val h),
      fun ⟨_, c, t, hu⟩ ↦ ⟨Unitization.mk (c, t),
        Subtype.ext (by simpa [causalUnitizedHom] using hu.symm)⟩⟩

@[simp, grind =]
theorem coe_causalUnitizedAlgEquiv (x : Unitization ℂ CausalPosDistribution) :
    (causalUnitizedAlgEquiv x : CausalNonnegDistribution) =
      algebraMap ℂ CausalNonnegDistribution x.fst + CausalPosDistribution.toNonneg x.snd := by
  simp [causalUnitizedAlgEquiv, causalUnitizedHom]

/-- Symmetric `ℂ`-algebra isomorphism from `causalUnitizedSubalgebra` onto
`Unitization ℂ CausalPosDistribution` sending `c • δ_0 + t ↦ (c, t)`. -/
def causalUnitizedToUnitization :
    causalUnitizedSubalgebra ≃ₐ[ℂ] Unitization ℂ CausalPosDistribution :=
  causalUnitizedAlgEquiv.symm

theorem causalUnitizedToUnitization_def :
    causalUnitizedToUnitization = causalUnitizedAlgEquiv.symm := by rfl

@[simp]
theorem causalUnitizedToUnitization_symm :
    causalUnitizedToUnitization.symm = causalUnitizedAlgEquiv := by rfl

@[simp, grind =]
theorem causalUnitizedToUnitization_mk (c : ℂ) (t : CausalPosDistribution)
    (h : algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t ∈
      causalUnitizedSubalgebra) :
    causalUnitizedToUnitization
      ⟨algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t, h⟩ =
      Unitization.mk (c, t) := by
  apply causalUnitizedAlgEquiv.injective
  ext1
  simp [causalUnitizedToUnitization]

/-- The canonical scalar extraction character `causalUnitizedSubalgebra →ₐ[ℂ] ℂ`, defined by
composing `Unitization.fstHom` with `causalUnitizedToUnitization`. -/
def causalUnitizedScalarHom : causalUnitizedSubalgebra →ₐ[ℂ] ℂ :=
  (Unitization.fstHom ℂ CausalPosDistribution).comp causalUnitizedToUnitization.toAlgHom

theorem causalUnitizedScalarHom_def :
    causalUnitizedScalarHom =
      (Unitization.fstHom ℂ CausalPosDistribution).comp causalUnitizedToUnitization.toAlgHom := by
  rfl

@[simp, grind =]
theorem causalUnitizedScalarHom_mk (c : ℂ) (t : CausalPosDistribution)
    (h : algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t ∈
      causalUnitizedSubalgebra) :
    causalUnitizedScalarHom
      ⟨algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t, h⟩ = c := by
  simp [causalUnitizedScalarHom]

@[simp]
theorem fstHom_comp_causalUnitizedToUnitization_mk (c : ℂ) (t : CausalPosDistribution)
    (h : algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t ∈
      causalUnitizedSubalgebra) :
    ((Unitization.fstHom ℂ CausalPosDistribution).comp causalUnitizedToUnitization.toAlgHom)
      ⟨algebraMap ℂ CausalNonnegDistribution c + CausalPosDistribution.toNonneg t, h⟩ = c := by
  simp

end PaperLib.CausalNonnegDistribution

end
