module

public import PaperLib.Analysis.Distribution.PointSupport
public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.Translation

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TensorProduct
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Compactly Supported Distributions and Convolution on `ℝ`

This module develops smooth pairing for compactly supported complex-valued distributions on `ℝ`
with `SmoothMap (⊤ : Opens ℝ) ℂ` (`𝓔(ℝ, ℂ)`), convolution `PaperLib.Distribution.compactConv` of
a compactly supported distribution with an arbitrary distribution on `ℝ`, and the bundled
commutative complex convolution algebra `PaperLib.CompactlySupportedDistribution` (`𝓔'(ℝ)`).

## Main declarations

* `PaperLib.Distribution.dsupport_neg_eq`, `PaperLib.Distribution.complexDeltaReal`,
  `PaperLib.Distribution.complexPairing_complexDeltaReal`,
  `PaperLib.Distribution.dsupport_complexDeltaReal`,
  `PaperLib.Distribution.deltaDerivSMul_zero_one`.
* `PaperLib.SmoothMap.smulCutoffToTestFunctionCLM`, `PaperLib.Distribution.pairSmooth`,
  `PaperLib.Distribution.pairSmooth_eq_complexPairing`,
  `PaperLib.Distribution.pairSmooth_ofContDiff_testFunction`,
  `PaperLib.Distribution.pairSmooth_lineDerivOp_one`.
* `PaperLib.Distribution.translateRealCLM`, `PaperLib.Distribution.dsupport_translateRealCLM`.
* `PaperLib.Distribution.convSmoothCLM`,
  `PaperLib.Distribution.iteratedDeriv_extend_convSmoothCLM`,
  `PaperLib.Distribution.exists_norm_iteratedDeriv_convSmoothCLM_le`.
* `PaperLib.Distribution.compactConv`, `PaperLib.Distribution.dsupport_compactConv_subset`,
  `PaperLib.Distribution.compactConv_assoc`, `PaperLib.Distribution.compactConv_comm`.
* `PaperLib.CompactlySupportedDistribution`, `PaperLib.CompactlySupportedDistribution.dirac`,
  `PaperLib.CompactlySupportedDistribution.diracGroupHom`,
  `PaperLib.CompactlySupportedDistribution.evalSmooth`,
  `PaperLib.CompactlySupportedDistribution.linearIndependent_dirac`,
  `PaperLib.CompactlySupportedDistribution.exists_infinite_dsupport`.
-/

public section
noncomputable section

open Complex Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Pointwise Topology

/-! ### Support compactness helpers and complex Dirac distributions on `ℝ` -/

namespace PaperLib.Distribution

open _root_.Distribution

section CompactDSupport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {Ω : Opens E}

/-- Negation preserves distributional support. -/
theorem dsupport_neg_eq [IsTopologicalAddGroup F] (t : 𝓓'(Ω, F)) :
    dsupport (-t) = dsupport t :=
  Subset.antisymm (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])
    (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simpa using hs φ hφ)

private lemma isCompact_dsupport_neg [IsTopologicalAddGroup F] {t : 𝓓'(Ω, F)}
    (ht : IsCompact (dsupport t)) : IsCompact (dsupport (-t)) := by rwa [dsupport_neg_eq]

private lemma isCompact_dsupport_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [ContinuousConstSMul 𝕜 F] (c : 𝕜) {t : 𝓓'(Ω, F)}
    (ht : IsCompact (dsupport t)) : IsCompact (dsupport (c • t)) :=
  ht.of_isClosed_subset isClosed_dsupport
    (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])

private lemma isCompact_dsupport_lineDerivOp [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (v : E) {t : 𝓓'(Ω, F)} (ht : IsCompact (dsupport t)) :
    IsCompact (dsupport (∂_{v} t : 𝓓'(Ω, F))) :=
  ht.of_isClosed_subset isClosed_dsupport (dsupport_lineDerivOp_subset v)

end CompactDSupport

section ComplexDelta

/-- The complex-valued Dirac point mass `δ_a` on `ℝ`, sending `φ` to `(φ a : ℂ)`. -/
def complexDeltaReal (a : ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) := mapCLM ofRealCLM (delta a)

/-- Definitional unfolding of `PaperLib.Distribution.complexDeltaReal`. -/
theorem complexDeltaReal_def (a : ℝ) :
    complexDeltaReal a = mapCLM ofRealCLM (delta a : 𝓓'((⊤ : Opens ℝ), ℝ)) := by rfl

@[simp, grind =] theorem complexDeltaReal_apply (a : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    complexDeltaReal a φ = (φ a : ℂ) := by rfl

/-- Evaluating `complexPairing` of `complexDeltaReal a` on `ψ ∈ 𝓓((⊤ : Opens ℝ), ℂ)` gives
`ψ a`. -/
@[simp, grind =] theorem complexPairing_complexDeltaReal (a : ℝ) (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    (complexDeltaReal a).complexPairing ψ = ψ a :=
  complexPairing_mapCLM_ofRealCLM_delta a ψ

/-- At order `0`, `deltaDerivSMul a 0 c` on `(⊤ : Opens ℝ)` equals `c • complexDeltaReal a`. -/
theorem deltaDerivSMul_zero_eq_smul_complexDeltaReal (a : ℝ) (c : ℂ) :
    (deltaDerivSMul a 0 c : 𝓓'((⊤ : Opens ℝ), ℂ)) = c • complexDeltaReal a := by
  ext φ; simp [Complex.real_smul, mul_comm]

/-- Bridge to `Distribution.deltaDerivSMul`: `deltaDerivSMul a 0 1 = complexDeltaReal a`. -/
@[simp, grind =] theorem deltaDerivSMul_zero_one (a : ℝ) :
    (deltaDerivSMul a 0 (1 : ℂ) : 𝓓'((⊤ : Opens ℝ), ℂ)) = complexDeltaReal a := by
  rw [deltaDerivSMul_zero_eq_smul_complexDeltaReal, one_smul]

/-- Iterating `∂_1` on `complexDeltaReal a` produces `deltaDerivSMul a k 1`. -/
theorem iterate_lineDerivOp_one_complexDeltaReal (a : ℝ) (k : ℕ) :
    ((lineDerivOp (1 : ℝ))^[k] (complexDeltaReal a)) =
      (deltaDerivSMul a k (1 : ℂ) : 𝓓'((⊤ : Opens ℝ), ℂ)) := by
  ext φ
  rw [iterate_lineDerivOp_apply_apply, complexDeltaReal_apply,
    TestFunction.coe_iterate_lineDerivOp_one,
    ← iteratedDeriv_eq_iterate, deltaDerivSMul_apply]
  simp [Complex.real_smul]

/-- The distributional support of `complexDeltaReal a` on `ℝ` is `{a}`. -/
@[simp, grind =] theorem dsupport_complexDeltaReal (a : ℝ) :
    dsupport (complexDeltaReal a) = {a} := by
  rw [← deltaDerivSMul_zero_one a]; exact dsupport_deltaDerivSMul_eq (mem_univ a) 0 one_ne_zero

/-- Every `complexDeltaReal a` has compact distributional support. -/
theorem isCompact_dsupport_complexDeltaReal (a : ℝ) :
    IsCompact (dsupport (complexDeltaReal a)) := by
  rw [dsupport_complexDeltaReal]; exact isCompact_singleton

/-- Every `deltaDerivSMul a k c` on `(⊤ : Opens ℝ)` has compact distributional support. -/
theorem isCompact_dsupport_deltaDerivSMul (a : ℝ) (k : ℕ) (c : ℂ) :
    IsCompact (dsupport (deltaDerivSMul a k c : 𝓓'((⊤ : Opens ℝ), ℂ))) :=
  isCompact_singleton.of_isClosed_subset isClosed_dsupport (dsupport_deltaDerivSMul_subset a k c)

end ComplexDelta

end PaperLib.Distribution

/-! ### Cutoff multiplication on `SmoothMap` and canonical smooth pairing -/

namespace PaperLib.SmoothMap

open _root_.SmoothMap

/-- Continuous `ℂ`-linear cutoff multiplication `φ ↦ χ • φ` sending `φ : SmoothMap (⊤ : Opens ℝ) ℂ`
to `𝓓((⊤ : Opens ℝ), ℂ)` for a real cutoff `χ ∈ 𝓓((⊤ : Opens ℝ), ℝ)`. -/
def smulCutoffToTestFunctionCLM (χ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    SmoothMap (⊤ : Opens ℝ) ℂ →L[ℂ] 𝓓((⊤ : Opens ℝ), ℂ) :=
  let K : Compacts ℝ := ⟨tsupport (χ : ℝ → ℝ), χ.hasCompactSupport⟩
  let K_top : Compacts (⊤ : Opens ℝ) :=
    K.map (fun x : ℝ ↦ ⟨x, mem_univ x⟩) (continuous_id.subtype_mk fun x ↦ mem_univ x)
  let P : SmoothMap (⊤ : Opens ℝ) ℂ →ₗ[ℂ] 𝓓^{⊤}_{K}(ℝ, ℂ) :=
    { toFun φ := ⟨fun x ↦ (χ x : ℂ) * φ.extend x,
        (ofRealCLM.contDiff.comp χ.contDiff).mul (contDiffOn_univ.mp φ.contDiffOn_extend),
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' φ ψ := ContDiffMapSupportedIn.ext fun x ↦ by
        change (χ x : ℂ) * (φ + ψ).extend x = (χ x : ℂ) * φ.extend x + (χ x : ℂ) * ψ.extend x
        rw [SmoothMap.extend_add, Pi.add_apply, mul_add]
      map_smul' c φ := ContDiffMapSupportedIn.ext fun x ↦ by
        change (χ x : ℂ) * (c • φ).extend x = c * ((χ x : ℂ) * φ.extend x)
        rw [SmoothMap.extend_smul, Pi.smul_apply, smul_eq_mul]; ring }
  let L : SmoothMap (⊤ : Opens ℝ) ℂ →L[ℂ] 𝓓^{⊤}_{K}(ℝ, ℂ) :=
    { toLinearMap := P
      cont := by
        classical
        refine WithSeminorms.continuous_of_isBounded
          (SmoothMap.withSeminorms_seminormFamily (Ω := (⊤ : Opens ℝ)) (F := ℂ) ℂ)
          (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K) P (.of_real fun i ↦ ?_)
        have hχ_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
            ∀ x : ℝ, ‖iteratedFDeriv ℝ j (χ : ℝ → ℝ) x‖ ≤ B := fun j ↦ by
          obtain ⟨B, hB⟩ := ((χ.contDiff.continuous_iteratedFDeriv
            (mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
            ((χ.hasCompactSupport.iteratedFDeriv j).comp_left norm_zero)
          exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB (mem_range_self x)).trans (le_max_right _ _)⟩
        choose B hB_nonneg hB using hχ_bound
        let C : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
        let s : Finset (Compacts (⊤ : Opens ℝ) × ℕ) :=
          (Finset.range (i + 1)).image (fun j ↦ (K_top, j))
        refine ⟨s, C, fun φ ↦ ((P φ).seminorm_le_iff ℂ (by positivity) i).2 fun _ x _ ↦ ?_⟩
        by_cases hxK : x ∈ (K : Set ℝ)
        · have hfun : (P φ : ℝ → ℂ) = fun y ↦ (χ y : ℝ) • φ.extend y := funext fun y ↦ by
            change (χ y : ℂ) * φ.extend y = (χ y : ℝ) • φ.extend y; rw [Complex.real_smul]
          rw [hfun]
          refine (norm_iteratedFDeriv_smul_le (n := i)
            (χ.contDiff.of_le (by exact_mod_cast le_top))
            ((contDiffOn_univ.mp φ.contDiffOn_extend).of_le (by exact_mod_cast le_top))
            x le_rfl).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hij_mem : (K_top, i - j) ∈ s :=
            Finset.mem_image.mpr ⟨i - j, Finset.mem_range.mpr (by omega), rfl⟩
          have h1 := SmoothMap.le_seminorm ℂ K_top (i - j) φ ⟨x, hxK, rfl⟩
          rw [SmoothMap.iteratedFDerivWithin_extend_eq_iteratedFDeriv φ (i - j) (mem_univ x)] at h1
          have hφ_le := h1.trans (Seminorm.le_def.mp
            (Finset.le_sup (f := SmoothMap.seminormFamily ℂ (⊤ : Opens ℝ) ℂ) hij_mem) φ)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hB j x) (Nat.cast_nonneg _)) hφ_le
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j))
        · have hx_not : x ∉ tsupport (iteratedFDeriv ℝ i (P φ : ℝ → ℂ)) :=
            fun h ↦ hxK ((P φ).tsupport_subset (tsupport_iteratedFDeriv_subset i h))
          rw [image_eq_zero_of_notMem_tsupport hx_not, norm_zero]
          exact mul_nonneg hC_nonneg (apply_nonneg _ _) }
  (TestFunction.ofSupportedInCLM ℂ (K := K) (subset_univ _)).comp L

@[simp, grind =] theorem smulCutoffToTestFunctionCLM_apply (χ : 𝓓((⊤ : Opens ℝ), ℝ))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) (x : ℝ) :
    smulCutoffToTestFunctionCLM χ φ x = (χ x : ℂ) * φ ⟨x, mem_univ x⟩ := by
  change (χ x : ℂ) * φ.extend x = (χ x : ℂ) * φ ⟨x, mem_univ x⟩
  rw [φ.extend_apply_of_mem (mem_univ x)]

/-- Evaluation of `smulCutoffToTestFunctionCLM χ φ` in terms of `φ.extend`. -/
theorem smulCutoffToTestFunctionCLM_apply_eq_extend (χ : 𝓓((⊤ : Opens ℝ), ℝ))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) (x : ℝ) :
    smulCutoffToTestFunctionCLM χ φ x = (χ x : ℂ) * φ.extend x := by rfl

/-- The topological support of `smulCutoffToTestFunctionCLM χ φ` lies in `tsupport χ`. -/
theorem tsupport_smulCutoffToTestFunctionCLM_subset (χ : 𝓓((⊤ : Opens ℝ), ℝ))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    tsupport (smulCutoffToTestFunctionCLM χ φ : ℝ → ℂ) ⊆ tsupport (χ : ℝ → ℝ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  rw [mem_support, smulCutoffToTestFunctionCLM_apply] at hx
  exact subset_tsupport _ (by exact_mod_cast left_ne_zero_of_mul hx)

end PaperLib.SmoothMap

namespace PaperLib.Distribution

open _root_.Distribution

section PairSmooth

private lemma exists_cutoff_top (K : Set ℝ) (hK : IsCompact K) :
    ∃ χ : 𝓓((⊤ : Opens ℝ), ℝ), ∀ᶠ x in 𝓝ˢ K, χ x = 1 :=
  let ⟨χ, hχ, _⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤) hK
    (subset_univ K)
  ⟨χ, hχ⟩

/-- Canonical continuous `ℂ`-linear pairing of a compactly supported distribution
`t : 𝓓'((⊤ : Opens ℝ), ℂ)` (`ht : IsCompact (dsupport t)`) with `SmoothMap (⊤ : Opens ℝ) ℂ`,
defined via `t.complexPairing (χ • φ)` for a smooth cutoff `χ = 1` near `dsupport t`. -/
def pairSmooth (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t)) :
    SmoothMap (⊤ : Opens ℝ) ℂ →L[ℂ] ℂ :=
  t.complexPairing.comp (SmoothMap.smulCutoffToTestFunctionCLM (exists_cutoff_top _ ht).choose)

/-- **Cutoff independence of `pairSmooth`.** -/
theorem pairSmooth_eq_complexPairing (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport t), χ x = 1) :
    pairSmooth t ht φ = t.complexPairing (SmoothMap.smulCutoffToTestFunctionCLM χ φ) := by
  change t.complexPairing
      (SmoothMap.smulCutoffToTestFunctionCLM (exists_cutoff_top _ ht).choose φ) =
    t.complexPairing (SmoothMap.smulCutoffToTestFunctionCLM χ φ)
  refine complexPairing_eq_of_eventuallyEq t ?_
  filter_upwards [(exists_cutoff_top _ ht).choose_spec, hχ] with x hx₁ hx₂
  simp [hx₁, hx₂]

/-- **Germ locality of `pairSmooth`.** Smooth maps agreeing near `dsupport t` pair equally. -/
theorem pairSmooth_congr_eventuallyEq (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    {φ₁ φ₂ : SmoothMap (⊤ : Opens ℝ) ℂ} (h : φ₁.extend =ᶠ[𝓝ˢ (dsupport t)] φ₂.extend) :
    pairSmooth t ht φ₁ = pairSmooth t ht φ₂ := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t) ht
  rw [pairSmooth_eq_complexPairing t ht φ₁ hχ, pairSmooth_eq_complexPairing t ht φ₂ hχ]
  refine complexPairing_eq_of_eventuallyEq t (h.mono fun x hx ↦ ?_)
  have hx' : φ₁.extend x = φ₂.extend x := hx
  rw [SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend,
    SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend, hx']

/-- Proof irrelevance in the compactness witness of `pairSmooth`. -/
theorem pairSmooth_congr_isCompact (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht₁ ht₂ : IsCompact (dsupport t)) : pairSmooth t ht₁ = pairSmooth t ht₂ := rfl

@[simp, grind =] theorem pairSmooth_zero (ht : IsCompact (dsupport (0 : 𝓓'((⊤ : Opens ℝ), ℂ)))) :
    pairSmooth 0 ht = 0 := by
  ext φ; obtain ⟨χ, hχ⟩ := exists_cutoff_top _ ht
  rw [pairSmooth_eq_complexPairing 0 ht φ hχ]; simp [complexPairing_apply]

/-- Additivity of `pairSmooth` in `t`. -/
theorem pairSmooth_add (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) (ht₁₂ : IsCompact (dsupport (t₁ + t₂))) :
    pairSmooth (t₁ + t₂) ht₁₂ = pairSmooth t₁ ht₁ + pairSmooth t₂ ht₂ := by
  ext φ; obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t₁ ∪ dsupport t₂) (ht₁.union ht₂)
  rw [add_apply, pairSmooth_eq_complexPairing (t₁ + t₂) ht₁₂ φ
      (hχ.filter_mono (nhdsSet_mono (dsupport_add_subset ⇑t₁ ⇑t₂))),
    pairSmooth_eq_complexPairing t₁ ht₁ φ (hχ.filter_mono (nhdsSet_mono subset_union_left)),
    pairSmooth_eq_complexPairing t₂ ht₂ φ (hχ.filter_mono (nhdsSet_mono subset_union_right)),
    complexPairing_add]

/-- `ℂ`-homogeneity of `pairSmooth` in `t`. -/
theorem pairSmooth_smul (c : ℂ) (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (hct : IsCompact (dsupport (c • t))) :
    pairSmooth (c • t) hct = c • pairSmooth t ht := by
  ext φ; obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t) ht
  have hsub : dsupport (c • t) ⊆ dsupport t :=
    dsupport_subset_dsupport fun _ _ hs ψ hψ ↦ by simp [hs ψ hψ]
  rw [smul_apply, smul_eq_mul,
    pairSmooth_eq_complexPairing (c • t) hct φ (hχ.filter_mono (nhdsSet_mono hsub)),
    pairSmooth_eq_complexPairing t ht φ hχ, complexPairing_smul]

/-- Negation of `pairSmooth` in `t`. -/
theorem pairSmooth_neg (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (hnt : IsCompact (dsupport (-t))) : pairSmooth (-t) hnt = -pairSmooth t ht := by
  ext φ; obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t) ht
  have hχn : ∀ᶠ x in 𝓝ˢ (dsupport (-t)), χ x = 1 := by rwa [dsupport_neg_eq]
  rw [neg_apply, pairSmooth_eq_complexPairing (-t) hnt φ hχn,
    pairSmooth_eq_complexPairing t ht φ hχ]
  simp only [complexPairing_apply, neg_apply]; ring

/-- Subtraction of `pairSmooth` in `t`. -/
theorem pairSmooth_sub (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) (ht₁₂ : IsCompact (dsupport (t₁ - t₂))) :
    pairSmooth (t₁ - t₂) ht₁₂ = pairSmooth t₁ ht₁ - pairSmooth t₂ ht₂ := by
  have hsub_eq : t₁ - t₂ = t₁ + (-t₂) := sub_eq_add_neg t₁ t₂
  rw [sub_eq_add_neg (pairSmooth t₁ ht₁), ← pairSmooth_neg t₂ ht₂ (isCompact_dsupport_neg ht₂)]
  simpa [hsub_eq] using
    pairSmooth_add t₁ (-t₂) ht₁ (isCompact_dsupport_neg ht₂) (hsub_eq ▸ ht₁₂)

/-- On `ψ : 𝓓((⊤ : Opens ℝ), ℂ)` viewed as a `SmoothMap`, `pairSmooth` agrees with
`t.complexPairing ψ`. -/
@[simp, grind =] theorem pairSmooth_ofContDiff_testFunction (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    pairSmooth t ht (SmoothMap.ofContDiff ψ ψ.contDiff) = t.complexPairing ψ := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t) ht
  rw [pairSmooth_eq_complexPairing t ht _ hχ]
  exact complexPairing_eq_of_eventuallyEq t (hχ.mono fun x hx ↦ by simp [hx])

/-- On a real test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)` embedded into `SmoothMap (⊤ : Opens ℝ) ℂ`,
`pairSmooth` agrees with `t φ`. -/
theorem pairSmooth_ofContDiff_real_testFunction (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    pairSmooth t ht (SmoothMap.ofContDiff (fun x ↦ (φ x : ℂ))
      (ofRealCLM.contDiff.comp φ.contDiff)) = t φ := by
  let ψ : 𝓓((⊤ : Opens ℝ), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ
  have hψ : SmoothMap.ofContDiff (Ω := (⊤ : Opens ℝ)) (fun x ↦ (φ x : ℂ))
        (ofRealCLM.contDiff.comp φ.contDiff) =
      SmoothMap.ofContDiff (Ω := (⊤ : Opens ℝ)) ψ ψ.contDiff := by ext x; rfl
  rw [hψ, pairSmooth_ofContDiff_testFunction, complexPairing_postcompCLM_ofRealCLM]

/-- Evaluating `pairSmooth` of `complexDeltaReal a` on `φ : SmoothMap (⊤ : Opens ℝ) ℂ` gives `φ` at
`a`. -/
@[simp, grind =]
theorem pairSmooth_complexDeltaReal (a : ℝ) (ht : IsCompact (dsupport (complexDeltaReal a)))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    pairSmooth (complexDeltaReal a) ht φ = φ ⟨a, mem_univ a⟩ := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport (complexDeltaReal a)) ht
  have hχa : χ a = 1 := hχ.self_of_nhdsSet a (by simp)
  rw [pairSmooth_eq_complexPairing (complexDeltaReal a) ht φ hχ, complexPairing_complexDeltaReal,
    SmoothMap.smulCutoffToTestFunctionCLM_apply, hχa, ofReal_one, one_mul]

/-- Evaluating `pairSmooth` of `∂_1 t` transposes differentiation onto `SmoothMap`. -/
theorem pairSmooth_lineDerivOp_one (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (ht' : IsCompact (dsupport (∂_{(1 : ℝ)} t : 𝓓'((⊤ : Opens ℝ), ℂ))))
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    pairSmooth (∂_{(1 : ℝ)} t : 𝓓'((⊤ : Opens ℝ), ℂ)) ht' φ =
      -pairSmooth t ht (SmoothMap.lineDerivCLM ℂ (1 : ℝ) φ) := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t) ht
  have hχ' := hχ.filter_mono (nhdsSet_mono (dsupport_lineDerivOp_subset (1 : ℝ)))
  rw [pairSmooth_eq_complexPairing (∂_{(1 : ℝ)} t : 𝓓'((⊤ : Opens ℝ), ℂ)) ht' φ hχ',
    complexPairing_lineDerivOp, pairSmooth_eq_complexPairing t ht _ hχ, neg_inj]
  refine complexPairing_eq_of_eventuallyEq t (hχ.eventually_nhdsSet.mono fun x hx ↦ ?_)
  have heq : (SmoothMap.smulCutoffToTestFunctionCLM χ φ : ℝ → ℂ) =ᶠ[𝓝 x] φ.extend :=
    hx.mono fun y hy ↦ by
      rw [SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend, hy, ofReal_one, one_mul]
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, heq.fderiv_eq,
    SmoothMap.smulCutoffToTestFunctionCLM_apply, hx.self_of_nhds, ofReal_one, one_mul,
    SmoothMap.lineDerivCLM_apply_eq_fderiv]

end PairSmooth

/-! ### Translation of distributions on `ℝ` -/

section TranslateReal

private def translateRealTestCLM (v : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦ TauCeti.translateTestFunction (h := -v) (mapsTo_univ _ _) φ)
    (fun K _ ↦
      let K' : Compacts ℝ := K.map (· - v) (continuous_sub_right v)
      let P : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K'}(ℝ, ℝ) :=
        { toFun f := ⟨fun x ↦ f (x + v), f.contDiff.comp (contDiff_id.add contDiff_const),
            fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
              hx ⟨x + v, f.tsupport_subset hmem, add_sub_cancel_right x v⟩⟩
          map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
          map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
      have hcont : Continuous P := by
        refine WithSeminorms.continuous_of_isBounded
          (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K)
          (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K') P (.of_real fun i ↦ ?_)
        refine ⟨{i}, 1, fun f ↦ ((P f).seminorm_le_iff ℝ (by positivity) i).2 fun _ x _ ↦ ?_⟩
        rw [Finset.sup_singleton, one_mul]
        have hfun : (P f : ℝ → ℝ) = fun y ↦ (f : ℝ → ℝ) (y - (-v)) :=
          funext fun y ↦ congrArg (f : ℝ → ℝ) (sub_neg_eq_add y v).symm
        rw [hfun, iteratedFDeriv_comp_sub (f := (f : ℝ → ℝ)) i (-v) x]
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp)
      (TestFunction.ofSupportedInCLM ℝ (K := K') (subset_univ _)).comp ⟨P, hcont⟩)
    (fun _ _ f ↦ by
      ext x; rw [TauCeti.translateTestFunction_apply]
      change f (x - (-v)) = f (x + v); rw [sub_neg_eq_add])

private lemma coe_translateTestFunction_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), F)) :
    (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) φ : ℝ → F) =
      fun x ↦ φ (x - h) :=
  funext (TauCeti.translateTestFunction_apply _ φ)

private lemma tsupport_translateTestFunction_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), F)) :
    tsupport (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h)
      (mapsTo_univ _ _) φ : ℝ → F) = (· - h) ⁻¹' tsupport (φ : ℝ → F) := by
  rw [coe_translateTestFunction_top]; exact TauCeti.tsupport_comp_sub_right (φ : ℝ → F) h

private lemma translateTestFunction_top_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ) (φ₁ φ₂ : 𝓓((⊤ : Opens ℝ), F)) :
    TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) (φ₁ + φ₂) =
      TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) φ₁ +
        TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) φ₂ := by
  ext x; simp

private lemma translateTestFunction_top_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), F)) :
    TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) (c • φ) =
      c • TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) φ := by
  ext x; simp

private lemma lineDerivOp_translateRealTest (v w : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∂_{w} (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v)
      (mapsTo_univ _ _) φ) =
      TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v)
        (mapsTo_univ _ _) (∂_{w} φ) := by
  ext x; rw [TestFunction.lineDerivOp_apply, TauCeti.lineDeriv_translateTestFunction,
    TauCeti.translateTestFunction_apply, TestFunction.lineDerivOp_apply]

/-- Continuous `ℂ`-linear translation operator on `𝓓'((⊤ : Opens ℝ), ℂ)` defined by
`⟨translateRealCLM v s, φ⟩ = ⟨s, x ↦ φ (x + v)⟩`. -/
def translateRealCLM (v : ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) →L[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  let L : 𝓓'((⊤ : Opens ℝ), ℂ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
    (translateRealTestCLM v).precompCompactConvergenceCLM ℂ
  { toFun := L, map_add' := L.map_add, map_smul' := fun _ _ ↦ by ext φ; rfl, cont := L.continuous }

@[simp, grind =]
theorem translateRealCLM_apply (v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    translateRealCLM v s φ =
      s (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v) (mapsTo_univ _ _) φ) := by
  rfl

@[simp, grind =] theorem translateRealCLM_zero :
    translateRealCLM 0 = ContinuousLinearMap.id ℂ 𝓓'((⊤ : Opens ℝ), ℂ) := by
  ext s φ; rw [translateRealCLM_apply, ContinuousLinearMap.id_apply]; congr 1; ext x; simp

/-- Translation by `u + v` composes translation by `v` with translation by `u`. -/
theorem translateRealCLM_add (u v : ℝ) :
    translateRealCLM (u + v) = (translateRealCLM u).comp (translateRealCLM v) := by
  ext s φ; simp only [ContinuousLinearMap.comp_apply, translateRealCLM_apply]; congr 1; ext x
  simp only [TauCeti.translateTestFunction_apply, sub_neg_eq_add]; ring_nf

@[simp, grind =] theorem translateRealCLM_add_apply (u v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    translateRealCLM (u + v) s = translateRealCLM u (translateRealCLM v s) :=
  DFunLike.congr_fun (translateRealCLM_add u v) s

@[simp] theorem translateRealCLM_neg_apply (v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    translateRealCLM (-v) (translateRealCLM v s) = s := by
  rw [← translateRealCLM_add_apply, neg_add_cancel, translateRealCLM_zero,
    ContinuousLinearMap.id_apply]

/-- Complex pairing with `translateRealCLM v s` shifts the complex test function by `v`. -/
theorem complexPairing_translateRealCLM (v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    (translateRealCLM v s).complexPairing ψ =
      s.complexPairing (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v)
        (mapsTo_univ _ _) ψ) := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      TestFunction.postcompCLM (𝕜 := ℝ) L (TauCeti.translateTestFunction
          (Omega := (⊤ : Opens ℝ)) (h := -v) (mapsTo_univ _ _) ψ) =
        TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v) (mapsTo_univ _ _)
          (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) := by ext x; simp
  simp [complexPairing_apply, hpart]

/-- Translating `complexDeltaReal a` by `v` yields `complexDeltaReal (a + v)`. -/
@[simp, grind =] theorem translateRealCLM_complexDeltaReal (v a : ℝ) :
    translateRealCLM v (complexDeltaReal a) = complexDeltaReal (a + v) := by
  ext φ; simp [sub_neg_eq_add]

/-- Translation commutes with directional differentiation on `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
theorem lineDerivOp_translateRealCLM (v w : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    (∂_{w} (translateRealCLM v s) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      translateRealCLM v (∂_{w} s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by
  ext φ
  have hneg : TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v)
      (mapsTo_univ _ _) (-∂_{w} φ) =
      -TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v)
        (mapsTo_univ _ _) (∂_{w} φ) := by ext x; simp
  rw [lineDerivOp_apply_apply, translateRealCLM_apply, translateRealCLM_apply,
    lineDerivOp_apply_apply, hneg, map_neg, map_neg, lineDerivOp_translateRealTest]

private lemma dsupport_translateRealCLM_subset (v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    dsupport (translateRealCLM v s) ⊆ (· + v) '' dsupport s := by
  intro y hy; by_contra hynot
  obtain ⟨U, hsU, hUopen, hyU⟩ := (notMem_dsupport_iff (y - v)).mp
    fun hmem ↦ hynot ⟨y - v, hmem, sub_add_cancel y v⟩
  refine (notMem_dsupport_iff y).mpr
    ⟨(· - v) ⁻¹' U, fun φ hφ ↦ ?_, hUopen.preimage (continuous_sub_right v), hyU⟩ hy
  rw [translateRealCLM_apply]; refine hsU _ ?_
  rw [tsupport_translateTestFunction_top]
  intro x hx
  have hx' : x - (-v) ∈ tsupport (φ : ℝ → ℝ) := hx
  rw [sub_neg_eq_add] at hx'
  simpa [mem_preimage, add_sub_cancel_right] using hφ hx'

/-- **Distributional support of a translated distribution.** -/
@[simp, grind =] theorem dsupport_translateRealCLM (v : ℝ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    dsupport (translateRealCLM v s) = (· + v) '' dsupport s := by
  refine Subset.antisymm (dsupport_translateRealCLM_subset v s) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := dsupport_translateRealCLM_subset (-v) (translateRealCLM v s)
  rw [translateRealCLM_neg_apply] at h1
  obtain ⟨z, hz, hzx⟩ := h1 hx
  have hzx' : z = x + v := by linarith
  simpa [hzx'] using hz

end TranslateReal

/-! ### Smoothness and compact-set derivative bounds for `x ↦ ⟨s_y, φ(x + y)⟩` -/

section ConvSmooth

private def convSmoothFun (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : ℂ :=
  s (TauCeti.translateTestFunction (h := -x) (mapsTo_univ _ _) φ)

private lemma convSmoothFun_eq_translatePairing_neg (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : convSmoothFun s φ x = s.translatePairing φ (-x) :=
  (s.translatePairing_eq fun y ↦ TauCeti.translateTestFunction_apply _ φ y).symm

private lemma contDiff_translatePairing_top (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ContDiff ℝ ∞ (s.translatePairing φ) := by
  rw [← contDiffOn_univ]
  have hset : {z : ℝ | MapsTo (· + z) (tsupport (φ : ℝ → ℝ)) (⊤ : Opens ℝ)} = univ :=
    eq_univ_of_forall fun _ _ _ ↦ trivial
  simpa only [hset] using s.contDiffOn_translatePairing φ

private lemma contDiff_convSmoothFun (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (convSmoothFun s φ) := by
  rw [funext (convSmoothFun_eq_translatePairing_neg s φ)]
  exact (contDiff_translatePairing_top s φ).comp contDiff_neg

private lemma deriv_convSmoothFun (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    deriv (convSmoothFun s φ) x = convSmoothFun s (∂_{(1 : ℝ)} φ) x := by
  have hfun : convSmoothFun s φ = (s.translatePairing φ) ∘ Neg.neg :=
    funext (convSmoothFun_eq_translatePairing_neg s φ)
  have hd : HasFDerivAt (s.translatePairing φ) (fderiv ℝ (s.translatePairing φ) (-x)) (-x) :=
    ((contDiff_translatePairing_top s φ).differentiable (by simp) (-x)).hasFDerivAt
  have hcomp : HasDerivAt (convSmoothFun s φ)
      (-fderiv ℝ (s.translatePairing φ) (-x) (1 : ℝ)) x := by
    rw [hfun]; simpa using hd.comp_hasDerivAt x (hasDerivAt_neg x)
  rw [hcomp.deriv, s.fderiv_translatePairing_apply φ (mapsTo_univ _ _) (1 : ℝ),
    ← convSmoothFun_eq_translatePairing_neg, convSmoothFun, lineDerivOp_apply_apply, map_neg,
    neg_neg, lineDerivOp_translateRealTest]
  rfl

private lemma iteratedDeriv_convSmoothFun (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (convSmoothFun s φ) x = convSmoothFun s ((lineDerivOp (1 : ℝ))^[k] φ) x := by
  induction k generalizing φ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, funext (deriv_convSmoothFun s φ), ih]

private lemma tsupport_iterate_lineDerivOp_one_subset (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (k : ℕ) :
    tsupport (((lineDerivOp (1 : ℝ))^[k] φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆
      tsupport (φ : ℝ → ℝ) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact (TestFunction.tsupport_lineDerivOp_subset _ 1).trans ih

private lemma exists_norm_iteratedDeriv_convSmoothFun_le (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (K₁ K₂ : Compacts ℝ) (N : ℕ) :
    ∃ (M : ℕ) (C_s : ℝ), 0 ≤ C_s ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ K₂ → ∀ B : ℝ, 0 ≤ B →
        (∀ j ≤ N + M, ∀ y : ℝ, ‖iteratedDeriv j (φ : ℝ → ℝ) y‖ ≤ B) →
        ∀ k ≤ N, ∀ x ∈ K₁, ‖iteratedDeriv k (convSmoothFun s φ) x‖ ≤ C_s * B := by
  let K_diff : Compacts ℝ := ⟨(K₂ : Set ℝ) - (K₁ : Set ℝ),
    sub_eq_add_neg (K₂ : Set ℝ) (K₁ : Set ℝ) ▸ K₂.isCompact.add K₁.isCompact.neg⟩
  obtain ⟨M, C_s, hC_s, hs_bound⟩ := s.exists_norm_apply_le (K := K_diff) (subset_univ _)
  refine ⟨M, C_s, hC_s, fun φ hφK₂ B hB hφB k hk x hxK₁ ↦ ?_⟩
  rw [iteratedDeriv_convSmoothFun]
  let η : 𝓓((⊤ : Opens ℝ), ℝ) := (lineDerivOp (1 : ℝ))^[k] φ
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x) (mapsTo_univ _ _) η
  change ‖s ψ‖ ≤ C_s * B
  refine hs_bound ψ ?_ B hB fun i hi y ↦ ?_
  · rw [tsupport_translateTestFunction_top]; intro y hy
    have hy' : y - (-x) ∈ tsupport (η : ℝ → ℝ) := hy
    rw [sub_neg_eq_add] at hy'
    exact ⟨y + x, hφK₂ (tsupport_iterate_lineDerivOp_one_subset φ k hy'), x, hxK₁,
      add_sub_cancel_right y x⟩
  · rw [coe_translateTestFunction_top, iteratedFDeriv_comp_sub (f := (η : ℝ → ℝ)) i (-x) y,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show (η : ℝ → ℝ) = deriv^[k] (φ : ℝ → ℝ) from TestFunction.coe_iterate_lineDerivOp_one φ k,
      iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
    exact hφB (i + k) (by omega) (y - (-x))

/-- Continuous `ℝ`-linear partial convolution map sending `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` to
`x ↦ s (y ↦ φ (x + y))` in `SmoothMap (⊤ : Opens ℝ) ℂ`. -/
def convSmoothCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] SmoothMap (⊤ : Opens ℝ) ℂ :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ SmoothMap.ofContDiff (convSmoothFun s φ) (contDiff_convSmoothFun s φ))
    (fun _ _ ↦ by ext x; change s _ = s _ + s _; rw [translateTestFunction_top_add, map_add])
    (fun c _ ↦ by ext x; change s _ = c • s _; rw [translateTestFunction_top_smul, map_smul])
    (fun K₂ hK₂ ↦ by
      let P : 𝓓^{⊤}_{K₂}(ℝ, ℝ) →ₗ[ℝ] SmoothMap (⊤ : Opens ℝ) ℂ :=
        { toFun f := SmoothMap.ofContDiff (convSmoothFun s (TestFunction.ofSupportedIn hK₂ f))
            (contDiff_convSmoothFun s (TestFunction.ofSupportedIn hK₂ f))
          map_add' f₁ f₂ := by
            ext x; change s _ = s _ + s _
            have hadd : TestFunction.ofSupportedIn hK₂ (f₁ + f₂) =
                TestFunction.ofSupportedIn hK₂ f₁ + TestFunction.ofSupportedIn hK₂ f₂ := rfl
            rw [hadd, translateTestFunction_top_add, map_add]
          map_smul' c f := by
            ext x; change s _ = c • s _
            have hsmul : TestFunction.ofSupportedIn hK₂ (c • f) =
                c • TestFunction.ofSupportedIn hK₂ f := rfl
            rw [hsmul, translateTestFunction_top_smul, map_smul] }
      change Continuous P
      refine SmoothMap.continuous_of_seminorm_bound ℝ
        (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K₂) P fun K₁_top N ↦ ?_
      let K₁ : Compacts ℝ := K₁_top.map Subtype.val continuous_subtype_val
      obtain ⟨M, C_s, hC_s, hbound⟩ := exists_norm_iteratedDeriv_convSmoothFun_le s K₁ K₂ N
      let finset : Finset ℕ := Finset.range (N + M + 1)
      refine ⟨finset, C_s, hC_s, fun f x hx ↦ ?_⟩
      have hcongr : iteratedFDerivWithin ℝ N (P f).extend (⊤ : Opens ℝ) x.1 =
          iteratedFDeriv ℝ N (convSmoothFun s (TestFunction.ofSupportedIn hK₂ f)) x.1 :=
        (SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (P f) (fun _ ↦ rfl) N x.2).trans
          (iteratedFDerivWithin_of_isOpen N isOpen_univ x.2)
      rw [hcongr, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine hbound (TestFunction.ofSupportedIn hK₂ f) f.tsupport_subset
        ((finset.sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K₂)) f) (apply_nonneg _ _)
        (fun j hj y ↦ ?_) N le_rfl x.1 ⟨x, hx, rfl⟩
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp)).trans
        (Seminorm.le_def.mp (Finset.le_sup
          (f := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K₂) (Finset.mem_range.mpr (by omega))) f))

@[simp, grind =]
theorem convSmoothCLM_apply (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (x : (⊤ : Opens ℝ)) :
    convSmoothCLM s φ x =
      s (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x.1)
        (mapsTo_univ _ _) φ) := by rfl

/-- Pointwise evaluation of `(convSmoothCLM s φ).extend` on `ℝ`. -/
@[grind =]
theorem extend_convSmoothCLM_apply (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (convSmoothCLM s φ).extend x =
      s (TauCeti.translateTestFunction (h := -x) (mapsTo_univ _ _) φ) := by
  rw [(convSmoothCLM s φ).extend_apply_of_mem (mem_univ x), convSmoothCLM_apply]

/-- Smoothness (`C^∞`) on `ℝ` of `x ↦ s (TauCeti.translateTestFunction (h := -x) _ φ)`. -/
theorem contDiff_extend_convSmoothCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (convSmoothCLM s φ).extend :=
  contDiffOn_univ.mp (convSmoothCLM s φ).contDiffOn_extend

/-- The `k`-th iterated derivative of `x ↦ ⟨s_y, φ(x + y)⟩` is `x ↦ ⟨s_y, φ^{(k)}(x + y)⟩`. -/
theorem iteratedDeriv_extend_convSmoothCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (convSmoothCLM s φ).extend x =
      s (TauCeti.translateTestFunction (h := -x) (mapsTo_univ _ _)
        ((lineDerivOp (1 : ℝ))^[k] φ)) := by
  have heq : (convSmoothCLM s φ).extend = convSmoothFun s φ :=
    funext (extend_convSmoothCLM_apply s φ)
  rw [heq, iteratedDeriv_convSmoothFun]; rfl

/-- Quantitative `C^N` norm bound on compact `K₁` for `(convSmoothCLM s φ).extend` in terms of
`sup_{j ≤ N + M} ‖iteratedDeriv j φ‖` when `tsupport φ ⊆ K₂`. -/
theorem exists_norm_iteratedDeriv_convSmoothCLM_le (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (K₁ K₂ : Compacts ℝ) (N : ℕ) :
    ∃ (M : ℕ) (C_s : ℝ), 0 ≤ C_s ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ K₂ → ∀ B : ℝ, 0 ≤ B →
        (∀ j ≤ N + M, ∀ y : ℝ, ‖iteratedDeriv j (φ : ℝ → ℝ) y‖ ≤ B) →
        ∀ k ≤ N, ∀ x ∈ K₁, ‖iteratedDeriv k (convSmoothCLM s φ).extend x‖ ≤ C_s * B := by
  obtain ⟨M, C_s, hC_s, h⟩ := exists_norm_iteratedDeriv_convSmoothFun_le s K₁ K₂ N
  refine ⟨M, C_s, hC_s, fun φ hφ B hB hφB k hk x hx ↦ ?_⟩
  have heq : (convSmoothCLM s φ).extend = convSmoothFun s φ :=
    funext (extend_convSmoothCLM_apply s φ)
  rw [heq]; exact h φ hφ B hB hφB k hk x hx

/-- Directional derivative along `1 : ℝ` of `convSmoothCLM s φ` shifts `∂_1` onto `φ`. -/
theorem lineDerivCLM_one_convSmoothCLM (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    SmoothMap.lineDerivCLM ℂ (1 : ℝ) (convSmoothCLM s φ) = convSmoothCLM s (∂_{(1 : ℝ)} φ) := by
  ext x; have heq : (convSmoothCLM s φ).extend = convSmoothFun s φ :=
    funext (extend_convSmoothCLM_apply s φ)
  rw [SmoothMap.lineDerivCLM_apply_eq_fderiv, fderiv_apply_one_eq_deriv, heq, deriv_convSmoothFun]
  rfl

/-- Applying `convSmoothCLM` to `∂_1 s` equals `- convSmoothCLM s (∂_1 φ)`. -/
theorem convSmoothCLM_lineDerivOp_one (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    convSmoothCLM (∂_{(1 : ℝ)} s : 𝓓'((⊤ : Opens ℝ), ℂ)) φ = -convSmoothCLM s (∂_{(1 : ℝ)} φ) := by
  ext x; rw [SmoothMap.instIsNegApply.neg_apply, convSmoothCLM_apply, convSmoothCLM_apply,
    lineDerivOp_apply_apply, map_neg, lineDerivOp_translateRealTest]

@[simp] theorem convSmoothCLM_zero : convSmoothCLM 0 = 0 := by ext φ x; simp

/-- Additivity of `convSmoothCLM` in `s`. -/
theorem convSmoothCLM_add (s₁ s₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    convSmoothCLM (s₁ + s₂) φ = convSmoothCLM s₁ φ + convSmoothCLM s₂ φ := by ext x; simp

/-- `ℂ`-homogeneity of `convSmoothCLM` in `s`. -/
theorem convSmoothCLM_smul (c : ℂ) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    convSmoothCLM (c • s) φ = c • convSmoothCLM s φ := by ext x; simp

end ConvSmooth

/-! ### Convolution `compactConv` of a compactly supported distribution with an arbitrary one -/

section CompactConv

/-- Convolution `t * s` of a compactly supported distribution `t : 𝓓'((⊤ : Opens ℝ), ℂ)`
(`ht : IsCompact (dsupport t)`) with an arbitrary distribution `s : 𝓓'((⊤ : Opens ℝ), ℂ)`, acting on
`φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` by pairing `t` with `x ↦ ⟨s_y, φ(x + y)⟩`. -/
def compactConv (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) : 𝓓'((⊤ : Opens ℝ), ℂ) where
  toFun φ := pairSmooth t ht (convSmoothCLM s φ)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' c φ := by
    change pairSmooth t ht (convSmoothCLM s (c • φ)) = c • pairSmooth t ht (convSmoothCLM s φ)
    rw [map_smul, ← algebraMap_smul ℂ c (convSmoothCLM s φ), map_smul, algebraMap_smul]
  cont := (pairSmooth t ht).continuous.comp (convSmoothCLM s).continuous

@[simp, grind =] theorem compactConv_apply (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    compactConv t ht s φ = pairSmooth t ht (convSmoothCLM s φ) := by rfl

/-- Proof irrelevance in the compactness witness of `compactConv`. -/
theorem compactConv_congr_isCompact (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht₁ ht₂ : IsCompact (dsupport t)) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv t ht₁ s = compactConv t ht₂ s := rfl

@[simp, grind =] theorem compactConv_zero_left
    (ht : IsCompact (dsupport (0 : 𝓓'((⊤ : Opens ℝ), ℂ)))) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv 0 ht s = 0 := by ext φ; simp

@[simp, grind =] theorem compactConv_zero_right (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) : compactConv t ht 0 = 0 := by ext φ; simp

/-- Left additivity of `compactConv`. -/
theorem compactConv_add_left (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) (ht₁₂ : IsCompact (dsupport (t₁ + t₂)))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (t₁ + t₂) ht₁₂ s = compactConv t₁ ht₁ s + compactConv t₂ ht₂ s := by
  ext φ; simp [pairSmooth_add t₁ t₂ ht₁ ht₂ ht₁₂]

/-- Right additivity of `compactConv`. -/
theorem compactConv_add_right (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s₁ s₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv t ht (s₁ + s₂) = compactConv t ht s₁ + compactConv t ht s₂ := by
  ext φ; simp [convSmoothCLM_add]

/-- Left `ℂ`-homogeneity of `compactConv`. -/
theorem compactConv_smul_left (c : ℂ) (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (hct : IsCompact (dsupport (c • t))) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (c • t) hct s = c • compactConv t ht s := by
  ext φ; simp [pairSmooth_smul c t ht hct]

/-- Right `ℂ`-homogeneity of `compactConv`. -/
theorem compactConv_smul_right (c : ℂ) (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) : compactConv t ht (c • s) = c • compactConv t ht s := by
  ext φ; simp [convSmoothCLM_smul]

/-- Left negation law for `compactConv`. -/
theorem compactConv_neg_left (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (hnt : IsCompact (dsupport (-t))) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (-t) hnt s = -compactConv t ht s := by ext φ; simp [pairSmooth_neg t ht hnt]

/-- Right negation law for `compactConv`. -/
theorem compactConv_neg_right (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) : compactConv t ht (-s) = -compactConv t ht s := by
  have hneg : (-s : 𝓓'((⊤ : Opens ℝ), ℂ)) = (-1 : ℂ) • s := by ext φ; simp
  rw [hneg, compactConv_smul_right]; ext φ; simp

/-- Left subtraction law for `compactConv`. -/
theorem compactConv_sub_left (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) (ht₁₂ : IsCompact (dsupport (t₁ - t₂)))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (t₁ - t₂) ht₁₂ s = compactConv t₁ ht₁ s - compactConv t₂ ht₂ s := by
  ext φ; simp [pairSmooth_sub t₁ t₂ ht₁ ht₂ ht₁₂]

/-- Right subtraction law for `compactConv`. -/
theorem compactConv_sub_right (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s₁ s₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv t ht (s₁ - s₂) = compactConv t ht s₁ - compactConv t ht s₂ := by
  rw [sub_eq_add_neg, compactConv_add_right, compactConv_neg_right, ← sub_eq_add_neg]

/-- Left convolution with `complexDeltaReal v` translates by `v`. -/
@[simp, grind =] theorem compactConv_complexDeltaReal_left (v : ℝ)
    (hv : IsCompact (dsupport (complexDeltaReal v))) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (complexDeltaReal v) hv s = translateRealCLM v s := by
  ext φ
  rw [compactConv_apply, pairSmooth_complexDeltaReal, convSmoothCLM_apply, translateRealCLM_apply]

/-- Right convolution with `complexDeltaReal v` translates by `v`. -/
@[simp, grind =] theorem compactConv_complexDeltaReal_right (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) (v : ℝ) :
    compactConv t ht (complexDeltaReal v) = translateRealCLM v t := by
  ext φ; rw [compactConv_apply, translateRealCLM_apply]
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v) (mapsTo_univ _ _) φ
  have hψ_cont : ContDiff ℝ ∞ (fun x : ℝ ↦ (ψ x : ℂ)) := ofRealCLM.contDiff.comp ψ.contDiff
  have hconv : convSmoothCLM (complexDeltaReal v) φ =
      SmoothMap.ofContDiff (Ω := (⊤ : Opens ℝ)) (fun x ↦ (ψ x : ℂ)) hψ_cont := by
    ext x; rw [convSmoothCLM_apply, complexDeltaReal_apply, TauCeti.translateTestFunction_apply,
      SmoothMap.ofContDiff_apply, TauCeti.translateTestFunction_apply]; congr 2; ring
  rw [hconv, pairSmooth_ofContDiff_real_testFunction]

/-- Left identity law: `complexDeltaReal 0 * s = s`. -/
@[grind =] theorem compactConv_complexDeltaReal_zero_left
    (h0 : IsCompact (dsupport (complexDeltaReal 0))) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (complexDeltaReal 0) h0 s = s := by
  rw [compactConv_complexDeltaReal_left, translateRealCLM_zero, ContinuousLinearMap.id_apply]

/-- Right identity law: `t * complexDeltaReal 0 = t`. -/
@[grind =] theorem compactConv_complexDeltaReal_zero_right (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) : compactConv t ht (complexDeltaReal 0) = t := by
  rw [compactConv_complexDeltaReal_right, translateRealCLM_zero, ContinuousLinearMap.id_apply]

/-- Convolution of two complex Dirac distributions adds their basepoints. -/
@[grind =] theorem compactConv_complexDeltaReal_complexDeltaReal (a b : ℝ)
    (ha : IsCompact (dsupport (complexDeltaReal a))) :
    compactConv (complexDeltaReal a) ha (complexDeltaReal b) = complexDeltaReal (a + b) := by
  rw [compactConv_complexDeltaReal_right, translateRealCLM_complexDeltaReal, add_comm]

/-- Differentiating `compactConv t ht s` along `1 : ℝ` differentiates the first factor `t`. -/
theorem lineDerivOp_one_compactConv_left (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (ht' : IsCompact (dsupport (∂_{(1 : ℝ)} t : 𝓓'((⊤ : Opens ℝ), ℂ))))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    (∂_{(1 : ℝ)} (compactConv t ht s) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      compactConv (∂_{(1 : ℝ)} t : 𝓓'((⊤ : Opens ℝ), ℂ)) ht' s := by
  ext φ; rw [lineDerivOp_apply_apply, map_neg, compactConv_apply, compactConv_apply,
    pairSmooth_lineDerivOp_one t ht ht', lineDerivCLM_one_convSmoothCLM]

/-- Differentiating `compactConv t ht s` along `1 : ℝ` differentiates the second factor `s`. -/
theorem lineDerivOp_one_compactConv_right (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    (∂_{(1 : ℝ)} (compactConv t ht s) : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      compactConv t ht (∂_{(1 : ℝ)} s : 𝓓'((⊤ : Opens ℝ), ℂ)) := by
  ext φ; rw [lineDerivOp_apply_apply, map_neg, compactConv_apply, compactConv_apply,
    convSmoothCLM_lineDerivOp_one, map_neg]

/-- Iterated differentiation of `compactConv t ht s` transfers to the first factor `t`. -/
theorem iterate_lineDerivOp_one_compactConv_left (k : ℕ) (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t))
    (htk : IsCompact (dsupport (((lineDerivOp (1 : ℝ))^[k] t : 𝓓'((⊤ : Opens ℝ), ℂ)))))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    ((lineDerivOp (1 : ℝ))^[k] (compactConv t ht s)) =
      compactConv ((lineDerivOp (1 : ℝ))^[k] t) htk s := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have ht1 := isCompact_dsupport_lineDerivOp (1 : ℝ) ht
    rw [Function.iterate_succ_apply, lineDerivOp_one_compactConv_left t ht ht1 s,
      ih (∂_{(1 : ℝ)} t) ht1]; rfl

/-- Iterated differentiation of `compactConv t ht s` transfers to the second factor `s`. -/
theorem iterate_lineDerivOp_one_compactConv_right (k : ℕ) (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : IsCompact (dsupport t)) (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    ((lineDerivOp (1 : ℝ))^[k] (compactConv t ht s)) =
      compactConv t ht ((lineDerivOp (1 : ℝ))^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, lineDerivOp_one_compactConv_right, ih,
      Function.iterate_succ_apply]

private lemma iterate_lineDerivOp_one_smul_complex (c : ℂ) (k : ℕ) (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    ((lineDerivOp (1 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) → 𝓓'((⊤ : Opens ℝ), ℂ))^[k] (c • T)) =
      c • ((lineDerivOp (1 : ℝ))^[k] T) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    have h1 : (∂_{(1 : ℝ)} (c • T) : 𝓓'((⊤ : Opens ℝ), ℂ)) = c • (∂_{(1 : ℝ)} T) := by
      ext φ; simp [lineDerivOp_apply_apply]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]

private lemma deltaDerivSMul_eq_smul_iterate_complexDeltaReal (a : ℝ) (k : ℕ) (c : ℂ) :
    (deltaDerivSMul a k c : 𝓓'((⊤ : Opens ℝ), ℂ)) =
      c • ((lineDerivOp (1 : ℝ))^[k] (complexDeltaReal a)) := by
  rw [iterate_lineDerivOp_one_complexDeltaReal]; ext φ; simp [Complex.real_smul, mul_comm]

/-- Left convolution with `deltaDerivSMul a k c` differentiates `k` times, translates by `a`, and
scales by `c`. -/
theorem compactConv_deltaDerivSMul_left (a : ℝ) (k : ℕ) (c : ℂ)
    (h : IsCompact (dsupport (deltaDerivSMul a k c : 𝓓'((⊤ : Opens ℝ), ℂ))))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (deltaDerivSMul a k c) h s =
      c • ((lineDerivOp (1 : ℝ))^[k] (translateRealCLM a s)) := by
  let Dk : 𝓓'((⊤ : Opens ℝ), ℂ) := (lineDerivOp (1 : ℝ))^[k] (complexDeltaReal a)
  have heq := deltaDerivSMul_eq_smul_iterate_complexDeltaReal a k c
  have hk_cpt : IsCompact (dsupport Dk) := by
    rw [show Dk = (deltaDerivSMul a k (1 : ℂ) : 𝓓'((⊤ : Opens ℝ), ℂ)) from
      iterate_lineDerivOp_one_complexDeltaReal a k]
    exact isCompact_dsupport_deltaDerivSMul a k 1
  have hsmul_cpt : IsCompact (dsupport (c • Dk)) := isCompact_dsupport_smul c hk_cpt
  have hcongr : compactConv (deltaDerivSMul a k c) h s = compactConv (c • Dk) hsmul_cpt s := by
    congr
  rw [hcongr, compactConv_smul_left c Dk hk_cpt hsmul_cpt s,
    ← iterate_lineDerivOp_one_compactConv_left k (complexDeltaReal a)
      (isCompact_dsupport_complexDeltaReal a) hk_cpt s, compactConv_complexDeltaReal_left]

/-- Right convolution with `deltaDerivSMul a k c` differentiates `k` times, translates by `a`, and
scales by `c`. -/
theorem compactConv_deltaDerivSMul_right (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (a : ℝ) (k : ℕ) (c : ℂ) :
    compactConv t ht (deltaDerivSMul a k c) =
      c • ((lineDerivOp (1 : ℝ))^[k] (translateRealCLM a t)) := by
  rw [deltaDerivSMul_eq_smul_iterate_complexDeltaReal, compactConv_smul_right,
    ← iterate_lineDerivOp_one_compactConv_right, compactConv_complexDeltaReal_right]

/-- Convolution of two `deltaDerivSMul` terms adds basepoints and orders and multiplies scalars. -/
theorem compactConv_deltaDerivSMul_deltaDerivSMul (a b : ℝ) (j k : ℕ) (c d : ℂ)
    (ha : IsCompact (dsupport (deltaDerivSMul a j c : 𝓓'((⊤ : Opens ℝ), ℂ)))) :
    compactConv (deltaDerivSMul a j c) ha (deltaDerivSMul b k d) =
      deltaDerivSMul (a + b) (j + k) (c * d) := by
  rw [compactConv_deltaDerivSMul_left, deltaDerivSMul_eq_smul_iterate_complexDeltaReal,
    deltaDerivSMul_eq_smul_iterate_complexDeltaReal (a + b) (j + k) (c * d), map_smul,
    iterate_lineDerivOp_one_smul_complex]
  have htr : ∀ m : ℕ, translateRealCLM a ((lineDerivOp (1 : ℝ))^[m] (complexDeltaReal b)) =
      (lineDerivOp (1 : ℝ))^[m] (complexDeltaReal (a + b)) := fun m ↦ by
    induction m with
    | zero => simp [add_comm]
    | succ m ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← lineDerivOp_translateRealCLM, ihm]
  rw [htr k]; ext φ; simp only [smul_apply, smul_eq_mul]; rw [← Function.iterate_add_apply]; ring_nf

/-- **Support inclusion for `compactConv`.** When `t` has compact support, `dsupport t + dsupport s`
is closed and contains `dsupport (compactConv t ht s)`. -/
theorem dsupport_compactConv_subset (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    dsupport (compactConv t ht s) ⊆ dsupport t + dsupport s := by
  refine sInter_subset_of_mem ⟨fun φ hφ ↦ ?_, isClosed_dsupport.add_left_of_isCompact ht⟩
  rw [compactConv_apply]
  let B : Set ℝ := tsupport (φ : ℝ → ℝ) - dsupport s
  have hB_closed : IsClosed B := by
    change IsClosed (tsupport (φ : ℝ → ℝ) - dsupport s)
    rw [sub_eq_add_neg]; exact isClosed_dsupport.neg.add_left_of_isCompact φ.hasCompactSupport
  have htB : dsupport t ⊆ Bᶜ := by
    rintro x hxt ⟨z, hzφ, y, hys, rfl⟩
    exact hφ hzφ ⟨z - y, hxt, y, hys, sub_add_cancel z y⟩
  have hzero_on : ∀ x ∈ Bᶜ, (convSmoothCLM s φ).extend x = 0 := fun x hxB ↦ by
    rw [extend_convSmoothCLM_apply]
    refine map_eq_zero_of_disjoint_dsupport s (disjoint_left.mpr fun y hyφ hys ↦ hxB ?_)
    rw [tsupport_translateTestFunction_top, mem_preimage, sub_neg_eq_add] at hyφ
    exact ⟨y + x, hyφ, y, hys, add_sub_cancel_left y x⟩
  have hev : (convSmoothCLM s φ).extend =ᶠ[𝓝ˢ (dsupport t)]
      (0 : SmoothMap (⊤ : Opens ℝ) ℂ).extend := by
    filter_upwards [hB_closed.isOpen_compl.mem_nhdsSet.mpr htB] with x hx
    rw [hzero_on x hx, SmoothMap.extend_zero, Pi.zero_apply]
  rw [pairSmooth_congr_eventuallyEq t ht hev, map_zero]

private def convSmoothComplex (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    SmoothMap (⊤ : Opens ℝ) ℂ :=
  convSmoothCLM s (TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ) +
    I • convSmoothCLM s (TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ)

private lemma extend_convSmoothComplex_apply (s : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) (x : ℝ) :
    (convSmoothComplex s ψ).extend x =
      s.complexPairing (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x)
        (mapsTo_univ _ _) ψ) := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x) (mapsTo_univ _ _)
          (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) =
        TestFunction.postcompCLM (𝕜 := ℝ) L
          (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x)
            (mapsTo_univ _ _) ψ) := by ext y; simp
  rw [convSmoothComplex, SmoothMap.extend_add, SmoothMap.extend_smul, Pi.add_apply, Pi.smul_apply,
    extend_convSmoothCLM_apply, extend_convSmoothCLM_apply, hpart, hpart, complexPairing_apply,
    smul_eq_mul]

private lemma complexPairing_compactConv (t : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht : IsCompact (dsupport t))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    (compactConv t ht s).complexPairing ψ = pairSmooth t ht (convSmoothComplex s ψ) := by
  rw [complexPairing_apply, compactConv_apply, compactConv_apply, convSmoothComplex, map_add,
    map_smul, smul_eq_mul]

/-- **Associativity of `compactConv`** when `t₁, t₂` have compact distributional support. -/
theorem compactConv_assoc (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) (ht₁₂ : IsCompact (dsupport (compactConv t₁ ht₁ t₂)))
    (s : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    compactConv (compactConv t₁ ht₁ t₂) ht₁₂ s = compactConv t₁ ht₁ (compactConv t₂ ht₂ s) := by
  ext φ; obtain ⟨χ, hχ⟩ := exists_cutoff_top (dsupport t₁ + dsupport t₂) (ht₁.add ht₂)
  have hχ₁₂ := hχ.filter_mono (nhdsSet_mono (dsupport_compactConv_subset t₁ ht₁ t₂))
  obtain ⟨W, hW_open, hsumW, hχW⟩ := mem_nhdsSet_iff_exists.mp hχ
  have hprodW : dsupport t₁ ×ˢ dsupport t₂ ⊆ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' W :=
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hsumW ⟨x, hx, y, hy, rfl⟩
  obtain ⟨U, V, hU_open, hV_open, ht₁U, ht₂V, hUVW⟩ :=
    generalized_tube_lemma ht₁ ht₂ (hW_open.preimage continuous_add) hprodW
  rw [compactConv_apply, pairSmooth_eq_complexPairing (compactConv t₁ ht₁ t₂) ht₁₂
      (convSmoothCLM s φ) hχ₁₂, complexPairing_compactConv, compactConv_apply]
  refine pairSmooth_congr_eventuallyEq t₁ ht₁ ?_
  filter_upwards [hU_open.mem_nhdsSet.mpr ht₁U] with x hxU
  rw [extend_convSmoothComplex_apply, extend_convSmoothCLM_apply, compactConv_apply]
  let χ_x : 𝓓((⊤ : Opens ℝ), ℝ) :=
    TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x) (mapsTo_univ _ _) χ
  have hχ_x : ∀ᶠ y in 𝓝ˢ (dsupport t₂), χ_x y = 1 := by
    filter_upwards [hV_open.mem_nhdsSet.mpr ht₂V] with y hyV
    have hxyW : (x, y) ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' W := hUVW ⟨hxU, hyV⟩
    rw [show χ_x y = χ (y - (-x)) from TauCeti.translateTestFunction_apply _ χ y,
      sub_neg_eq_add, add_comm]
    exact hχW hxyW
  rw [pairSmooth_eq_complexPairing t₂ ht₂ _ hχ_x]; congr 1; ext y
  rw [TauCeti.translateTestFunction_apply, SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend,
    SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend, extend_convSmoothCLM_apply,
    extend_convSmoothCLM_apply, TauCeti.translateTestFunction_apply, sub_neg_eq_add]
  congr 2; ext w; simp only [TauCeti.translateTestFunction_apply, sub_neg_eq_add]; ring_nf

private lemma tensorProduct_eq_transportCLM_prodComm (S T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    S.tensorProduct T (show ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
        ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) by simp) =
      transportCLM (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (mapsTo_univ _ _)
        (T.tensorProduct S (show ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
          ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) by simp)) := by
  have hV : ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) := by simp
  refine tensorProduct_eq S T hV fun φ ψ ↦ ?_
  rw [transportCLM_apply]
  have hswap : (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).transportTestFunction (mapsTo_univ _ _)
      (TestFunction.prodSMulCLM ψ hV.symm.subset φ) =
      TestFunction.prodSMulCLM φ hV.symm.subset ψ := by ext p; simp [mul_comm]
  rw [hswap, tensorProduct_prodSMulCLM, mul_comm]

private def cutoffAddTestFunction (χ₁ χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) where
  toFun p := χ₁ p.1 * χ₂ p.2 * φ (p.1 + p.2)
  contDiff' := ((χ₁.contDiff.comp contDiff_fst).mul (χ₂.contDiff.comp contDiff_snd)).mul
    (φ.contDiff.comp (contDiff_fst.add contDiff_snd))
  hasCompactSupport' := by
    refine (χ₁.hasCompactSupport.prod χ₂.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun p hp ↦ ?_)
        ((isClosed_tsupport _).prod (isClosed_tsupport _)))
    rw [mem_support] at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))⟩
  tsupport_subset' := subset_univ _

private lemma cutoffAddTestFunction_apply (χ₁ χ₂ φ : 𝓓((⊤ : Opens ℝ), ℝ)) (p : ℝ × ℝ) :
    cutoffAddTestFunction χ₁ χ₂ φ p = χ₁ p.1 * χ₂ p.2 * φ (p.1 + p.2) := rfl

private lemma tensorProduct_cutoffAddTestFunction (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht₁ : IsCompact (dsupport t₁)) {χ₁ χ₂ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ₁ : ∀ᶠ x in 𝓝ˢ (dsupport t₁), χ₁ x = 1)
    (hχ₂ : ∀ᶠ y in 𝓝ˢ (dsupport t₂), χ₂ y = 1) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    t₁.tensorProduct t₂ (show ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
        ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) by simp)
        (cutoffAddTestFunction χ₁ χ₂ φ) =
      compactConv t₁ ht₁ t₂ φ := by
  have hV : ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) := by simp
  rw [tensorProduct_apply, compactConv_apply, pairSmooth_eq_complexPairing t₁ ht₁ _ hχ₁]
  congr 1; ext x
  rw [partialPairing_apply, SmoothMap.smulCutoffToTestFunctionCLM_apply_eq_extend,
    extend_convSmoothCLM_apply]
  have hslice : TestFunction.sliceRight (mapsTo_snd_prod.mono_left hV)
        (cutoffAddTestFunction χ₁ χ₂ φ) x =
      χ₁ x • TestFunction.smulLeftCLM χ₂.contDiff
        (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -x)
          (mapsTo_univ _ _) φ) := by
    ext y
    simp only [TestFunction.sliceRight_apply, cutoffAddTestFunction_apply, smul_apply,
      TestFunction.smulLeftCLM_apply, TauCeti.translateTestFunction_apply, smul_eq_mul,
      sub_neg_eq_add]
    rw [add_comm x y, mul_assoc]
  rw [hslice, map_smul, Complex.real_smul]; congr 1
  exact map_eq_map_of_eventuallyEq t₂ (hχ₂.mono fun y hy ↦ by have h : χ₂ y = 1 := hy; simp [h])

/-- **Commutativity of `compactConv`** when both `t₁` and `t₂` have compact distributional support.
-/
theorem compactConv_comm (t₁ t₂ : 𝓓'((⊤ : Opens ℝ), ℂ)) (ht₁ : IsCompact (dsupport t₁))
    (ht₂ : IsCompact (dsupport t₂)) : compactConv t₁ ht₁ t₂ = compactConv t₂ ht₂ t₁ := by
  ext φ
  obtain ⟨χ₁, hχ₁⟩ := exists_cutoff_top (dsupport t₁) ht₁
  obtain ⟨χ₂, hχ₂⟩ := exists_cutoff_top (dsupport t₂) ht₂
  rw [← tensorProduct_cutoffAddTestFunction t₁ t₂ ht₁ hχ₁ hχ₂ φ,
    ← tensorProduct_cutoffAddTestFunction t₂ t₁ ht₂ hχ₂ hχ₁ φ,
    tensorProduct_eq_transportCLM_prodComm t₁ t₂, transportCLM_apply]
  congr 1; ext p
  simp only [ContinuousLinearEquiv.transportTestFunction_apply,
    ContinuousLinearEquiv.prodComm_symm, ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, cutoffAddTestFunction_apply]
  rw [mul_comm (χ₁ p.2) (χ₂ p.1), add_comm p.2 p.1]

end CompactConv

/-! ### Support of continuous functions embedded via `ofFun` -/

section SupportOfFun

/-- On `(⊤ : Opens ℝ)`, the distributional support of a continuous function `f : ℝ → ℂ` embedded
via `Distribution.ofFun` with respect to Lebesgue measure equals `tsupport f`. -/
theorem dsupport_ofFun_eq_tsupport {f : ℝ → ℂ} (hf : Continuous f) :
    dsupport (ofFun (⊤ : Opens ℝ) f volume ⊤) = tsupport f := by
  have hloc : LocallyIntegrableOn f (⊤ : Opens ℝ) volume :=
    (hf.locallyIntegrable (μ := volume)).locallyIntegrableOn _
  refine Subset.antisymm ?_ ?_
  · refine sInter_subset_of_mem ⟨fun φ hφ ↦ ?_, isClosed_tsupport f⟩
    rw [ofFun_apply hloc]
    have hzero : (fun x : ℝ ↦ φ x • f x) = 0 := funext fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
      · simp [image_eq_zero_of_notMem_tsupport (hφ hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hzero]; simp
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_dsupport
    by_contra hxnot
    let U : Opens ℝ :=
      ⟨(dsupport (ofFun (⊤ : Opens ℝ) f volume ⊤))ᶜ, isClosed_dsupport.isOpen_compl⟩
    have hlocU : LocallyIntegrableOn f U volume :=
      (hf.locallyIntegrable (μ := volume)).locallyIntegrableOn _
    have hU0 : ofFun U f volume ⊤ = ofFun U (0 : ℝ → ℂ) volume ⊤ := by
      ext ψ; rw [ofFun_zero, zero_apply, ofFun_apply hlocU]
      let ψ_top : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
      have hvan :=
        isVanishingOn_compl_dsupport (ofFun (⊤ : Opens ℝ) f volume ⊤) ψ_top ψ.tsupport_subset
      rwa [ofFun_apply hloc] at hvan
    exact hx (Measure.eqOn_open_of_ae_eq
      (ofFun_injective hlocU locallyIntegrableOn_zero hU0) U.isOpen hf.continuousOn
      continuousOn_const hxnot)

end SupportOfFun

end PaperLib.Distribution

namespace PaperLib.IsCompact

/-- Translation preserves compactness of distributional support. -/
theorem dsupport_translateRealCLM {s : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (hs : IsCompact (Distribution.dsupport s)) (v : ℝ) :
    IsCompact (Distribution.dsupport (Distribution.translateRealCLM v s)) := by
  rw [Distribution.dsupport_translateRealCLM]; exact hs.image (continuous_add_const v)

/-- If both `t` and `s` have compact distributional support, then so does
`PaperLib.Distribution.compactConv t ht s`. -/
theorem dsupport_compactConv {t s : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (ht : IsCompact (Distribution.dsupport t)) (hs : IsCompact (Distribution.dsupport s)) :
    IsCompact (Distribution.dsupport (Distribution.compactConv t ht s)) :=
  (ht.add hs).of_isClosed_subset Distribution.isClosed_dsupport
    (Distribution.dsupport_compactConv_subset t ht s)

end PaperLib.IsCompact

/-! ### Bundled convolution algebra `CompactlySupportedDistribution` (`𝓔'(ℝ)`) -/

namespace PaperLib

/-- Bundled complex-valued distribution on `ℝ` with compact distributional support (`𝓔'(ℝ)`),
equipped with convolution `PaperLib.Distribution.compactConv` as multiplication. -/
@[ext] structure CompactlySupportedDistribution where
  /-- The underlying classical complex-valued distribution on `ℝ`. -/
  toDistribution : 𝓓'((⊤ : Opens ℝ), ℂ)
  /-- Compactness of the distributional support of `toDistribution`. -/
  isCompact_dsupport : IsCompact (Distribution.dsupport toDistribution)

end PaperLib

namespace PaperLib.CompactlySupportedDistribution

/-- Coercion from `CompactlySupportedDistribution` to `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
instance instCoeOutDistribution : CoeOut CompactlySupportedDistribution 𝓓'((⊤ : Opens ℝ), ℂ) :=
  ⟨toDistribution⟩

/-- `toDistribution` is injective on `CompactlySupportedDistribution`. -/
theorem toDistribution_injective :
    Function.Injective (toDistribution : CompactlySupportedDistribution → 𝓓'((⊤ : Opens ℝ), ℂ)) :=
  fun _ _ h ↦ CompactlySupportedDistribution.ext h

/-- The zero compactly supported distribution. -/
instance instZero : Zero CompactlySupportedDistribution :=
  ⟨⟨0, by
    rw [(Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).mpr rfl]
    exact isCompact_empty⟩⟩

/-- `CompactlySupportedDistribution` is inhabited by `0`. -/
instance instInhabited : Inhabited CompactlySupportedDistribution := ⟨0⟩

/-- Addition of compactly supported distributions. -/
instance instAdd : Add CompactlySupportedDistribution :=
  ⟨fun u v ↦ ⟨u.1 + v.1, by
    exact (u.2.union v.2).of_isClosed_subset Distribution.isClosed_dsupport
      (Distribution.dsupport_add_subset ⇑u.1 ⇑v.1)⟩⟩

/-- Negation of a compactly supported distribution. -/
instance instNeg : Neg CompactlySupportedDistribution :=
  ⟨fun u ↦ ⟨-u.1, by rw [Distribution.dsupport_neg_eq]; exact u.2⟩⟩

/-- Subtraction of compactly supported distributions. -/
instance instSub : Sub CompactlySupportedDistribution :=
  ⟨fun u v ↦ ⟨u.1 - v.1, by
    rw [sub_eq_add_neg]
    exact (u + (-v)).2⟩⟩

/-- Scalar multiplication on `CompactlySupportedDistribution` for any compatible scalar semiring. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] : SMul R CompactlySupportedDistribution :=
  ⟨fun c u ↦ ⟨c • u.1, u.2.of_isClosed_subset Distribution.isClosed_dsupport
    (Distribution.dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])⟩⟩

@[simp, grind =] theorem toDistribution_zero :
    (0 : CompactlySupportedDistribution).toDistribution = 0 := rfl

@[simp, grind =] theorem toDistribution_add (u v : CompactlySupportedDistribution) :
    (u + v).toDistribution = u.toDistribution + v.toDistribution := rfl

@[simp, grind =] theorem toDistribution_neg (u : CompactlySupportedDistribution) :
    (-u).toDistribution = -u.toDistribution := rfl

@[simp, grind =] theorem toDistribution_sub (u v : CompactlySupportedDistribution) :
    (u - v).toDistribution = u.toDistribution - v.toDistribution := rfl

@[simp, grind =] theorem toDistribution_smul {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] (c : R) (u : CompactlySupportedDistribution) :
    (c • u).toDistribution = c • u.toDistribution := rfl

/-- Additive commutative group structure on `CompactlySupportedDistribution`. -/
instance instAddCommGroup : AddCommGroup CompactlySupportedDistribution :=
  toDistribution_injective.addCommGroup toDistribution rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `CompactlySupportedDistribution` for any compatible scalar semiring. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] : Module R CompactlySupportedDistribution :=
  toDistribution_injective.module R ⟨⟨toDistribution, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Compatibility of `ℝ`- and `ℂ`-scalar actions on `CompactlySupportedDistribution`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ CompactlySupportedDistribution where
  smul_assoc r c u := toDistribution_injective (smul_assoc r c u.1)

/-- Multiplicative identity `1 = δ_0` of `CompactlySupportedDistribution`. -/
instance instOne : One CompactlySupportedDistribution :=
  ⟨⟨Distribution.complexDeltaReal 0, Distribution.isCompact_dsupport_complexDeltaReal 0⟩⟩

/-- Convolution product on `CompactlySupportedDistribution`. -/
instance instMul : Mul CompactlySupportedDistribution :=
  ⟨fun u v ↦ ⟨Distribution.compactConv u.1 u.2 v.1, IsCompact.dsupport_compactConv u.2 v.2⟩⟩

@[simp, grind =] theorem toDistribution_one :
    (1 : CompactlySupportedDistribution).toDistribution = Distribution.complexDeltaReal 0 := rfl

@[simp, grind =] theorem toDistribution_mul (u v : CompactlySupportedDistribution) :
    (u * v).toDistribution = Distribution.compactConv u.1 u.2 v.1 := rfl

/-- Commutative convolution ring structure on `CompactlySupportedDistribution`. -/
instance instCommRing : CommRing CompactlySupportedDistribution where
  __ := instAddCommGroup
  __ := instOne
  __ := instMul
  left_distrib u v w := toDistribution_injective <|
    Distribution.compactConv_add_right u.1 u.2 v.1 w.1
  right_distrib u v w := toDistribution_injective <|
    Distribution.compactConv_add_left u.1 v.1 u.2 v.2 (u + v).2 w.1
  zero_mul u := toDistribution_injective <|
    Distribution.compactConv_zero_left (0 : CompactlySupportedDistribution).2 u.1
  mul_zero u := toDistribution_injective <| Distribution.compactConv_zero_right u.1 u.2
  mul_assoc u v w := toDistribution_injective <|
    Distribution.compactConv_assoc u.1 v.1 u.2 v.2 (u * v).2 w.1
  one_mul u := toDistribution_injective <|
    Distribution.compactConv_complexDeltaReal_zero_left (1 : CompactlySupportedDistribution).2 u.1
  mul_one u := toDistribution_injective <|
    Distribution.compactConv_complexDeltaReal_zero_right u.1 u.2
  mul_comm u v := toDistribution_injective <| Distribution.compactConv_comm u.1 v.1 u.2 v.2

/-- `ℂ`-algebra structure on `CompactlySupportedDistribution` via `c ↦ c • δ_0`. -/
instance instAlgebra : Algebra ℂ CompactlySupportedDistribution where
  algebraMap :=
    { toFun c := c • (1 : CompactlySupportedDistribution)
      map_one' := one_smul ℂ 1
      map_mul' c d := toDistribution_injective <| by
        simp only [toDistribution_smul, toDistribution_mul, toDistribution_one]
        rw [Distribution.compactConv_smul_left c _
          (Distribution.isCompact_dsupport_complexDeltaReal 0)
          _ _, Distribution.compactConv_smul_right,
          Distribution.compactConv_complexDeltaReal_zero_left, mul_smul]
      map_zero' := zero_smul ℂ 1
      map_add' c d := add_smul c d 1 }
  commutes' _ _ := mul_comm _ _
  smul_def' c u := toDistribution_injective <| by
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toDistribution_smul,
      toDistribution_mul, toDistribution_one]
    rw [Distribution.compactConv_smul_left c _
      (Distribution.isCompact_dsupport_complexDeltaReal 0) _ _,
      Distribution.compactConv_complexDeltaReal_zero_left]

@[simp, grind =]
theorem algebraMap_apply (c : ℂ) : algebraMap ℂ CompactlySupportedDistribution c = c • 1 := rfl

/-- `CompactlySupportedDistribution` is nontrivial since `0 ≠ 1` (`δ_0 ≠ 0`). -/
instance instNontrivial : Nontrivial CompactlySupportedDistribution := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hsupp := congrArg (fun u ↦ Distribution.dsupport u.toDistribution) h
  have h0 := (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).mpr rfl
  rw [toDistribution_zero, toDistribution_one, h0, Distribution.dsupport_complexDeltaReal] at hsupp
  exact singleton_ne_empty (0 : ℝ) hsupp.symm

/-- The bundled Dirac distribution `δ_a` at `a ∈ ℝ` in `CompactlySupportedDistribution`. -/
def dirac (a : ℝ) : CompactlySupportedDistribution :=
  ⟨Distribution.complexDeltaReal a, Distribution.isCompact_dsupport_complexDeltaReal a⟩

/-- Definitional unfolding of `PaperLib.CompactlySupportedDistribution.dirac`. -/
theorem dirac_def (a : ℝ) :
    dirac a = ⟨Distribution.complexDeltaReal a,
      Distribution.isCompact_dsupport_complexDeltaReal a⟩ := by rfl

@[simp, grind =] theorem toDistribution_dirac (a : ℝ) :
    (dirac a).toDistribution = Distribution.complexDeltaReal a := by rfl

@[grind =] theorem dsupport_dirac (a : ℝ) :
    Distribution.dsupport (dirac a).toDistribution = {a} := Distribution.dsupport_complexDeltaReal a

/-- `dirac 0` is the multiplicative identity `1` of `CompactlySupportedDistribution`. -/
@[simp, grind =] theorem dirac_zero : dirac 0 = 1 := by rfl

/-- Convolution of Dirac point masses: `dirac (a + b) = dirac a * dirac b`. -/
@[simp, grind =] theorem dirac_add (a b : ℝ) : dirac (a + b) = dirac a * dirac b :=
  toDistribution_injective
    (Distribution.compactConv_complexDeltaReal_complexDeltaReal a b (dirac a).2).symm

/-- Multiplicative group homomorphism embedding `Multiplicative ℝ` into
`CompactlySupportedDistributionˣ` via `a ↦ δ_a`. -/
def diracGroupHom : Multiplicative ℝ →* CompactlySupportedDistributionˣ where
  toFun x :=
    { val := dirac x.toAdd, inv := dirac (-x.toAdd)
      val_inv := by rw [← dirac_add, add_neg_cancel, dirac_zero]
      inv_val := by rw [← dirac_add, neg_add_cancel, dirac_zero] }
  map_one' := Units.ext (by simp [toAdd_one])
  map_mul' _ _ := Units.ext (by simp [toAdd_mul, dirac_add])

@[simp, grind =] theorem val_diracGroupHom (x : Multiplicative ℝ) :
    (diracGroupHom x : CompactlySupportedDistribution) = dirac x.toAdd := by rfl

@[simp, grind =] theorem val_inv_diracGroupHom (x : Multiplicative ℝ) :
    (↑(diracGroupHom x)⁻¹ : CompactlySupportedDistribution) = dirac (-x.toAdd) := by rfl

/-- The family of Dirac point masses `{δ_a}_{a ∈ ℝ}` is linearly independent over `ℂ`. -/
theorem linearIndependent_dirac : LinearIndependent ℂ dirac := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum a₀ ha₀
  obtain ⟨χ, -, hχ1, hχsupp⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := (⊤ : Opens ℝ)) (n := ⊤) (isCompact_singleton (x := a₀))
    (s.erase a₀).finite_toSet.isClosed.isOpen_compl (singleton_subset_iff.mpr (by simp))
    (subset_univ _)
  have hχ_a₀ : χ a₀ = 1 := hχ1.self_of_nhdsSet a₀ rfl
  have hχ_other : ∀ b ∈ s.erase a₀, χ b = 0 := fun b hb ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hχsupp hmem hb
  have heval : (∑ a ∈ s, c a • dirac a).toDistribution χ = 0 := by
    rw [hsum, toDistribution_zero, zero_apply]
  let proj : CompactlySupportedDistribution →ₗ[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
    { toFun := toDistribution, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdist_sum : (∑ a ∈ s, c a • dirac a).toDistribution =
      ∑ a ∈ s, c a • Distribution.complexDeltaReal a := map_sum proj (fun a ↦ c a • dirac a) s
  rw [hdist_sum, sum_apply, ← Finset.add_sum_erase s _ ha₀] at heval
  have hrest : ∑ b ∈ s.erase a₀, (c b • Distribution.complexDeltaReal b) χ = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by simp [hχ_other b hb]
  rw [hrest, add_zero] at heval; simpa [hχ_a₀] using heval

/-- Canonical `ℂ`-bilinear pairing between `CompactlySupportedDistribution` and
`SmoothMap (⊤ : Opens ℝ) ℂ`. -/
def smoothPairing :
    CompactlySupportedDistribution →ₗ[ℂ] SmoothMap (⊤ : Opens ℝ) ℂ →ₗ[ℂ] ℂ where
  toFun u := (Distribution.pairSmooth u.toDistribution u.isCompact_dsupport).toLinearMap
  map_add' u v := LinearMap.ext fun φ ↦ DFunLike.congr_fun
    (Distribution.pairSmooth_add u.toDistribution v.toDistribution u.isCompact_dsupport
      v.isCompact_dsupport (u + v).isCompact_dsupport) φ
  map_smul' c u := LinearMap.ext fun φ ↦ DFunLike.congr_fun
    (Distribution.pairSmooth_smul c u.toDistribution u.isCompact_dsupport
      (c • u).isCompact_dsupport) φ

@[simp, grind =]
theorem smoothPairing_apply (u : CompactlySupportedDistribution) (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    smoothPairing u φ = Distribution.pairSmooth u.toDistribution u.isCompact_dsupport φ := by rfl

/-- Evaluation of compactly supported distributions against `φ : SmoothMap (⊤ : Opens ℝ) ℂ`. -/
def evalSmooth (φ : SmoothMap (⊤ : Opens ℝ) ℂ) : CompactlySupportedDistribution →ₗ[ℂ] ℂ :=
  smoothPairing.flip φ

/-- Definitional unfolding of `PaperLib.CompactlySupportedDistribution.evalSmooth`. -/
theorem evalSmooth_def (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    evalSmooth φ = smoothPairing.flip φ := by rfl

@[simp, grind =]
theorem evalSmooth_apply (φ : SmoothMap (⊤ : Opens ℝ) ℂ) (u : CompactlySupportedDistribution) :
    evalSmooth φ u = Distribution.pairSmooth u.toDistribution u.isCompact_dsupport φ := by rfl

/-- Evaluating `evalSmooth φ` on `dirac a` yields `φ` at `a`. -/
@[grind =] theorem evalSmooth_dirac (φ : SmoothMap (⊤ : Opens ℝ) ℂ) (a : ℝ) :
    evalSmooth φ (dirac a) = φ ⟨a, mem_univ a⟩ :=
  Distribution.pairSmooth_complexDeltaReal a (dirac a).isCompact_dsupport φ

/-- Evaluating `evalSmooth φ` on `dirac a` in terms of `φ.extend`. -/
theorem evalSmooth_dirac_eq_extend (φ : SmoothMap (⊤ : Opens ℝ) ℂ) (a : ℝ) :
    evalSmooth φ (dirac a) = φ.extend a := by
  rw [evalSmooth_dirac, φ.extend_apply_of_mem (mem_univ a)]

/-- Evaluating `evalSmooth φ` on `1 = dirac 0` yields `φ` at `0`. -/
@[grind =]
theorem evalSmooth_one (φ : SmoothMap (⊤ : Opens ℝ) ℂ) : evalSmooth φ 1 = φ ⟨0, mem_univ 0⟩ :=
  evalSmooth_dirac φ 0

/-- Evaluating `evalSmooth φ` on `1` in terms of `φ.extend`. -/
theorem evalSmooth_one_eq_extend (φ : SmoothMap (⊤ : Opens ℝ) ℂ) : evalSmooth φ 1 = φ.extend 0 :=
  evalSmooth_dirac_eq_extend φ 0

/-- `smoothPairing` separates elements of `CompactlySupportedDistribution`. -/
theorem smoothPairing_injective : Function.Injective smoothPairing := fun _ _ huv ↦ by
  ext φ
  simpa only [smoothPairing_apply, Distribution.pairSmooth_ofContDiff_real_testFunction] using
    LinearMap.congr_fun huv
      (SmoothMap.ofContDiff (fun x ↦ (φ x : ℂ)) (ofRealCLM.contDiff.comp φ.contDiff))

/-- Canonical `ℂ`-linear inclusion of `CompactlySupportedDistribution` into the strong dual of
`SmoothMap (⊤ : Opens ℝ) ℂ`. -/
def toStrongDualSmooth :
    CompactlySupportedDistribution →ₗ[ℂ] StrongDual ℂ (SmoothMap (⊤ : Opens ℝ) ℂ) where
  toFun u := Distribution.pairSmooth u.toDistribution u.isCompact_dsupport
  map_add' u v := Distribution.pairSmooth_add u.toDistribution v.toDistribution
    u.isCompact_dsupport v.isCompact_dsupport (u + v).isCompact_dsupport
  map_smul' c u := Distribution.pairSmooth_smul c u.toDistribution u.isCompact_dsupport
    (c • u).isCompact_dsupport

@[simp, grind =] theorem toStrongDualSmooth_apply (u : CompactlySupportedDistribution)
    (φ : SmoothMap (⊤ : Opens ℝ) ℂ) : toStrongDualSmooth u φ = evalSmooth φ u := by rfl

/-- `toStrongDualSmooth` is injective. -/
theorem toStrongDualSmooth_injective : Function.Injective toStrongDualSmooth := fun _ _ h ↦
  smoothPairing_injective (LinearMap.ext fun φ ↦ DFunLike.congr_fun h φ)

/-- Continuity of `evalSmooth φ` with respect to the weak-`*` topology `WeakBilin smoothPairing`
induced by `SmoothMap (⊤ : Opens ℝ) ℂ`. -/
@[fun_prop] theorem continuous_evalSmooth (φ : SmoothMap (⊤ : Opens ℝ) ℂ) :
    Continuous (fun u : WeakBilin smoothPairing ↦ evalSmooth φ u) :=
  WeakBilin.eval_continuous smoothPairing φ

/-- The canonical inclusion from `WeakBilin smoothPairing` into
`WeakDual ℂ (SmoothMap (⊤ : Opens ℝ) ℂ)` is topology-inducing. -/
theorem isInducing_toWeakDualSmooth :
    Topology.IsInducing (fun u : WeakBilin smoothPairing ↦
      StrongDual.toWeakDual (toStrongDualSmooth u)) :=
  Topology.IsInducing.of_comp
    (WeakDual.continuous_of_continuous_eval fun φ ↦ continuous_evalSmooth φ)
    WeakDual.coeFn_continuous (WeakBilin.isEmbedding smoothPairing_injective).isInducing

/-- The canonical inclusion from `WeakBilin smoothPairing` into
`WeakDual ℂ (SmoothMap (⊤ : Opens ℝ) ℂ)` is a topological embedding. -/
theorem isEmbedding_toWeakDualSmooth :
    Topology.IsEmbedding (fun u : WeakBilin smoothPairing ↦
      StrongDual.toWeakDual (toStrongDualSmooth u)) :=
  ⟨isInducing_toWeakDualSmooth,
    StrongDual.toWeakDual.injective.comp toStrongDualSmooth_injective⟩

/-- Existence of an element of `CompactlySupportedDistribution` whose distributional support is
not finite, witnessed by a smooth bump test function embedded via `Distribution.ofFun`. -/
theorem exists_infinite_dsupport :
    ∃ u : CompactlySupportedDistribution,
      ¬ (Distribution.dsupport u.toDistribution).Finite := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := (⊤ : Opens ℝ)) (n := ⊤) (isCompact_singleton (x := (0 : ℝ))) (subset_univ _)
  let f : ℝ → ℂ := fun x ↦ (χ x : ℂ)
  have htsupp_eq : tsupport f = tsupport (χ : ℝ → ℝ) := by
    have hsupp : support f = support (χ : ℝ → ℝ) := by ext x; simp [f]
    rw [tsupport, tsupport, hsupp]
  have hdsupp : Distribution.dsupport (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) =
      tsupport (χ : ℝ → ℝ) :=
    (Distribution.dsupport_ofFun_eq_tsupport (ofRealCLM.continuous.comp χ.continuous)).trans
      htsupp_eq
  refine ⟨⟨Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤, hdsupp ▸ χ.hasCompactSupport⟩, ?_⟩
  change ¬ (Distribution.dsupport (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤)).Finite
  rw [hdsupp]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1 by simpa [nhdsSet_singleton] using hχ)
  refine (Ioo_infinite (by linarith : -δ < δ)).mono fun x hx ↦ subset_tsupport _ ?_
  have hx_ball : x ∈ ball (0 : ℝ) δ := by rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact hx
  rw [mem_support, hball x hx_ball]; exact one_ne_zero

end PaperLib.CompactlySupportedDistribution
