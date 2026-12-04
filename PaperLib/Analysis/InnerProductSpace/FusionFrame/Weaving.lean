module

public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Painless
public import PaperLib.Analysis.InnerProductSpace.WeavingFrame
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weaving Fusion Frames in Hilbert Spaces

Theory of weaving fusion frames in Hilbert spaces (Casazza, Lynch, and Tremain, 2016), including
woven families of complete subspaces and positive weights, uniform weaving fusion frame bounds,
tight weaving fusion frames, finite-index characterizations, bounded linear weaving fusion
analysis, synthesis, and frame operators with unconditional reconstruction formulas, isometric
invariance under linear isometric equivalences, and concrete Hilbert-basis weaving and separation
examples under standard Lean axioms.

## Main declarations

- Woven subspace completeness and predicates (`PaperLib.InnerProductSpace`):
  `instCompleteSpaceWeaveFamily`, `AreWeavingFusionFramesWithBounds`,
  `areWeavingFusionFramesWithBounds_def`, `areWeavingFusionFramesWithBounds_iff`,
  `AreWeavingFusionFrames`, `areWeavingFusionFrames_def`, `areWeavingFusionFrames_iff`,
  `AreTightWeavingFusionFramesWithBound`, `areTightWeavingFusionFramesWithBound_def`,
  `areTightWeavingFusionFramesWithBound_iff`.
- Core bounds and symmetry (`PaperLib.InnerProductSpace`):
  `AreWeavingFusionFramesWithBounds.areWeavingFusionFrames`,
  `AreWeavingFusionFramesWithBounds.lower_pos`, `AreWeavingFusionFramesWithBounds.le`,
  `AreWeavingFusionFramesWithBounds.upper_pos`,
  `AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds`,
  `AreWeavingFusionFramesWithBounds.mono`,
  `AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds_left`,
  `AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds_right`,
  `AreWeavingFusionFramesWithBounds.symm`,
  `IsFusionFrameWithBounds.areWeavingFusionFramesWithBounds_self`,
  `AreWeavingFusionFrames.isFusionFrame`, `AreWeavingFusionFrames.isFusionFrame_left`,
  `AreWeavingFusionFrames.isFusionFrame_right`, `AreWeavingFusionFrames.symm`,
  `AreWeavingFusionFrames.weight_pos_left`, `AreWeavingFusionFrames.weight_pos_right`,
  `IsFusionFrame.areWeavingFusionFrames_self`,
  `AreTightWeavingFusionFramesWithBound.areWeavingFusionFramesWithBounds`,
  `AreTightWeavingFusionFramesWithBound.areWeavingFusionFrames`,
  `AreTightWeavingFusionFramesWithBound.tsum_eq`, `AreTightWeavingFusionFramesWithBound.symm`.
- Finite-index characterizations (`PaperLib.InnerProductSpace`):
  `areWeavingFusionFramesWithBounds_fintype_iff`,
  `areTightWeavingFusionFramesWithBound_fintype_iff`,
  `areWeavingFusionFrames_fintype_iff_forall_finset`.
- Weaving fusion operators (`PaperLib.InnerProductSpace`): `weavingAnalysisCLM`,
  `weavingAnalysisCLM_def`, `weavingSynthesisCLM`, `weavingSynthesisCLM_def`,
  `weavingFrameCLM`, `weavingFrameCLM_def`, `weavingFrameCLM_eq_comp`,
  `adjoint_weavingSynthesisCLM`, `adjoint_weavingAnalysisCLM`, `hasSum_weavingFrameCLM`,
  `isSelfAdjoint_weavingFrameCLM`, `isPositive_weavingFrameCLM`,
  `isUnit_weavingFrameCLM_of_areWeavingFusionFrames`, `hasSum_weavingFrame_reconstruct_left`,
  `hasSum_weavingFrame_reconstruct_right`, `weavingFrameCLM_fintype_eq`.
- Isometric invariance (`PaperLib.InnerProductSpace`):
  `instCompleteSpaceSubmoduleMapLinearIsometryEquiv`,
  `completeSpace_submodule_map_linearIsometryEquiv`,
  `AreWeavingFusionFramesWithBounds.map_linearIsometryEquiv`,
  `AreWeavingFusionFrames.map_linearIsometryEquiv`.
- Hilbert-basis examples and separation (`PaperLib.InnerProductSpace`): `singletonSpanFamily`,
  `singletonSpanFamily_def`, `consecutivePairSpanFamily`, `consecutivePairSpanFamily_def`,
  `swapZeroOneSpanFamily`, `swapZeroOneSpanFamily_def`, `isParsevalFusionFrame_singletonSpan`,
  `areWeavingFusionFramesWithBounds_singletonSpan_consecutivePairSpan`,
  `isParsevalFusionFrame_swapZeroOneSpan`,
  `tsum_norm_starProjection_weaveFamily_swapZeroOne_eq_zero`,
  `not_areWeavingFusionFrames_singletonSpan_swapZeroOneSpan`.

## References

* T. Bemrose, P. G. Casazza, K. Gröchenig, M. C. Lammers, and R. G. Lynch, *Weaving frames*,
  Oper. Matrices **10** (2016), 1093–1116, `doi:10.7153/oam-10-61`.
* A. Khosravi and J. Sohrabi Banyarani, *Weaving g-frames and weaving fusion frames*,
  Bull. Malays. Math. Sci. Soc. **42** (2019), 3111–3129, `doi:10.1007/s40840-018-0647-4`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Springer New York, 2018,
  `doi:10.1007/978-0-8176-4815-2`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

section FusionFrameWeaving
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Completeness of woven subspaces and weaving fusion frame predicates -/

section WeavingFusionDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every fiber `weaveFamily σ V W i` of a woven family of complete subspaces is complete. -/
instance instCompleteSpaceWeaveFamily {V W : ι → Submodule 𝕜 H}
    [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (W i)]
    (σ : Set ι) (i : ι) : CompleteSpace (weaveFamily σ V W i : Submodule 𝕜 H) := by
  by_cases hi : i ∈ σ
  · rw [weaveFamily_apply_of_mem V W hi]; infer_instance
  · rw [weaveFamily_apply_of_notMem V W hi]; infer_instance

variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)] {w : ι → ℝ}
variable {A B A' B' : ℝ}

/-- Two weighted families `(V, v)` and `(W, w)` of complete subspaces are `(A, B)`-weaving fusion
frames if `0 < A ≤ B` and for every `σ : Set ι`, the woven weighted subspace family
`(weaveFamily σ V W, weaveFamily σ v w)` is an `(A, B)`-fusion frame for `H`. -/
def AreWeavingFusionFramesWithBounds (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
    IsFusionFrameWithBounds (weaveFamily σ V W) (weaveFamily σ v w) A B

/-- Definitional equation for `PaperLib.InnerProductSpace.AreWeavingFusionFramesWithBounds`. -/
theorem areWeavingFusionFramesWithBounds_def (V : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (V i)] (v : ι → ℝ) (W : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (W i)] (w : ι → ℝ) (A B : ℝ) :
    AreWeavingFusionFramesWithBounds V v W w A B =
      (0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
        IsFusionFrameWithBounds (weaveFamily σ V W) (weaveFamily σ v w) A B) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.AreWeavingFusionFramesWithBounds`. -/
@[grind =] theorem areWeavingFusionFramesWithBounds_iff :
    AreWeavingFusionFramesWithBounds V v W w A B ↔
      0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
        IsFusionFrameWithBounds (weaveFamily σ V W) (weaveFamily σ v w) A B := by rfl

/-- Two weighted families `(V, v)` and `(W, w)` of complete subspaces are weaving fusion frames if
there exist uniform bounds `0 < A ≤ B` for which they are `(A, B)`-weaving fusion frames. -/
def AreWeavingFusionFrames (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) : Prop :=
  ∃ A B, AreWeavingFusionFramesWithBounds V v W w A B

/-- Definitional equation for `PaperLib.InnerProductSpace.AreWeavingFusionFrames`. -/
theorem areWeavingFusionFrames_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)] (w : ι → ℝ) :
    AreWeavingFusionFrames V v W w =
      ∃ A B, AreWeavingFusionFramesWithBounds V v W w A B := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.AreWeavingFusionFrames`. -/
@[grind =] theorem areWeavingFusionFrames_iff :
    AreWeavingFusionFrames V v W w ↔
      ∃ A B, AreWeavingFusionFramesWithBounds V v W w A B := by rfl

/-- Two weighted families `(V, v)` and `(W, w)` of complete subspaces are `A`-tight weaving fusion
frames if they are `(A, A)`-weaving fusion frames. -/
def AreTightWeavingFusionFramesWithBound (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (A : ℝ) : Prop :=
  AreWeavingFusionFramesWithBounds V v W w A A

/-- Definitional equation for `PaperLib.InnerProductSpace.AreTightWeavingFusionFramesWithBound`. -/
theorem areTightWeavingFusionFramesWithBound_def (V : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (V i)] (v : ι → ℝ) (W : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (W i)] (w : ι → ℝ) (A : ℝ) :
    AreTightWeavingFusionFramesWithBound V v W w A =
      AreWeavingFusionFramesWithBounds V v W w A A := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.AreTightWeavingFusionFramesWithBound`. -/
@[grind =] theorem areTightWeavingFusionFramesWithBound_iff :
    AreTightWeavingFusionFramesWithBound V v W w A ↔
      AreWeavingFusionFramesWithBounds V v W w A A := by rfl

/-- Every `(A, B)`-weaving fusion frame pair is a weaving fusion frame pair. -/
theorem AreWeavingFusionFramesWithBounds.areWeavingFusionFrames
    (h : AreWeavingFusionFramesWithBounds V v W w A B) :
    AreWeavingFusionFrames V v W w := ⟨A, B, h⟩

/-- Positivity of the uniform lower weaving fusion frame bound `A`. -/
theorem AreWeavingFusionFramesWithBounds.lower_pos
    (h : AreWeavingFusionFramesWithBounds V v W w A B) : 0 < A := h.1

/-- Ordering `A ≤ B` between the uniform lower and upper weaving fusion frame bounds. -/
theorem AreWeavingFusionFramesWithBounds.le
    (h : AreWeavingFusionFramesWithBounds V v W w A B) : A ≤ B := h.2.1

/-- Positivity of the uniform upper weaving fusion frame bound `B`. -/
theorem AreWeavingFusionFramesWithBounds.upper_pos
    (h : AreWeavingFusionFramesWithBounds V v W w A B) : 0 < B :=
  h.lower_pos.trans_le h.le

/-- Each woven family of an `(A, B)`-weaving fusion frame pair is an `(A, B)`-fusion frame. -/
theorem AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds
    (h : AreWeavingFusionFramesWithBounds V v W w A B) (σ : Set ι) :
    IsFusionFrameWithBounds (weaveFamily σ V W) (weaveFamily σ v w) A B := h.2.2 σ

/-- Widening the uniform bounds of an `(A, B)`-weaving fusion frame pair to `0 < A' ≤ A` and
`B ≤ B'`. -/
theorem AreWeavingFusionFramesWithBounds.mono
    (h : AreWeavingFusionFramesWithBounds V v W w A B) (hA' : 0 < A')
    (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    AreWeavingFusionFramesWithBounds V v W w A' B' :=
  ⟨hA', hAA'.trans (h.le.trans hBB'), fun σ ↦ (h.2.2 σ).mono hA' hAA' hBB'⟩

/-- The left family `(V, v)` of an `(A, B)`-weaving fusion frame pair is an `(A, B)`-fusion frame
(taking `σ = Set.univ`). -/
theorem AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds_left
    (h : AreWeavingFusionFramesWithBounds V v W w A B) :
    IsFusionFrameWithBounds V v A B := by
  have hσ := h.2.2 Set.univ
  rw [isFusionFrameWithBounds_iff] at hσ ⊢
  simpa only [weaveFamily_univ] using hσ

/-- The right family `(W, w)` of an `(A, B)`-weaving fusion frame pair is an `(A, B)`-fusion frame
(taking `σ = ∅`). -/
theorem AreWeavingFusionFramesWithBounds.isFusionFrameWithBounds_right
    (h : AreWeavingFusionFramesWithBounds V v W w A B) :
    IsFusionFrameWithBounds W w A B := by
  have hσ := h.2.2 ∅
  rw [isFusionFrameWithBounds_iff] at hσ ⊢
  simpa only [weaveFamily_empty] using hσ

/-- Symmetry of `AreWeavingFusionFramesWithBounds` via complementation `σ ↦ σᶜ`. -/
theorem AreWeavingFusionFramesWithBounds.symm
    (h : AreWeavingFusionFramesWithBounds V v W w A B) :
    AreWeavingFusionFramesWithBounds W w V v A B := by
  refine ⟨h.1, h.2.1, fun σ ↦ ?_⟩
  have hσ := h.2.2 σᶜ
  rw [isFusionFrameWithBounds_iff] at hσ ⊢
  simpa only [weaveFamily_compl] using hσ

/-- Every `(A, B)`-fusion frame weaves with itself with bounds `(A, B)`. -/
theorem IsFusionFrameWithBounds.areWeavingFusionFramesWithBounds_self
    (hV : IsFusionFrameWithBounds V v A B) :
    AreWeavingFusionFramesWithBounds V v V v A B := by
  refine ⟨hV.lower_pos, hV.le, fun σ ↦ ?_⟩
  rw [isFusionFrameWithBounds_iff]
  have hV' := isFusionFrameWithBounds_iff.mp hV
  simpa only [weaveFamily_self] using hV'

/-- Every woven family of a weaving fusion frame pair is a fusion frame. -/
theorem AreWeavingFusionFrames.isFusionFrame
    (h : AreWeavingFusionFrames V v W w) (σ : Set ι) :
    IsFusionFrame (weaveFamily σ V W) (weaveFamily σ v w) :=
  let ⟨A, B, hAB⟩ := h; isFusionFrame_iff.mpr ⟨A, B, hAB.2.2 σ⟩

/-- The left family `(V, v)` of a weaving fusion frame pair is a fusion frame. -/
theorem AreWeavingFusionFrames.isFusionFrame_left
    (h : AreWeavingFusionFrames V v W w) : IsFusionFrame V v :=
  let ⟨A, B, hAB⟩ := h; isFusionFrame_iff.mpr ⟨A, B, hAB.isFusionFrameWithBounds_left⟩

/-- The right family `(W, w)` of a weaving fusion frame pair is a fusion frame. -/
theorem AreWeavingFusionFrames.isFusionFrame_right
    (h : AreWeavingFusionFrames V v W w) : IsFusionFrame W w :=
  let ⟨A, B, hAB⟩ := h; isFusionFrame_iff.mpr ⟨A, B, hAB.isFusionFrameWithBounds_right⟩

/-- Symmetry of `AreWeavingFusionFrames` via complementation `σ ↦ σᶜ`. -/
theorem AreWeavingFusionFrames.symm
    (h : AreWeavingFusionFrames V v W w) : AreWeavingFusionFrames W w V v :=
  let ⟨A, B, hAB⟩ := h; ⟨A, B, hAB.symm⟩

/-- Positivity of the left weights `v i` of a weaving fusion frame pair. -/
theorem AreWeavingFusionFrames.weight_pos_left
    (h : AreWeavingFusionFrames V v W w) (i : ι) : 0 < v i :=
  h.isFusionFrame_left.weight_pos i

/-- Positivity of the right weights `w i` of a weaving fusion frame pair. -/
theorem AreWeavingFusionFrames.weight_pos_right
    (h : AreWeavingFusionFrames V v W w) (i : ι) : 0 < w i :=
  h.isFusionFrame_right.weight_pos i

/-- Every fusion frame weaves with itself. -/
theorem IsFusionFrame.areWeavingFusionFrames_self (hV : IsFusionFrame V v) :
    AreWeavingFusionFrames V v V v :=
  let ⟨A, B, hAB⟩ := isFusionFrame_iff.mp hV
  ⟨A, B, hAB.areWeavingFusionFramesWithBounds_self⟩

/-- An `A`-tight weaving fusion frame pair is an `(A, A)`-weaving fusion frame pair. -/
theorem AreTightWeavingFusionFramesWithBound.areWeavingFusionFramesWithBounds
    (h : AreTightWeavingFusionFramesWithBound V v W w A) :
    AreWeavingFusionFramesWithBounds V v W w A A := h

/-- Every `A`-tight weaving fusion frame pair is a weaving fusion frame pair. -/
theorem AreTightWeavingFusionFramesWithBound.areWeavingFusionFrames
    (h : AreTightWeavingFusionFramesWithBound V v W w A) :
    AreWeavingFusionFrames V v W w := ⟨A, A, h⟩

/-- Exact energy identity for every weaving of an `A`-tight weaving fusion frame pair. -/
theorem AreTightWeavingFusionFramesWithBound.tsum_eq
    (h : AreTightWeavingFusionFramesWithBound V v W w A) (σ : Set ι) (f : H) :
    (∑' i, weaveFamily σ v w i ^ 2 * ‖(weaveFamily σ V W i).starProjection f‖ ^ 2) =
      A * ‖f‖ ^ 2 :=
  le_antisymm ((h.2.2 σ).le_upper f) ((h.2.2 σ).lower_le f)

/-- Symmetry of `AreTightWeavingFusionFramesWithBound`. -/
theorem AreTightWeavingFusionFramesWithBound.symm
    (h : AreTightWeavingFusionFramesWithBound V v W w A) :
    AreTightWeavingFusionFramesWithBound W w V v A :=
  AreWeavingFusionFramesWithBounds.symm h

end WeavingFusionDefs

/-! ### Finite-index characterizations -/

section WeavingFusionFintype

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)] {w : ι → ℝ}
variable {A B : ℝ}

private lemma starProjection_apply_congr {U₁ U₂ : Submodule 𝕜 H}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (f : H) :
    U₁.starProjection f = U₂.starProjection f := by
  subst hU; rfl

private lemma tsum_weaveFamily_starProjection_sq [Fintype ι] [DecidableEq ι]
    (σ : Finset ι) (f : H) :
    (∑' i, weaveFamily (σ : Set ι) v w i ^ 2 *
      ‖(weaveFamily (σ : Set ι) V W i).starProjection f‖ ^ 2) =
    (∑ i ∈ σ, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) +
      (∑ i ∈ σᶜ, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) := by
  rw [tsum_fintype, ← Finset.sum_add_sum_compl σ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ∈ (σ : Set ι) := Finset.mem_coe.mpr hi
    rw [weaveFamily_apply_of_mem v w his,
      starProjection_apply_congr (weaveFamily_apply_of_mem V W his) f]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ∉ (σ : Set ι) := by
      simpa only [Finset.mem_compl, Finset.mem_coe] using hi
    rw [weaveFamily_apply_of_notMem v w his,
      starProjection_apply_congr (weaveFamily_apply_of_notMem V W his) f]

/-- Finite-index characterization of `(A, B)`-weaving fusion frames via finite-subset splitting. -/
theorem areWeavingFusionFramesWithBounds_fintype_iff [Fintype ι] [DecidableEq ι] :
    AreWeavingFusionFramesWithBounds V v W w A B ↔
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ 0 < A ∧ A ≤ B ∧
        ∀ (σ : Finset ι) (f : H),
          A * ‖f‖ ^ 2 ≤
            (∑ i ∈ σ, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) +
              (∑ i ∈ σᶜ, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
          (∑ i ∈ σ, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) +
            (∑ i ∈ σᶜ, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  classical
  refine ⟨fun h ↦ ⟨h.areWeavingFusionFrames.weight_pos_left,
      h.areWeavingFusionFrames.weight_pos_right, h.lower_pos, h.le, fun σ f ↦ ?_⟩,
    fun ⟨hv, hw, hA, hAB, hbd⟩ ↦ ⟨hA, hAB, fun s ↦ ?_⟩⟩
  · have hσ := h.2.2 (σ : Set ι)
    rw [← tsum_weaveFamily_starProjection_sq]
    exact ⟨hσ.lower_le f, hσ.le_upper f⟩
  · have hs_eq : (s.toFinset : Set ι) = s := Set.coe_toFinset s
    rw [isFusionFrameWithBounds_iff]
    refine ⟨fun i ↦ ?_, hA, hAB, fun f ↦ ⟨Summable.of_finite, ?_⟩⟩
    · by_cases hi : i ∈ s
      · rw [weaveFamily_apply_of_mem v w hi]; exact hv i
      · rw [weaveFamily_apply_of_notMem v w hi]; exact hw i
    · have hbd' := hbd s.toFinset f
      rw [← tsum_weaveFamily_starProjection_sq, hs_eq] at hbd'
      exact hbd'

/-- Finite-index characterization of `A`-tight weaving fusion frames via finite-subset
splitting. -/
theorem areTightWeavingFusionFramesWithBound_fintype_iff [Fintype ι] [DecidableEq ι] :
    AreTightWeavingFusionFramesWithBound V v W w A ↔
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ 0 < A ∧
        ∀ (σ : Finset ι) (f : H),
          (∑ i ∈ σ, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) +
            (∑ i ∈ σᶜ, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) = A * ‖f‖ ^ 2 := by
  rw [areTightWeavingFusionFramesWithBound_iff, areWeavingFusionFramesWithBounds_fintype_iff]
  refine ⟨fun ⟨hv, hw, hA, _, hbd⟩ ↦ ⟨hv, hw, hA, fun σ f ↦ le_antisymm (hbd σ f).2 (hbd σ f).1⟩,
    fun ⟨hv, hw, hA, heq⟩ ↦ ⟨hv, hw, hA, le_rfl, fun σ f ↦ ⟨(heq σ f).ge, (heq σ f).le⟩⟩⟩

/-- Over a finite index type `ι`, `(V, v)` and `(W, w)` are weaving fusion frames if and only if
every finite-subset weaving `(weaveFamily (σ : Set ι) V W, weaveFamily (σ : Set ι) v w)` is a
fusion frame. -/
theorem areWeavingFusionFrames_fintype_iff_forall_finset [Finite ι] :
    AreWeavingFusionFrames V v W w ↔
      ∀ σ : Finset ι,
        IsFusionFrame (weaveFamily (σ : Set ι) V W) (weaveFamily (σ : Set ι) v w) := by
  have := Fintype.ofFinite ι
  classical
  refine ⟨fun h σ ↦ h.isFusionFrame (σ : Set ι), fun h ↦ ?_⟩
  let A_fn : Finset ι → ℝ := fun σ ↦ Classical.choose (isFusionFrame_iff.mp (h σ))
  let B_fn : Finset ι → ℝ :=
    fun σ ↦ Classical.choose (Classical.choose_spec (isFusionFrame_iff.mp (h σ)))
  have hspec : ∀ σ : Finset ι,
      IsFusionFrameWithBounds (weaveFamily (σ : Set ι) V W) (weaveFamily (σ : Set ι) v w)
        (A_fn σ) (B_fn σ) :=
    fun σ ↦ Classical.choose_spec (Classical.choose_spec (isFusionFrame_iff.mp (h σ)))
  let A : ℝ := Finset.univ.inf' Finset.univ_nonempty A_fn
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty B_fn
  have hA : 0 < A :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ (hspec σ).lower_pos
  have hAB : A ≤ B :=
    (Finset.inf'_le A_fn (Finset.mem_univ ∅)).trans
      ((hspec ∅).le.trans (Finset.le_sup' B_fn (Finset.mem_univ ∅)))
  refine ⟨A, B, hA, hAB, fun s ↦ ?_⟩
  have hmono := (hspec s.toFinset).mono hA
    (Finset.inf'_le A_fn (Finset.mem_univ s.toFinset))
    (Finset.le_sup' B_fn (Finset.mem_univ s.toFinset))
  have hs_eq : (s.toFinset : Set ι) = s := Set.coe_toFinset s
  rw [isFusionFrameWithBounds_iff] at hmono ⊢
  simpa only [hs_eq] using hmono

end WeavingFusionFintype

/-! ### Weaving fusion analysis, synthesis, and frame operators -/

section WeavingFusionOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)] {w : ι → ℝ}

/-- The bounded linear weaving fusion analysis operator associated with a subset `σ : Set ι`. -/
noncomputable def weavingAnalysisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) : H →L[𝕜] lp (fun i ↦ (weaveFamily σ V W i : Submodule 𝕜 H)) 2 :=
  fusionAnalysisCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- Definitional equation for `PaperLib.InnerProductSpace.weavingAnalysisCLM`. -/
theorem weavingAnalysisCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    weavingAnalysisCLM V v W w σ =
      fusionAnalysisCLM (weaveFamily σ V W) (weaveFamily σ v w) := by rfl

section WeavingFusionOperatorsComplete

variable [CompleteSpace H]

/-- The bounded linear weaving fusion synthesis operator associated with a subset `σ : Set ι`. -/
noncomputable def weavingSynthesisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) : lp (fun i ↦ (weaveFamily σ V W i : Submodule 𝕜 H)) 2 →L[𝕜] H :=
  fusionSynthesisCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- Definitional equation for `PaperLib.InnerProductSpace.weavingSynthesisCLM`. -/
theorem weavingSynthesisCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    weavingSynthesisCLM V v W w σ =
      fusionSynthesisCLM (weaveFamily σ V W) (weaveFamily σ v w) := by rfl

/-- The bounded linear weaving fusion frame operator associated with a subset `σ : Set ι`. -/
noncomputable def weavingFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) : H →L[𝕜] H :=
  fusionFrameCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- Definitional equation for `PaperLib.InnerProductSpace.weavingFrameCLM`. -/
theorem weavingFrameCLM_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    weavingFrameCLM V v W w σ =
      fusionFrameCLM (weaveFamily σ V W) (weaveFamily σ v w) := by rfl

/-- Factorization `weavingFrameCLM V v W w σ = (weavingSynthesisCLM V v W w σ).comp
(weavingAnalysisCLM V v W w σ)`. -/
theorem weavingFrameCLM_eq_comp (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    weavingFrameCLM V v W w σ =
      (weavingSynthesisCLM V v W w σ).comp (weavingAnalysisCLM V v W w σ) :=
  fusionFrameCLM_def (weaveFamily σ V W) (weaveFamily σ v w)

/-- The adjoint of `weavingSynthesisCLM V v W w σ` is `weavingAnalysisCLM V v W w σ`. -/
@[simp] theorem adjoint_weavingSynthesisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    (weavingSynthesisCLM V v W w σ).adjoint = weavingAnalysisCLM V v W w σ :=
  adjoint_fusionSynthesisCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- The adjoint of `weavingAnalysisCLM V v W w σ` is `weavingSynthesisCLM V v W w σ`. -/
@[simp] theorem adjoint_weavingAnalysisCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    (weavingAnalysisCLM V v W w σ).adjoint = weavingSynthesisCLM V v W w σ :=
  adjoint_fusionAnalysisCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- Unconditional series representation of `weavingFrameCLM V v W w σ f` for a weaving fusion
frame pair. -/
theorem hasSum_weavingFrameCLM (hw : AreWeavingFusionFrames V v W w) (σ : Set ι) (f : H) :
    HasSum
      (fun i ↦ ((weaveFamily σ v w i ^ 2 : ℝ) : 𝕜) • (weaveFamily σ V W i).starProjection f)
      (weavingFrameCLM V v W w σ f) :=
  hasSum_fusionFrameCLM (hw.isFusionFrame σ).isBesselFusionSequence f

/-- Self-adjointness of `weavingFrameCLM V v W w σ`. -/
theorem isSelfAdjoint_weavingFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    IsSelfAdjoint (weavingFrameCLM V v W w σ) :=
  isSelfAdjoint_fusionFrameCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- Positivity of `weavingFrameCLM V v W w σ`. -/
theorem isPositive_weavingFrameCLM (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (W i)]
    (w : ι → ℝ) (σ : Set ι) :
    ContinuousLinearMap.IsPositive (weavingFrameCLM V v W w σ) :=
  isPositive_fusionFrameCLM (weaveFamily σ V W) (weaveFamily σ v w)

/-- For a weaving fusion frame pair, `weavingFrameCLM V v W w σ` is invertible in `H →L[𝕜] H` for
every `σ : Set ι`. -/
theorem isUnit_weavingFrameCLM_of_areWeavingFusionFrames
    (hw : AreWeavingFusionFrames V v W w) (σ : Set ι) :
    IsUnit (weavingFrameCLM V v W w σ) :=
  isUnit_fusionFrameCLM_of_isFusionFrame (hw.isFusionFrame σ)

/-- Left unconditional reconstruction formula for a weaving fusion frame pair. -/
theorem hasSum_weavingFrame_reconstruct_left
    (hw : AreWeavingFusionFrames V v W w) (σ : Set ι) (f : H) :
    HasSum
      (fun i ↦ ((weaveFamily σ v w i ^ 2 : ℝ) : 𝕜) •
        (weaveFamily σ V W i).starProjection (Ring.inverse (weavingFrameCLM V v W w σ) f))
      f :=
  hasSum_fusionFrame_reconstruct_left (hw.isFusionFrame σ) f

/-- Right unconditional reconstruction formula for a weaving fusion frame pair. -/
theorem hasSum_weavingFrame_reconstruct_right
    (hw : AreWeavingFusionFrames V v W w) (σ : Set ι) (f : H) :
    HasSum
      (fun i ↦ ((weaveFamily σ v w i ^ 2 : ℝ) : 𝕜) •
        Ring.inverse (weavingFrameCLM V v W w σ) ((weaveFamily σ V W i).starProjection f))
      f :=
  hasSum_fusionFrame_reconstruct_right (hw.isFusionFrame σ) f

/-- Finite-index splitting of `weavingFrameCLM V v W w (σ : Set ι) f` over `σ` and `σᶜ`. -/
theorem weavingFrameCLM_fintype_eq [Fintype ι] [DecidableEq ι]
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (σ : Finset ι) (f : H) :
    weavingFrameCLM V v W w (σ : Set ι) f =
      (∑ i ∈ σ, ((v i ^ 2 : ℝ) : 𝕜) • (V i).starProjection f) +
        (∑ i ∈ σᶜ, ((w i ^ 2 : ℝ) : 𝕜) • (W i).starProjection f) := by
  have hbessel : IsBesselFusionSequence
      (weaveFamily (σ : Set ι) V W) (weaveFamily (σ : Set ι) v w) := by
    simp only [isBesselFusionSequence_iff, isBesselFusionSequenceWithBound_iff]
    refine ⟨∑ i, weaveFamily (σ : Set ι) v w i ^ 2, fun i ↦ ?_,
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _, fun g ↦ ⟨Summable.of_finite, ?_⟩⟩
    · by_cases hi : i ∈ (σ : Set ι)
      · rw [weaveFamily_apply_of_mem v w hi]; exact hv i
      · rw [weaveFamily_apply_of_notMem v w hi]; exact hw i
    · rw [tsum_fintype, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hle : ‖(weaveFamily (σ : Set ι) V W i).starProjection g‖ ≤ ‖g‖ :=
        ((weaveFamily (σ : Set ι) V W i).starProjection.le_of_opNorm_le
          (Submodule.starProjection_norm_le (weaveFamily (σ : Set ι) V W i)) g).trans
          (one_mul ‖g‖).le
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hs := hasSum_fusionFrameCLM hbessel f
  rw [weavingFrameCLM_def, hs.unique (hasSum_fintype _), ← Finset.sum_add_sum_compl σ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ∈ (σ : Set ι) := Finset.mem_coe.mpr hi
    rw [weaveFamily_apply_of_mem v w his,
      starProjection_apply_congr (weaveFamily_apply_of_mem V W his) f]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ∉ (σ : Set ι) := by
      simpa only [Finset.mem_compl, Finset.mem_coe] using hi
    rw [weaveFamily_apply_of_notMem v w his,
      starProjection_apply_congr (weaveFamily_apply_of_notMem V W his) f]

end WeavingFusionOperatorsComplete

end WeavingFusionOperators

/-! ### Isometric invariance -/

section WeavingFusionIsometry

variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- Pushing forward a complete submodule `U` along a linear isometric equivalence
`Q : H ≃ₗᵢ[𝕜] H'` produces a complete submodule `U.map (Q.toLinearEquiv : H →ₗ[𝕜] H')`. -/
theorem completeSpace_submodule_map_linearIsometryEquiv
    (Q : H ≃ₗᵢ[𝕜] H') (U : Submodule 𝕜 H) [CompleteSpace U] :
    CompleteSpace (U.map (Q.toLinearEquiv : H →ₗ[𝕜] H')) := by
  let e : U ≃ U.map (Q.toLinearEquiv : H →ₗ[𝕜] H') :=
    { toFun := fun u ↦ ⟨Q u, Submodule.mem_map_of_mem u.2⟩
      invFun := fun y ↦ ⟨Q.symm y, by
        rcases y.2 with ⟨u, hu, hy⟩
        rw [← hy]
        change Q.symm (Q u) ∈ U
        rwa [Q.symm_apply_apply]⟩
      left_inv := fun u ↦ Subtype.ext (Q.symm_apply_apply u)
      right_inv := fun y ↦ Subtype.ext (Q.apply_symm_apply y) }
  have hiso : Isometry e := by
    refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
    change dist (Q u₁) (Q u₂) = dist (u₁ : H) (u₂ : H)
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub, Q.norm_map]
  exact (completeSpace_congr hiso.isUniformEmbedding).mp ‹CompleteSpace U›

/-- Instance wrapper for
`PaperLib.InnerProductSpace.completeSpace_submodule_map_linearIsometryEquiv`. -/
scoped instance instCompleteSpaceSubmoduleMapLinearIsometryEquiv
    (Q : H ≃ₗᵢ[𝕜] H') (U : Submodule 𝕜 H) [CompleteSpace U] :
    CompleteSpace (U.map (Q.toLinearEquiv : H →ₗ[𝕜] H')) :=
  completeSpace_submodule_map_linearIsometryEquiv Q U

/-- `(A, B)`-weaving fusion frames are preserved under pushing forward all subspaces by a linear
isometric equivalence `Q : H ≃ₗᵢ[𝕜] H'`. -/
theorem AreWeavingFusionFramesWithBounds.map_linearIsometryEquiv
    {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)] {w : ι → ℝ}
    {A B : ℝ} (h : AreWeavingFusionFramesWithBounds V v W w A B) (Q : H ≃ₗᵢ[𝕜] H') :
    AreWeavingFusionFramesWithBounds
      (fun i ↦ (V i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) v
      (fun i ↦ (W i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) w A B := by
  refine ⟨h.1, h.2.1, fun σ ↦ ?_⟩
  have hσ := h.2.2 σ
  rw [isFusionFrameWithBounds_iff] at hσ ⊢
  have hmap : weaveFamily σ
      (fun i ↦ (V i).map (Q.toLinearEquiv : H →ₗ[𝕜] H'))
      (fun i ↦ (W i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) =
      fun i ↦ (weaveFamily σ V W i).map (Q.toLinearEquiv : H →ₗ[𝕜] H') :=
    @weaveFamily_comp_left (Submodule 𝕜 H) (Submodule 𝕜 H') ι
      (fun U ↦ U.map (Q.toLinearEquiv : H →ₗ[𝕜] H')) σ V W
  refine ⟨hσ.1, h.1, h.2.1, fun g ↦ ?_⟩
  have hterm :
      (fun i ↦ weaveFamily σ v w i ^ 2 *
        ‖(weaveFamily σ
          (fun i ↦ (V i).map (Q.toLinearEquiv : H →ₗ[𝕜] H'))
          (fun i ↦ (W i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) i).starProjection g‖ ^ 2) =
      (fun i ↦ weaveFamily σ v w i ^ 2 *
        ‖(weaveFamily σ V W i).starProjection (Q.symm g)‖ ^ 2) := by
    funext i
    rw [starProjection_apply_congr (congrFun hmap i) g,
      Submodule.starProjection_map_apply, Q.norm_map]
  rw [hterm, ← Q.symm.norm_map g]
  exact hσ.2.2.2 (Q.symm g)

/-- Weaving fusion frames are preserved under pushing forward all subspaces by a linear
isometric equivalence `Q : H ≃ₗᵢ[𝕜] H'`. -/
theorem AreWeavingFusionFrames.map_linearIsometryEquiv
    {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)] {w : ι → ℝ}
    (h : AreWeavingFusionFrames V v W w) (Q : H ≃ₗᵢ[𝕜] H') :
    AreWeavingFusionFrames
      (fun i ↦ (V i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) v
      (fun i ↦ (W i).map (Q.toLinearEquiv : H →ₗ[𝕜] H')) w :=
  let ⟨A, B, hAB⟩ := h; ⟨A, B, hAB.map_linearIsometryEquiv Q⟩

end WeavingFusionIsometry

/-! ### Hilbert-basis weaving fusion frame examples and separation witnesses -/

section WeavingFusionExamples

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The family of one-dimensional spans `𝕜 ∙ (e n)` generated by a Hilbert basis `e`. -/
noncomputable def singletonSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  𝕜 ∙ (e n)

/-- Definitional equation for `PaperLib.InnerProductSpace.singletonSpanFamily`. -/
theorem singletonSpanFamily_def (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    singletonSpanFamily e n = 𝕜 ∙ (e n) := by rfl

instance instCompleteSpaceSingletonSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    CompleteSpace (singletonSpanFamily e n) := by
  rw [singletonSpanFamily_def]
  infer_instance

/-- The family of consecutive two-dimensional spans `Submodule.span 𝕜 {e n, e (n + 1)}` generated
by a Hilbert basis `e`. -/
noncomputable def consecutivePairSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {e n, e (n + 1)}

/-- Definitional equation for `PaperLib.InnerProductSpace.consecutivePairSpanFamily`. -/
theorem consecutivePairSpanFamily_def (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    consecutivePairSpanFamily e n = Submodule.span 𝕜 {e n, e (n + 1)} := by rfl

instance instCompleteSpaceConsecutivePairSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    CompleteSpace (consecutivePairSpanFamily e n) := by
  rw [consecutivePairSpanFamily_def]
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e n, e (n + 1)} : Set H)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
  exact FiniteDimensional.completeSpace 𝕜 _

/-- The family of one-dimensional spans `𝕜 ∙ (e (Equiv.swap 0 1 n))` obtained by swapping the
first two basis lines of a Hilbert basis `e`. -/
noncomputable def swapZeroOneSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  𝕜 ∙ (e (Equiv.swap 0 1 n))

/-- Definitional equation for `PaperLib.InnerProductSpace.swapZeroOneSpanFamily`. -/
theorem swapZeroOneSpanFamily_def (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    swapZeroOneSpanFamily e n = 𝕜 ∙ (e (Equiv.swap 0 1 n)) := by rfl

instance instCompleteSpaceSwapZeroOneSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    CompleteSpace (swapZeroOneSpanFamily e n) := by
  rw [swapZeroOneSpanFamily_def]
  infer_instance

private lemma starProjection_singletonSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) (f : H) :
    (singletonSpanFamily e n).starProjection f = ⟪e n, f⟫_𝕜 • e n := by
  rw [starProjection_apply_congr (singletonSpanFamily_def e n) f,
    Submodule.starProjection_unit_singleton 𝕜 (e.orthonormal.1 n)]

private lemma norm_starProjection_singletonSpanFamily_sq (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) (f : H) :
    ‖(singletonSpanFamily e n).starProjection f‖ ^ 2 = ‖⟪e n, f⟫_𝕜‖ ^ 2 := by
  rw [starProjection_singletonSpanFamily, norm_smul, e.orthonormal.1 n, mul_one]

private lemma starProjection_consecutivePairSpanFamily (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) (f : H) :
    (consecutivePairSpanFamily e n).starProjection f =
      ⟪e n, f⟫_𝕜 • e n + ⟪e (n + 1), f⟫_𝕜 • e (n + 1) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e n, e (n + 1)} : Set H)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
  have : CompleteSpace (Submodule.span 𝕜 ({e n, e (n + 1)} : Set H)) :=
    FiniteDimensional.completeSpace 𝕜 _
  rw [starProjection_apply_congr (consecutivePairSpanFamily_def e n) f]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := Submodule.span 𝕜 ({e n, e (n + 1)} : Set H)) (u := f)
    (v := ⟪e n, f⟫_𝕜 • e n + ⟪e (n + 1), f⟫_𝕜 • e (n + 1)) ?_ fun w hw ↦ ?_
  · exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · refine Submodule.span_induction (fun z hz ↦ inner_eq_zero_symm.mp ?_) (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rcases hz with rfl | hzn
    · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, e.orthonormal.1 n,
        e.orthonormal.2 n.succ_ne_self.symm]
      simp
    · rw [Set.mem_singleton_iff] at hzn; subst hzn
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, e.orthonormal.1 (n + 1),
        e.orthonormal.2 n.succ_ne_self]
      simp

private lemma norm_starProjection_consecutivePairSpanFamily_sq
    (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) (f : H) :
    ‖(consecutivePairSpanFamily e n).starProjection f‖ ^ 2 =
      ‖⟪e n, f⟫_𝕜‖ ^ 2 + ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2 := by
  rw [starProjection_consecutivePairSpanFamily, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  have horth : ⟪⟪e n, f⟫_𝕜 • e n, ⟪e (n + 1), f⟫_𝕜 • e (n + 1)⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_smul_right, e.orthonormal.2 n.succ_ne_self.symm, mul_zero,
      mul_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, horth, inner_eq_zero_symm.mpr horth,
    add_zero, zero_add, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
    norm_smul, norm_smul, e.orthonormal.1 n, e.orthonormal.1 (n + 1), mul_one, mul_one]

private lemma summable_norm_inner_hilbertBasis_sq (e : HilbertBasis ℕ 𝕜 H) (f : H) :
    Summable (fun n : ℕ ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2) := by
  have hs : Summable (fun n : ℕ ↦ ‖e.repr f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (e.repr f).2.summable (by norm_num)
  simpa only [e.repr_apply_apply] using hs

private lemma tsum_norm_inner_hilbertBasis_sq (e : HilbertBasis ℕ 𝕜 H) (f : H) :
    (∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 := by
  have hs := e.tsum_inner_mul_inner f f
  have hterm : (fun n : ℕ ↦ ⟪f, e n⟫_𝕜 * ⟪e n, f⟫_𝕜) =
      (fun n : ℕ ↦ ((‖⟪e n, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
    funext n
    rw [← inner_conj_symm, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hterm, ← RCLike.ofReal_tsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hs
  exact RCLike.ofReal_injective hs

/-- The one-dimensional spans `(𝕜 ∙ e n)_{n ∈ ℕ}` of a Hilbert basis `e : HilbertBasis ℕ 𝕜 H`
with unit weights form a Parseval fusion frame for `H`. -/
theorem isParsevalFusionFrame_singletonSpan (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalFusionFrame (singletonSpanFamily e) (fun _ ↦ 1) := by
  rw [isParsevalFusionFrame_iff, isFusionFrameWithBounds_iff]
  refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  simp only [one_pow, one_mul, norm_starProjection_singletonSpanFamily_sq]
  exact ⟨summable_norm_inner_hilbertBasis_sq e f,
    (tsum_norm_inner_hilbertBasis_sq e f).ge,
    (tsum_norm_inner_hilbertBasis_sq e f).le⟩

/-- For any Hilbert basis `e : HilbertBasis ℕ 𝕜 H`, the singleton spans `(𝕜 ∙ e n)_{n ∈ ℕ}` and
consecutive pair spans `(\mathrm{span}\{e_n, e_{n+1}\})_{n ∈ ℕ}` with unit weights form
`(1, 2)`-weaving fusion frames for `H`. -/
theorem areWeavingFusionFramesWithBounds_singletonSpan_consecutivePairSpan
    (e : HilbertBasis ℕ 𝕜 H) :
    AreWeavingFusionFramesWithBounds
      (singletonSpanFamily e) (fun _ ↦ 1)
      (consecutivePairSpanFamily e) (fun _ ↦ 1) 1 2 := by
  refine ⟨zero_lt_one, by norm_num, fun σ ↦ ?_⟩
  rw [isFusionFrameWithBounds_iff]
  refine ⟨fun _ ↦ by rw [weaveFamily_self]; exact zero_lt_one, zero_lt_one, by norm_num, fun f ↦ ?_⟩
  have h1 : ∀ n : ℕ, weaveFamily σ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) n ^ 2 *
      ‖(weaveFamily σ (singletonSpanFamily e) (consecutivePairSpanFamily e) n).starProjection f‖
        ^ 2 =
      ‖(weaveFamily σ (singletonSpanFamily e) (consecutivePairSpanFamily e) n).starProjection f‖
        ^ 2 := by
    intro n; rw [weaveFamily_self, one_pow, one_mul]
  simp_rw [h1]
  have hlow_pt : ∀ n : ℕ,
      ‖⟪e n, f⟫_𝕜‖ ^ 2 ≤
        ‖(weaveFamily σ (singletonSpanFamily e) (consecutivePairSpanFamily e) n).starProjection
          f‖ ^ 2 := by
    intro n; by_cases hn : n ∈ σ
    · rw [starProjection_apply_congr (weaveFamily_apply_of_mem _ _ hn) f,
        norm_starProjection_singletonSpanFamily_sq]
    · rw [starProjection_apply_congr (weaveFamily_apply_of_notMem _ _ hn) f,
        norm_starProjection_consecutivePairSpanFamily_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hup_pt : ∀ n : ℕ,
      ‖(weaveFamily σ (singletonSpanFamily e) (consecutivePairSpanFamily e) n).starProjection
        f‖ ^ 2 ≤
        ‖⟪e n, f⟫_𝕜‖ ^ 2 + ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2 := by
    intro n; by_cases hn : n ∈ σ
    · rw [starProjection_apply_congr (weaveFamily_apply_of_mem _ _ hn) f,
        norm_starProjection_singletonSpanFamily_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [starProjection_apply_congr (weaveFamily_apply_of_notMem _ _ hn) f,
        norm_starProjection_consecutivePairSpanFamily_sq]
  have hsum0 := summable_norm_inner_hilbertBasis_sq e f
  have hsum1 : Summable (fun n : ℕ ↦ ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) :=
    hsum0.comp_injective Nat.succ_injective
  have hsum_w : Summable (fun n : ℕ ↦
      ‖(weaveFamily σ (singletonSpanFamily e) (consecutivePairSpanFamily e) n).starProjection
        f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hup_pt (hsum0.add hsum1)
  refine ⟨hsum_w, ?_, ?_⟩
  · rw [one_mul, ← tsum_norm_inner_hilbertBasis_sq e f]
    exact hsum0.tsum_le_tsum hlow_pt hsum_w
  · have htsum_up := hsum_w.tsum_le_tsum hup_pt (hsum0.add hsum1)
    rw [hsum0.tsum_add hsum1] at htsum_up
    have hshift : (∑' n : ℕ, ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) ≤ ∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2 :=
      hsum1.tsum_le_tsum_of_inj Nat.succ Nat.succ_injective (fun _ _ ↦ sq_nonneg _)
        (fun _ ↦ le_rfl) hsum0
    linarith [tsum_norm_inner_hilbertBasis_sq e f]

/-- Swapping the first two basis lines of a Hilbert basis `e` still yields a Parseval fusion
frame with unit weights. -/
theorem isParsevalFusionFrame_swapZeroOneSpan (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalFusionFrame (swapZeroOneSpanFamily e) (fun _ ↦ 1) := by
  rw [isParsevalFusionFrame_iff, isFusionFrameWithBounds_iff]
  refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have hterm : ∀ n : ℕ,
      (1 : ℝ) ^ 2 * ‖(swapZeroOneSpanFamily e n).starProjection f‖ ^ 2 =
        ‖⟪e (Equiv.swap 0 1 n), f⟫_𝕜‖ ^ 2 := by
    intro n
    rw [one_pow, one_mul, starProjection_apply_congr (swapZeroOneSpanFamily_def e n) f,
      Submodule.starProjection_unit_singleton 𝕜 (e.orthonormal.1 _),
      norm_smul, e.orthonormal.1 _, mul_one]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ ↦ ‖⟪e (Equiv.swap 0 1 n), f⟫_𝕜‖ ^ 2) :=
    (Equiv.swap (0 : ℕ) 1).summable_iff.mpr (summable_norm_inner_hilbertBasis_sq e f)
  have htsum : (∑' n : ℕ, ‖⟪e (Equiv.swap 0 1 n), f⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [(Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2),
      tsum_norm_inner_hilbertBasis_sq e f]
  rw [one_mul]
  exact ⟨hsum, htsum.ge, htsum.le⟩

/-- At `σ = {0}`, every subspace in the woven family between `singletonSpanFamily e` and
`swapZeroOneSpanFamily e` is orthogonal to `e 1`, so the projection energy at `e 1` vanishes. -/
theorem tsum_norm_starProjection_weaveFamily_swapZeroOne_eq_zero (e : HilbertBasis ℕ 𝕜 H) :
    (∑' n : ℕ,
      ‖(weaveFamily ({0} : Set ℕ) (singletonSpanFamily e)
        (swapZeroOneSpanFamily e) n).starProjection
        (e 1)‖ ^ 2) = 0 := by
  have hzero : ∀ n : ℕ,
      (weaveFamily ({0} : Set ℕ) (singletonSpanFamily e) (swapZeroOneSpanFamily e) n).starProjection
        (e 1) = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [starProjection_apply_congr (weaveFamily_apply_of_mem _ _ (Set.mem_singleton 0)) (e 1),
        starProjection_singletonSpanFamily, e.orthonormal.2 zero_ne_one, zero_smul]
    · have hnot : n ∉ ({0} : Set ℕ) := Set.mem_singleton_iff.not.mpr hn0
      have hU : weaveFamily ({0} : Set ℕ) (singletonSpanFamily e) (swapZeroOneSpanFamily e) n =
          𝕜 ∙ (e (Equiv.swap 0 1 n)) :=
        weaveFamily_apply_of_notMem _ _ hnot
      have hne : Equiv.swap (0 : ℕ) 1 n ≠ 1 := by
        intro h1
        have := congrArg (Equiv.swap (0 : ℕ) 1) h1
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hn0 this
      rw [starProjection_apply_congr hU (e 1),
        Submodule.starProjection_unit_singleton 𝕜 (e.orthonormal.1 _),
        e.orthonormal.2 hne, zero_smul]
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]

/-- For any Hilbert basis `e : HilbertBasis ℕ 𝕜 H`, the singleton spans `(𝕜 ∙ e n)_{n ∈ ℕ}` and
the `(0, 1)`-swapped singleton spans are each Parseval fusion frames with unit weights, yet fail
to be weaving fusion frames. -/
theorem not_areWeavingFusionFrames_singletonSpan_swapZeroOneSpan (e : HilbertBasis ℕ 𝕜 H) :
    ¬ AreWeavingFusionFrames
      (singletonSpanFamily e) (fun _ ↦ 1)
      (swapZeroOneSpanFamily e) (fun _ ↦ 1) := by
  rintro ⟨A, B, hA, _, hσ⟩
  have hlow := (hσ ({0} : Set ℕ)).lower_le (e 1)
  have h1 : ∀ n : ℕ, weaveFamily ({0} : Set ℕ) (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) n ^ 2 *
      ‖(weaveFamily ({0} : Set ℕ) (singletonSpanFamily e)
        (swapZeroOneSpanFamily e) n).starProjection
        (e 1)‖ ^ 2 =
      ‖(weaveFamily ({0} : Set ℕ) (singletonSpanFamily e)
        (swapZeroOneSpanFamily e) n).starProjection
        (e 1)‖ ^ 2 := by
    intro n; rw [weaveFamily_self, one_pow, one_mul]
  simp_rw [h1] at hlow
  rw [tsum_norm_starProjection_weaveFamily_swapZeroOne_eq_zero e,
    e.orthonormal.1 1, one_pow, mul_one] at hlow
  linarith

end WeavingFusionExamples

end PaperLib.InnerProductSpace
end FusionFrameWeaving
