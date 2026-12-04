module

public import PaperLib.Analysis.BallCovering.BasisConstants
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Haar System Spaces and Rearrangement-Invariant Function Spaces

Following Lindenstrauss–Tzafriri (*Classical Banach Spaces II*, 1979, Proposition 2.c.1) and
Lechner–Motakis–Müller–Schlumprecht (*Forum Math. Sigma* 10 (2022), Paper No. e32,
Definition 2.12 and Proposition 2.13(a)), this module develops:

1. **Rearrangement-invariant Köthe function spaces**
   (`MeasureTheory.IsRearrangementInvariantSpace`): mixin predicate requiring norm invariance under
   `μ`-equimeasurable extended norms in `L⁰(μ)`, instantiated on `Lp ℝ p μ` for `1 ≤ p ≤ ∞`.
2. **Linear span of the Haar system on `[0, 1]`** (`MeasureTheory.unitInterval.haarSpan`):
   the `ℝ`-linear span of `TauCeti.unitInterval.haarFun`, containing all dyadic cell indicators,
   consisting of bounded measurable functions in every `Lᵖ([0, 1])`, dense in `Lᵖ([0, 1])` for
   `1 ≤ p < ∞`, and admitting dyadic step decompositions at fine dyadic levels.
3. **Haar system spaces** (`MeasureTheory.HaarSystemSpace`): real Banach spaces `X` equipped with a
   dense injective linear embedding `embedHaarSpan : unitInterval.haarSpan →ₗ[ℝ] X` whose norm is
   rearrangement-invariant on `haarSpan` and normalized by `‖h₀‖ = 1`.
4. **Two-sided `L¹`/`L^∞` norm inequalities and canonical `L¹` embedding**
   (Lechner et al. 2022, Proposition 2.13(a)):
   `HaarSystemSpace.eLpNorm_one_le_norm_embedHaarSpan`,
   `HaarSystemSpace.norm_embedHaarSpan_le_eLpNorm_top`, and the canonical contractive linear
   operator `HaarSystemSpace.toL1 : X →L[ℝ] Lp ℝ 1 volume`.

## Main declarations

- `MeasureTheory.IsRearrangementInvariantSpace`, `MeasureTheory.isRearrangementInvariantSpace_def`,
  `MeasureTheory.isRearrangementInvariantSpace_iff`,
  `MeasureTheory.Lp.instIsRearrangementInvariantSpace`.
- `MeasureTheory.unitInterval.haarSpan`, `MeasureTheory.unitInterval.haarFun_mem_haarSpan`,
  `MeasureTheory.unitInterval.indicator_dyadicCell_mem_haarSpan`,
  `MeasureTheory.unitInterval.measurable_of_mem_haarSpan`,
  `MeasureTheory.unitInterval.aestronglyMeasurable_of_mem_haarSpan`,
  `MeasureTheory.unitInterval.bddAbove_range_abs_of_mem_haarSpan`,
  `MeasureTheory.unitInterval.memLp_of_mem_haarSpan`,
  `MeasureTheory.unitInterval.haarSpan_toLp_dense`,
  `MeasureTheory.unitInterval.exists_dyadicStep_of_mem_haarSpan`,
  `MeasureTheory.unitInterval.embedInBFS`, `MeasureTheory.unitInterval.toAEEqFun_embedInBFS`.
- `MeasureTheory.HaarSystemSpace`, `MeasureTheory.HaarSystemSpace.haarVec`,
  `MeasureTheory.HaarSystemSpace.haarVec_def`, `MeasureTheory.HaarSystemSpace.haarVec_ne_zero`,
  `MeasureTheory.HaarSystemSpace.norm_haarVec_zero`,
  `MeasureTheory.HaarSystemSpace.eLpNorm_one_le_norm_embedHaarSpan`,
  `MeasureTheory.HaarSystemSpace.norm_embedHaarSpan_le_eLpNorm_top`,
  `MeasureTheory.HaarSystemSpace.toL1`, `MeasureTheory.HaarSystemSpace.toL1_embedHaarSpan`,
  `MeasureTheory.HaarSystemSpace.norm_toL1_apply_le`,
  `MeasureTheory.HaarSystemSpace.norm_toL1_le`.
-/

public noncomputable section

universe u

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace MeasureTheory

/-! ### Rearrangement-Invariant Köthe Function Spaces -/

/-- A Köthe function space `X` over `(Ω, μ)` is *rearrangement-invariant* if elements whose `L⁰(μ)`
classes have `μ`-equimeasurable extended norms share the same norm in `X`. -/
class IsRearrangementInvariantSpace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] : Prop where
  /-- Norm invariance under `μ`-equimeasurable extended norms in `L⁰(μ)`. -/
  equimeasurableENorm_norm_eq : ∀ f g : X,
    EquimeasurableENorm (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g) μ → ‖f‖ = ‖g‖

section RearrangementInvariant
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X]

/-- Definitional unfolding of `MeasureTheory.IsRearrangementInvariantSpace`. -/
theorem isRearrangementInvariantSpace_def :
    IsRearrangementInvariantSpace μ X = ∀ f g : X,
      EquimeasurableENorm (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g) μ → ‖f‖ = ‖g‖ :=
  propext ⟨fun h ↦ h.equimeasurableENorm_norm_eq, fun h ↦ ⟨h⟩⟩

/-- Characterization of `MeasureTheory.IsRearrangementInvariantSpace`. -/
@[simp, grind =] theorem isRearrangementInvariantSpace_iff :
    IsRearrangementInvariantSpace μ X ↔ ∀ f g : X,
      EquimeasurableENorm (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g) μ → ‖f‖ = ‖g‖ :=
  ⟨fun h ↦ h.equimeasurableENorm_norm_eq, fun h ↦ ⟨h⟩⟩

end RearrangementInvariant

namespace Lp

/-- For `1 ≤ p ≤ ∞`, `Lp ℝ p μ` is a rearrangement-invariant Köthe function space over `(Ω, μ)`. -/
instance instIsRearrangementInvariantSpace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : IsRearrangementInvariantSpace μ (Lp ℝ p μ) where
  equimeasurableENorm_norm_eq f g h := by
    simp only [Lp.norm_def]
    congr 1
    exact h.eLpNorm_eq (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g) p

end Lp

/-! ### The Linear Span of the Haar System on `[0, 1]` -/

namespace unitInterval

/-- The `ℝ`-linear span of the Haar functions `TauCeti.unitInterval.haarFun` on `[0, 1]`. -/
def haarSpan : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ (Set.range TauCeti.unitInterval.haarFun)

/-- Every Haar function belongs to `MeasureTheory.unitInterval.haarSpan`. -/
theorem haarFun_mem_haarSpan (n : ℕ) : TauCeti.unitInterval.haarFun n ∈ haarSpan :=
  Submodule.subset_span ⟨n, rfl⟩

/-- The indicator function of every dyadic cell belongs to `MeasureTheory.unitInterval.haarSpan`. -/
theorem indicator_dyadicCell_mem_haarSpan (n : ℕ) :
    (TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ) ∈ haarSpan := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [TauCeti.unitInterval.dyadicCell_zero, Set.indicator_empty]
      exact haarSpan.zero_mem
    rcases eq_or_ne n 1 with rfl | hn1
    · have h1 : (TauCeti.unitInterval.dyadicCell 1).indicator (1 : I → ℝ) =
          TauCeti.unitInterval.haarFun 0 := by
        ext x; simp
      rw [h1]
      exact haarFun_mem_haarSpan 0
    have hm : 0 < n / 2 := by omega
    have hu : (TauCeti.unitInterval.dyadicCell (n / 2)).indicator (1 : I → ℝ) ∈ haarSpan :=
      ih (n / 2) (by omega)
    have hv : TauCeti.unitInterval.haarFun (n / 2) ∈ haarSpan := haarFun_mem_haarSpan (n / 2)
    have hsplit : (TauCeti.unitInterval.dyadicCell (n / 2)).indicator (1 : I → ℝ) =
        (TauCeti.unitInterval.dyadicCell (2 * (n / 2))).indicator (1 : I → ℝ) +
          (TauCeti.unitInterval.dyadicCell (2 * (n / 2) + 1)).indicator (1 : I → ℝ) := by
      rw [TauCeti.unitInterval.dyadicCell_eq_union hm]
      ext x
      exact congrFun (Set.indicator_union_of_disjoint
        TauCeti.unitInterval.disjoint_dyadicCell_two_mul 1) x
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk2 : (k + k) / 2 = k := by omega
      have h2k : 2 * k = k + k := by omega
      have heq : (TauCeti.unitInterval.dyadicCell (k + k)).indicator (1 : I → ℝ) =
          ((1 / 2 : ℝ) • ((TauCeti.unitInterval.dyadicCell k).indicator (1 : I → ℝ) +
            TauCeti.unitInterval.haarFun k)) := by
        ext x
        have hs := congrFun hsplit x
        rw [hk2, h2k] at hs
        have hh := congrFun (TauCeti.unitInterval.haarFun_of_ne_zero (by omega : k ≠ 0)) x
        rw [h2k] at hh
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hs hh ⊢
        linarith
      rw [heq]
      exact haarSpan.smul_mem _ (haarSpan.add_mem (hk2 ▸ hu) (hk2 ▸ hv))
    · have hk2 : (2 * k + 1) / 2 = k := by omega
      have heq : (TauCeti.unitInterval.dyadicCell (2 * k + 1)).indicator (1 : I → ℝ) =
          ((1 / 2 : ℝ) • ((TauCeti.unitInterval.dyadicCell k).indicator (1 : I → ℝ) -
            TauCeti.unitInterval.haarFun k)) := by
        ext x
        have hs := congrFun hsplit x
        rw [hk2] at hs
        have hh := congrFun (TauCeti.unitInterval.haarFun_of_ne_zero (by omega : k ≠ 0)) x
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hs hh ⊢
        linarith
      rw [heq]
      exact haarSpan.smul_mem _ (haarSpan.sub_mem (hk2 ▸ hu) (hk2 ▸ hv))

/-- Every function in `MeasureTheory.unitInterval.haarSpan` is Borel measurable. -/
theorem measurable_of_mem_haarSpan {f : I → ℝ} (hf : f ∈ haarSpan) : Measurable f := by
  refine Submodule.span_induction ?_ measurable_zero (fun _ _ _ _ ha hb ↦ ha.add hb)
    (fun c _ _ ha ↦ ha.const_smul c) hf
  rintro _ ⟨n, rfl⟩
  exact TauCeti.unitInterval.measurable_haarFun n

/-- Every function in `MeasureTheory.unitInterval.haarSpan` is `volume`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_mem_haarSpan {f : I → ℝ} (hf : f ∈ haarSpan) :
    AEStronglyMeasurable f (volume : Measure I) :=
  (measurable_of_mem_haarSpan hf).aestronglyMeasurable

/-- Every function in `MeasureTheory.unitInterval.haarSpan` is uniformly bounded on `[0, 1]`. -/
theorem bddAbove_range_abs_of_mem_haarSpan {f : I → ℝ} (hf : f ∈ haarSpan) :
    BddAbove (Set.range fun x : I ↦ |f x|) := by
  refine Submodule.span_induction ?_ ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
    (fun u v _ _ ⟨Mu, hMu⟩ ⟨Mv, hMv⟩ ↦ ⟨Mu + Mv, by
      rintro _ ⟨x, rfl⟩
      dsimp only
      exact (abs_add_le _ _).trans
        (add_le_add (hMu (Set.mem_range_self x)) (hMv (Set.mem_range_self x)))⟩)
    (fun c u _ ⟨Mu, hMu⟩ ↦ ⟨|c| * Mu, by
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hMu (Set.mem_range_self x)) (abs_nonneg c)⟩) hf
  rintro _ ⟨n, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Real.norm_eq_abs] using TauCeti.unitInterval.norm_haarFun_le n x

/-- Every function in `MeasureTheory.unitInterval.haarSpan` belongs to `MemLp f p volume` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_of_mem_haarSpan (p : ℝ≥0∞) {f : I → ℝ} (hf : f ∈ haarSpan) :
    MemLp f p (volume : Measure I) := by
  obtain ⟨M, hM⟩ := bddAbove_range_abs_of_mem_haarSpan hf
  refine MemLp.of_bound (aestronglyMeasurable_of_mem_haarSpan hf) (max M 0) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (hM (Set.mem_range_self x)).trans (le_max_left M 0)

/-- The image of `MeasureTheory.unitInterval.haarSpan` in `Lp ℝ p volume` is norm-dense whenever
`1 ≤ p < ∞`. -/
theorem haarSpan_toLp_dense (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (fun f : haarSpan ↦ (memLp_of_mem_haarSpan p f.2).toLp f.1) := by
  rw [denseRange_iff_closure_range]
  ext g
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  let b := TauCeti.unitInterval.haarBasis ℝ p hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((b.tendsto_proj g).eventually (Metric.ball_mem_nhds g hε))
  let fN : haarSpan := ⟨∑ i ∈ Finset.range N, b.coord i g • TauCeti.unitInterval.haarFun i,
    haarSpan.sum_mem fun i _ ↦ haarSpan.smul_mem _ (haarFun_mem_haarSpan i)⟩
  refine ⟨(memLp_of_mem_haarSpan p fN.2).toLp fN.1, Set.mem_range_self fN, ?_⟩
  have heq : (memLp_of_mem_haarSpan p fN.2).toLp fN.1 = b.proj N g := by
    rw [SchauderBasis.proj_apply]
    refine Lp.ext ?_
    filter_upwards [(memLp_of_mem_haarSpan p fN.2).coeFn_toLp,
      Lp.coeFn_finsetSum (Finset.range N) (fun i ↦ b.coord i g • b i),
      ae_all_iff.mpr fun i : ℕ ↦ (Lp.coeFn_smul (b.coord i g) (b i)).trans
        ((TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := p) hp i).const_smul (b.coord i g))]
      with x h1 h2 h3
    rw [h1, h2, Finset.sum_apply]
    simp only [fN, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [smul_eq_mul] using (h3 i).symm
  rw [heq, dist_comm]
  exact hN N le_rfl

private lemma dyadicCell_two_pow_add_eq (k i : ℕ) (hi : i < 2 ^ k) :
    TauCeti.unitInterval.dyadicCell (2 ^ k + i) =
      TauCeti.unitInterval.cellIdx (2 ^ k) ⁻¹' {i} := by
  have hlog : Nat.log 2 (2 ^ k + i) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx (by positivity), hlog,
    Nat.add_sub_cancel_left]

private lemma volume_dyadicCell_two_pow_add (k i : ℕ) (hi : i < 2 ^ k) :
    volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [dyadicCell_two_pow_add_eq k i hi, TauCeti.unitInterval.volume_preimage_cellIdx hi]

private lemma volume_dyadicCell_two_pow_add_ne_zero (k i : ℕ) (hi : i < 2 ^ k) :
    volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) ≠ 0 := by
  rw [volume_dyadicCell_two_pow_add k i hi]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private lemma mem_haarSpan_measurable_dyadicFiltration {f : I → ℝ} (hf : f ∈ haarSpan) :
    ∃ k : ℕ, Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ k)] f := by
  refine Submodule.span_induction ?_
    ⟨0, @measurable_const ℝ I _ (TauCeti.unitInterval.dyadicFiltration (2 ^ 0)) 0⟩
    (fun u v _ _ ⟨k₁, hu⟩ ⟨k₂, hv⟩ ↦ ⟨max k₁ k₂,
      (hu.mono (TauCeti.unitInterval.dyadicFiltration.mono
        (Nat.pow_le_pow_right two_pos (le_max_left _ _))) le_rfl).add
      (hv.mono (TauCeti.unitInterval.dyadicFiltration.mono
        (Nat.pow_le_pow_right two_pos (le_max_right _ _))) le_rfl)⟩)
    (fun c u _ ⟨k, hu⟩ ↦ ⟨k, hu.const_smul c⟩) hf
  rintro _ ⟨n, rfl⟩
  refine ⟨n + 1, (TauCeti.unitInterval.measurable_haarFun_dyadicFiltration n).mono
    (TauCeti.unitInterval.dyadicFiltration.mono ?_) le_rfl⟩
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  omega

private lemma eq_dyadicStep_of_measurable {f : I → ℝ} {k : ℕ}
    (hf : Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ k)] f) :
    ∃ c : ℕ → ℝ, f = ∑ i ∈ Finset.range (2 ^ k),
      c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ) := by
  rw [TauCeti.unitInterval.dyadicFiltration_two_pow_eq_comap] at hf
  have hne (i : ℕ) (hi : i < 2 ^ k) :
      (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (volume_dyadicCell_two_pow_add_ne_zero k i hi)
  let c : ℕ → ℝ := fun i ↦ if hi : i < 2 ^ k then f (hne i hi).choose else 0
  refine ⟨c, funext fun x ↦ ?_⟩
  let j := TauCeti.unitInterval.cellIdx (2 ^ k) x
  have hj : j < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
  have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
    rw [dyadicCell_two_pow_add_eq k j hj]; rfl
  have hconst : f x = c j := by
    simp only [c, dite_eq_left_of_eq_true (eq_true hj)]
    obtain ⟨S, _, hS⟩ := hf (measurableSet_singleton (f (hne j hj).choose))
    have h2 : TauCeti.unitInterval.cellIdx (2 ^ k) (hne j hj).choose = j :=
      Eq.mp (congrArg (fun S : Set I ↦ (hne j hj).choose ∈ S)
        (dyadicCell_two_pow_add_eq k j hj)) (hne j hj).choose_spec
    have hmem_S : j ∈ S := by
      have h1 : (hne j hj).choose ∈ f ⁻¹' {f (hne j hj).choose} := rfl
      rw [← hS, Set.mem_preimage, h2] at h1
      exact h1
    have hx_pre : x ∈ TauCeti.unitInterval.cellIdx (2 ^ k) ⁻¹' S := hmem_S
    rw [hS, Set.mem_preimage, Set.mem_singleton_iff] at hx_pre
    exact hx_pre
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)
    (fun i hi hij ↦ by
      have hnot : x ∉ TauCeti.unitInterval.dyadicCell (2 ^ k + i) := by
        rw [dyadicCell_two_pow_add_eq k i (Finset.mem_range.mp hi), Set.mem_preimage,
          Set.mem_singleton_iff]
        exact hij.symm
      simp [hnot])]
  simp [hxj, hconst]

/-- Every function in `MeasureTheory.unitInterval.haarSpan` is a finite linear combination of
dyadic cell indicators at some level `k : ℕ`. -/
theorem exists_dyadicStep_of_mem_haarSpan {f : I → ℝ} (hf : f ∈ haarSpan) :
    ∃ (k : ℕ) (c : ℕ → ℝ), f = ∑ i ∈ Finset.range (2 ^ k),
      c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ) := by
  obtain ⟨k, hfk⟩ := mem_haarSpan_measurable_dyadicFiltration hf
  obtain ⟨c, hfc⟩ := eq_dyadicStep_of_measurable hfk
  exact ⟨k, c, hfc⟩

/-- Canonical linear embedding of `MeasureTheory.unitInterval.haarSpan` into a Banach function
space `X` over `(unitInterval, volume)`. -/
def embedInBFS (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace (volume (α := I)) X] [IsBanachFunctionSpace (volume (α := I)) X] :
    haarSpan →ₗ[ℝ] X where
  toFun f := KoetheFunctionSpace.ofLpTop (volume : Measure I) X
    ((memLp_of_mem_haarSpan ∞ f.2).toLp f.1)
  map_add' f g := KoetheFunctionSpace.ext (μ := (volume : Measure I)) <| by
    simp only [map_add, KoetheFunctionSpace.toAEEqFun_ofLpTop]
    exact AEEqFun.ext <| by
      filter_upwards [(memLp_of_mem_haarSpan ∞ (f + g).2).coeFn_toLp,
        (memLp_of_mem_haarSpan ∞ f.2).coeFn_toLp,
        (memLp_of_mem_haarSpan ∞ g.2).coeFn_toLp,
        AEEqFun.coeFn_add ((memLp_of_mem_haarSpan ∞ f.2).toLp f.1 : I →ₘ[volume] ℝ)
          ((memLp_of_mem_haarSpan ∞ g.2).toLp g.1 : I →ₘ[volume] ℝ)] with x hfg hf hg hadd
      rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := KoetheFunctionSpace.ext (μ := (volume : Measure I)) <| by
    simp only [RingHom.id_apply, map_smul, KoetheFunctionSpace.toAEEqFun_ofLpTop]
    exact AEEqFun.ext <| by
      filter_upwards [(memLp_of_mem_haarSpan ∞ (c • f).2).coeFn_toLp,
        (memLp_of_mem_haarSpan ∞ f.2).coeFn_toLp,
        AEEqFun.coeFn_smul c ((memLp_of_mem_haarSpan ∞ f.2).toLp f.1 : I →ₘ[volume] ℝ)]
        with x hcf hf hsm
      rw [hcf, hsm, Pi.smul_apply, hf]; rfl

/-- The `L⁰(volume)` class of `embedInBFS X f` is `((memLp_of_mem_haarSpan ∞ f.2).toLp f.1 : _)`. -/
@[simp, grind =] theorem toAEEqFun_embedInBFS (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace (volume (α := I)) X]
    [IsBanachFunctionSpace (volume (α := I)) X] (f : haarSpan) :
    KoetheFunctionSpace.toAEEqFun (μ := (volume : Measure I)) (embedInBFS X f) =
      ((memLp_of_mem_haarSpan ∞ f.2).toLp f.1 : I →ₘ[volume] ℝ) :=
  KoetheFunctionSpace.toAEEqFun_ofLpTop _

end unitInterval

/-! ### Dyadic Step Decomposition Helpers for `unitInterval.haarSpan` -/

private lemma dyadicCell_two_pow_add_eq (k i : ℕ) (hi : i < 2 ^ k) :
    TauCeti.unitInterval.dyadicCell (2 ^ k + i) =
      TauCeti.unitInterval.cellIdx (2 ^ k) ⁻¹' {i} := by
  have hlog : Nat.log 2 (2 ^ k + i) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx (by positivity), hlog,
    Nat.add_sub_cancel_left]

private lemma volume_dyadicCell_two_pow_add (k i : ℕ) (hi : i < 2 ^ k) :
    volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [dyadicCell_two_pow_add_eq k i hi, TauCeti.unitInterval.volume_preimage_cellIdx hi]

private lemma volume_dyadicCell_two_pow_add_ne_zero (k i : ℕ) (hi : i < 2 ^ k) :
    volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) ≠ 0 := by
  rw [volume_dyadicCell_two_pow_add k i hi]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private lemma dyadicStep_mem_haarSpan (k : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2 ^ k),
      c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)) ∈
      unitInterval.haarSpan :=
  unitInterval.haarSpan.sum_mem fun i _ ↦
    unitInterval.haarSpan.smul_mem _ (unitInterval.indicator_dyadicCell_mem_haarSpan (2 ^ k + i))

private lemma dyadicStep_apply_of_lt {k i : ℕ} (hi : i < 2 ^ k) (c : ℕ → ℝ) {x : I}
    (hx : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i)) :
    (∑ j ∈ Finset.range (2 ^ k),
      c j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ)) x = c i := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
    (fun j hj hji ↦ by
      have hnot : x ∉ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
        rw [dyadicCell_two_pow_add_eq k j (Finset.mem_range.mp hj), Set.mem_preimage,
          Set.mem_singleton_iff]
        rw [dyadicCell_two_pow_add_eq k i hi, Set.mem_preimage, Set.mem_singleton_iff] at hx
        omega
      simp [hnot])]
  simp [hx]

private lemma equimeasurableENorm_dyadicStep_perm (k : ℕ) (c : ℕ → ℝ)
    (perm : Equiv.Perm (Fin (2 ^ k))) (ε : Fin (2 ^ k) → ℝ) (hε : ∀ i, |ε i| = 1) :
    EquimeasurableENorm
      (∑ i ∈ Finset.range (2 ^ k),
        (if hi : i < 2 ^ k then ε ⟨i, hi⟩ * c (perm ⟨i, hi⟩) else 0) •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ))
      (volume : Measure I)
      (∑ i ∈ Finset.range (2 ^ k),
        c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ))
      (volume : Measure I) := by
  let g₁ := ∑ i ∈ Finset.range (2 ^ k),
    (if hi : i < 2 ^ k then ε ⟨i, hi⟩ * c (perm ⟨i, hi⟩) else 0) •
      (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)
  let g₂ := ∑ i ∈ Finset.range (2 ^ k),
    c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)
  rw [MeasureTheory.equimeasurableENorm_iff]
  intro r
  have hset1 : {x : I | r < ‖g₁ x‖ₑ} =
      ⋃ i ∈ Finset.filter (fun i : Fin (2 ^ k) ↦ r < ‖c (perm i)‖ₑ) Finset.univ,
        TauCeti.unitInterval.dyadicCell (2 ^ k + i.1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    let j : Fin (2 ^ k) :=
      ⟨TauCeti.unitInterval.cellIdx (2 ^ k) x,
        TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x⟩
    have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j.1) := by
      rw [dyadicCell_two_pow_add_eq k j.1 j.2]; rfl
    have hg1x : ‖g₁ x‖ₑ = ‖c (perm j)‖ₑ := by
      dsimp only [g₁]
      rw [dyadicStep_apply_of_lt j.2 _ hxj, dite_eq_left_of_eq_true (eq_true j.2),
        Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, hε j, one_mul]
    refine ⟨fun hr ↦ ⟨j, hg1x ▸ hr, hxj⟩, fun ⟨i, hri, hxi⟩ ↦ ?_⟩
    have hij : i = j := Fin.ext <| by
      rw [dyadicCell_two_pow_add_eq k i.1 i.2, Set.mem_preimage, Set.mem_singleton_iff] at hxi
      exact hxi.symm
    rwa [hg1x, ← hij]
  have hset2 : {x : I | r < ‖g₂ x‖ₑ} =
      ⋃ i ∈ Finset.filter (fun i : Fin (2 ^ k) ↦ r < ‖c i‖ₑ) Finset.univ,
        TauCeti.unitInterval.dyadicCell (2 ^ k + i.1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    let j : Fin (2 ^ k) :=
      ⟨TauCeti.unitInterval.cellIdx (2 ^ k) x,
        TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x⟩
    have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j.1) := by
      rw [dyadicCell_two_pow_add_eq k j.1 j.2]; rfl
    have hg2x : ‖g₂ x‖ₑ = ‖c j‖ₑ := by
      dsimp only [g₂]
      rw [dyadicStep_apply_of_lt j.2 _ hxj]
    refine ⟨fun hr ↦ ⟨j, hg2x ▸ hr, hxj⟩, fun ⟨i, hri, hxi⟩ ↦ ?_⟩
    have hij : i = j := Fin.ext <| by
      rw [dyadicCell_two_pow_add_eq k i.1 i.2, Set.mem_preimage, Set.mem_singleton_iff] at hxi
      exact hxi.symm
    rwa [hg2x, ← hij]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ k)))
      (fun i : Fin (2 ^ k) ↦ TauCeti.unitInterval.dyadicCell (2 ^ k + i.1)) := by
    intro i _ j _ hij
    exact TauCeti.unitInterval.disjoint_dyadicCell
      (by rw [Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega),
              Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)])
      (by omega)
  rw [hset1, hset2,
    measure_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
      (fun i _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell _),
    measure_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
      (fun i _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell _)]
  simp_rw [fun i : Fin (2 ^ k) ↦ volume_dyadicCell_two_pow_add k i.1 i.2]
  rw [Finset.sum_const, Finset.sum_const]
  congr 1
  exact Finset.card_bij (fun i _ ↦ perm i) (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ perm.injective h)
    (fun j hj ↦ ⟨perm.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

/-! ### Haar System Spaces and Proposition 2.13(a) -/

/-- A *Haar system space* (Lechner–Motakis–Müller–Schlumprecht 2022, Definition 2.12) is a real
Banach space `X` equipped with an injective linear embedding `embedHaarSpan` of
`MeasureTheory.unitInterval.haarSpan` having dense range, rearrangement-invariant norm on
`haarSpan`, and `‖embedHaarSpan h₀‖ = 1`. -/
class HaarSystemSpace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Type u where
  /-- Canonical linear embedding of `unitInterval.haarSpan` into `X`. -/
  embedHaarSpan : unitInterval.haarSpan →ₗ[ℝ] X
  /-- Injectivity of `embedHaarSpan`. -/
  embedHaarSpan_injective : Function.Injective embedHaarSpan
  /-- Density of the image of `embedHaarSpan` in `X`. -/
  denseRange_embedHaarSpan : DenseRange embedHaarSpan
  /-- Rearrangement invariance of the `X`-norm on `unitInterval.haarSpan`. -/
  norm_embedHaarSpan_eq_of_equimeasurableENorm : ∀ f g : unitInterval.haarSpan,
    EquimeasurableENorm f.1 (volume : Measure I) g.1 (volume : Measure I) →
      ‖embedHaarSpan f‖ = ‖embedHaarSpan g‖
  /-- Normalization of the constant Haar function `h₀ = 1`. -/
  norm_embedHaarSpan_haarFun_zero :
    ‖embedHaarSpan ⟨TauCeti.unitInterval.haarFun 0,
      unitInterval.haarFun_mem_haarSpan 0⟩‖ = 1

namespace HaarSystemSpace

section Core
variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [HaarSystemSpace X]

/-- The `n`-th Haar vector in a Haar system space `X`. -/
@[expose] def haarVec (n : ℕ) : X :=
  embedHaarSpan ⟨TauCeti.unitInterval.haarFun n, unitInterval.haarFun_mem_haarSpan n⟩

/-- Definitional unfolding of `HaarSystemSpace.haarVec`. -/
theorem haarVec_def (n : ℕ) :
    haarVec X n = embedHaarSpan
      ⟨TauCeti.unitInterval.haarFun n, unitInterval.haarFun_mem_haarSpan n⟩ :=
  rfl

/-- The `0`-th Haar vector in `X` has norm `1`. -/
@[simp, grind =] theorem norm_haarVec_zero : ‖haarVec X 0‖ = 1 :=
  norm_embedHaarSpan_haarFun_zero

/-- Every Haar vector in `X` is nonzero. -/
theorem haarVec_ne_zero (n : ℕ) : haarVec X n ≠ 0 := by
  intro h
  have hinj : (⟨TauCeti.unitInterval.haarFun n, unitInterval.haarFun_mem_haarSpan n⟩ :
      unitInterval.haarSpan) = 0 :=
    embedHaarSpan_injective (h.trans (map_zero embedHaarSpan).symm)
  have hfun : TauCeti.unitInterval.haarFun n = 0 := congrArg Subtype.val hinj
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := congrFun hfun (0 : I)
    simp at h0
  · obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero (by
      rw [TauCeti.unitInterval.volume_dyadicCell (by omega : 0 < 2 * n)]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    have h0 := congrFun hfun x
    rw [TauCeti.unitInterval.haarFun_eq_one hn hx] at h0
    norm_num at h0

/-! #### Proposition 2.13(a): Two-Sided `L¹`/`L^∞` Bounds and `toL1` -/

private lemma norm_embedHaarSpan_eq_of_dyadicStep_abs_eq (k : ℕ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i < 2 ^ k, |c i| = M) :
    ‖embedHaarSpan (X := X)
      ⟨∑ i ∈ Finset.range (2 ^ k),
          c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
        dyadicStep_mem_haarSpan k c⟩‖ = M := by
  let f : unitInterval.haarSpan :=
    ⟨∑ i ∈ Finset.range (2 ^ k),
        c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      dyadicStep_mem_haarSpan k c⟩
  let g : unitInterval.haarSpan :=
    M • ⟨TauCeti.unitInterval.haarFun 0, unitInterval.haarFun_mem_haarSpan 0⟩
  have hfg : EquimeasurableENorm f.1 (volume : Measure I) g.1 (volume : Measure I) := by
    refine EquimeasurableENorm.of_ae_eq_enorm (ae_of_all _ fun x ↦ ?_)
    dsimp only [f, g]
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    congr 1
    let j := TauCeti.unitInterval.cellIdx (2 ^ k) x
    have hj : j < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
    have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
      rw [dyadicCell_two_pow_add_eq k j hj]; rfl
    rw [dyadicStep_apply_of_lt hj c hxj, hc j hj]
    simp [abs_of_nonneg hM]
  calc ‖embedHaarSpan (X := X) f‖
      = ‖embedHaarSpan (X := X) g‖ := norm_embedHaarSpan_eq_of_equimeasurableENorm f g hfg
    _ = M := by
        dsimp only [g]
        rw [map_smul, norm_smul, norm_embedHaarSpan_haarFun_zero, mul_one, Real.norm_of_nonneg hM]

private lemma norm_embedHaarSpan_dyadicStep_le (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (d : ℕ) (c : ℕ → ℝ), (∀ i < 2 ^ k, |c i| ≤ M) →
      ((Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M)).card ≤ d →
      ‖embedHaarSpan (X := X)
        ⟨∑ i ∈ Finset.range (2 ^ k),
            c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
          dyadicStep_mem_haarSpan k c⟩‖ ≤ M := by
  intro d
  induction d with
  | zero =>
    intro c hc hd
    have hempty : (Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hd)
    have heq : ∀ i < 2 ^ k, |c i| = M := by
      intro i hi
      refine le_antisymm (hc i hi) (not_lt.mp fun hlt ↦ ?_)
      have hmem : i ∈ (Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    exact (norm_embedHaarSpan_eq_of_dyadicStep_abs_eq X k c hM heq).le
  | succ d ih =>
    intro c hc hd
    by_cases hzero : (Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M) = ∅
    · have heq : ∀ i < 2 ^ k, |c i| = M := by
        intro i hi
        refine le_antisymm (hc i hi) (not_lt.mp fun hlt ↦ ?_)
        have hmem : i ∈ (Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩
        rw [hzero] at hmem
        exact Finset.notMem_empty i hmem
      exact (norm_embedHaarSpan_eq_of_dyadicStep_abs_eq X k c hM heq).le
    · obtain ⟨i₀, hi₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
      have hi₀_lt : i₀ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
      have hi₀_strict : |c i₀| < M := (Finset.mem_filter.mp hi₀_mem).2
      have hM_pos : 0 < M := lt_of_le_of_lt (abs_nonneg _) hi₀_strict
      let cPlus : ℕ → ℝ := fun i ↦ if i = i₀ then M else c i
      let cMinus : ℕ → ℝ := fun i ↦ if i = i₀ then -M else c i
      let wPlus : ℝ := (M + c i₀) / (2 * M)
      let wMinus : ℝ := (M - c i₀) / (2 * M)
      have hwPlus_nonneg : 0 ≤ wPlus :=
        div_nonneg (by linarith [(abs_lt.mp hi₀_strict).1]) (by positivity)
      have hwMinus_nonneg : 0 ≤ wMinus :=
        div_nonneg (by linarith [(abs_lt.mp hi₀_strict).2]) (by positivity)
      have hw_sum : wPlus + wMinus = 1 := by
        dsimp only [wPlus, wMinus]; field_simp; ring
      have hc_comb (i : ℕ) : c i = wPlus * cPlus i + wMinus * cMinus i := by
        by_cases hi : i = i₀
        · subst hi
          simp only [cPlus, cMinus, ↓reduceIte, wPlus, wMinus]
          field_simp; ring
        · simp only [cPlus, cMinus, hi, ↓reduceIte]
          calc c i = (wPlus + wMinus) * c i := by rw [hw_sum, one_mul]
            _ = wPlus * c i + wMinus * c i := add_mul _ _ _
      let f : unitInterval.haarSpan :=
        ⟨∑ i ∈ Finset.range (2 ^ k),
            c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
          dyadicStep_mem_haarSpan k c⟩
      let fPlus : unitInterval.haarSpan :=
        ⟨∑ i ∈ Finset.range (2 ^ k),
            cPlus i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
          dyadicStep_mem_haarSpan k cPlus⟩
      let fMinus : unitInterval.haarSpan :=
        ⟨∑ i ∈ Finset.range (2 ^ k),
            cMinus i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
          dyadicStep_mem_haarSpan k cMinus⟩
      have hf_eq : f = wPlus • fPlus + wMinus • fMinus := by
        ext x
        simp only [f, fPlus, fMinus, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc_comb i]
        ring
      have hsub_plus : (Finset.range (2 ^ k)).filter (fun i ↦ |cPlus i| < M) ⊆
          ((Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M)).erase i₀ := by
        intro i hi
        obtain ⟨hir, hlt⟩ := Finset.mem_filter.mp hi
        have hne : i ≠ i₀ := by
          rintro rfl
          simp [cPlus, abs_of_pos hM_pos] at hlt
        exact Finset.mem_erase.mpr
          ⟨hne, Finset.mem_filter.mpr ⟨hir, by simpa [cPlus, hne] using hlt⟩⟩
      have hsub_minus : (Finset.range (2 ^ k)).filter (fun i ↦ |cMinus i| < M) ⊆
          ((Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M)).erase i₀ := by
        intro i hi
        obtain ⟨hir, hlt⟩ := Finset.mem_filter.mp hi
        have hne : i ≠ i₀ := by
          rintro rfl
          simp [cMinus, abs_of_pos hM_pos] at hlt
        exact Finset.mem_erase.mpr
          ⟨hne, Finset.mem_filter.mpr ⟨hir, by simpa [cMinus, hne] using hlt⟩⟩
      have hcard_er : (((Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M)).erase i₀).card ≤ d := by
        rw [Finset.card_erase_of_mem hi₀_mem]
        omega
      have hfPlus_le : ‖embedHaarSpan (X := X) fPlus‖ ≤ M :=
        ih cPlus (fun i hi ↦ by
          by_cases h : i = i₀
          · subst h; simp [cPlus, abs_of_pos hM_pos]
          · simpa [cPlus, h] using hc i hi)
          ((Finset.card_le_card hsub_plus).trans hcard_er)
      have hfMinus_le : ‖embedHaarSpan (X := X) fMinus‖ ≤ M :=
        ih cMinus (fun i hi ↦ by
          by_cases h : i = i₀
          · subst h; simp [cMinus, abs_of_pos hM_pos]
          · simpa [cMinus, h] using hc i hi)
          ((Finset.card_le_card hsub_minus).trans hcard_er)
      calc ‖embedHaarSpan (X := X) f‖
          = ‖wPlus • embedHaarSpan (X := X) fPlus + wMinus • embedHaarSpan (X := X) fMinus‖ := by
            rw [hf_eq, map_add, map_smul, map_smul]
        _ ≤ ‖wPlus • embedHaarSpan (X := X) fPlus‖ + ‖wMinus • embedHaarSpan (X := X) fMinus‖ :=
            norm_add_le _ _
        _ = wPlus * ‖embedHaarSpan (X := X) fPlus‖ + wMinus * ‖embedHaarSpan (X := X) fMinus‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hwPlus_nonneg,
              Real.norm_of_nonneg hwMinus_nonneg]
        _ ≤ wPlus * M + wMinus * M :=
            add_le_add (mul_le_mul_of_nonneg_left hfPlus_le hwPlus_nonneg)
              (mul_le_mul_of_nonneg_left hfMinus_le hwMinus_nonneg)
        _ = (wPlus + wMinus) * M := (add_mul _ _ _).symm
        _ = M := by rw [hw_sum, one_mul]

/-- For every `f ∈ unitInterval.haarSpan`, `∫ t : I, |f.1 t| ≤ ‖embedHaarSpan f‖`
(Lechner et al. 2022, Proposition 2.13(a), lower bound). -/
theorem eLpNorm_one_le_norm_embedHaarSpan (f : unitInterval.haarSpan) :
    ∫ t : I, |f.1 t| ≤ ‖embedHaarSpan (X := X) f‖ := by
  obtain ⟨k, c, hfc⟩ := unitInterval.exists_dyadicStep_of_mem_haarSpan f.2
  let fabs : unitInterval.haarSpan :=
    ⟨∑ i ∈ Finset.range (2 ^ k),
        |c i| • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      dyadicStep_mem_haarSpan k (fun i ↦ |c i|)⟩
  have hf_fabs : EquimeasurableENorm fabs.1 (volume : Measure I) f.1 (volume : Measure I) := by
    refine EquimeasurableENorm.of_ae_eq_enorm (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs (fabs.1 x), Real.eNorm_eq_ofReal_abs (f.1 x)]
    congr 1
    let j := TauCeti.unitInterval.cellIdx (2 ^ k) x
    have hj : j < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
    have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
      rw [dyadicCell_two_pow_add_eq k j hj]; rfl
    dsimp only [fabs]
    rw [hfc, dyadicStep_apply_of_lt hj c hxj, dyadicStep_apply_of_lt hj (fun i ↦ |c i|) hxj,
      abs_abs]
  let shift (m : ℕ) : unitInterval.haarSpan :=
    ⟨∑ i ∈ Finset.range (2 ^ k),
        |c ((i + m) % 2 ^ k)| •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      dyadicStep_mem_haarSpan k (fun i ↦ |c ((i + m) % 2 ^ k)|)⟩
  have hshift_eq (m : ℕ) :
      EquimeasurableENorm (shift m).1 (volume : Measure I) fabs.1 (volume : Measure I) := by
    let perm : Equiv.Perm (Fin (2 ^ k)) :=
      { toFun := fun i ↦ ⟨(i.1 + m) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
        invFun := fun i ↦ ⟨(i.1 + (2 ^ k - m % 2 ^ k)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
        left_inv := fun i ↦ Fin.ext <| by
          dsimp only
          have hm : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have h1 : ((i.1 + m) % 2 ^ k + (2 ^ k - m % 2 ^ k)) % 2 ^ k =
              (i.1 + m + (2 ^ k - m % 2 ^ k)) % 2 ^ k := Nat.mod_add_mod _ _ _
          have hdiv := Nat.mod_add_div m (2 ^ k)
          have h2 : i.1 + m + (2 ^ k - m % 2 ^ k) = (i.1 + 2 ^ k) + 2 ^ k * (m / 2 ^ k) := by
            omega
          rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        right_inv := fun i ↦ Fin.ext <| by
          dsimp only
          have hm : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have h1 : ((i.1 + (2 ^ k - m % 2 ^ k)) % 2 ^ k + m) % 2 ^ k =
              (i.1 + (2 ^ k - m % 2 ^ k) + m) % 2 ^ k := Nat.mod_add_mod _ _ _
          have hdiv := Nat.mod_add_div m (2 ^ k)
          have h2 : i.1 + (2 ^ k - m % 2 ^ k) + m = (i.1 + 2 ^ k) + 2 ^ k * (m / 2 ^ k) := by
            omega
          rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
    have h1 : (shift m).1 = ∑ i ∈ Finset.range (2 ^ k),
        (if hi : i < 2 ^ k then (1 : ℝ) * |c (perm ⟨i, hi⟩)| else 0) •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ) := by
      ext x
      simp only [shift, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp hi)), one_mul]
      dsimp only [perm, Equiv.coe_fn_mk]
    rw [h1]
    exact equimeasurableENorm_dyadicStep_perm k (fun i ↦ |c i|) perm 1 (fun _ ↦ abs_one)
  have hsum_shift : ∑ m ∈ Finset.range (2 ^ k), shift m =
      (∑ j ∈ Finset.range (2 ^ k), |c j|) •
        ⟨TauCeti.unitInterval.haarFun 0, unitInterval.haarFun_mem_haarSpan 0⟩ := by
    ext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, SetLike.val_smul, TauCeti.unitInterval.haarFun_zero, Pi.one_apply, mul_one]
    let i₀ := TauCeti.unitInterval.cellIdx (2 ^ k) x
    have hi₀ : i₀ < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
    have hxi₀ : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i₀) := by
      rw [dyadicCell_two_pow_add_eq k i₀ hi₀]; rfl
    have hstep (m : ℕ) : (shift m).1 x = |c ((i₀ + m) % 2 ^ k)| :=
      dyadicStep_apply_of_lt hi₀ _ hxi₀
    simp_rw [hstep]
    refine Finset.sum_bij (fun m _ ↦ (i₀ + m) % 2 ^ k)
      (fun m _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos k)))
      (fun m₁ hm₁ m₂ hm₂ hmod ↦ ?_)
      (fun j hj ↦ ⟨(j + (2 ^ k - i₀)) % 2 ^ k,
        Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos k)), by
          calc (i₀ + (j + (2 ^ k - i₀)) % 2 ^ k) % 2 ^ k
              = (i₀ + (j + (2 ^ k - i₀))) % 2 ^ k := Nat.add_mod_mod _ _ _
            _ = (j + 2 ^ k) % 2 ^ k := by congr 1; omega
            _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
      (fun _ _ ↦ rfl)
    have hm₁' := Finset.mem_range.mp hm₁
    have hm₂' := Finset.mem_range.mp hm₂
    set N := 2 ^ k
    change m₁ < N at hm₁'
    change m₂ < N at hm₂'
    have h1 := Nat.div_add_mod (i₀ + m₁) N
    have h2 := Nat.div_add_mod (i₀ + m₂) N
    have hq_le {a b q₁ q₂ : ℕ} (ha : a < N) (hb : b < N)
        (heq : N * q₁ + b = N * q₂ + a) : q₁ ≤ q₂ := by
      by_contra hlt
      push Not at hlt
      have hstep : N * (q₂ + 1) ≤ N * q₁ := Nat.mul_le_mul_left N hlt
      linarith
    have hq_eq : (i₀ + m₁) / N = (i₀ + m₂) / N :=
      le_antisymm
        (hq_le hm₁' hm₂' (by linarith))
        (hq_le hm₂' hm₁' (by linarith))
    rw [hq_eq] at h1
    omega
  have hint : ∫ t : I, |f.1 t| = (∑ j ∈ Finset.range (2 ^ k), |c j|) * ((2 ^ k : ℝ))⁻¹ := by
    have habs_eq : (fun t : I ↦ |f.1 t|) = fabs.1 := funext fun x ↦ by
      let j := TauCeti.unitInterval.cellIdx (2 ^ k) x
      have hj : j < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
      have hxj : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
        rw [dyadicCell_two_pow_add_eq k j hj]; rfl
      dsimp only [fabs]
      rw [hfc, dyadicStep_apply_of_lt hj c hxj, dyadicStep_apply_of_lt hj (fun i ↦ |c i|) hxj]
    rw [habs_eq]
    dsimp only [fabs]
    have hint_one (i : ℕ) : Integrable
        (|c i| • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)) :=
      ((integrable_const (1 : ℝ)).indicator
        (TauCeti.unitInterval.measurableSet_dyadicCell _)).smul _
    have hint_sum : ∀ s : Finset ℕ,
        Integrable (fun t : I ↦ (∑ i ∈ s,
          |c i| • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)) t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Pi.add_apply]
        exact (hint_one a).add ih
    have hsum_int : ∀ s : Finset ℕ,
        ∫ t : I, (∑ i ∈ s,
          |c i| • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)) t =
        ∑ i ∈ s, ∫ t : I,
          (|c i| • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (integral_add (hint_one a) (hint_sum s)).trans (by rw [ih])
    rw [hsum_int]
    simp_rw [Pi.smul_apply, integral_smul,
      integral_indicator_one (TauCeti.unitInterval.measurableSet_dyadicCell _),
      measureReal_def]
    have hvol : ∀ i ∈ Finset.range (2 ^ k),
        (volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i))).toReal = ((2 ^ k : ℝ))⁻¹ := by
      intro i hi
      rw [volume_dyadicCell_two_pow_add k i (Finset.mem_range.mp hi), ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (Finset.sum_mul _ _ _).symm
    rw [hvol i hi, smul_eq_mul]
  have hbound : ∑ j ∈ Finset.range (2 ^ k), |c j| ≤ (2 ^ k : ℝ) * ‖embedHaarSpan (X := X) f‖ := by
    calc ∑ j ∈ Finset.range (2 ^ k), |c j|
        = ‖embedHaarSpan (X := X) (∑ m ∈ Finset.range (2 ^ k), shift m)‖ := by
          rw [hsum_shift, map_smul, norm_smul, norm_embedHaarSpan_haarFun_zero, mul_one,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ = ‖∑ m ∈ Finset.range (2 ^ k), embedHaarSpan (X := X) (shift m)‖ := by rw [map_sum]
      _ ≤ ∑ m ∈ Finset.range (2 ^ k), ‖embedHaarSpan (X := X) (shift m)‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.range (2 ^ k), ‖embedHaarSpan (X := X) f‖ :=
          Finset.sum_congr rfl fun m _ ↦
            norm_embedHaarSpan_eq_of_equimeasurableENorm (shift m) f ((hshift_eq m).trans hf_fabs)
      _ = (2 ^ k : ℝ) * ‖embedHaarSpan (X := X) f‖ := by simp
  rw [hint]
  exact (mul_inv_le_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm] using hbound)

/-- For every `f ∈ unitInterval.haarSpan`,
`‖embedHaarSpan f‖ ≤ (eLpNorm f.1 ⊤ (volume : Measure I)).toReal`
(Lechner et al. 2022, Proposition 2.13(a), upper bound). -/
theorem norm_embedHaarSpan_le_eLpNorm_top (f : unitInterval.haarSpan) :
    ‖embedHaarSpan (X := X) f‖ ≤ (eLpNorm f.1 ⊤ (volume : Measure I)).toReal := by
  obtain ⟨k, c, hfc⟩ := unitInterval.exists_dyadicStep_of_mem_haarSpan f.2
  have htop : eLpNorm f.1 ⊤ (volume : Measure I) = eLpNormEssSup f.1 (volume : Measure I) :=
    eLpNorm_exponent_top (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2)
  have hne_top : eLpNorm f.1 ⊤ (volume : Measure I) ≠ ⊤ :=
    (unitInterval.memLp_of_mem_haarSpan ⊤ f.2).eLpNorm_lt_top.ne
  let M := (eLpNorm f.1 ⊤ (volume : Measure I)).toReal
  have hc_le (i : ℕ) (hi : i < 2 ^ k) : |c i| ≤ M := by
    by_contra hlt
    push Not at hlt
    have hsub : TauCeti.unitInterval.dyadicCell (2 ^ k + i) ⊆
        {x : I | ENNReal.ofReal M < ‖f.1 x‖ₑ} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
      rw [hfc, dyadicStep_apply_of_lt hi c hx]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hlt
    have hpos : 0 < volume {x : I | ENNReal.ofReal M < ‖f.1 x‖ₑ} :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr (volume_dyadicCell_two_pow_add_ne_zero k i hi))
        (measure_mono hsub)
    have hle_ess : essSup (fun x : I ↦ ‖f.1 x‖ₑ) (volume : Measure I) ≤ ENNReal.ofReal M := by
      rw [← eLpNormEssSup_eq_essSup_eNorm, ← htop, ENNReal.ofReal_toReal hne_top]
    have hae : ∀ᵐ x ∂(volume : Measure I), ‖f.1 x‖ₑ ≤ ENNReal.ofReal M :=
      Filter.Eventually.mono ae_le_essSup fun x hx ↦ hx.trans hle_ess
    rw [ae_iff] at hae
    have hnull : volume {x : I | ENNReal.ofReal M < ‖f.1 x‖ₑ} = 0 := by
      simpa only [not_le] using hae
    exact hpos.ne' hnull
  have hf_eq : f = ⟨∑ i ∈ Finset.range (2 ^ k),
      c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      dyadicStep_mem_haarSpan k c⟩ := Subtype.ext hfc
  have hgoal : ‖embedHaarSpan (X := X)
      ⟨∑ i ∈ Finset.range (2 ^ k),
          c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
        dyadicStep_mem_haarSpan k c⟩‖ ≤ M :=
    norm_embedHaarSpan_dyadicStep_le X k ENNReal.toReal_nonneg
      ((Finset.range (2 ^ k)).filter (fun i ↦ |c i| < M)).card c hc_le le_rfl
  calc ‖embedHaarSpan (X := X) f‖
      = ‖embedHaarSpan (X := X)
          ⟨∑ i ∈ Finset.range (2 ^ k),
              c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
            dyadicStep_mem_haarSpan k c⟩‖ := by rw [hf_eq]
    _ ≤ M := hgoal

private def haarSpanEquivRange :
    unitInterval.haarSpan ≃ₗ[ℝ] LinearMap.range (embedHaarSpan (X := X)) :=
  LinearEquiv.ofInjective (embedHaarSpan (X := X)) embedHaarSpan_injective

private lemma denseRange_haarSpanRange_subtype :
    DenseRange (LinearMap.range (embedHaarSpan (X := X))).subtypeL := by
  have hset : Set.range (LinearMap.range (embedHaarSpan (X := X))).subtypeL =
      Set.range (embedHaarSpan (X := X)) := by
    ext x; simp
  rw [DenseRange, hset]
  exact denseRange_embedHaarSpan

private def toL1OnRange :
    LinearMap.range (embedHaarSpan (X := X)) →L[ℝ] Lp ℝ 1 (volume : Measure I) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        let f := (haarSpanEquivRange X).symm y
        (unitInterval.memLp_of_mem_haarSpan 1 f.2).toLp f.1
      map_add' := fun y₁ y₂ ↦ Lp.ext <| by
        rw [map_add]
        filter_upwards
          [(unitInterval.memLp_of_mem_haarSpan 1
              ((haarSpanEquivRange X).symm y₁ + (haarSpanEquivRange X).symm y₂).2).coeFn_toLp,
            Lp.coeFn_add
              ((unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y₁).2).toLp _)
              ((unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y₂).2).toLp _),
            (unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y₁).2).coeFn_toLp,
            (unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y₂).2).coeFn_toLp]
          with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun c y ↦ Lp.ext <| by
        rw [map_smul, RingHom.id_apply]
        filter_upwards
          [(unitInterval.memLp_of_mem_haarSpan 1
              (c • (haarSpanEquivRange X).symm y).2).coeFn_toLp,
            Lp.coeFn_smul c
              ((unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y).2).toLp _),
            (unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y).2).coeFn_toLp]
          with x hcf hsm hf
        rw [hcf, hsm, Pi.smul_apply, hf]; rfl }
    1
    (fun y ↦ by
      let f := (haarSpanEquivRange X).symm y
      have hy : embedHaarSpan (X := X) f = y.1 :=
        congrArg Subtype.val ((haarSpanEquivRange X).apply_symm_apply y)
      change ‖(unitInterval.memLp_of_mem_haarSpan 1 f.2).toLp f.1‖ ≤ 1 * ‖y.1‖
      rw [one_mul, Lp.norm_def,
        eLpNorm_congr_ae (unitInterval.memLp_of_mem_haarSpan 1 f.2).coeFn_toLp,
        eLpNorm_one_eq_lintegral_eNorm (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2),
        ← integral_norm_eq_lintegral_eNorm
          (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2)]
      simp only [Real.norm_eq_abs]
      exact hy ▸ eLpNorm_one_le_norm_embedHaarSpan X f)

/-- Canonical continuous linear embedding `toL1 : X →L[ℝ] Lp ℝ 1 (volume : Measure I)` extending
`embedHaarSpan` (Lechner et al. 2022, Proposition 2.13(a)). -/
def toL1 : X →L[ℝ] Lp ℝ 1 (volume : Measure I) :=
  (toL1OnRange X).extend (LinearMap.range (embedHaarSpan (X := X))).subtypeL

/-- On `unitInterval.haarSpan`, `HaarSystemSpace.toL1 X (embedHaarSpan f)` is the `L¹`-class of
`f.1`. -/
@[simp, grind =] theorem toL1_embedHaarSpan (f : unitInterval.haarSpan) :
    toL1 X (embedHaarSpan (X := X) f) = (unitInterval.memLp_of_mem_haarSpan 1 f.2).toLp f.1 := by
  let y : LinearMap.range (embedHaarSpan (X := X)) := ⟨embedHaarSpan (X := X) f, f, rfl⟩
  have hy : (LinearMap.range (embedHaarSpan (X := X))).subtypeL y = embedHaarSpan (X := X) f := rfl
  rw [← hy, toL1, (toL1OnRange X).extend_eq (denseRange_haarSpanRange_subtype X)
    isometry_subtype_coe.isUniformInducing y]
  have hsymm : (haarSpanEquivRange X).symm y = f :=
    (haarSpanEquivRange X).symm_apply_apply f
  change (unitInterval.memLp_of_mem_haarSpan 1 ((haarSpanEquivRange X).symm y).2).toLp _ = _
  congr 1
  rw [hsymm]

/-- `HaarSystemSpace.toL1 X` is norm-contractive pointwise: `‖toL1 X x‖ ≤ ‖x‖`. -/
theorem norm_toL1_apply_le (x : X) : ‖toL1 X x‖ ≤ ‖x‖ := by
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_le (toL1 X).continuous.norm continuous_norm) fun f ↦ ?_
  rw [toL1_embedHaarSpan, Lp.norm_def,
    eLpNorm_congr_ae (unitInterval.memLp_of_mem_haarSpan 1 f.2).coeFn_toLp,
    eLpNorm_one_eq_lintegral_eNorm (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2),
    ← integral_norm_eq_lintegral_eNorm (unitInterval.aestronglyMeasurable_of_mem_haarSpan f.2)]
  simpa only [Real.norm_eq_abs] using eLpNorm_one_le_norm_embedHaarSpan X f

/-- The operator norm of `HaarSystemSpace.toL1 X` is at most `1`. -/
theorem norm_toL1_le : ‖toL1 X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_toL1_apply_le X x

end Core
end HaarSystemSpace
end MeasureTheory
