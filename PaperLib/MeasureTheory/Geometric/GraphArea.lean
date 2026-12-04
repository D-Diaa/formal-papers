module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph

import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Linear Hausdorff Measure Bound for Graphs of Real Lipschitz Functions

For a real-valued `K`-Lipschitz function `ψ` defined on an arbitrary subset `A` of a
finite-dimensional real inner product space `E` of dimension `d`, the `d`-dimensional Hausdorff
measure of the graph of `ψ` over `A` is bounded by `√(1 + K²)`, and hence by `K + 1`, times the
`d`-dimensional Hausdorff measure of `A`.

To handle arbitrary (possibly non-measurable) sets `A`, `ψ` is extended to a globally `K`-Lipschitz
function `φ : E → ℝ` via McShane's extension (`LipschitzOnWith.extend_real`), and `A` is
enclosed in a measurable hull `toMeasurable volume A`. Rademacher's theorem
(`LipschitzWith.ae_differentiableAt`) partitions this hull into a Borel set where `φ` is
differentiable and a volume-null exceptional set whose image under
`TauCeti.normalGraphEmbedding φ` is `μHE[d]`-null. Applying the graph area formula
(`euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq` in
`TauCeti`) and bounding `‖fderiv ℝ φ x‖ ≤ K` yields the sharp `√(1 + K²)` bound and the
linear `K + 1` bound.
Passing from `μHE[d]` to raw Hausdorff measure `μH[d]` uses
`TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure`, and permuting coordinates in
`WithLp 2` gives the bound for `{WithLp.toLp 2 (x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`.

## Main declarations

* `MeasureTheory.euclideanHausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul`: sharp
  `√(1 + K²)` bound for `μHE[finrank ℝ E]` of a Lipschitz normal graph over any set `A`.
* `MeasureTheory.euclideanHausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul`: linear
  `(K + 1)` bound for `μHE[finrank ℝ E]` of a Lipschitz normal graph over any set `A`.
* `MeasureTheory.hausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul`: sharp `√(1 + K²)` bound
  for raw Hausdorff measure `μH[(finrank ℝ E : ℝ)]` of a normal graph.
* `MeasureTheory.hausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul`: linear `(K + 1)`
  bound for raw Hausdorff measure `μH[(finrank ℝ E : ℝ)]` of a normal graph.
* `MeasureTheory.euclideanHausdorffMeasure_graph_prod_le_sqrt_mul` and
  `MeasureTheory.hausdorffMeasure_graph_prod_le_sqrt_mul`: sharp `√(1 + K²)` bounds for
  `{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`.
* `MeasureTheory.euclideanHausdorffMeasure_graph_prod_le_add_one_mul` and
  `MeasureTheory.hausdorffMeasure_graph_prod_le_add_one_mul`: linear `(K + 1)` bounds for the graph
  `{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`.
* `MeasureTheory.hausdorffMeasure_normalGraphEmbedding_two_mul_Icc` and
  `MeasureTheory.hausdorffMeasure_graph_prod_two_mul_Icc`: concrete examples for `ψ x = 2 * x` on
  `[0, 1] ⊆ ℝ`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1996, Theorem 3.2.3.
-/

open MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory

section NormalGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open TauCeti in
/-- Sharp `√(1 + K²)` bound for the normalized Euclidean Hausdorff measure of the normal graph of
a function `ψ : E → ℝ` that is `K`-Lipschitz on an arbitrary subset `A ⊆ E`. -/
public theorem euclideanHausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding ψ '' A) ≤
      ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * μHE[Module.finrank ℝ E] A := by
  obtain ⟨φ, hφ_lip, hφ_eq⟩ := hψ.extend_real
  have himg_eq : TauCeti.normalGraphEmbedding ψ '' A = TauCeti.normalGraphEmbedding φ '' A :=
    image_congr fun x hx ↦ by
      refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
      · simp [hφ_eq hx]
      · simp
  let S : Set E := toMeasurable volume A
  have hAS : A ⊆ S := subset_toMeasurable volume A
  have hSm : MeasurableSet S := measurableSet_toMeasurable volume A
  have hSvol : volume S = volume A := measure_toMeasurable A
  let D : Set E := {x | DifferentiableAt ℝ φ x}
  have hDm : MeasurableSet D := measurableSet_of_differentiableAt ℝ φ
  have hDc : volume Dᶜ = 0 := ae_iff.1 hφ_lip.ae_differentiableAt
  let S₁ : Set E := S ∩ D
  let S₂ : Set E := S \ D
  have hS₁m : MeasurableSet S₁ := hSm.inter hDm
  have hS₂vol : volume S₂ = 0 := measure_mono_null (fun _ hx ↦ hx.2) hDc
  have hS₂img : μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' S₂) = 0 :=
    (hφ_lip.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff S₂).2 hS₂vol
  have hSS₁₂ : S ⊆ S₁ ∪ S₂ := fun x hx ↦ by
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hx, hxD⟩
    · exact Or.inr ⟨hx, hxD⟩
  have harea :
      μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' S₁) =
        ∫⁻ x in S₁, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) :=
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      hS₁m fun _ hx ↦ hx.2
  have hbound :
      ∫⁻ x in S₁, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * volume S₁ := by
    calc
      ∫⁻ x in S₁, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2))
          ≤ ∫⁻ _ in S₁, ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) := by
            refine setLIntegral_mono' hS₁m fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
            refine Real.sqrt_le_sqrt ?_
            have hfd : ‖fderiv ℝ φ x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hφ_lip
            gcongr
      _ = ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * volume S₁ :=
            setLIntegral_const S₁ _
  calc
    μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding ψ '' A)
        = μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' A) := by rw [himg_eq]
    _ ≤ μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' (S₁ ∪ S₂)) :=
        measure_mono (image_mono (hAS.trans hSS₁₂))
    _ ≤ μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' S₁) +
          μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' S₂) := by
        rw [image_union]
        exact measure_union_le _ _
    _ = μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding φ '' S₁) := by rw [hS₂img, add_zero]
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * volume S₁ := harea ▸ hbound
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * volume S := by
        gcongr
        exact inter_subset_left
    _ = ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * μHE[Module.finrank ℝ E] A := by
        rw [hSvol, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

private lemma ofReal_sqrt_one_add_sq_le_add_one (K : ℝ≥0) :
    ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) ≤ (K : ℝ≥0∞) + 1 := by
  have hsq : Real.sqrt (1 + (K : ℝ) ^ 2) ≤ (K : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [K.coe_nonneg]⟩
  calc
    ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) ≤ ENNReal.ofReal ((K : ℝ) + 1) :=
      ENNReal.ofReal_le_ofReal hsq
    _ = (K : ℝ≥0∞) + 1 := by
      rw [ENNReal.ofReal_add K.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one]

/-- Linear-in-Lipschitz-constant bound for the normalized Euclidean Hausdorff measure of the normal
graph of a function `ψ : E → ℝ` that is `K`-Lipschitz on an arbitrary subset `A ⊆ E`. -/
public theorem euclideanHausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding ψ '' A) ≤
      ((K : ℝ≥0∞) + 1) * μHE[Module.finrank ℝ E] A := by
  refine (euclideanHausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul hψ).trans ?_
  gcongr
  exact ofReal_sqrt_one_add_sq_le_add_one K

/-- Helper transferring an inequality for `μHE[d]` between two Borel spaces to raw Hausdorff measure
`μH[(d : ℝ)]` via `TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure`. -/
private lemma hausdorffMeasure_le_of_euclideanHausdorffMeasure_le {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {d : ℕ} {c : ℝ≥0∞} {s : Set X} {t : Set Y}
    (h : μHE[d] s ≤ c * μHE[d] t) :
    μH[(d : ℝ)] s ≤ c * μH[(d : ℝ)] t := by
  set κ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hκ0 : κ ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hκtop : κ ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right hκ0 hκtop).1 h

/-- Sharp `√(1 + K²)` bound for the raw Hausdorff measure of the normal graph of a function
`ψ : E → ℝ` that is `K`-Lipschitz on an arbitrary subset `A ⊆ E`. -/
public theorem hausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μH[(Module.finrank ℝ E : ℝ)] (TauCeti.normalGraphEmbedding ψ '' A) ≤
      ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * μH[(Module.finrank ℝ E : ℝ)] A :=
  hausdorffMeasure_le_of_euclideanHausdorffMeasure_le
    (euclideanHausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul hψ)

/-- Linear-in-Lipschitz-constant bound for the raw Hausdorff measure of the normal graph of a
function `ψ : E → ℝ` that is `K`-Lipschitz on an arbitrary subset `A ⊆ E`. -/
public theorem hausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μH[(Module.finrank ℝ E : ℝ)] (TauCeti.normalGraphEmbedding ψ '' A) ≤
      ((K : ℝ≥0∞) + 1) * μH[(Module.finrank ℝ E : ℝ)] A :=
  hausdorffMeasure_le_of_euclideanHausdorffMeasure_le
    (euclideanHausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul hψ)

end NormalGraph

section GraphProd

private lemma graph_prod_eq_image_withLpProdComm {E : Type*} [PseudoEMetricSpace E]
    (ψ : E → ℝ) (A : Set E) :
    {WithLp.toLp 2 (x, ψ x) | x ∈ A} =
      IsometryEquiv.withLpProdComm 2 ℝ E '' (TauCeti.normalGraphEmbedding ψ '' A) := by
  ext p
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨TauCeti.normalGraphEmbedding ψ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [IsometryEquiv.withLpProdComm_apply, TauCeti.normalGraphEmbedding_snd,
      TauCeti.normalGraphEmbedding_fst]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [IsometryEquiv.withLpProdComm_apply, TauCeti.normalGraphEmbedding_snd,
      TauCeti.normalGraphEmbedding_fst]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sharp `√(1 + K²)` bound for the normalized Euclidean Hausdorff measure of the graph
`{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`. -/
public theorem euclideanHausdorffMeasure_graph_prod_le_sqrt_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μHE[Module.finrank ℝ E] {WithLp.toLp 2 (x, ψ x) | x ∈ A} ≤
      ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * μHE[Module.finrank ℝ E] A := by
  rw [graph_prod_eq_image_withLpProdComm,
    (IsometryEquiv.withLpProdComm 2 ℝ E).isometry.euclideanHausdorffMeasure_image]
  exact euclideanHausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul hψ

/-- Sharp `√(1 + K²)` bound for the raw Hausdorff measure of the graph
`{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`. -/
public theorem hausdorffMeasure_graph_prod_le_sqrt_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μH[(Module.finrank ℝ E : ℝ)] {WithLp.toLp 2 (x, ψ x) | x ∈ A} ≤
      ENNReal.ofReal (Real.sqrt (1 + (K : ℝ) ^ 2)) * μH[(Module.finrank ℝ E : ℝ)] A := by
  rw [graph_prod_eq_image_withLpProdComm, IsometryEquiv.hausdorffMeasure_image]
  exact hausdorffMeasure_normalGraphEmbedding_image_le_sqrt_mul hψ

/-- Linear-in-Lipschitz-constant bound for the normalized Euclidean Hausdorff measure of the graph
`{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`. -/
public theorem euclideanHausdorffMeasure_graph_prod_le_add_one_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μHE[Module.finrank ℝ E] {WithLp.toLp 2 (x, ψ x) | x ∈ A} ≤
      ((K : ℝ≥0∞) + 1) * μHE[Module.finrank ℝ E] A := by
  rw [graph_prod_eq_image_withLpProdComm,
    (IsometryEquiv.withLpProdComm 2 ℝ E).isometry.euclideanHausdorffMeasure_image]
  exact euclideanHausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul hψ

/-- Linear-in-Lipschitz-constant bound for the raw Hausdorff measure of the graph
`{(x, ψ x) | x ∈ A}` in `WithLp 2 (E × ℝ)`. -/
public theorem hausdorffMeasure_graph_prod_le_add_one_mul
    {A : Set E} {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ A) :
    μH[(Module.finrank ℝ E : ℝ)] {WithLp.toLp 2 (x, ψ x) | x ∈ A} ≤
      ((K : ℝ≥0∞) + 1) * μH[(Module.finrank ℝ E : ℝ)] A := by
  rw [graph_prod_eq_image_withLpProdComm, IsometryEquiv.hausdorffMeasure_image]
  exact hausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul hψ

end GraphProd

section Examples

open TauCeti in
/-- Concrete example for
`MeasureTheory.hausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul`:
for `ψ x = 2 * x` on `[0, 1] ⊆ ℝ`, `ψ` is `2`-Lipschitz, the graph has exact `1`-dimensional
Hausdorff measure `√5`, and `0 < √5 ≤ (2 + 1) * μH[1] [0, 1] = 3`. -/
public theorem hausdorffMeasure_normalGraphEmbedding_two_mul_Icc :
    LipschitzOnWith 2 (fun x : ℝ ↦ 2 * x) (Icc (0 : ℝ) 1) ∧
      μH[(Module.finrank ℝ ℝ : ℝ)]
          (TauCeti.normalGraphEmbedding (fun x : ℝ ↦ 2 * x) '' Icc (0 : ℝ) 1) =
        ENNReal.ofReal (Real.sqrt 5) ∧
      0 < μH[(Module.finrank ℝ ℝ : ℝ)]
          (TauCeti.normalGraphEmbedding (fun x : ℝ ↦ 2 * x) '' Icc (0 : ℝ) 1) ∧
      μH[(Module.finrank ℝ ℝ : ℝ)]
          (TauCeti.normalGraphEmbedding (fun x : ℝ ↦ 2 * x) '' Icc (0 : ℝ) 1) ≤
        ((2 : ℝ≥0∞) + 1) * μH[(Module.finrank ℝ ℝ : ℝ)] (Icc (0 : ℝ) 1) := by
  have hlip : LipschitzOnWith 2 (fun x : ℝ ↦ 2 * x) (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_ofNat]
    norm_num
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun y : ℝ ↦ 2 * y) x := fun x _ ↦
    differentiableAt_id.const_mul 2
  have hjac (x : ℝ) : ‖fderiv ℝ (fun y : ℝ ↦ 2 * y) x‖ = 2 := by
    rw [← norm_deriv_eq_norm_fderiv]
    have hd : deriv (fun y : ℝ ↦ 2 * y) x = 2 := by
      simp
    rw [hd, Real.norm_of_nonneg (by positivity)]
  have heq :
      μH[(Module.finrank ℝ ℝ : ℝ)]
          (TauCeti.normalGraphEmbedding (fun x : ℝ ↦ 2 * x) '' Icc (0 : ℝ) 1) =
        ENNReal.ofReal (Real.sqrt 5) := by
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    have harea :=
      euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
        measurableSet_Icc hdiff
    rw [hfin] at harea ⊢
    rw [Nat.cast_one, ← Measure.euclideanHausdorffMeasure_one, harea]
    have hcongr :
        (∫⁻ x in Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (fun y : ℝ ↦ 2 * y) x‖ ^ 2))) =
          ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt 5) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [hjac x]
      norm_num
    rw [hcongr, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  refine ⟨hlip, heq, ?_, hausdorffMeasure_normalGraphEmbedding_image_le_add_one_mul hlip⟩
  rw [heq, ENNReal.ofReal_pos]
  positivity

/-- Concrete example for `MeasureTheory.hausdorffMeasure_graph_prod_le_add_one_mul`:
for `ψ x = 2 * x` on `[0, 1] ⊆ ℝ`, the graph in `WithLp 2 (ℝ × ℝ)` has exact `1`-dimensional
Hausdorff measure `√5 ≤ (2 + 1) * μH[1] [0, 1]`. -/
public theorem hausdorffMeasure_graph_prod_two_mul_Icc :
    μH[(Module.finrank ℝ ℝ : ℝ)] {WithLp.toLp 2 (x, 2 * x) | x ∈ Icc (0 : ℝ) 1} =
        ENNReal.ofReal (Real.sqrt 5) ∧
      μH[(Module.finrank ℝ ℝ : ℝ)] {WithLp.toLp 2 (x, 2 * x) | x ∈ Icc (0 : ℝ) 1} ≤
        ((2 : ℝ≥0∞) + 1) * μH[(Module.finrank ℝ ℝ : ℝ)] (Icc (0 : ℝ) 1) := by
  have h := hausdorffMeasure_normalGraphEmbedding_two_mul_Icc
  have heq :
      μH[(Module.finrank ℝ ℝ : ℝ)] {WithLp.toLp 2 (x, 2 * x) | x ∈ Icc (0 : ℝ) 1} =
        ENNReal.ofReal (Real.sqrt 5) := by
    rw [graph_prod_eq_image_withLpProdComm, IsometryEquiv.hausdorffMeasure_image, h.2.1]
  exact ⟨heq, hausdorffMeasure_graph_prod_le_add_one_mul h.1⟩

end Examples

end MeasureTheory
