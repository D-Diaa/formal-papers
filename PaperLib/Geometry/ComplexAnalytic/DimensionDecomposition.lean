module

public import PaperLib.Geometry.Complex.Analytic.BishopShiffman
public import PaperLib.Geometry.ComplexAnalytic.LocalParametrization
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Pure-Dimensional Stratum Decomposition of Complex-Analytic Sets

Proves under standard Lean axioms nonvanishing of `2k`-Hausdorff measure and dimension uniqueness
for nonempty `k`-dimensional complex-analytic submanifolds, sharp Hausdorff nullity above `2m` for
bounded Weierstrass projections (`IsWeierstrassBounded.isChartHausdorffNull_of_lt`), and the global
topological union identity `Z = ⋃ k : Fin (N + 1), closure (complexAnalyticRegLocus e k Z U) ∩ U`.
Combining Weierstrass induction on `m` with Bishop's continuation theorem
(`PaperLib.Geometry.Complex.Analytic.bishop_isPureDimComplexAnalyticSetIn_closure_inter`) yields
`@[megatheorem_corollary]` complex-analyticity, pure `k`-dimensionality, and singular-locus
`2k`-Hausdorff nullity of every stratum `closure (complexAnalyticRegLocus e k Z U) ∩ U` in `ℂ^N`.

## Main declarations

* Standard Lean axioms submanifold dimension uniqueness, Weierstrass Hausdorff bounds, and union:
  `ComplexAnalytic.hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold`,
  `ComplexAnalytic.eq_of_isAnalyticSubmanifold_nonempty`,
  `ComplexAnalytic.IsWeierstrassBounded.isChartHausdorffNull_of_lt`,
  `ComplexAnalytic.IsWeierstrassBounded.complexAnalyticRegLocus_eq_empty_of_gt`,
  `ComplexAnalytic.eq_iUnion_closure_complexAnalyticRegLocus_inter`.
* `@[megatheorem_corollary]` pure-dimensional stratum theorems (from Bishop's extension theorem):
  `ComplexAnalytic.isPureDimComplexAnalyticSetIn_closure_sdiff_of_null_sing`,
  `ComplexAnalytic.IsWeierstrassBounded.isPureDimComplexAnalyticSetIn_closure_regLocus`,
  `ComplexAnalytic.isPureDimComplexAnalyticSetIn_closure_regLocus`,
  `ComplexAnalytic.isChartHausdorffNull_sdiff_complexAnalyticRegLocus`.
-/

public section

open Filter Function IsManifold MeasureTheory Measure Metric Set Topology
open ContinuousLinearMap (proj)
open scoped ContDiff ENNReal Manifold NNReal
open PaperLib.Geometry.Complex.Analytic (ComplexAnalyticAt IsChartHausdorffNull
  IsComplexAnalyticSetIn IsMComplexAnalyticSetIn IsPureDimComplexAnalyticSetIn
  bishop_isPureDimComplexAnalyticSetIn_closure_inter complexAnalyticRegLocus
  complexAnalyticRegLocus_subset isChartHausdorffNull_empty isChartHausdorffNull_model_iff
  isChartHausdorffNull_of_forall_exists_nhds isComplexAnalyticSetIn_iff isMComplexAnalyticSetIn_iff
  isMComplexAnalyticSetIn_model_iff isPureDimComplexAnalyticSetIn_empty
  isPureDimComplexAnalyticSetIn_iff mComplexAnalyticAt_model_iff mem_complexAnalyticRegLocus_iff)
open TauCeti (IsAnalyticSubmanifold IsMAnalyticSubmanifold firstCoords firstCoords_apply_of_le
  firstCoords_firstCoords_of_le isMAnalyticSubmanifold_iff_of_continuousLinearEquiv
  isMAnalyticSubmanifold_model_iff isMAnalyticSubmanifold_model_refl_iff)

namespace ComplexAnalytic

/-! ### 1. Submanifold dimension uniqueness and Weierstrass Hausdorff bounds -/

/-- Every nonempty `k`-dimensional complex-analytic submanifold `S ⊆ Fin N → ℂ` has strictly
positive `(2 * k)`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold {N k : ℕ} {S : Set (Fin N → ℂ)}
    (hS : IsAnalyticSubmanifold k S) (hne : S.Nonempty) : μH[2 * (k : ℝ)] S ≠ 0 := by
  intro hnull
  obtain ⟨p, hp⟩ := hne
  obtain ⟨χ, hpχ, hχ⟩ := hS.exists_isAnalyticChart p hp
  let u₀ : Fin k → ℂ := firstCoords ℂ N k (χ p)
  let Ψ : (Fin k → ℂ) → Fin N → ℂ := fun u ↦ χ.symm (firstCoords ℂ k N u)
  have hnhds : (firstCoords ℂ k N ⁻¹' χ.target) ∩ (Ψ ⁻¹' χ.source) ∈ 𝓝 u₀ := by
    have h1 : firstCoords ℂ k N ⁻¹' χ.target ∈ 𝓝 u₀ :=
      (firstCoords ℂ k N).continuous.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds <| by
        rw [hχ.firstCoords_firstCoords_apply hpχ hp]; exact χ.map_source hpχ)
    have hΨ_an : AnalyticAt ℂ Ψ u₀ := hχ.analyticAt_symm_firstCoords hpχ hp
    have hΨu₀ : Ψ u₀ = p := hχ.symm_firstCoords_firstCoords_apply hpχ hp
    exact inter_mem h1
      (hΨ_an.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds (hΨu₀.symm ▸ hpχ)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  let f : (Fin N → ℂ) → Fin k → ℂ := fun y ↦ firstCoords ℂ N k (χ y)
  have hf_an : AnalyticOnNhd ℂ f χ.source := fun y hy ↦
    ((firstCoords ℂ N k).analyticAt (χ y)).comp (hχ.analyticOnNhd y hy)
  have hf_diff : DifferentiableOn ℝ f (S ∩ χ.source) :=
    ((((hf_an.restrictScalars (𝕜 := ℝ)).contDiffOn χ.open_source.uniqueDiffOn).of_le
      le_top).differentiableOn one_ne_zero).mono inter_subset_right
  have hsub : ball u₀ ρ ⊆ f '' (S ∩ χ.source) := fun u hu ↦ by
    have hu_t : firstCoords ℂ k N u ∈ χ.target := (hball hu).1
    have hΨ_src : Ψ u ∈ χ.source := (hball hu).2
    have hΨ_S : Ψ u ∈ S := (hχ.mem_iff hΨ_src).2 fun i hi ↦ by
      dsimp only [Ψ]; rw [χ.right_inv hu_t]; exact firstCoords_apply_of_le u hi
    refine ⟨Ψ u, ⟨hΨ_S, hΨ_src⟩, ?_⟩
    dsimp only [f, Ψ]; rw [χ.right_inv hu_t, firstCoords_firstCoords_of_le hS.le u]
  have hball_null : μH[2 * (k : ℝ)] (ball u₀ ρ) = 0 := measure_mono_null hsub
    (hf_diff.hausdorffMeasure_image_eq_zero (by positivity)
      (measure_mono_null inter_subset_left hnull))
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfin : (Module.finrank ℝ (Fin k → ℂ) : ℝ) = 2 * (k : ℝ) := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfinC,
      smul_eq_mul, mul_comm]; push_cast; rfl
  have hvol : volume (ball u₀ ρ) = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure (Fin k → ℂ))
      (μH[(Module.finrank ℝ (Fin k → ℂ) : ℝ)]) (hfin.symm ▸ hball_null)
  exact isOpen_ball.measure_ne_zero volume ⟨u₀, mem_ball_self hρ⟩ hvol

/-- Dimension uniqueness for nonempty complex-analytic submanifolds of `Fin N → ℂ`. -/
theorem eq_of_isAnalyticSubmanifold_nonempty {N k₁ k₂ : ℕ} {S : Set (Fin N → ℂ)}
    (h₁ : IsAnalyticSubmanifold k₁ S) (h₂ : IsAnalyticSubmanifold k₂ S) (hne : S.Nonempty) :
    k₁ = k₂ := by
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)
  · have hm : IsMAnalyticSubmanifold 𝓘(ℂ, Fin N → ℂ) (.refl ℂ _) k₂ S :=
      isMAnalyticSubmanifold_model_refl_iff.2 h₂
    have hnull := isChartHausdorffNull_model_iff.1 <|
      PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt hm
        (r := 2 * (k₁ : ℝ)) (by exact_mod_cast (by omega : 2 * k₂ < 2 * k₁))
    exact hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold h₁ hne hnull
  · have hm : IsMAnalyticSubmanifold 𝓘(ℂ, Fin N → ℂ) (.refl ℂ _) k₁ S :=
      isMAnalyticSubmanifold_model_refl_iff.2 h₁
    have hnull := isChartHausdorffNull_model_iff.1 <|
      PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt hm
        (r := 2 * (k₂ : ℝ)) (by exact_mod_cast (by omega : 2 * k₁ < 2 * k₂))
    exact hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold h₂ hne hnull

private theorem isChartHausdorffNull_image_equiv {n₁ n₂ : ℕ}
    (L : (Fin n₁ → ℂ) ≃L[ℂ] Fin n₂ → ℂ) {d : ℝ} (hd : 0 ≤ d) {s : Set (Fin n₁ → ℂ)}
    (hs : IsChartHausdorffNull (Fin n₁ → ℂ) d s) :
    IsChartHausdorffNull (Fin n₂ → ℂ) d (L '' s) := by
  rw [isChartHausdorffNull_model_iff] at hs ⊢
  exact (L.toContinuousLinearMap.restrictScalars ℝ).differentiable.differentiableOn
    |>.hausdorffMeasure_image_eq_zero hd hs

private theorem notMem_interior_image_eq_zero_base {c m : ℕ} {Z : Set (Fin (c + m) → ℂ)}
    {B₀ : Set (Fin m → ℂ)} (hB₀_open : IsOpen B₀) (hB₀_conn : IsPreconnected B₀)
    {Δ : (Fin m → ℂ) → ℂ} (hΔ_an : AnalyticOnNhd ℂ Δ B₀) (hΔ_nz : ∃ u ∈ B₀, Δ u ≠ 0)
    (hZ_B₀ : ∀ v ∈ Z, baseCoords c m v ∈ B₀) (u : Fin m → ℂ) :
    u ∉ interior (baseCoords c m '' (Z ∩ {v | Δ (baseCoords c m v) = 0})) := by
  intro hu_int
  obtain ⟨v₀, ⟨hv₀Z, _⟩, hv₀_eq⟩ := interior_subset hu_int
  have huB₀ : u ∈ B₀ := hv₀_eq ▸ hZ_B₀ v₀ hv₀Z
  have hd :=
    PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.subset_closure_sdiff_setOf_eq_zero hB₀_open
      hB₀_conn hΔ_an hΔ_nz huB₀
  obtain ⟨u', hu'_int, _, hu'_nz⟩ :=
    _root_.mem_closure_iff.1 hd _ isOpen_interior hu_int
  obtain ⟨v', ⟨hv'Z, hv'0⟩, rfl⟩ := interior_subset hu'_int
  exact hu'_nz ⟨hZ_B₀ v' hv'Z, hv'0⟩

/-- Every bounded Weierstrass analytic set over an `m`-dimensional base is chart `d`-Hausdorff null
for every exponent `d > 2m`. -/
theorem IsWeierstrassBounded.isChartHausdorffNull_of_lt {c m : ℕ}
    {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) {d : ℝ} (hd : 2 * (m : ℝ) < d) :
    IsChartHausdorffNull (Fin (c + m) → ℂ) d Z := by
  have hd_nonneg : 0 ≤ d := (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)).trans hd.le
  have hstep {c' m' : ℕ} {Z₁ : Set (Fin (c' + (m' + 1)) → ℂ)} {B₁ : Set (Fin (m' + 1) → ℂ)}
      {w₁ : Fin c' → ℂ} {R₁ : Fin c' → ℝ} (hZ₁ : IsWeierstrassBounded c' (m' + 1) Z₁ B₁ w₁ R₁)
      (hm' : m' < m) {x₀ : Fin (c' + (m' + 1)) → ℂ} (hx₀ : x₀ ∈ Z₁)
      (hnot : baseCoords c' (m' + 1) x₀ ∉ interior (baseCoords c' (m' + 1) '' Z₁)) :
      ∃ O ∈ 𝓝 x₀, IsChartHausdorffNull (Fin (c' + (m' + 1)) → ℂ) d (Z₁ ∩ O) := by
    obtain ⟨L_base, U₀, B', w₀', R', hU₀_open, hu₀U₀, _, _, hZ'⟩ :=
      hZ₁.exists_step_of_notMem_interior (hZ₁.baseCoords_mem hx₀) hnot
    let L := liftBaseEquiv c' m' L_base
    let O := {v : Fin (c' + (m' + 1)) → ℂ | baseCoords c' (m' + 1) v ∈ U₀}
    have hO_nhds : O ∈ 𝓝 x₀ :=
      (hU₀_open.preimage (continuous_baseCoords c' (m' + 1))).mem_nhds hu₀U₀
    have hd' : 2 * (m' : ℝ) < d :=
      (by exact_mod_cast (by omega : 2 * m' < 2 * m) : 2 * (m' : ℝ) < 2 * (m : ℝ)).trans hd
    have hnull' := hZ'.isChartHausdorffNull_of_lt hd'
    have himg : Z₁ ∩ O = L '' (L ⁻¹' (Z₁ ∩ O)) :=
      (image_preimage_eq (Z₁ ∩ O) L.surjective).symm
    exact ⟨O, hO_nhds, himg ▸ isChartHausdorffNull_image_equiv L hd_nonneg hnull'⟩
  refine isChartHausdorffNull_of_forall_exists_nhds fun x₀ hx₀ ↦ ?_
  by_cases hu₀_int : baseCoords c m x₀ ∈ interior (baseCoords c m '' Z)
  · obtain ⟨ρ, Δ, hρ, hB₀_B, _, hΔ_an, hΔ_nz, hreg⟩ :=
      hZ.exists_open_base_smooth_sheet_discriminant hu₀_int
    let B₀ := ball (baseCoords c m x₀) ρ
    let O := {v : Fin (c + m) → ℂ | baseCoords c m v ∈ B₀}
    have hO_nhds : O ∈ 𝓝 x₀ :=
      (isOpen_ball.preimage (continuous_baseCoords c m)).mem_nhds (mem_ball_self hρ)
    let S_reg := {v ∈ Z | baseCoords c m v ∈ B₀ ∧ Δ (baseCoords c m v) ≠ 0}
    let Z₀ := Z ∩ O
    let Z_H := Z₀ ∩ {v | Δ (baseCoords c m v) = 0}
    have hS_null : IsChartHausdorffNull (Fin (c + m) → ℂ) d S_reg :=
      PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt
        (isMAnalyticSubmanifold_model_refl_iff.2 hreg) hd
    have hZH_null : IsChartHausdorffNull (Fin (c + m) → ℂ) d Z_H := by
      cases m with
      | zero =>
        obtain ⟨u₁, _, hΔu₁⟩ := hΔ_nz
        have hempty : Z_H = ∅ := eq_empty_of_forall_notMem fun v ⟨_, h0⟩ ↦
          hΔu₁ (Subsingleton.elim u₁ (baseCoords c 0 v) ▸ h0)
        exact hempty ▸ isChartHausdorffNull_empty
      | succ m' =>
        have hZ_H_wb : IsWeierstrassBounded c (m' + 1) Z_H B₀ w₀ R :=
          (hZ.mono_base isOpen_ball hB₀_B).inter_eq_zero_base hΔ_an
        refine isChartHausdorffNull_of_forall_exists_nhds fun y hy ↦
          hstep hZ_H_wb (Nat.lt_succ_self m') hy
            (notMem_interior_image_eq_zero_base (Z := Z₀) isOpen_ball
              (convex_ball _ ρ).isPreconnected hΔ_an hΔ_nz (fun _ hv ↦ hv.2) _)
    have hunion : Z ∩ O ⊆ S_reg ∪ Z_H := fun v ⟨hvZ, hvB₀⟩ ↦
      if h0 : Δ (baseCoords c m v) = 0 then Or.inr ⟨⟨hvZ, hvB₀⟩, h0⟩ else Or.inl ⟨hvZ, hvB₀, h0⟩
    exact ⟨O, hO_nhds, (hS_null.union hZH_null).mono hunion⟩
  · cases m with
    | zero =>
      have himg : baseCoords c 0 '' Z = univ :=
        eq_univ_of_forall fun u ↦ ⟨x₀, hx₀, Subsingleton.elim _ u⟩
      exact absurd (by simp [himg]) hu₀_int
    | succ m' => exact hstep hZ (Nat.lt_succ_self m') hx₀ hu₀_int
termination_by m

/-- Above the base dimension `m`, every `k`-dimensional regular locus (`m < k`) of a bounded
Weierstrass analytic set is empty. -/
theorem IsWeierstrassBounded.complexAnalyticRegLocus_eq_empty_of_gt {c m N k : ℕ}
    (e : (Fin (c + m) → ℂ) ≃L[ℂ] Fin N → ℂ) {Z : Set (Fin (c + m) → ℂ)}
    {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) (hmk : m < k) :
    complexAnalyticRegLocus e k Z (weierstrassCylinder c m B w₀ R) = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  obtain ⟨hvZ, W, _, hvW, _, hsubm⟩ := mem_complexAnalyticRegLocus_iff.1 hv
  have hsubm' : IsAnalyticSubmanifold k (Z ∩ W) := by
    rwa [isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _),
      isMAnalyticSubmanifold_model_refl_iff] at hsubm
  have hnull := isChartHausdorffNull_model_iff.1 <|
    (hZ.isChartHausdorffNull_of_lt (d := 2 * (k : ℝ))
      (by exact_mod_cast (by omega : 2 * m < 2 * k))).mono (inter_subset_left (t := W))
  exact hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold hsubm' ⟨v, hvZ, hvW⟩ hnull

/-- Every complex-analytic subset `Z` of an open set `U ⊆ Fin N → ℂ` equals the union over
`0 ≤ k ≤ N` of the relative closures `closure (complexAnalyticRegLocus e k Z U) ∩ U`. -/
theorem eq_iUnion_closure_complexAnalyticRegLocus_inter {N n' : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hZ : IsComplexAnalyticSetIn Z U) :
    Z = ⋃ k : Fin (N + 1), closure (complexAnalyticRegLocus e k Z U) ∩ U := by
  refine Subset.antisymm (fun x hxZ ↦ ?_) (iUnion_subset fun k ↦
    (inter_subset_inter_left U (closure_mono (complexAnalyticRegLocus_subset e k Z U))).trans_eq
      hZ.closure_inter_eq)
  have hxcl := subset_closure_iUnion_complexAnalyticRegLocus e hU hZ hxZ
  rw [closure_iUnion_of_finite, mem_iUnion] at hxcl
  obtain ⟨k, hxk⟩ := hxcl
  exact mem_iUnion.2 ⟨k, hxk, (isComplexAnalyticSetIn_iff.1 hZ).1 hxZ⟩

/-! ### 2. Open-localization and equivariance helpers for regular-locus closures -/

private theorem closure_inter_open_eq {X : Type*} [TopologicalSpace X] {s O : Set X}
    (hO : IsOpen O) : closure (s ∩ O) ∩ O = closure s ∩ O :=
  Subset.antisymm (inter_subset_inter_left O (closure_mono inter_subset_left)) fun _ ⟨hxcl, hxO⟩ ↦
    ⟨_root_.mem_closure_iff.2 fun V hV hxV ↦
      let ⟨y, ⟨hyV, hyO⟩, hys⟩ := _root_.mem_closure_iff.1 hxcl (V ∩ O) (hV.inter hO) ⟨hxV, hxO⟩
      ⟨y, hyV, hys, hyO⟩, hxO⟩

private theorem closure_inter_open_eq_closure_closure_inter {X : Type*} [TopologicalSpace X]
    {s O : Set X} (hO : IsOpen O) : closure (s ∩ O) = closure (closure s ∩ O) :=
  Subset.antisymm (closure_mono (inter_subset_inter_left O subset_closure)) <|
    closure_minimal (fun _ hx ↦ ((closure_inter_open_eq hO).symm ▸ hx).1) isClosed_closure

private theorem complexAnalyticRegLocus_inter_open {N n' k : ℕ} (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ)
    {Z U O : Set (Fin N → ℂ)} (hO : IsOpen O) (hOU : O ⊆ U) :
    complexAnalyticRegLocus e k (Z ∩ O) O = complexAnalyticRegLocus e k Z U ∩ O := by
  ext x; simp only [mem_complexAnalyticRegLocus_iff, mem_inter_iff]
  refine ⟨fun ⟨⟨hxZ, hxO⟩, W, hWo, hxW, hWO, hsW⟩ ↦
    ⟨⟨hxZ, W, hWo, hxW, hWO.trans hOU, by
      have heq : (Z ∩ O) ∩ W = Z ∩ W := by rw [inter_assoc, inter_eq_right.2 hWO]
      rwa [heq] at hsW⟩, hxO⟩, fun ⟨⟨hxZ, W, hWo, hxW, _, hsW⟩, hxO⟩ ↦
    ⟨⟨hxZ, hxO⟩, W ∩ O, hWo.inter hO, ⟨hxW, hxO⟩, inter_subset_right, by
      have heq : (Z ∩ O) ∩ (W ∩ O) = (Z ∩ W) ∩ O := by ext; simp only [mem_inter_iff]; tauto
      exact heq ▸ hsW.inter hO ⟨x, ⟨hxZ, hxW⟩, hxO⟩⟩⟩

private theorem complexAnalyticRegLocus_subset_regLocus_closure_inter {N n' k : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)} (hZ : IsComplexAnalyticSetIn Z U) :
    complexAnalyticRegLocus e k Z U ⊆
      complexAnalyticRegLocus e k (closure (complexAnalyticRegLocus e k Z U) ∩ U) U := by
  set R_k := complexAnalyticRegLocus e k Z U
  set S_k := closure R_k ∩ U
  have hSk_Z : S_k ⊆ Z :=
    (inter_subset_inter_left U (closure_mono (complexAnalyticRegLocus_subset e k Z U))).trans_eq
      hZ.closure_inter_eq
  intro x hxR
  obtain ⟨hxZ, W, hWo, hxW, hWU, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hxR
  have hZW_Rk : Z ∩ W ⊆ R_k := fun y ⟨hyZ, hyW⟩ ↦
    mem_complexAnalyticRegLocus_iff.2 ⟨hyZ, W, hWo, hyW, hWU, hsW⟩
  have heq : S_k ∩ W = Z ∩ W := Subset.antisymm (inter_subset_inter_left W hSk_Z) fun y hy ↦
    ⟨⟨subset_closure (hZW_Rk hy), hWU hy.2⟩, hy.2⟩
  exact mem_complexAnalyticRegLocus_iff.2
    ⟨⟨subset_closure (hZW_Rk ⟨hxZ, hxW⟩), hWU hxW⟩, W, hWo, hxW, hWU, heq ▸ hsW⟩

private theorem glue_pureDim_and_null_sing_of_open_cover {N n' k : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)}
    (hZ : IsComplexAnalyticSetIn Z U)
    (hloc : ∀ x₀ ∈ U, ∃ O, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∧
      let S_O := closure (complexAnalyticRegLocus e k (Z ∩ O) O) ∩ O
      IsPureDimComplexAnalyticSetIn e k S_O O ∧
        IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) (S_O \ complexAnalyticRegLocus e k S_O O)) :
    let S := closure (complexAnalyticRegLocus e k Z U) ∩ U
    IsPureDimComplexAnalyticSetIn e k S U ∧
      IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) (S \ complexAnalyticRegLocus e k S U) := by
  dsimp only
  set R_k := complexAnalyticRegLocus e k Z U
  set S := closure R_k ∩ U
  have hSO_eq {O : Set (Fin N → ℂ)} (hO : IsOpen O) (hOU : O ⊆ U) :
      closure (complexAnalyticRegLocus e k (Z ∩ O) O) ∩ O = S ∩ O := by
    rw [complexAnalyticRegLocus_inter_open e hO hOU, closure_inter_open_eq hO]
    dsimp only [S]; rw [inter_assoc, inter_eq_right.2 hOU]
  have hS_an : IsMComplexAnalyticSetIn (Fin N → ℂ) S U := by
    refine isMComplexAnalyticSetIn_iff.2 ⟨inter_subset_right, fun x₀ hx₀ ↦
      mComplexAnalyticAt_model_iff.2 ?_⟩
    obtain ⟨O, hO, hx₀O, hOU, hpure_O, _⟩ := hloc x₀ hx₀
    have hO_in := hSO_eq hO hOU ▸ (isPureDimComplexAnalyticSetIn_iff.1 hpure_O).1
    have hO_an : ComplexAnalyticAt (S ∩ O) x₀ :=
      mComplexAnalyticAt_model_iff.1 ((isMComplexAnalyticSetIn_iff.1 hO_in).2 x₀ hx₀O)
    exact hO_an.congr (by filter_upwards [hO.mem_nhds hx₀O] with y hyO using by simp [hyO])
  have hS_pure : IsPureDimComplexAnalyticSetIn e k S U :=
    isPureDimComplexAnalyticSetIn_iff.2 ⟨hS_an, inter_subset_left.trans
      (closure_mono (complexAnalyticRegLocus_subset_regLocus_closure_inter e hZ))⟩
  refine ⟨hS_pure, isChartHausdorffNull_of_forall_exists_nhds fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨O, hO, hx₀O, hOU, _, hnull_O⟩ := hloc x₀ hx₀.1.2
  refine ⟨O, hO.mem_nhds hx₀O, ?_⟩
  rw [hSO_eq hO hOU, complexAnalyticRegLocus_inter_open e hO hOU] at hnull_O
  refine IsChartHausdorffNull.mono ?_ hnull_O
  rintro y ⟨⟨hyS, hy_not⟩, hyO⟩
  exact ⟨⟨hyS, hyO⟩, fun hyRO ↦ hy_not hyRO.1⟩

private theorem complexAnalyticRegLocus_image_equiv {n₁ n₂ N k : ℕ}
    (L : (Fin n₁ → ℂ) ≃L[ℂ] Fin n₂ → ℂ) (e : (Fin n₂ → ℂ) ≃L[ℂ] Fin N → ℂ)
    {s U' : Set (Fin n₁ → ℂ)} :
    L '' complexAnalyticRegLocus (L.trans e) k s U' =
      complexAnalyticRegLocus e k (L '' s) (L '' U') := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, hxR, rfl⟩
    obtain ⟨hxs, W', hW'o, hxW', hW'U', hsW'⟩ := mem_complexAnalyticRegLocus_iff.1 hxR
    refine mem_complexAnalyticRegLocus_iff.2
      ⟨mem_image_of_mem L hxs, L '' W', L.toHomeomorph.isOpenMap W' hW'o,
        mem_image_of_mem L hxW', image_mono hW'U', ?_⟩
    rw [← Set.image_inter L.injective, isMAnalyticSubmanifold_model_iff, ← image_comp]
    change IsAnalyticSubmanifold k (⇑(L.trans e) '' (s ∩ W'))
    rwa [isMAnalyticSubmanifold_model_iff] at hsW'
  · intro hyR
    obtain ⟨⟨x, hxs, rfl⟩, W, hWo, hxW, hWU, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hyR
    refine ⟨x, mem_complexAnalyticRegLocus_iff.2 ⟨hxs, L ⁻¹' W, hWo.preimage L.continuous, hxW,
      fun z hz ↦ L.injective.mem_set_image.1 (hWU hz), ?_⟩, rfl⟩
    have himg : L '' (s ∩ L ⁻¹' W) = (L '' s) ∩ W := by
      ext v; refine ⟨?_, ?_⟩
      · rintro ⟨z, ⟨hzs, hzW⟩, rfl⟩; exact ⟨mem_image_of_mem L hzs, hzW⟩
      · rintro ⟨⟨z, hzs, rfl⟩, hzW⟩; exact ⟨z, ⟨hzs, hzW⟩, rfl⟩
    rw [isMAnalyticSubmanifold_model_iff]
    change IsAnalyticSubmanifold k ((e ∘ L) '' (s ∩ L ⁻¹' W))
    rw [image_comp, himg]
    rwa [isMAnalyticSubmanifold_model_iff] at hsW

private theorem transport_pureDim_and_null_sing_equiv {n₁ n₂ N k : ℕ}
    (L : (Fin n₁ → ℂ) ≃L[ℂ] Fin n₂ → ℂ) (e : (Fin n₂ → ℂ) ≃L[ℂ] Fin N → ℂ)
    {Z' U' : Set (Fin n₁ → ℂ)} {Z₂ O : Set (Fin n₂ → ℂ)}
    (hUO : L '' U' = O) (hZ₂ : L '' Z' = Z₂)
    (hpure' : IsPureDimComplexAnalyticSetIn (L.trans e) k
      (closure (complexAnalyticRegLocus (L.trans e) k Z' U') ∩ U') U')
    (hnull' : IsChartHausdorffNull (Fin n₁ → ℂ) (2 * (k : ℝ))
      ((closure (complexAnalyticRegLocus (L.trans e) k Z' U') ∩ U') \
        complexAnalyticRegLocus (L.trans e) k
          (closure (complexAnalyticRegLocus (L.trans e) k Z' U') ∩ U') U')) :
    let S_O := closure (complexAnalyticRegLocus e k Z₂ O) ∩ O
    IsPureDimComplexAnalyticSetIn e k S_O O ∧
      IsChartHausdorffNull (Fin n₂ → ℂ) (2 * (k : ℝ))
        (S_O \ complexAnalyticRegLocus e k S_O O) := by
  dsimp only
  set S' := closure (complexAnalyticRegLocus (L.trans e) k Z' U') ∩ U'
  set S_O := closure (complexAnalyticRegLocus e k Z₂ O) ∩ O
  have hcl_img : L '' closure (complexAnalyticRegLocus (L.trans e) k Z' U') =
      closure (L '' complexAnalyticRegLocus (L.trans e) k Z' U') :=
    L.toHomeomorph.image_closure _
  have hS_img : L '' S' = S_O := by
    dsimp only [S', S_O]
    rw [Set.image_inter L.injective, hcl_img, complexAnalyticRegLocus_image_equiv, hZ₂, hUO]
  have hSO_an : IsMComplexAnalyticSetIn (Fin n₂ → ℂ) S_O O := by
    refine isMComplexAnalyticSetIn_iff.2
      ⟨inter_subset_right, fun y hyO ↦ mComplexAnalyticAt_model_iff.2 ?_⟩
    have hy' : L.symm y ∈ U' := L.injective.mem_set_image.1 (by simpa [hUO] using hyO)
    have han' : ComplexAnalyticAt S' (L.symm y) := mComplexAnalyticAt_model_iff.1 <|
      (isMComplexAnalyticSetIn_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hpure').1).2 _ hy'
    have hpre : L.symm ⁻¹' S' = S_O := by
      rw [← hS_img]; ext v
      exact ⟨fun h ↦ ⟨L.symm v, h, L.apply_symm_apply v⟩,
        fun ⟨x, hx, hxv⟩ ↦ by subst hxv; simpa using hx⟩
    exact hpre ▸ han'.preimage (L.symm.analyticAt y)
  have hSO_dense : S_O ⊆ closure (complexAnalyticRegLocus e k S_O O) := by
    rw [← hS_img, ← hUO, ← complexAnalyticRegLocus_image_equiv L e]
    exact (image_mono (isPureDimComplexAnalyticSetIn_iff.1 hpure').2).trans_eq
      (L.toHomeomorph.image_closure _)
  refine ⟨isPureDimComplexAnalyticSetIn_iff.2 ⟨hSO_an, hSO_dense⟩, ?_⟩
  have hsdiff : S_O \ complexAnalyticRegLocus e k S_O O =
      L '' (S' \ complexAnalyticRegLocus (L.trans e) k S' U') := by
    rw [Set.image_sdiff L.injective, hS_img, complexAnalyticRegLocus_image_equiv, hS_img, hUO]
  rw [hsdiff]
  exact isChartHausdorffNull_image_equiv L (by positivity) hnull'

/-! ### 3. Pure-dimensional stratum decomposition via Bishop's extension theorem -/

/-- **Residual pure-dimensional difference closure.** If `T` is a pure `k`-dimensional
complex-analytic subset of an open set `U ⊆ Fin N → ℂ` whose singular locus
`T \ complexAnalyticRegLocus e k T U` is chart `2k`-Hausdorff null, and `B` is any complex-analytic
subset of `U`, then `closure (T \ B) ∩ U` is also a pure `k`-dimensional complex-analytic subset of
`U` with chart `2k`-Hausdorff null singular locus. -/
@[megatheorem_corollary]
theorem isPureDimComplexAnalyticSetIn_closure_sdiff_of_null_sing {N n' k : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {T B U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hT : IsPureDimComplexAnalyticSetIn e k T U)
    (hsing : IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ))
      (T \ complexAnalyticRegLocus e k T U))
    (hB : IsComplexAnalyticSetIn B U) :
    let S := closure (T \ B) ∩ U
    IsPureDimComplexAnalyticSetIn e k S U ∧
      IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) (S \ complexAnalyticRegLocus e k S U) := by
  classical
  dsimp only
  let B_obs := T ∩ B
  let A := T \ B
  have hT_an : IsMComplexAnalyticSetIn (Fin N → ℂ) T U :=
    (isPureDimComplexAnalyticSetIn_iff.1 hT).1
  have hTU : T ⊆ U := (isMComplexAnalyticSetIn_iff.1 hT_an).1
  have hB_obs : IsMComplexAnalyticSetIn (Fin N → ℂ) B_obs U :=
    hT_an.inter (isMComplexAnalyticSetIn_model_iff.2 hB)
  have hU_sdiff : IsOpen (U \ B_obs) := hB_obs.isOpen_sdiff hU
  have hA_eq : T ∩ (U \ B_obs) = A := by
    ext x; simp only [A, B_obs, mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxT, _, hxnot⟩ ↦ ⟨hxT, fun hxB ↦ hxnot ⟨hxT, hxB⟩⟩,
      fun ⟨hxT, hxnot⟩ ↦ ⟨hxT, hTU hxT, fun ⟨_, hxB⟩ ↦ hxnot hxB⟩⟩
  have hA_pure : IsPureDimComplexAnalyticSetIn e k A (U \ B_obs) := by
    simpa only [hA_eq, inter_eq_right.2 sdiff_subset] using hT.inter_open hU_sdiff
  let R_T := complexAnalyticRegLocus e k T U
  let K := closure A ∩ B_obs ∩ U
  have hK_reg_null : IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) (K ∩ R_T) := by
    refine isChartHausdorffNull_of_forall_exists_nhds fun p ⟨⟨⟨hp_cl, hpT, hpB⟩, hpU⟩, hpR⟩ ↦ ?_
    obtain ⟨_, W, hWo, hpW, _, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hpR
    have hsW' : IsAnalyticSubmanifold k (T ∩ W) := by
      rwa [isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _),
        isMAnalyticSubmanifold_model_refl_iff] at hsW
    obtain ⟨W_B, hWBo, hpWB, r_B, f, hf_an, hBW_eq⟩ :=
      ((isComplexAnalyticSetIn_iff.1 hB).2 p hpU).exists_isOpen
    obtain ⟨χ, hpχ, hχ⟩ := hsW'.exists_isAnalyticChart p ⟨hpT, hpW⟩
    let W₀ := W ∩ W_B ∩ χ.source
    have hpW₀ : p ∈ W₀ := ⟨⟨hpW, hpWB⟩, hpχ⟩
    have hW₀o : IsOpen W₀ := (hWo.inter hWBo).inter χ.open_source
    let u₀ : Fin k → ℂ := firstCoords ℂ N k (χ p)
    let Ψ : (Fin k → ℂ) → Fin N → ℂ := fun u ↦ χ.symm (firstCoords ℂ k N u)
    have hΨu₀ : Ψ u₀ = p := hχ.symm_firstCoords_firstCoords_apply hpχ ⟨hpT, hpW⟩
    have hnhds : (firstCoords ℂ k N ⁻¹' χ.target) ∩ (Ψ ⁻¹' W₀) ∈ 𝓝 u₀ :=
      inter_mem ((firstCoords ℂ k N).continuous.continuousAt.preimage_mem_nhds
        (χ.open_target.mem_nhds <| by
          rw [hχ.firstCoords_firstCoords_apply hpχ ⟨hpT, hpW⟩]; exact χ.map_source hpχ))
        ((hχ.analyticAt_symm_firstCoords hpχ ⟨hpT, hpW⟩).continuousAt.preimage_mem_nhds
          (hW₀o.mem_nhds (by change Ψ u₀ ∈ W₀; rwa [hΨu₀])))
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let D := ball u₀ ρ
    let π_k : (Fin N → ℂ) → Fin k → ℂ := fun y ↦ firstCoords ℂ N k (χ y)
    let Op := W₀ ∩ π_k ⁻¹' D
    have hOp_open : IsOpen Op :=
      (ContinuousOn.comp (firstCoords ℂ N k).continuous.continuousOn
        (χ.continuousOn.mono inter_subset_right) (mapsTo_univ _ _)).isOpen_inter_preimage
        hW₀o isOpen_ball
    have hpOp : p ∈ Op := ⟨hpW₀, mem_ball_self hρ⟩
    have hΨ_an : AnalyticOnNhd ℂ Ψ D := fun u hu ↦
      (hχ.analyticOnNhd_symm _ (hball hu).1).comp ((firstCoords ℂ k N).analyticAt u)
    have hsurj : ∀ q ∈ T ∩ Op, ∃ u ∈ D, Ψ u = q := fun q ⟨hqT, ⟨⟨hqW, _⟩, hqχ⟩, hqD⟩ ↦
      ⟨π_k q, hqD, hχ.symm_firstCoords_firstCoords_apply hqχ ⟨hqT, hqW⟩⟩
    obtain ⟨q₀, hq₀Op, hq₀T, hq₀nB⟩ := _root_.mem_closure_iff.1 hp_cl Op hOp_open hpOp
    obtain ⟨u₁, hu₁D, rfl⟩ := hsurj q₀ ⟨hq₀T, hq₀Op⟩
    have hΨu₁_WB : Ψ u₁ ∈ W_B := hq₀Op.1.1.2
    have hex_i : ∃ i₀ : Fin r_B, f i₀ (Ψ u₁) ≠ 0 := by
      by_contra! hall
      have hmem : Ψ u₁ ∈ B ∩ W_B := hBW_eq.symm ▸ ⟨hall, hΨu₁_WB⟩
      exact hq₀nB hmem.1
    obtain ⟨i₀, hfi₀⟩ := hex_i
    let g : (Fin k → ℂ) → ℂ := fun u ↦ f i₀ (Ψ u)
    have hg_an : AnalyticOnNhd ℂ g D := fun u hu ↦
      (hf_an i₀ (Ψ u) (hball hu).2.1.2).comp (hΨ_an u hu)
    have hg_null :=
      PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.hausdorffMeasure_setOf_eq_zero isOpen_ball
        (convex_ball u₀ ρ).isPreconnected hg_an ⟨u₁, hu₁D, hfi₀⟩
    have hΨ_diff : DifferentiableOn ℝ Ψ D :=
      (((hΨ_an.restrictScalars (𝕜 := ℝ)).contDiffOn isOpen_ball.uniqueDiffOn).of_le
        le_top).differentiableOn one_ne_zero
    have hsub_img : (K ∩ R_T) ∩ Op ⊆ Ψ '' {u ∈ D | g u = 0} := by
      rintro y ⟨⟨⟨⟨_, hyT, hyB⟩, _⟩, _⟩, hyOp⟩
      obtain ⟨u, huD, rfl⟩ := hsurj y ⟨hyT, hyOp⟩
      have hyBW : Ψ u ∈ {z | ∀ i, f i z = 0} ∩ W_B := hBW_eq ▸ ⟨hyB, hyOp.1.1.2⟩
      exact ⟨u, ⟨huD, hyBW.1 i₀⟩, rfl⟩
    refine ⟨Op, hOp_open.mem_nhds hpOp, ?_⟩
    rw [isChartHausdorffNull_model_iff]
    exact measure_mono_null hsub_img
      ((hΨ_diff.mono (s := {u ∈ D | g u = 0}) fun _ hu ↦ hu.1).hausdorffMeasure_image_eq_zero
        (by positivity) hg_null)
  have hK_null : IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) K :=
    (hsing.union hK_reg_null).mono fun y hyK ↦
      if hyR : y ∈ R_T then Or.inr ⟨hyK, hyR⟩ else Or.inl ⟨hyK.1.2.1, hyR⟩
  have hS_pure := bishop_isPureDimComplexAnalyticSetIn_closure_inter e hU hB_obs hA_pure hK_null
  set S := closure A ∩ U
  have hRT_sub : R_T \ B ⊆ complexAnalyticRegLocus e k S U := by
    rintro x ⟨hxR, hxnB⟩
    obtain ⟨hxT, W, hWo, hxW, hWU, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hxR
    have hUB_open : IsOpen (U \ B) := hB.isOpen_sdiff hU
    let W' := W ∩ (U \ B)
    have hxW' : x ∈ W' := ⟨hxW, hTU hxT, hxnB⟩
    have heq : S ∩ W' = (T ∩ W) ∩ (U \ B) := by
      have hW'_sub : W' ⊆ U \ B_obs := fun z ⟨_, hzU, hznB⟩ ↦ ⟨hzU, fun ⟨_, hzB⟩ ↦ hznB hzB⟩
      have hcl_A : closure A ∩ (U \ B_obs) = A :=
        (isPureDimComplexAnalyticSetIn_iff.1 hA_pure).1.closure_inter_eq
      calc S ∩ W' = closure A ∩ W' := by
            dsimp only [S]; rw [inter_assoc, inter_eq_right.2 (inter_subset_left.trans hWU)]
        _ = (closure A ∩ (U \ B_obs)) ∩ W' := by rw [inter_assoc, inter_eq_right.2 hW'_sub]
        _ = A ∩ W' := by rw [hcl_A]
        _ = (T ∩ W) ∩ (U \ B) := by
            ext z; simp only [A, W', mem_inter_iff, Set.mem_sdiff]; tauto
    exact mem_complexAnalyticRegLocus_iff.2 ⟨⟨subset_closure ⟨hxT, hxnB⟩, hTU hxT⟩, W',
      hWo.inter hUB_open, hxW', inter_subset_left.trans hWU,
      heq ▸ hsW.inter hUB_open ⟨x, ⟨hxT, hxW⟩, hTU hxT, hxnB⟩⟩
  have hsdiff_sub : S \ complexAnalyticRegLocus e k S U ⊆ (T \ R_T) ∪ K := by
    rintro y ⟨hyS, hynreg⟩
    have hyT : y ∈ T :=
      ((inter_subset_inter_left U (closure_mono sdiff_subset)).trans_eq hT_an.closure_inter_eq) hyS
    by_cases hyB : y ∈ B
    · exact Or.inr ⟨⟨hyS.1, hyT, hyB⟩, hyS.2⟩
    · exact Or.inl ⟨hyT, fun hyR ↦ hynreg (hRT_sub ⟨hyR, hyB⟩)⟩
  exact ⟨hS_pure, (hsing.union hK_null).mono hsdiff_sub⟩

/-- Every bounded Weierstrass analytic set `Z` in `Cyl = weierstrassCylinder c m B w₀ R` has pure
`k`-dimensional regular-locus closures `closure (complexAnalyticRegLocus e k Z Cyl) ∩ Cyl` with
chart `2k`-Hausdorff null singular loci for all `k : ℕ`. -/
@[megatheorem_corollary]
theorem IsWeierstrassBounded.isPureDimComplexAnalyticSetIn_closure_regLocus {c m N k : ℕ}
    (e : (Fin (c + m) → ℂ) ≃L[ℂ] Fin N → ℂ) {Z : Set (Fin (c + m) → ℂ)}
    {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ} {R : Fin c → ℝ}
    (hZ : IsWeierstrassBounded c m Z B w₀ R) :
    let Cyl := weierstrassCylinder c m B w₀ R
    let S := closure (complexAnalyticRegLocus e k Z Cyl) ∩ Cyl
    IsPureDimComplexAnalyticSetIn e k S Cyl ∧
      IsChartHausdorffNull (Fin (c + m) → ℂ) (2 * (k : ℝ))
        (S \ complexAnalyticRegLocus e k S Cyl) := by
  dsimp only
  let Cyl := weierstrassCylinder c m B w₀ R
  have hCyl_open : IsOpen Cyl := isOpen_weierstrassCylinder hZ.isOpen_base
  by_cases hmk : m < k
  · rw [hZ.complexAnalyticRegLocus_eq_empty_of_gt e hmk, closure_empty, empty_inter]
    exact ⟨isPureDimComplexAnalyticSetIn_empty e k Cyl, by simp⟩
  have hstep {c' m' N' : ℕ} (e' : (Fin (c' + (m' + 1)) → ℂ) ≃L[ℂ] Fin N' → ℂ)
      {Z₁ : Set (Fin (c' + (m' + 1)) → ℂ)} {B₁ : Set (Fin (m' + 1) → ℂ)}
      {w₁ : Fin c' → ℂ} {R₁ : Fin c' → ℝ} (hZ₁ : IsWeierstrassBounded c' (m' + 1) Z₁ B₁ w₁ R₁)
      (hm' : m' < m) {x₀ : Fin (c' + (m' + 1)) → ℂ}
      (hx₀ : x₀ ∈ weierstrassCylinder c' (m' + 1) B₁ w₁ R₁)
      (hnot : baseCoords c' (m' + 1) x₀ ∉ interior (baseCoords c' (m' + 1) '' Z₁)) :
      ∃ O, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ weierstrassCylinder c' (m' + 1) B₁ w₁ R₁ ∧
        let S_O := closure (complexAnalyticRegLocus e' k (Z₁ ∩ O) O) ∩ O
        IsPureDimComplexAnalyticSetIn e' k S_O O ∧
          IsChartHausdorffNull (Fin (c' + (m' + 1)) → ℂ) (2 * (k : ℝ))
            (S_O \ complexAnalyticRegLocus e' k S_O O) := by
    obtain ⟨L_base, U₀, B', w₀', R', hU₀_open, hu₀U₀, _, hcyl_eq, hZ'⟩ :=
      hZ₁.exists_step_of_notMem_interior (mem_weierstrassCylinder.1 hx₀).1 hnot
    let L := liftBaseEquiv c' m' L_base
    let Cyl₁ := weierstrassCylinder c' (m' + 1) B₁ w₁ R₁
    let O := Cyl₁ ∩ {v | baseCoords c' (m' + 1) v ∈ U₀}
    have hO_open : IsOpen O := (isOpen_weierstrassCylinder hZ₁.isOpen_base).inter
      (hU₀_open.preimage (continuous_baseCoords c' (m' + 1)))
    have hZ_eq : Z₁ ∩ O = Z₁ ∩ {v | baseCoords c' (m' + 1) v ∈ U₀} := by
      ext v; exact ⟨fun ⟨hvZ, _, hvU₀⟩ ↦ ⟨hvZ, hvU₀⟩,
        fun ⟨hvZ, hvU₀⟩ ↦ ⟨hvZ, hZ₁.subset_weierstrassCylinder hvZ, hvU₀⟩⟩
    obtain ⟨hpure', hnull'⟩ := hZ'.isPureDimComplexAnalyticSetIn_closure_regLocus (k := k)
      (L.trans e')
    refine ⟨O, hO_open, ⟨hx₀, hu₀U₀⟩, inter_subset_left, ?_⟩
    exact transport_pureDim_and_null_sing_equiv L e' hcyl_eq
      (by rw [hZ_eq]; exact image_preimage_eq _ L.surjective) hpure' hnull'
  refine glue_pureDim_and_null_sing_of_open_cover e hZ.isComplexAnalyticSetIn
    fun x₀ hx₀ ↦ ?_
  by_cases hu₀_int : baseCoords c m x₀ ∈ interior (baseCoords c m '' Z)
  · obtain ⟨ρ, Δ, hρ, hB₀_B, _, hΔ_an, hΔ_nz, hreg⟩ :=
      hZ.exists_open_base_smooth_sheet_discriminant hu₀_int
    let B₀ := ball (baseCoords c m x₀) ρ
    let O := weierstrassCylinder c m B₀ w₀ R
    have hO_open : IsOpen O := isOpen_weierstrassCylinder isOpen_ball
    have hx₀O : x₀ ∈ O :=
      mem_weierstrassCylinder.2 ⟨mem_ball_self hρ, (mem_weierstrassCylinder.1 hx₀).2⟩
    have hO_sub : O ⊆ Cyl := fun _ hv ↦
      let hv' := mem_weierstrassCylinder.1 hv
      mem_weierstrassCylinder.2 ⟨hB₀_B hv'.1, hv'.2⟩
    refine ⟨O, hO_open, hx₀O, hO_sub, ?_⟩
    dsimp only
    let Z₀ := Z ∩ O
    have hZ₀_eq : Z₀ = Z ∩ {v | baseCoords c m v ∈ B₀} := by
      ext v; exact ⟨fun ⟨hvZ, hvO⟩ ↦ ⟨hvZ, (mem_weierstrassCylinder.1 hvO).1⟩,
        fun ⟨hvZ, hvB₀⟩ ↦ ⟨hvZ, mem_weierstrassCylinder.2
          ⟨hvB₀, (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hvZ)).2⟩⟩⟩
    have hZ₀_wb : IsWeierstrassBounded c m Z₀ B₀ w₀ R := hZ₀_eq ▸ hZ.mono_base isOpen_ball hB₀_B
    let Z_H := Z₀ ∩ {v | Δ (baseCoords c m v) = 0}
    have hZH_wb : IsWeierstrassBounded c m Z_H B₀ w₀ R := hZ₀_wb.inter_eq_zero_base hΔ_an
    have hZH_an : IsMComplexAnalyticSetIn (Fin (c + m) → ℂ) Z_H O :=
      isMComplexAnalyticSetIn_model_iff.2 hZH_wb.isComplexAnalyticSetIn
    have hZH_null : IsChartHausdorffNull (Fin (c + m) → ℂ) (2 * (m : ℝ)) Z_H := by
      cases m with
      | zero =>
        obtain ⟨u₁, _, hΔu₁⟩ := hΔ_nz
        have hempty : Z_H = ∅ := eq_empty_of_forall_notMem fun v ⟨_, h0⟩ ↦
          hΔu₁ (Subsingleton.elim u₁ (baseCoords c 0 v) ▸ h0)
        exact hempty ▸ isChartHausdorffNull_empty
      | succ m' =>
        refine isChartHausdorffNull_of_forall_exists_nhds fun y hy ↦ ?_
        obtain ⟨L_base, U₀, B', w₀', R', hU₀_open, hyU₀, _, _, hZ'⟩ :=
          hZH_wb.exists_step_of_notMem_interior (hZH_wb.baseCoords_mem hy)
            (notMem_interior_image_eq_zero_base (Z := Z₀) isOpen_ball
              (convex_ball _ ρ).isPreconnected hΔ_an hΔ_nz
              (fun _ hv ↦ (mem_weierstrassCylinder.1 hv.2).1) _)
        let L := liftBaseEquiv c m' L_base
        let Oy := {v : Fin (c + (m' + 1)) → ℂ | baseCoords c (m' + 1) v ∈ U₀}
        have hnull' := hZ'.isChartHausdorffNull_of_lt (d := 2 * ((m' + 1 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : 2 * m' < 2 * (m' + 1)))
        exact ⟨Oy, (hU₀_open.preimage (continuous_baseCoords c (m' + 1))).mem_nhds hyU₀,
          (image_preimage_eq (Z_H ∩ Oy) L.surjective).symm ▸
            isChartHausdorffNull_image_equiv L (by positivity) hnull'⟩
    let A_m := Z₀ \ Z_H
    have hAm_eq : A_m = {v ∈ Z | baseCoords c m v ∈ B₀ ∧ Δ (baseCoords c m v) ≠ 0} := by
      ext v; simp only [A_m, Z_H, Z₀, O, Set.mem_sdiff, mem_inter_iff, mem_weierstrassCylinder,
        mem_ofPred_eq]
      exact ⟨fun ⟨⟨hvZ, hvB₀, _⟩, hnot⟩ ↦ ⟨hvZ, hvB₀, fun h0 ↦
        hnot ⟨⟨hvZ, hvB₀, (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hvZ)).2⟩,
          h0⟩⟩,
        fun ⟨hvZ, hvB₀, hnz⟩ ↦
          ⟨⟨hvZ, hvB₀, (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hvZ)).2⟩,
            fun ⟨_, h0⟩ ↦ hnz h0⟩⟩
    have hAm_subm : IsMAnalyticSubmanifold 𝓘(ℂ, Fin (c + m) → ℂ) e m A_m :=
      (isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _)).2
        (isMAnalyticSubmanifold_model_refl_iff.2 (hAm_eq ▸ hreg))
    have hO_ZH_open : IsOpen (O \ Z_H) := hZH_an.isOpen_sdiff hO_open
    have hAm_cl : closure A_m ∩ (O \ Z_H) = A_m := Subset.antisymm
      (fun v ⟨hvcl, hvO, hvnZH⟩ ↦ ⟨hZ₀_wb.isComplexAnalyticSetIn.closure_inter_eq ▸
        ⟨closure_mono sdiff_subset hvcl, hvO⟩, hvnZH⟩)
      (subset_inter subset_closure fun v ⟨hvZ₀, hvn⟩ ↦ ⟨hvZ₀.2, hvn⟩)
    have hAm_pure : IsPureDimComplexAnalyticSetIn e m A_m (O \ Z_H) :=
      PaperLib.Geometry.Complex.Analytic.IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn
        hAm_subm hO_ZH_open (fun _ ⟨hvZ₀, hvn⟩ ↦ ⟨hvZ₀.2, hvn⟩) hAm_cl
    let S_m0 := closure A_m ∩ O
    have hSm0_pure : IsPureDimComplexAnalyticSetIn e m S_m0 O :=
      bishop_isPureDimComplexAnalyticSetIn_closure_inter e hO_open hZH_an hAm_pure
        (hZH_null.mono fun _ hv ↦ hv.1.2)
    rcases eq_or_lt_of_le (not_lt.1 hmk) with rfl | hkm
    · have hRm_eq : S_m0 = closure (complexAnalyticRegLocus e k Z₀ O) ∩ O := by
        refine Subset.antisymm (inter_subset_inter_left O (closure_mono ?_))
          (inter_subset_inter_left O (closure_minimal ?_ isClosed_closure))
        · rw [hAm_eq]; exact hZ.subset_complexAnalyticRegLocus_of_smooth_sheet e hΔ_an hreg
        · intro y hy_reg; by_contra hy_ncl
          obtain ⟨hyZ₀, W, hWo, hyW, _, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hy_reg
          have hsW' : IsAnalyticSubmanifold k ((Z₀ ∩ W) ∩ (closure A_m)ᶜ) := by
            have hs1 : IsAnalyticSubmanifold k (Z₀ ∩ W) := by
              rwa [isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _),
                isMAnalyticSubmanifold_model_refl_iff] at hsW
            exact isMAnalyticSubmanifold_model_refl_iff.1 <|
              (isMAnalyticSubmanifold_model_refl_iff.2 hs1).inter isClosed_closure.isOpen_compl
                ⟨y, ⟨hyZ₀, hyW⟩, hy_ncl⟩
          have hsub_ZH : (Z₀ ∩ W) ∩ (closure A_m)ᶜ ⊆ Z_H := fun z ⟨⟨hzZ₀, _⟩, hzncl⟩ ↦
            by_contra fun hznZH ↦ hzncl (subset_closure ⟨hzZ₀, hznZH⟩)
          exact hausdorffMeasure_ne_zero_of_isAnalyticSubmanifold hsW' ⟨y, ⟨hyZ₀, hyW⟩, hy_ncl⟩
            (isChartHausdorffNull_model_iff.1 (hZH_null.mono hsub_ZH))
      have hAm_in_reg : A_m ⊆ complexAnalyticRegLocus e k S_m0 O := by
        intro v hvAm
        have hvO : v ∈ O \ Z_H := ⟨hvAm.1.2, hvAm.2⟩
        have heq : S_m0 ∩ (O \ Z_H) = A_m := by
          calc S_m0 ∩ (O \ Z_H) = closure A_m ∩ (O \ Z_H) := by
                dsimp only [S_m0]; rw [inter_assoc, inter_eq_right.2 sdiff_subset]
            _ = A_m := hAm_cl
        exact mem_complexAnalyticRegLocus_iff.2 ⟨⟨subset_closure hvAm, hvAm.1.2⟩, O \ Z_H,
          hO_ZH_open, hvO, sdiff_subset, heq ▸ hAm_subm⟩
      have hSm0_sing : IsChartHausdorffNull (Fin (c + k) → ℂ) (2 * (k : ℝ))
          (S_m0 \ complexAnalyticRegLocus e k S_m0 O) := by
        refine hZH_null.mono fun y ⟨hySm, hynreg⟩ ↦ ?_
        have hyZ₀ : y ∈ Z₀ :=
          ((inter_subset_inter_left O (closure_mono sdiff_subset)).trans_eq
            hZ₀_wb.isComplexAnalyticSetIn.closure_inter_eq) hySm
        exact by_contra fun hynZH ↦ hynreg (hAm_in_reg ⟨hyZ₀, hynZH⟩)
      rw [← hRm_eq]
      exact ⟨hSm0_pure, hSm0_sing⟩
    · cases m with
      | zero => omega
      | succ m' =>
        obtain ⟨hTk_pure, hTk_sing⟩ := glue_pureDim_and_null_sing_of_open_cover e
          hZH_wb.isComplexAnalyticSetIn fun y hyO ↦
            hstep e hZH_wb (Nat.lt_succ_self m') hyO
              (notMem_interior_image_eq_zero_base (Z := Z₀) isOpen_ball
                (convex_ball _ ρ).isPreconnected hΔ_an hΔ_nz
                (fun _ hv ↦ (mem_weierstrassCylinder.1 hv.2).1) _)
        set T_k := closure (complexAnalyticRegLocus e k Z_H O) ∩ O
        have hSm0_an : IsMComplexAnalyticSetIn (Fin (c + (m' + 1)) → ℂ) S_m0 O :=
          (isPureDimComplexAnalyticSetIn_iff.1 hSm0_pure).1
        obtain ⟨hSk_pure, hSk_sing⟩ := isPureDimComplexAnalyticSetIn_closure_sdiff_of_null_sing e
          hO_open hTk_pure hTk_sing (isMComplexAnalyticSetIn_model_iff.1 hSm0_an)
        let U_rem := O \ S_m0
        have hU_rem_open : IsOpen U_rem := hSm0_an.isOpen_sdiff hO_open
        have hRk_sub_rem : complexAnalyticRegLocus e k Z₀ O ⊆ U_rem := by
          intro y hyR
          obtain ⟨hyZ₀, W, hWo, hyW, _, hsW⟩ := mem_complexAnalyticRegLocus_iff.1 hyR
          refine ⟨hyZ₀.2, fun ⟨hycl, _⟩ ↦ ?_⟩
          obtain ⟨z, hzW, hzAm⟩ := _root_.mem_closure_iff.1 hycl W hWo hyW
          have hsub_k : IsAnalyticSubmanifold k ((Z₀ ∩ W) ∩ (O \ Z_H)) := by
            have hs1 : IsAnalyticSubmanifold k (Z₀ ∩ W) := by
              rwa [isMAnalyticSubmanifold_iff_of_continuousLinearEquiv e (.refl ℂ _),
                isMAnalyticSubmanifold_model_refl_iff] at hsW
            exact isMAnalyticSubmanifold_model_refl_iff.1 <|
              (isMAnalyticSubmanifold_model_refl_iff.2 hs1).inter hO_ZH_open
                ⟨z, ⟨hzAm.1, hzW⟩, hzAm.1.2, hzAm.2⟩
          have hsub_m : IsAnalyticSubmanifold (m' + 1) ((Z₀ ∩ W) ∩ (O \ Z_H)) := by
            have heq : (Z₀ ∩ W) ∩ (O \ Z_H) = A_m ∩ W := by
              ext w; simp only [A_m, mem_inter_iff, Set.mem_sdiff]
              exact ⟨fun ⟨⟨hwZ₀, hwW⟩, _, hwnZH⟩ ↦ ⟨⟨hwZ₀, hwnZH⟩, hwW⟩,
                fun ⟨⟨hwZ₀, hwnZH⟩, hwW⟩ ↦ ⟨⟨hwZ₀, hwW⟩, hwZ₀.2, hwnZH⟩⟩
            rw [heq, hAm_eq]
            exact isMAnalyticSubmanifold_model_refl_iff.1 <|
              (isMAnalyticSubmanifold_model_refl_iff.2 hreg).inter hWo
                ⟨z, hAm_eq ▸ hzAm, hzW⟩
          exact hkm.ne (eq_of_isAnalyticSubmanifold_nonempty hsub_k hsub_m
            ⟨z, ⟨hzAm.1, hzW⟩, hzAm.1.2, hzAm.2⟩)
        have hZ₀_rem : Z₀ ∩ U_rem = Z_H ∩ U_rem := by
          ext v; simp only [U_rem, S_m0, mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨hvZ₀, hvO, hvnSm⟩ ↦ ⟨⟨hvZ₀, by_contra fun hnz ↦
            hvnSm ⟨subset_closure ⟨hvZ₀, fun ⟨_, h0⟩ ↦ hnz h0⟩, hvO⟩⟩, hvO, hvnSm⟩,
            fun ⟨hvZH, hvrem⟩ ↦ ⟨hvZH.1, hvrem⟩⟩
        have hRk_eq : complexAnalyticRegLocus e k Z₀ O =
            complexAnalyticRegLocus e k Z_H O ∩ U_rem := by
          calc complexAnalyticRegLocus e k Z₀ O
              = complexAnalyticRegLocus e k Z₀ O ∩ U_rem :=
                (inter_eq_left.2 hRk_sub_rem).symm
            _ = complexAnalyticRegLocus e k (Z₀ ∩ U_rem) U_rem :=
                (complexAnalyticRegLocus_inter_open e hU_rem_open sdiff_subset).symm
            _ = complexAnalyticRegLocus e k (Z_H ∩ U_rem) U_rem := by rw [hZ₀_rem]
            _ = complexAnalyticRegLocus e k Z_H O ∩ U_rem :=
                complexAnalyticRegLocus_inter_open e hU_rem_open sdiff_subset
        have hTk_sdiff_eq : T_k \ S_m0 =
            closure (complexAnalyticRegLocus e k Z_H O) ∩ U_rem := by
          ext v; simp only [T_k, U_rem, mem_inter_iff, Set.mem_sdiff]; tauto
        have hSO_eq : closure (complexAnalyticRegLocus e k Z₀ O) ∩ O =
            closure (T_k \ S_m0) ∩ O := by
          rw [hRk_eq, closure_inter_open_eq_closure_closure_inter hU_rem_open, ← hTk_sdiff_eq]
        rw [hSO_eq]
        exact ⟨hSk_pure, hSk_sing⟩
  · cases m with
    | zero =>
      by_cases hZne : Z.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hZne
        have himg : baseCoords c 0 '' Z = univ :=
          eq_univ_of_forall fun u ↦ ⟨v₀, hv₀, Subsingleton.elim _ u⟩
        exact absurd (by simp [himg]) hu₀_int
      · refine ⟨Cyl, hCyl_open, hx₀, Subset.rfl, ?_⟩
        dsimp only
        rw [not_nonempty_iff_eq_empty.1 hZne, empty_inter,
          show complexAnalyticRegLocus e k ∅ Cyl = ∅ from
            Subset.antisymm (complexAnalyticRegLocus_subset e k ∅ Cyl) (empty_subset _),
          closure_empty, empty_inter]
        exact ⟨isPureDimComplexAnalyticSetIn_empty e k Cyl, by simp⟩
    | succ m' => exact hstep e hZ (Nat.lt_succ_self m') hx₀ hu₀_int
termination_by m

/-- **Pure-dimensional stratum theorem in `ℂ^N`.** For every open set `U ⊆ Fin N → ℂ`, every
complex-analytic subset `Z` of `U`, and every `k : ℕ`, the `k`-dimensional regular-locus closure
`closure (complexAnalyticRegLocus e k Z U) ∩ U` is a pure `k`-dimensional complex-analytic subset
of `U`. -/
@[megatheorem_corollary]
theorem isPureDimComplexAnalyticSetIn_closure_regLocus {N n' k : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hZ : IsComplexAnalyticSetIn Z U) :
    IsPureDimComplexAnalyticSetIn e k (closure (complexAnalyticRegLocus e k Z U) ∩ U) U := by
  let L₀ : (Fin (0 + N) → ℂ) ≃L[ℂ] (Fin N → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ proj (Fin.natAdd 0 i))
    (ContinuousLinearMap.pi fun j ↦ proj (Fin.cast (zero_add N) j))
    (fun _ ↦ funext fun _ ↦ by simp) (fun _ ↦ funext fun _ ↦ by simp)
  have hL₀_coe : (L₀ : (Fin (0 + N) → ℂ) → Fin N → ℂ) = baseCoords 0 N :=
    funext fun v ↦ funext fun i ↦ (baseCoords_apply 0 N v i).symm
  have hcyl : L₀ '' weierstrassCylinder 0 N U Fin.elim0 Fin.elim0 = U := by
    ext u; refine ⟨?_, fun hu ↦ ⟨L₀.symm u, mem_weierstrassCylinder.2 ?_, L₀.apply_symm_apply u⟩⟩
    · rintro ⟨v, hv, rfl⟩; simpa only [hL₀_coe] using (mem_weierstrassCylinder.1 hv).1
    · refine ⟨?_, fun q ↦ q.elim0⟩; rw [← hL₀_coe, L₀.apply_symm_apply]; exact hu
  have hZ_img : L₀ '' (baseCoords 0 N ⁻¹' Z) = Z := by
    rw [hL₀_coe]; exact image_baseCoords_preimage_zero Z
  obtain ⟨hpure', hnull'⟩ := (isWeierstrassBounded_zero hU hZ)
    |>.isPureDimComplexAnalyticSetIn_closure_regLocus (k := k) (L₀.trans e)
  exact (transport_pureDim_and_null_sing_equiv L₀ e hcyl hZ_img hpure' hnull').1

/-- For every complex-analytic subset `Z` of an open set `U ⊆ Fin N → ℂ`, the singular locus of the
`k`-dimensional stratum `S = closure (complexAnalyticRegLocus e k Z U) ∩ U` is chart `2k`-Hausdorff
null. -/
@[megatheorem_corollary]
theorem isChartHausdorffNull_sdiff_complexAnalyticRegLocus {N n' k : ℕ}
    (e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ) {Z U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hZ : IsComplexAnalyticSetIn Z U) :
    let S := closure (complexAnalyticRegLocus e k Z U) ∩ U
    IsChartHausdorffNull (Fin N → ℂ) (2 * (k : ℝ)) (S \ complexAnalyticRegLocus e k S U) := by
  let L₀ : (Fin (0 + N) → ℂ) ≃L[ℂ] (Fin N → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ proj (Fin.natAdd 0 i))
    (ContinuousLinearMap.pi fun j ↦ proj (Fin.cast (zero_add N) j))
    (fun _ ↦ funext fun _ ↦ by simp) (fun _ ↦ funext fun _ ↦ by simp)
  have hL₀_coe : (L₀ : (Fin (0 + N) → ℂ) → Fin N → ℂ) = baseCoords 0 N :=
    funext fun v ↦ funext fun i ↦ (baseCoords_apply 0 N v i).symm
  have hcyl : L₀ '' weierstrassCylinder 0 N U Fin.elim0 Fin.elim0 = U := by
    ext u; refine ⟨?_, fun hu ↦ ⟨L₀.symm u, mem_weierstrassCylinder.2 ?_, L₀.apply_symm_apply u⟩⟩
    · rintro ⟨v, hv, rfl⟩; simpa only [hL₀_coe] using (mem_weierstrassCylinder.1 hv).1
    · refine ⟨?_, fun q ↦ q.elim0⟩; rw [← hL₀_coe, L₀.apply_symm_apply]; exact hu
  have hZ_img : L₀ '' (baseCoords 0 N ⁻¹' Z) = Z := by
    rw [hL₀_coe]; exact image_baseCoords_preimage_zero Z
  obtain ⟨hpure', hnull'⟩ := (isWeierstrassBounded_zero hU hZ)
    |>.isPureDimComplexAnalyticSetIn_closure_regLocus (k := k) (L₀.trans e)
  exact (transport_pureDim_and_null_sing_equiv L₀ e hcyl hZ_img hpure' hnull').2

end ComplexAnalytic
