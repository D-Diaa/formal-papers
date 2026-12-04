/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticCoords
public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticSymbol

/-!
# Global Formal `L²`-Adjoint, Elliptic Laplacians, and Local Differential Symbols

Constructs the global formal `L²`-adjoint `formalAdjointOp OV OW D` of a differential operator `D`
between smooth real vector bundles over a compact manifold equipped with a `FixedPtAtlas` and
orthonormal frames `(OV, OW)`, proves `D*` is a differential operator of order `d` with
`σ_{D*}(x, ξ) = (-1)^d σ_D(x, ξ)^*`, defines the positive symmetric elliptic Laplacians
`Δ_V = D* D` and `Δ_W = D D*`, and packages chartwise differential symbol matrices `localCoeffCLM`,
`localOpSymbol`, smooth chart-weight cutoffs `exists_chartWeight_eta_cutoff`, and globally elliptic
Laplacian extensions `exists_elliptic_extension_laplacian`.
-/

public section

noncomputable section

open Bundle Finset Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace LineDeriv Manifold Matrix RealInnerProductSpace SchwartzMap

namespace PaperLib.Geometry.IndexTheory

open TauCeti

/-! ### 3. Global Formal `L²`-Adjoint and Elliptic Laplacians -/

section FormalAdjointSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Smooth compactly supported coordinate function `(γ_i ∘ csymm_i)² * ρ_i` on `CoordinateSpace n`,
extended by `0` outside `ball 0 (A.radius i)`. -/
def chartWeightSq (A : FixedPtAtlas I f U) (i : Fin A.m) :
    C^∞⟮𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)), CoordinateSpace (Module.finrank ℝ E); ℝ⟯ :=
  ⟨fun y ↦ (A.chartWeight i y) ^ 2, ((A.contDiff_chartWeight i).pow 2).contMDiff⟩

omit [T2Space M] in
@[simp]
theorem chartWeightSq_apply (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartWeightSq A i y =
      (ball 0 (A.radius i)).indicator
        (fun z ↦ (A.γ i (A.csymm i z)) ^ 2 * A.density i z) y := by
  change (A.chartWeight i y) ^ 2 = _
  by_cases hy : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hy, A.chartWeight_sq i hy]
  · rw [Set.indicator_of_notMem hy, A.chartWeight_def, Set.indicator_of_notMem hy,
      zero_pow two_ne_zero]

omit [T2Space M] in
theorem tsupport_chartWeightSq_subset_ball (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartWeightSq A i : CoordinateSpace (Module.finrank ℝ E) → ℝ) ⊆
      ball 0 (A.radius i) := by
  refine (closure_mono ?_).trans (A.tsupport_chartWeight_subset i)
  intro y hy
  simp only [Function.mem_support] at hy ⊢
  exact fun h0 ↦ hy (by change (A.chartWeight i y) ^ 2 = 0; rw [h0, zero_pow two_ne_zero])

omit [T2Space M] in
theorem hasCompactSupport_chartWeightSq (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport (chartWeightSq A i : CoordinateSpace (Module.finrank ℝ E) → ℝ) :=
  (isCompact_closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).of_isClosed_subset
    (isClosed_tsupport _) ((tsupport_chartWeightSq_subset_ball A i).trans ball_subset_closedBall)

/-- Smooth function `ρ_i⁻¹` on `ball 0 (2 * A.radius i)` multiplied by the integrated-by-parts
local adjoint coordinate of `D` in chart `i`. -/
def formalAdjointChartCoord (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (a : Fin (Module.finrank ℝ F)) (t : Cₛ^∞⟮I; G, W⟯) :
    CoordinateSpace (Module.finrank ℝ E) → ℝ :=
  fun y ↦ (ball 0 (A.radius i)).indicator (fun z ↦ (A.density i z)⁻¹ *
    ∑ b : Fin (Module.finrank ℝ G), ∑ k ∈ Finset.range (d + 1),
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (-1 : ℝ) ^ k *
          coordMultiDeriv (Module.finrank ℝ E) α
            (chartWeightSq A i * localCoeff OV OW D i b a α *
              chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) z) y

theorem contDiffAt_formalAdjointChartCoord (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (a : Fin (Module.finrank ℝ F)) (t : Cₛ^∞⟮I; G, W⟯)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (formalAdjointChartCoord OV OW D i a t) y := by
  let S : C^∞⟮𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)),
      CoordinateSpace (Module.finrank ℝ E); ℝ⟯ :=
    ∑ b : Fin (Module.finrank ℝ G), ∑ k ∈ Finset.range (d + 1),
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        ((-1 : ℝ) ^ k) •
          coordMultiDeriv (Module.finrank ℝ E) α
            (chartWeightSq A i * localCoeff OV OW D i b a α *
              chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t)
  have hS_eval : ∀ z, S z =
      ∑ b : Fin (Module.finrank ℝ G), ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ k,
          (-1 : ℝ) ^ k *
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartWeightSq A i * localCoeff OV OW D i b a α *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) z := fun z ↦ by
    simp only [S, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  have hts_S : tsupport (S : CoordinateSpace (Module.finrank ℝ E) → ℝ) ⊆ ball 0 (A.radius i) := by
    have hterm : ∀ (b : Fin (Module.finrank ℝ G)) (α : Fin (Module.finrank ℝ E) → ℕ),
        tsupport (coordMultiDeriv (Module.finrank ℝ E) α
          (chartWeightSq A i * localCoeff OV OW D i b a α *
            chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) :
            CoordinateSpace (Module.finrank ℝ E) → ℝ) ⊆ ball 0 (A.radius i) := fun b α ↦ by
      refine (tsupport_coordMultiDeriv_subset α _).trans ?_
      refine (closure_mono ?_).trans (tsupport_chartWeightSq_subset_ball A i)
      intro z hz
      simp only [Function.mem_support] at hz ⊢
      exact fun h0 ↦ hz (by change (chartWeightSq A i z * _) * _ = 0; rw [h0, zero_mul, zero_mul])
    intro z hz
    by_contra hnot
    have hzero : ∀ (b : Fin (Module.finrank ℝ G)) (α : Fin (Module.finrank ℝ E) → ℕ),
        ∀ᶠ w in 𝓝 z,
          coordMultiDeriv (Module.finrank ℝ E) α
            (chartWeightSq A i * localCoeff OV OW D i b a α *
              chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) w = 0 := fun b α ↦
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (hterm b α h)
    have hall : ∀ᶠ w in 𝓝 z, S w = 0 := by
      have h1 : ∀ b, ∀ᶠ w in 𝓝 z, ∑ k ∈ Finset.range (d + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ k, (-1 : ℝ) ^ k *
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartWeightSq A i * localCoeff OV OW D i b a α *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) w = 0 := fun b ↦ by
        have h2 : ∀ k ∈ Finset.range (d + 1), ∀ᶠ w in 𝓝 z,
            ∑ α ∈ Finset.piAntidiag Finset.univ k, (-1 : ℝ) ^ k *
              coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) w = 0 :=
            fun k _ ↦ by
          filter_upwards [(Finset.eventually_all _).mpr fun α _ ↦ hzero b α] with w hw
          refine Finset.sum_eq_zero fun α hα ↦ by rw [hw α hα, mul_zero]
        filter_upwards [(Finset.eventually_all _).mpr h2] with w hw
        exact Finset.sum_eq_zero fun k hk ↦ hw k hk
      filter_upwards [Filter.eventually_all.mpr h1] with w hw
      rw [hS_eval]
      exact Finset.sum_eq_zero fun b _ ↦ hw b
    exact (notMem_tsupport_iff_eventuallyEq.mpr hall) hz
  by_cases hy : y ∈ ball 0 (A.radius i)
  · have hy2 : y ∈ ball 0 (2 * A.radius i) :=
      ball_subset_ball (by have := A.radius_pos i; linarith) hy
    have hev : formalAdjointChartCoord OV OW D i a t =ᶠ[𝓝 y]
        fun z ↦ (A.density i z)⁻¹ * S z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [formalAdjointChartCoord, Set.indicator_of_mem hz, hS_eval]
    have hinv : ContDiffAt ℝ ∞ (fun z ↦ (A.density i z)⁻¹) y :=
      (A.contDiffAt_density hy2).inv (ne_of_gt (A.density_pos hy2))
    exact (hinv.mul (contMDiffAt_iff_contDiffAt.mp (S.contMDiff y))).congr_of_eventuallyEq hev
  · have hnot : y ∉ tsupport (S : CoordinateSpace (Module.finrank ℝ E) → ℝ) :=
      fun h ↦ hy (hts_S h)
    have hev : formalAdjointChartCoord OV OW D i a t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
      rw [formalAdjointChartCoord]
      by_cases hzb : z ∈ ball 0 (A.radius i)
      · rw [Set.indicator_of_mem hzb, ← hS_eval, hz]
        simp
      · rw [Set.indicator_of_notMem hzb]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Chartwise contribution `D_i^* : Cₛ^∞(W) →ₗ Cₛ^∞(V)` supported in `A.dom i`. -/
def formalAdjointChart (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) :
    Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun t :=
    let c : Fin (Module.finrank ℝ F) → M → ℝ :=
      fun a x ↦
        (A.bigDom i).indicator (fun z ↦ formalAdjointChartCoord OV OW D i a t (A.cmap i z)) x
    have hsm : ∀ a, ∀ x ∈ A.bigDom i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c a) x := fun a x hx ↦ by
      have hev : c a =ᶠ[𝓝 x] fun z ↦ formalAdjointChartCoord OV OW D i a t (A.cmap i z) := by
        filter_upwards [(A.isOpen_bigDom i).mem_nhds hx] with z hz
        exact Set.indicator_of_mem hz _
      have h1 := (contDiffAt_formalAdjointChartCoord OV OW D i a t (A.cmap i x)).contMDiffAt
      have h2 := A.cmap_eq i ▸ contMDiffAt_centeredChart I (A.bigDom_subset_source i hx)
      exact (h1.comp x h2).congr_of_eventuallyEq hev
    have hsupp : ∀ a, tsupport (c a) ⊆ A.dom i := fun a ↦ by
      have hzero_at : ∀ x ∉ A.dom i, ∀ᶠ z in 𝓝 x, c a z = 0 := fun x hnot_dom ↦ by
        by_cases hxbig : x ∈ A.bigDom i
        · have hnot_b : A.cmap i x ∉ ball 0 (A.radius i) := fun hb ↦
            hnot_dom (by
              rw [A.dom_eq, ← A.csymm_eq]
              exact ⟨A.cmap i x, hb, A.csymm_cmap (A.bigDom_subset_closedBigDom i hxbig)⟩)
          have hnot_ts : A.cmap i x ∉ tsupport (chartWeightSq A i :
              CoordinateSpace (Module.finrank ℝ E) → ℝ) :=
            fun h ↦ hnot_b (tsupport_chartWeightSq_subset_ball A i h)
          have hcm_cont : ContinuousAt (A.cmap i) x :=
            (A.cmap_eq i ▸
              contMDiffAt_centeredChart I (A.bigDom_subset_source i hxbig)).continuousAt
          filter_upwards [(A.isOpen_bigDom i).mem_nhds hxbig,
            hcm_cont.preimage_mem_nhds
              ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot_ts)] with z hzbig hzw
          dsimp only [c]
          rw [Set.indicator_of_mem hzbig, formalAdjointChartCoord]
          by_cases hzb : A.cmap i z ∈ ball 0 (A.radius i)
          · rw [Set.indicator_of_mem hzb]
            have h0 : ∀ (b : Fin (Module.finrank ℝ G)) (α : Fin (Module.finrank ℝ E) → ℕ),
                coordMultiDeriv (Module.finrank ℝ E) α
                  (chartWeightSq A i * localCoeff OV OW D i b a α *
                    chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t)
                  (A.cmap i z) = 0 := by
              intro b α
              refine image_eq_zero_of_notMem_tsupport ?_
              intro hmem
              have hmem2 := tsupport_coordMultiDeriv_subset α _ hmem
              have hmem3 : A.cmap i z ∈ tsupport (chartWeightSq A i :
                  CoordinateSpace (Module.finrank ℝ E) → ℝ) := by
                refine closure_mono (fun w hw ↦ ?_) hmem2
                simp only [Function.mem_support] at hw ⊢
                exact fun h0 ↦ hw (by
                  change (chartWeightSq A i w * _) * _ = 0
                  rw [h0, zero_mul, zero_mul])
              exact hzw hmem3
            simp [h0]
          · rw [Set.indicator_of_notMem hzb]
        · have hnot_cl : x ∉ centeredChartSymm I (A.center i) ''
              closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i) := fun h ↦ by
            rw [A.bigDom_eq] at hxbig
            exact hxbig (Set.image_mono
              (closedBall_subset_ball (by have := A.radius_pos i; linarith)) h)
          have hcl : IsClosed (centeredChartSymm I (A.center i) ''
              closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)) :=
            (isCompact_centeredChartSymm_image (I := I) (isCompact_closedBall _ _) (fun _ hy ↦
              A.target_subset i _ (closedBall_subset_closedBall
                (by have := A.radius_pos i; linarith) hy))).isClosed
          filter_upwards [hcl.isOpen_compl.mem_nhds hnot_cl] with z hz
          dsimp only [c]
          by_cases hzbig : z ∈ A.bigDom i
          · rw [Set.indicator_of_mem hzbig, formalAdjointChartCoord]
            have hnb : A.cmap i z ∉ ball 0 (A.radius i) := fun hb ↦ by
              apply hz
              rw [← A.csymm_eq]
              exact ⟨A.cmap i z, ball_subset_closedBall hb,
                A.csymm_cmap (A.bigDom_subset_closedBigDom i hzbig)⟩
            rw [Set.indicator_of_notMem hnb]
          · rw [Set.indicator_of_notMem hzbig]
      intro x hx
      by_contra hnot
      exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero_at x hnot)) hx
    ⟨fun x ↦ ∑ a, c a x • OV.frame i x a, OV.contMDiff_section_of_frameCoords hsm hsupp⟩
  map_add' t₁ t₂ := by
    ext x
    change (∑ a, (A.bigDom i).indicator
        (fun z ↦ formalAdjointChartCoord OV OW D i a (t₁ + t₂) (A.cmap i z)) x •
          OV.frame i x a) =
      (∑ a, (A.bigDom i).indicator
        (fun z ↦ formalAdjointChartCoord OV OW D i a t₁ (A.cmap i z)) x • OV.frame i x a) +
      (∑ a, (A.bigDom i).indicator
        (fun z ↦ formalAdjointChartCoord OV OW D i a t₂ (A.cmap i z)) x • OV.frame i x a)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← add_smul]
    congr 1
    by_cases hx : x ∈ A.bigDom i
    · simp only [Set.indicator_of_mem hx, formalAdjointChartCoord]
      by_cases hb : A.cmap i x ∈ ball 0 (A.radius i)
      · simp only [Set.indicator_of_mem hb, map_add, mul_add]
        rw [← mul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← mul_add]
        rfl
      · simp [Set.indicator_of_notMem hb]
    · simp [Set.indicator_of_notMem hx]
  map_smul' r t := by
    ext x
    change (∑ a, (A.bigDom i).indicator
        (fun z ↦ formalAdjointChartCoord OV OW D i a (r • t) (A.cmap i z)) x •
          OV.frame i x a) =
      r • (∑ a, (A.bigDom i).indicator
        (fun z ↦ formalAdjointChartCoord OV OW D i a t (A.cmap i z)) x • OV.frame i x a)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul]
    congr 1
    by_cases hx : x ∈ A.bigDom i
    · simp only [Set.indicator_of_mem hx, formalAdjointChartCoord]
      by_cases hb : A.cmap i x ∈ ball 0 (A.radius i)
      · simp only [Set.indicator_of_mem hb, map_smul, mul_smul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun α _ ↦ ?_
        change _ * (_ * (r * _)) = r * (_ * (_ * _))
        ring
      · simp [Set.indicator_of_notMem hb]
    · simp [Set.indicator_of_notMem hx]

/-- Global formal `L²`-adjoint `D* = ∑_i D_i^* : Cₛ^∞(W) →ₗ Cₛ^∞(V)`. -/
def lefAdj (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  ∑ i : Fin A.m, formalAdjointChart OV OW D i

/-- **Exact global `L²` adjoint identity** for `lefAdj`. -/
theorem atlasIntegral_fiberInner_formalAdjoint (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; G, W⟯) :
    A.atlasIntegral (fun x ↦ OW.fiberInner x (D.1 s x) (t x)) =
      A.atlasIntegral (fun x ↦ OV.fiberInner x (s x) (lefAdj OV OW D t x)) := by
  have hchart : ∀ i : Fin A.m,
      (∫ y in ball 0 (A.radius i),
        ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
          OW.fiberInner (A.csymm i y) (D.1 s (A.csymm i y)) (t (A.csymm i y))) =
      A.atlasIntegral (fun x ↦ OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x)) := by
    intro i
    -- Compute RHS via `atlasIntegral_eq_chart_integral` on chart `i`.
    have hsupp_i : ∀ x ∉ A.bigDom i,
        OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x) = 0 := fun x hx ↦ by
      have h0 : formalAdjointChart OV OW D i t x = 0 := by
        change ∑ a, ((A.bigDom i).indicator _ x) • OV.frame i x a = 0
        simp [Set.indicator_of_notMem hx]
      rw [h0, OV.fiberInner_zero_right]
    have hint_i : IntegrableOn
        (fun z ↦ A.density i z •
          OV.fiberInner (A.csymm i z) (s (A.csymm i z))
            (formalAdjointChart OV OW D i t (A.csymm i z)))
        (ball 0 (2 * A.radius i)) := by
      have hcont : ContinuousOn (fun z ↦ A.density i z •
          OV.fiberInner (A.csymm i z) (s (A.csymm i z))
            (formalAdjointChart OV OW D i t (A.csymm i z)))
          (ball 0 (2 * A.radius i)) := by
        have hcs := A.csymm_eq i ▸
          continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball i hz
        have hρ : ContinuousOn (A.density i) (ball 0 (2 * A.radius i)) := fun z hz ↦
          (A.contDiffAt_density hz).continuousAt.continuousWithinAt
        have hfi := (OV.contMDiff_fiberInner s (formalAdjointChart OV OW D i t)).continuous
          |>.continuousOn.comp hcs (Set.mapsTo_univ _ _)
        exact hρ.smul hfi
      have hzero_out : ∀ z ∈ ball 0 (2 * A.radius i), z ∉ closedBall 0 (A.radius i) →
          A.density i z • OV.fiberInner (A.csymm i z) (s (A.csymm i z))
            (formalAdjointChart OV OW D i t (A.csymm i z)) = 0 := fun z hz hnot ↦ by
        have hnb : z ∉ ball 0 (A.radius i) := fun hb ↦ hnot (ball_subset_closedBall hb)
        have h0 : formalAdjointChart OV OW D i t (A.csymm i z) = 0 := by
          change ∑ a, ((A.bigDom i).indicator
            (fun w ↦ formalAdjointChartCoord OV OW D i a t (A.cmap i w)) (A.csymm i z)) •
            OV.frame i (A.csymm i z) a = 0
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hxbig : A.csymm i z ∈ A.bigDom i := by
            rw [A.bigDom_eq, A.csymm_eq]; exact ⟨z, hz, rfl⟩
          rw [Set.indicator_of_mem hxbig, A.cmap_csymm (ball_subset_closedBall hz),
            formalAdjointChartCoord, Set.indicator_of_notMem hnb, zero_smul]
        rw [h0, OV.fiberInner_zero_right, smul_zero]
      have hcb_sub : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i) ⊆
          ball 0 (2 * A.radius i) :=
        closedBall_subset_ball (by have := A.radius_pos i; linarith)
      have hint_cb :=
        (hcont.mono hcb_sub).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
      rw [← integrable_indicator_iff measurableSet_ball]
      have heq_ind : Set.indicator (ball 0 (2 * A.radius i))
            (fun z ↦ A.density i z • OV.fiberInner (A.csymm i z) (s (A.csymm i z))
              (formalAdjointChart OV OW D i t (A.csymm i z))) =
          Set.indicator (closedBall 0 (A.radius i))
            (fun z ↦ A.density i z • OV.fiberInner (A.csymm i z) (s (A.csymm i z))
              (formalAdjointChart OV OW D i t (A.csymm i z))) := by
        funext z
        by_cases hzc : z ∈ closedBall 0 (A.radius i)
        · rw [Set.indicator_of_mem (hcb_sub hzc), Set.indicator_of_mem hzc]
        · rw [Set.indicator_of_notMem hzc]
          by_cases hzb : z ∈ ball 0 (2 * A.radius i)
          · rw [Set.indicator_of_mem hzb, hzero_out z hzb hzc]
          · rw [Set.indicator_of_notMem hzb]
      rw [heq_ind, integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact hint_cb
    rw [A.atlasIntegral_eq_chart_integral i hsupp_i hint_i]
    -- Simplify RHS to a whole-space integral over `CoordinateSpace n` where `ρ_i` cancels `ρ_i⁻¹`.
    have hRHS_eq :
        ∫ y in ball 0 (2 * A.radius i),
          A.density i y • OV.fiberInner (A.csymm i y) (s (A.csymm i y))
            (formalAdjointChart OV OW D i t (A.csymm i y)) =
        ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ G),
          ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
            (-1 : ℝ) ^ k * ∫ y,
              coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
                chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s y := by
      have hterm_int : ∀ a b k α,
          Integrable (fun y ↦
            (-1 : ℝ) ^ k *
              (coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
                chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s y)) :=
          fun a b k α ↦ by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact continuous_const.mul ((ContMDiff.continuous (ContMDiffMap.contMDiff _)).mul
            (ContMDiff.continuous (ContMDiffMap.contMDiff _)))
        · refine ((hasCompactSupport_coordMultiDeriv α
            ((hasCompactSupport_chartWeightSq A i).mul_right.mul_right)).mul_right).comp_left
            (mul_zero _)
      simp_rw [← integral_const_mul]
      simp_rw [← integral_finsetSum (Finset.piAntidiag Finset.univ _) fun α _ ↦ hterm_int _ _ _ α]
      simp_rw [← integral_finsetSum (Finset.range (d + 1)) fun k _ ↦
        integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int _ _ k α]
      simp_rw [← integral_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum (Finset.range (d + 1)) fun k _ ↦
          integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int _ b k α]
      rw [← integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum (Finset.range (d + 1)) fun k _ ↦
            integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int a b k α]
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball 0 (A.radius i)
      · have hy2 : y ∈ ball 0 (2 * A.radius i) :=
          ball_subset_ball (by have := A.radius_pos i; linarith) hy
        have hxbig : A.csymm i y ∈ A.bigDom i :=
          A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩)
        rw [Set.indicator_of_mem hy2]
        have hfc_adj : formalAdjointChart OV OW D i t (A.csymm i y) =
            ∑ a, formalAdjointChartCoord OV OW D i a t y • OV.frame i (A.csymm i y) a := by
          change ∑ a, ((A.bigDom i).indicator _ (A.csymm i y)) • OV.frame i (A.csymm i y) a = _
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Set.indicator_of_mem hxbig, A.cmap_csymm (ball_subset_closedBall hy2)]
        rw [hfc_adj, OV.fiberInner_sum_right]
        change A.density i y * ∑ a, OV.fiberInner (A.csymm i y) (s (A.csymm i y))
          (formalAdjointChartCoord OV OW D i a t y • OV.frame i (A.csymm i y) a) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [OV.fiberInner_smul_right, OV.fiberInner_symm, ← OV.frameCoord_def,
          formalAdjointChartCoord, Set.indicator_of_mem hy]
        have hρ_ne : A.density i y ≠ 0 := ne_of_gt (A.density_pos hy2)
        have hcancel : A.density i y * (((A.density i y)⁻¹ *
            ∑ b, ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
              (-1 : ℝ) ^ k * coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y) *
            OV.frameCoord i (A.csymm i y) a (s (A.csymm i y))) =
            ∑ b, ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
              (-1 : ℝ) ^ k * (coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
                OV.frameCoord i (A.csymm i y) a (s (A.csymm i y))) := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ by ring
        rw [hcancel]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases hts : y ∈ tsupport (chartWeightSq A i : CoordinateSpace (Module.finrank ℝ E) → ℝ)
        · have hγ_ts : A.csymm i y ∈ tsupport (A.γ i : M → ℝ) := by
            have h1 : A.csymm i y ∈ tsupport (A.γ i : M → ℝ) := by
              by_contra hnot
              have hcs_cont : ContinuousAt (A.csymm i) y :=
                (A.csymm_eq i ▸ continuousOn_centeredChartSymm I
                  (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt (isOpen_ball.mem_nhds hy2)
              have hev : ∀ᶠ z in 𝓝 y, chartWeightSq A i z = 0 := by
                filter_upwards [hcs_cont.preimage_mem_nhds
                  (notMem_tsupport_iff_eventuallyEq.mp hnot), isOpen_ball.mem_nhds hy]
                  with z hz hzb
                simp [chartWeightSq_apply, Set.indicator_of_mem hzb,
                  show (A.γ i) (A.csymm i z) = 0 from hz]
              exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hts
            exact h1
          have hη1 : A.η i (A.csymm i y) = 1 :=
            ((eventually_nhdsSet_iff_forall.mp (A.η_eq_one_nhds i)) _ hγ_ts).self_of_nhds
          have hζ1 : A.ζ i (A.csymm i y) = 1 :=
            ((eventually_nhdsSet_iff_forall.mp (A.ζ_eq_one_nhds i)) _
              (subset_tsupport _ (by simp [Function.mem_support, hη1]))).self_of_nhds
          rw [chartPullSection_apply, Set.indicator_of_mem hy, hζ1, one_mul]
        · have h0 : coordMultiDeriv (Module.finrank ℝ E) α
              (chartWeightSq A i * localCoeff OV OW D i b a α *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hts ?_
            refine closure_mono (fun w hw ↦ ?_) (tsupport_coordMultiDeriv_subset α _ hmem)
            simp only [Function.mem_support] at hw ⊢
            exact fun h0 ↦ hw (by
              change (chartWeightSq A i w * _) * _ = 0
              rw [h0, zero_mul, zero_mul])
          rw [h0, zero_mul, zero_mul]
      · have h0_rhs : ∀ a b α,
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartWeightSq A i * localCoeff OV OW D i b a α *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y = 0 :=
            fun a b α ↦ by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
          refine (tsupport_chartWeightSq_subset_ball A i) ?_
          refine closure_mono (fun w hw ↦ ?_) (tsupport_coordMultiDeriv_subset α _ hmem)
          simp only [Function.mem_support] at hw ⊢
          exact fun h0 ↦ hw (by
            change (chartWeightSq A i w * _) * _ = 0
            rw [h0, zero_mul, zero_mul])
        have hR0 : ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ G),
            ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
              (-1 : ℝ) ^ k * (coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
                chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s y) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
            Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ by
              rw [h0_rhs a b α, zero_mul, mul_zero]
        dsimp only
        rw [hR0]
        by_cases hy2 : y ∈ ball 0 (2 * A.radius i)
        · rw [Set.indicator_of_mem hy2]
          have h0 : formalAdjointChart OV OW D i t (A.csymm i y) = 0 := by
            change ∑ a, ((A.bigDom i).indicator _ (A.csymm i y)) • OV.frame i (A.csymm i y) a = 0
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            have hxbig : A.csymm i y ∈ A.bigDom i := by
              rw [A.bigDom_eq, A.csymm_eq]; exact ⟨y, hy2, rfl⟩
            rw [Set.indicator_of_mem hxbig, A.cmap_csymm (ball_subset_closedBall hy2),
              formalAdjointChartCoord, Set.indicator_of_notMem hy, zero_smul]
          rw [h0, OV.fiberInner_zero_right, smul_zero]
        · rw [Set.indicator_of_notMem hy2]
    rw [hRHS_eq]
    -- Now apply multi-index integration by parts to each summand!
    have hibp : ∀ a b k, ∀ α ∈ Finset.piAntidiag Finset.univ k,
        (-1 : ℝ) ^ k * ∫ y,
          coordMultiDeriv (Module.finrank ℝ E) α
            (chartWeightSq A i * localCoeff OV OW D i b a α *
              chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
            chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s y =
        ∫ y, (chartWeightSq A i * localCoeff OV OW D i b a α *
            chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
          coordMultiDeriv (Module.finrank ℝ E) α
            (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y := fun a b k α hα ↦ by
      have hsumα : ∑ j, α j = k := (Finset.mem_piAntidiag.mp hα).1
      have hcs : HasCompactSupport
          ((chartWeightSq A i * localCoeff OV OW D i b a α *
            chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t :
              C^∞⟮𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)),
                CoordinateSpace (Module.finrank ℝ E); ℝ⟯) :
            CoordinateSpace (Module.finrank ℝ E) → ℝ) :=
        ((hasCompactSupport_chartWeightSq A i).mul_right).mul_right
      have h := integral_mul_coordMultiDeriv_eq α
        (chartWeightSq A i * localCoeff OV OW D i b a α *
          chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t)
        (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) hcs
      rw [hsumα] at h
      exact h.symm
    have hRHS2 :
        ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ G),
          ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
            (-1 : ℝ) ^ k * ∫ y,
              coordMultiDeriv (Module.finrank ℝ E) α
                (chartWeightSq A i * localCoeff OV OW D i b a α *
                  chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
                chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s y =
        ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ G),
          ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
            ∫ y, (chartWeightSq A i * localCoeff OV OW D i b a α *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
              coordMultiDeriv (Module.finrank ℝ E) α
                (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α hα ↦ hibp a b k α hα
    rw [hRHS2]
    have hterm_int2 : ∀ a b α,
        Integrable (fun y ↦
          (chartWeightSq A i * localCoeff OV OW D i b a α *
              chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t) y *
            coordMultiDeriv (Module.finrank ℝ E) α
              (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y) := fun a b α ↦ by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (ContMDiff.continuous (ContMDiffMap.contMDiff _)).mul
          (ContMDiff.continuous (ContMDiffMap.contMDiff _))
      · exact (((hasCompactSupport_chartWeightSq A i).mul_right).mul_right).mul_right
    simp_rw [← integral_finsetSum (Finset.piAntidiag Finset.univ _) fun α _ ↦ hterm_int2 _ _ α]
    simp_rw [← integral_finsetSum (Finset.range (d + 1)) fun k _ ↦
      integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int2 _ _ α]
    simp_rw [← integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum (Finset.range (d + 1)) fun k _ ↦
        integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int2 _ b α]
    rw [← integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum (Finset.range (d + 1)) fun k _ ↦
          integrable_finsetSum (Finset.piAntidiag Finset.univ k) fun α _ ↦ hterm_int2 a b α]
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hy]
      have hxbig : A.csymm i y ∈ A.bigDom i :=
        A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩)
      rw [OW.fiberInner_eq_sum_frameCoord hxbig, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hfactor :
          (∑ a : Fin (Module.finrank ℝ F), ∑ k ∈ Finset.range (d + 1),
            ∑ α ∈ Finset.piAntidiag Finset.univ k,
              (chartWeightSq A i y * localCoeff OV OW D i b a α y *
                chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t y) *
                coordMultiDeriv (Module.finrank ℝ E) α
                  (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y) =
          chartWeightSq A i y * chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t y *
            (∑ a : Fin (Module.finrank ℝ F), ∑ k ∈ Finset.range (d + 1),
              ∑ α ∈ Finset.piAntidiag Finset.univ k,
                localCoeff OV OW D i b a α y *
                  coordMultiDeriv (Module.finrank ℝ E) α
                    (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s) y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      change _ = ∑ a, ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (chartWeightSq A i y * localCoeff OV OW D i b a α y *
          chartPullSection OW i (A.η i) (tsupport_η_subset_dom A i) b t y) * _
      rw [hfactor, ← chartPullSection_apply_D_eq_sum OV OW D i b s y,
        chartWeightSq_apply, Set.indicator_of_mem hy,
        chartPullSection_apply, Set.indicator_of_mem hy,
        chartPullSection_apply, Set.indicator_of_mem hy]
      by_cases hγ : A.γ i (A.csymm i y) = 0
      · simp [hγ]
      · have hη1 : A.η i (A.csymm i y) = 1 :=
          ((eventually_nhdsSet_iff_forall.mp (A.η_eq_one_nhds i)) _
            (subset_tsupport _ hγ)).self_of_nhds
        rw [hη1, one_mul, one_mul]
        ring
    · rw [Set.indicator_of_notMem hy]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
      change (chartWeightSq A i y * _ * _) * _ = 0
      rw [chartWeightSq_apply, Set.indicator_of_notMem hy, zero_mul, zero_mul, zero_mul]
  rw [A.atlasIntegral_def]
  simp_rw [hchart]
  have hint_cont : ∀ g : M → ℝ, Continuous g → ∀ j : Fin A.m,
      IntegrableOn (fun y ↦ ((A.γ j (A.csymm j y)) ^ 2 * A.density j y) • g (A.csymm j y))
        (ball 0 (A.radius j)) := fun g hg j ↦ by
    have hcb : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius j) ⊆
        ball 0 (2 * A.radius j) :=
      closedBall_subset_ball (by have := A.radius_pos j; linarith)
    have hcs := (A.csymm_eq j ▸
      continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball j hz).mono hcb
    have hγ := (A.γ j).2.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    have hρ : ContinuousOn (A.density j) (closedBall 0 (A.radius j)) := fun z hz ↦
      (A.contDiffAt_density (hcb hz)).continuousAt.continuousWithinAt
    have hg' := hg.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    exact (((hγ.pow 2).mul hρ).smul hg').integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hsum_int :
      ∑ i : Fin A.m,
        A.atlasIntegral (fun x ↦ OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x)) =
      A.atlasIntegral (fun x ↦
        ∑ i : Fin A.m, OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x)) := by
    have hcont_sum : ∀ S : Finset (Fin A.m), Continuous (fun x ↦
        ∑ j ∈ S, OV.fiberInner x (s x) (formalAdjointChart OV OW D j t x)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i S hi ih =>
        have h : (fun x ↦ ∑ j ∈ insert i S,
              OV.fiberInner x (s x) (formalAdjointChart OV OW D j t x)) =
            fun x ↦ OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x) +
              ∑ j ∈ S, OV.fiberInner x (s x) (formalAdjointChart OV OW D j t x) := by
          funext x; exact Finset.sum_insert hi
        rw [h]
        exact (OV.contMDiff_fiberInner s (formalAdjointChart OV OW D i t)).continuous.add ih
    have hrec : ∀ (S : Finset (Fin A.m)),
        ∑ i ∈ S, A.atlasIntegral
            (fun x ↦ OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x)) =
        A.atlasIntegral (fun x ↦
          ∑ i ∈ S, OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp [A.atlasIntegral_def]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, ih]
        have hsum_eq : (fun x ↦ ∑ j ∈ insert i S,
              OV.fiberInner x (s x) (formalAdjointChart OV OW D j t x)) =
            fun x ↦ OV.fiberInner x (s x) (formalAdjointChart OV OW D i t x) +
              ∑ j ∈ S, OV.fiberInner x (s x) (formalAdjointChart OV OW D j t x) := by
          funext x; exact Finset.sum_insert hi
        rw [hsum_eq, A.atlasIntegral_add
          (hint_cont _ (OV.contMDiff_fiberInner s (formalAdjointChart OV OW D i t)).continuous)
          (hint_cont _ (hcont_sum S))]
    exact hrec Finset.univ
  rw [hsum_int]
  congr 1
  funext x
  rw [← OV.fiberInner_sum_right]
  have hfa_eval : ∀ (S : Finset (Fin A.m))
      (P : Fin A.m → Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯),
      ((∑ i ∈ S, P i) t) x = ∑ i ∈ S, P i t x := fun S P ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply]
      change P i t x + ((∑ j ∈ S, P j) t) x = _
      rw [ih]
  rw [lefAdj, hfa_eval]

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem atlasIntegral_zero_real (A : FixedPtAtlas I f U) :
    A.atlasIntegral (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [A.atlasIntegral_def]

omit [CompactSpace M] [T2Space M] in
private theorem atlasIntegral_sub_of_continuous (A : FixedPtAtlas I f U) {g₁ g₂ : M → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    A.atlasIntegral (fun x ↦ g₁ x - g₂ x) = A.atlasIntegral g₁ - A.atlasIntegral g₂ := by
  have hint : ∀ g : M → ℝ, Continuous g → ∀ j : Fin A.m,
      IntegrableOn (fun y ↦ ((A.γ j (A.csymm j y)) ^ 2 * A.density j y) • g (A.csymm j y))
        (ball 0 (A.radius j)) := fun g hg j ↦ by
    have hcb : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius j) ⊆
        ball 0 (2 * A.radius j) :=
      closedBall_subset_ball (by have := A.radius_pos j; linarith)
    have hcs := (A.csymm_eq j ▸
      continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball j hz).mono hcb
    have hγ := (A.γ j).2.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    have hρ : ContinuousOn (A.density j) (closedBall 0 (A.radius j)) := fun z hz ↦
      (A.contDiffAt_density (hcb hz)).continuousAt.continuousWithinAt
    have hg' := hg.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    exact (((hγ.pow 2).mul hρ).smul hg').integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have h1 : (fun x ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + (-1 : ℝ) • g₂ x := by
    funext x; simp [sub_eq_add_neg]
  have hneg_cont : Continuous (fun x ↦ (-1 : ℝ) • g₂ x) := hg₂.const_smul (-1 : ℝ)
  rw [h1, A.atlasIntegral_add (hint g₁ hg₁) (hint _ hneg_cont),
    A.atlasIntegral_smul (-1 : ℝ) g₂]
  simp [sub_eq_add_neg]

/-- Iterated commutator adjunction: `[⋯[D*, g₁], …, g_k]` is `(-1)^k` times the formal adjoint of
`[⋯[D, g₁], …, g_k]`. -/
theorem atlasIntegral_list_prod_smulCommutator_formalAdjoint
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {k : ℕ} (g : Fin k → C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; G, W⟯) :
    A.atlasIntegral (fun x ↦ OV.fiberInner x (s x)
        ((List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod (lefAdj OV OW D) t x)) =
      (-1 : ℝ) ^ k *
        A.atlasIntegral (fun x ↦ OW.fiberInner x
          ((List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod D.1 s x) (t x)) := by
  have hstep : ∀ (c : ℝ) (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
      (Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (h : C^∞⟮I, M; ℝ⟯),
      (∀ s' t', A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (Q t' x)) =
        c * A.atlasIntegral (fun x ↦ OW.fiberInner x (P s' x) (t' x))) →
      ∀ s' t', A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (smulCommutator ℝ h Q t' x)) =
        (-c) * A.atlasIntegral (fun x ↦ OW.fiberInner x (smulCommutator ℝ h P s' x) (t' x)) := by
    intro c P Q h hPQ s' t'
    have h1 : A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x - h x • Q t' x)) =
        A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x)) -
          A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (h x • Q t' x)) := by
      have hsub : (fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x - h x • Q t' x)) =
          fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x) -
            OV.fiberInner x (s' x) (h x • Q t' x) := by
        funext x
        rw [sub_eq_add_neg, OV.fiberInner_add_right, ← neg_one_smul ℝ (h x • Q t' x),
          OV.fiberInner_smul_right]
        ring
      have hcont2 : Continuous (fun x ↦ OV.fiberInner x (s' x) (h x • Q t' x)) := by
        have heq : (fun x ↦ OV.fiberInner x (s' x) (h x • Q t' x)) =
            fun x ↦ OV.fiberInner x (s' x) ((h • Q t') x) := by
          funext x; rw [ContMDiffSection.smul_apply]
        rw [heq]
        exact (OV.contMDiff_fiberInner s' (h • Q t')).continuous
      rw [hsub]
      exact atlasIntegral_sub_of_continuous A (OV.contMDiff_fiberInner s' (Q (h • t'))).continuous
        hcont2
    have h2 : A.atlasIntegral (fun x ↦ OW.fiberInner x (P (h • s') x - h x • P s' x) (t' x)) =
        A.atlasIntegral (fun x ↦ OW.fiberInner x (P (h • s') x) (t' x)) -
          A.atlasIntegral (fun x ↦ OW.fiberInner x (h x • P s' x) (t' x)) := by
      have hsub : (fun x ↦ OW.fiberInner x (P (h • s') x - h x • P s' x) (t' x)) =
          fun x ↦ OW.fiberInner x (P (h • s') x) (t' x) -
            OW.fiberInner x (h x • P s' x) (t' x) := by
        funext x
        rw [sub_eq_add_neg, OW.fiberInner_add_left, ← neg_one_smul ℝ (h x • P s' x),
          OW.fiberInner_smul_left]
        ring
      have hcont2 : Continuous (fun x ↦ OW.fiberInner x (h x • P s' x) (t' x)) := by
        have heq : (fun x ↦ OW.fiberInner x (h x • P s' x) (t' x)) =
            fun x ↦ OW.fiberInner x ((h • P s') x) (t' x) := by
          funext x; rw [ContMDiffSection.smul_apply]
        rw [heq]
        exact (OW.contMDiff_fiberInner (h • P s') t').continuous
      rw [hsub]
      exact atlasIntegral_sub_of_continuous A (OW.contMDiff_fiberInner (P (h • s')) t').continuous
        hcont2
    have h3 : A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (h x • Q t' x)) =
        c * A.atlasIntegral (fun x ↦ OW.fiberInner x (P (h • s') x) (t' x)) := by
      rw [← hPQ (h • s') t']
      congr 1; funext x
      rw [ContMDiffSection.smul_apply, OV.fiberInner_smul_right, OV.fiberInner_smul_left]
    have h4 : A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x)) =
        c * A.atlasIntegral (fun x ↦ OW.fiberInner x (h x • P s' x) (t' x)) := by
      rw [hPQ s' (h • t')]
      congr 2; funext x
      rw [ContMDiffSection.smul_apply, OW.fiberInner_smul_right, OW.fiberInner_smul_left]
    have hQ : (fun x ↦ OV.fiberInner x (s' x) (smulCommutator ℝ h Q t' x)) =
        fun x ↦ OV.fiberInner x (s' x) (Q (h • t') x - h x • Q t' x) := by
      funext x
      rw [smulCommutator_apply_apply]
      change OV.fiberInner x (s' x) (Q (h • t') x - (h • Q t') x) = _
      rw [ContMDiffSection.smul_apply]
    have hP : (fun x ↦ OW.fiberInner x (smulCommutator ℝ h P s' x) (t' x)) =
        fun x ↦ OW.fiberInner x (P (h • s') x - h x • P s' x) (t' x) := by
      funext x
      rw [smulCommutator_apply_apply]
      change OW.fiberInner x (P (h • s') x - (h • P s') x) (t' x) = _
      rw [ContMDiffSection.smul_apply]
    rw [hQ, hP, h1, h2, h3, h4]
    ring
  have hgen : ∀ (k : ℕ) (g : Fin k → C^∞⟮I, M; ℝ⟯)
      (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
      (Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯),
      (∀ s' t', A.atlasIntegral (fun x ↦ OW.fiberInner x (P s' x) (t' x)) =
        A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x) (Q t' x))) →
      ∀ s' t',
        A.atlasIntegral (fun x ↦ OV.fiberInner x (s' x)
          ((List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod Q t' x)) =
        (-1 : ℝ) ^ k * A.atlasIntegral (fun x ↦ OW.fiberInner x
          ((List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod P s' x) (t' x)) := by
    intro k
    induction k with
    | zero =>
      intro g P Q hPQ s' t'
      simpa using (hPQ s' t').symm
    | succ k ih =>
      intro g P Q hPQ s' t'
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
        mul_apply_eq_comp, mul_apply_eq_comp, pow_succ', neg_one_mul]
      exact hstep ((-1 : ℝ) ^ k)
        ((List.ofFn fun j ↦ smulCommutator ℝ (g j.succ)).prod P)
        ((List.ofFn fun j ↦ smulCommutator ℝ (g j.succ)).prod Q)
        (g 0) (ih (fun j ↦ g j.succ) P Q hPQ) s' t'
  exact hgen k g D.1 (lefAdj OV OW D)
    (atlasIntegral_fiberInner_formalAdjoint OV OW D) s t

/-- `lefAdj OV OW D` is a differential operator of order at most `d`. -/
theorem formalAdjoint_mem_differentialOperators (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    lefAdj OV OW D ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; F, V⟯ d := by
  rw [mem_differentialOperators_iff_forall_list_prod]
  intro g
  refine LinearMap.ext fun t ↦ eq_zero_of_atlasIntegral_fiberInner_self_eq_zero A OV ?_
  have h := atlasIntegral_list_prod_smulCommutator_formalAdjoint OV OW D g
    ((List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod (lefAdj OV OW D) t) t
  have hD0 : (List.ofFn fun j ↦ smulCommutator ℝ (g j)).prod D.1 = 0 :=
    (mem_differentialOperators_iff_forall_list_prod.mp D.2) g
  rw [hD0] at h
  simpa [atlasIntegral_zero_real A] using h

/-- Bundled global formal `L²`-adjoint differential operator `D*` of order `d`. -/
def formalAdjointOp (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; F, V⟯ d :=
  ⟨lefAdj OV OW D, formalAdjoint_mem_differentialOperators OV OW D⟩

@[simp]
theorem formalAdjointOp_coe (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (formalAdjointOp OV OW D).1 = lefAdj OV OW D := by
  dsimp only [formalAdjointOp]

/-- **Principal symbol adjunction**: `⟨σ_{D*}(x, ξ) w, v⟩_V = (-1)^d ⟨w, σ_D(x, ξ) v⟩_W`. -/
theorem fiberInner_bundlePrincipalSymbol_formalAdjointOp [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) (w : W x) :
    OV.fiberInner x (bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
        BoundarylessManifold.isInteriorPoint ξ w) v =
      (-1 : ℝ) ^ d * OW.fiberInner x w
        (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ v) := by
  obtain ⟨s, hs⟩ := exists_contMDiffSection_eq_at (I := I) (F := F) (V := V) x v
  obtain ⟨t, ht⟩ := exists_contMDiffSection_eq_at (I := I) (F := G) (V := W) x w
  obtain ⟨g₀, hg₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv (I := I) (x := x) BoundarylessManifold.isInteriorPoint).symm ξ)
  have hξ_eq : mvfderiv I (g₀ : C^∞⟮I, M; ℝ⟯) x = ξ := by
    rw [← smoothCotangentEquiv_toCotangent (I := I) (x := x)
        BoundarylessManifold.isInteriorPoint g₀,
      hg₀, LinearEquiv.apply_symm_apply]
  let P_D := (List.ofFn fun _ : Fin d ↦ smulCommutator ℝ (g₀ : C^∞⟮I, M; ℝ⟯)).prod D.1
  let P_adj := (List.ofFn fun _ : Fin d ↦ smulCommutator ℝ (g₀ : C^∞⟮I, M; ℝ⟯)).prod
    (lefAdj OV OW D)
  have hP_D_ord : P_D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 0 := by
    have hD' : D.1 ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ (0 + d) := by
      simp only [zero_add]; exact D.2
    exact list_prod_smulCommutator_mem_differentialOperators hD'
      (fun _ : Fin d ↦ (g₀ : C^∞⟮I, M; ℝ⟯))
  let diffFn : M → ℝ := fun z ↦
    OV.fiberInner z (s z) (P_adj t z) - (-1 : ℝ) ^ d * OW.fiberInner z (P_D s z) (t z)
  have hdiff_cont : Continuous diffFn :=
    (OV.contMDiff_fiberInner s (P_adj t)).continuous.sub
      (continuous_const.mul (OW.contMDiff_fiberInner (P_D s) t).continuous)
  have hdiff_zero : ∀ h : C^∞⟮I, M; ℝ⟯, A.atlasIntegral (fun z ↦ h z * diffFn z) = 0 := fun h ↦ by
    have h1 : (fun z ↦ h z * diffFn z) =
        fun z ↦ OV.fiberInner z ((h • s) z) (P_adj t z) -
          (-1 : ℝ) ^ d * OW.fiberInner z (P_D (h • s) z) (t z) := by
      funext z
      dsimp only [diffFn]
      rw [mem_differentialOperators_zero_iff.mp hP_D_ord h s, ContMDiffSection.smul_apply,
        ContMDiffSection.smul_apply, OV.fiberInner_smul_left, OW.fiberInner_smul_left]
      ring
    have hcont_rhs : Continuous (fun z ↦ (-1 : ℝ) ^ d * OW.fiberInner z (P_D (h • s) z) (t z)) :=
      continuous_const.mul (OW.contMDiff_fiberInner (P_D (h • s)) t).continuous
    rw [h1, atlasIntegral_sub_of_continuous A
      (OV.contMDiff_fiberInner (h • s) (P_adj t)).continuous hcont_rhs]
    have hsm : A.atlasIntegral (fun z ↦ (-1 : ℝ) ^ d * OW.fiberInner z (P_D (h • s) z) (t z)) =
        (-1 : ℝ) ^ d * A.atlasIntegral (fun z ↦ OW.fiberInner z (P_D (h • s) z) (t z)) :=
      A.atlasIntegral_smul ((-1 : ℝ) ^ d) _
    rw [hsm]
    have hadj := atlasIntegral_list_prod_smulCommutator_formalAdjoint OV OW D
      (fun _ : Fin d ↦ (g₀ : C^∞⟮I, M; ℝ⟯)) (h • s) t
    exact sub_eq_zero.mpr hadj
  have hpt : diffFn x = 0 := eq_zero_of_atlasIntegral_mul_eq_zero A hdiff_cont hdiff_zero x
  have hpt_eq : OV.fiberInner x (P_adj t x) (s x) =
      (-1 : ℝ) ^ d * OW.fiberInner x (t x) (P_D s x) := by
    dsimp only [diffFn] at hpt
    rw [OV.fiberInner_symm, OW.fiberInner_symm]
    linarith
  have hsym_D : P_D s x = (d.factorial : ℝ) •
      bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ (s x) := by
    rw [bundlePrincipalSymbol_def, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]
    have h1 := bundleCommutatorSymbol_mvfderiv I F V G W D x
      BoundarylessManifold.isInteriorPoint (fun _ ↦ g₀) s
    simp only [hξ_eq] at h1
    rw [h1, commutatorSymbol_apply_apply]
  have hsym_adj : P_adj t x = (d.factorial : ℝ) •
      bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
        BoundarylessManifold.isInteriorPoint ξ (t x) := by
    rw [bundlePrincipalSymbol_def, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]
    have h1 := bundleCommutatorSymbol_mvfderiv I G W F V (formalAdjointOp OV OW D) x
      BoundarylessManifold.isInteriorPoint (fun _ ↦ g₀) t
    simp only [hξ_eq] at h1
    rw [h1, commutatorSymbol_apply_apply]
    rfl
  rw [hsym_adj, hsym_D, hs, ht, OV.fiberInner_smul_left, OW.fiberInner_smul_right] at hpt_eq
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact mul_left_cancel₀ hfac_ne (by linarith)

/-- If `D` is elliptic, its formal `L²`-adjoint `formalAdjointOp OV OW D` is also elliptic. -/
theorem isElliptic_formalAdjointOp [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (formalAdjointOp OV OW D) := by
  rw [isEllipticDifferentialOperator_iff] at hD ⊢
  intro x hx ξ hξ
  have hbijD := hD x hx ξ hξ
  let eVx :=
    (trivializationAt F V x).linearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)
  let eWx :=
    (trivializationAt G W x).linearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)
  let _ : FiniteDimensional ℝ (V x) := eVx.symm.finiteDimensional
  let _ : FiniteDimensional ℝ (W x) := eWx.symm.finiteDimensional
  have hfin : Module.finrank ℝ (W x) = Module.finrank ℝ (V x) :=
    (LinearEquiv.ofBijective _ hbijD).symm.finrank_eq
  have hinj : Function.Injective
      (bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x hx ξ) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨v, hv⟩ := hbijD.2 w
    have h0 := fiberInner_bundlePrincipalSymbol_formalAdjointOp OV OW D x ξ v w
    rw [hw, OV.fiberInner_zero_left, hv] at h0
    have hsign : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hww : OW.fiberInner x w w = 0 := (mul_eq_zero.mp h0.symm).resolve_left hsign
    exact OW.fiberInner_self_eq_zero x w hww
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Elliptic Laplacian `Δ_V = D* ∘ D` of order `2d` on `Cₛ^∞(V)`. -/
@[expose] def laplacianV (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d) :=
  ⟨(formalAdjointOp OV OW D).1.comp D.1,
    comp_mem_differentialOperators (formalAdjointOp OV OW D).2 D.2⟩

/-- Elliptic Laplacian `Δ_W = D ∘ D*` of order `2d` on `Cₛ^∞(W)`. -/
@[expose] def laplacianW (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; G, W⟯ (d + d) :=
  ⟨D.1.comp (formalAdjointOp OV OW D).1,
    comp_mem_differentialOperators D.2 (formalAdjointOp OV OW D).2⟩

@[simp]
theorem laplacianV_coe (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (laplacianV OV OW D).1 = (formalAdjointOp OV OW D).1.comp D.1 := by
  dsimp only [laplacianV]

@[simp]
theorem laplacianW_coe (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (laplacianW OV OW D).1 = D.1.comp (formalAdjointOp OV OW D).1 := by
  dsimp only [laplacianW]

theorem isElliptic_laplacianV [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (laplacianV OV OW D) :=
  (isElliptic_formalAdjointOp OV OW D hD).comp hD

theorem isElliptic_laplacianW [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (laplacianW OV OW D) :=
  hD.comp (isElliptic_formalAdjointOp OV OW D hD)

theorem atlasIntegral_laplacianV_eq (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s₁ s₂ : Cₛ^∞⟮I; F, V⟯) :
    A.atlasIntegral (fun x ↦ OV.fiberInner x (s₁ x) ((laplacianV OV OW D).1 s₂ x)) =
      A.atlasIntegral (fun x ↦ OW.fiberInner x (D.1 s₁ x) (D.1 s₂ x)) :=
  (atlasIntegral_fiberInner_formalAdjoint OV OW D s₁ (D.1 s₂)).symm

theorem atlasIntegral_laplacianV_symm (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s₁ s₂ : Cₛ^∞⟮I; F, V⟯) :
    A.atlasIntegral (fun x ↦ OV.fiberInner x ((laplacianV OV OW D).1 s₁ x) (s₂ x)) =
      A.atlasIntegral (fun x ↦ OV.fiberInner x (s₁ x) ((laplacianV OV OW D).1 s₂ x)) := by
  have h1 : (fun x ↦ OV.fiberInner x ((laplacianV OV OW D).1 s₁ x) (s₂ x)) =
      fun x ↦ OV.fiberInner x (s₂ x) ((laplacianV OV OW D).1 s₁ x) :=
    funext fun x ↦ OV.fiberInner_symm x _ _
  rw [h1, atlasIntegral_laplacianV_eq, atlasIntegral_laplacianV_eq]
  congr 1; funext x; exact OW.fiberInner_symm x _ _

theorem atlasIntegral_laplacianW_eq (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t₁ t₂ : Cₛ^∞⟮I; G, W⟯) :
    A.atlasIntegral (fun x ↦ OW.fiberInner x ((laplacianW OV OW D).1 t₁ x) (t₂ x)) =
      A.atlasIntegral (fun x ↦
        OV.fiberInner x ((formalAdjointOp OV OW D).1 t₁ x) ((formalAdjointOp OV OW D).1 t₂ x)) :=
  atlasIntegral_fiberInner_formalAdjoint OV OW D ((formalAdjointOp OV OW D).1 t₁) t₂

theorem atlasIntegral_laplacianW_symm (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t₁ t₂ : Cₛ^∞⟮I; G, W⟯) :
    A.atlasIntegral (fun x ↦ OW.fiberInner x ((laplacianW OV OW D).1 t₁ x) (t₂ x)) =
      A.atlasIntegral (fun x ↦ OW.fiberInner x (t₁ x) ((laplacianW OV OW D).1 t₂ x)) := by
  have h1 : (fun x ↦ OW.fiberInner x (t₁ x) ((laplacianW OV OW D).1 t₂ x)) =
      fun x ↦ OW.fiberInner x ((laplacianW OV OW D).1 t₂ x) (t₁ x) :=
    funext fun x ↦ OW.fiberInner_symm x _ _
  rw [h1, atlasIntegral_laplacianW_eq, atlasIntegral_laplacianW_eq]
  congr 1; funext x; exact OV.fiberInner_symm x _ _

theorem laplacianV_apply_eq_zero_iff (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) :
    (laplacianV OV OW D).1 s = 0 ↔ D.1 s = 0 := by
  constructor
  · intro h
    refine eq_zero_of_atlasIntegral_fiberInner_self_eq_zero A OW ?_
    rw [← atlasIntegral_laplacianV_eq OV OW D s s, h]
    simpa [OV.fiberInner_zero_right] using atlasIntegral_zero_real A
  · intro h
    change (formalAdjointOp OV OW D).1 (D.1 s) = 0
    rw [h, map_zero]

theorem laplacianW_apply_eq_zero_iff (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : Cₛ^∞⟮I; G, W⟯) :
    (laplacianW OV OW D).1 t = 0 ↔ (formalAdjointOp OV OW D).1 t = 0 := by
  constructor
  · intro h
    refine eq_zero_of_atlasIntegral_fiberInner_self_eq_zero A OV ?_
    rw [← atlasIntegral_laplacianW_eq OV OW D t t, h]
    simpa [OW.fiberInner_zero_left] using atlasIntegral_zero_real A
  · intro h
    change D.1 ((formalAdjointOp OV OW D).1 t) = 0
    rw [h, map_zero]

theorem laplacianW_comp_D (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (laplacianW OV OW D).1.comp D.1 = D.1.comp (laplacianV OV OW D).1 := by
  rw [laplacianW_coe, laplacianV_coe, LinearMap.comp_assoc]

/-- Positivity of the Fourier-signed principal symbol `(-1)^d σ_{Δ_V}(x, ξ)` of `Δ_V = D* D`:
`(-1)^d ⟨σ_{Δ_V}(x, ξ) v, v⟩_V = ⟨σ_D(x, ξ) v, σ_D(x, ξ) v⟩_W`. -/
theorem fiberInner_bundlePrincipalSymbol_laplacianV [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v₁ v₂ : V x) :
    (-1 : ℝ) ^ d * OV.fiberInner x
        (bundlePrincipalSymbol I F V F V (laplacianV OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ v₁) v₂ =
      OW.fiberInner x
        (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ v₁)
        (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ v₂) := by
  rw [laplacianV, bundlePrincipalSymbol_comp, LinearMap.comp_apply,
    fiberInner_bundlePrincipalSymbol_formalAdjointOp]
  rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by ring, one_pow, one_mul]

/-- Positivity of the Fourier-signed principal symbol `(-1)^d σ_{Δ_W}(x, ξ)` of `Δ_W = D D*`:
`(-1)^d ⟨σ_{Δ_W}(x, ξ) w₁, w₂⟩_W = ⟨σ_{D*}(x, ξ) w₁, σ_{D*}(x, ξ) w₂⟩_V`. -/
theorem fiberInner_bundlePrincipalSymbol_laplacianW [BoundarylessManifold I M]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (w₁ w₂ : W x) :
    (-1 : ℝ) ^ d * OW.fiberInner x
        (bundlePrincipalSymbol I G W G W (laplacianW OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ w₁) w₂ =
      OV.fiberInner x
        (bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ w₁)
        (bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
          BoundarylessManifold.isInteriorPoint ξ w₂) := by
  rw [laplacianW, bundlePrincipalSymbol_comp, LinearMap.comp_apply, OW.fiberInner_symm]
  have h := fiberInner_bundlePrincipalSymbol_formalAdjointOp OV OW D x ξ
    (bundlePrincipalSymbol I G W F V (formalAdjointOp OV OW D) x
      BoundarylessManifold.isInteriorPoint ξ w₁) w₂
  rw [OV.fiberInner_symm] at h
  rw [← h]

end FormalAdjointSection

/-! ### 4. Local Differential Symbol Wrappers -/

section LocalEllipticSymbols

/-- On a Schwartz function whose real and imaginary parts equal `g_re, g_im : CoordSmooth n`,
the iterated line derivative `∂^{multiIndexDirs α}` equals `coordMultiDeriv n α`. -/
theorem iteratedLineDerivOp_multiIndexDirs_eq_coordMultiDeriv {n : ℕ}
    (u : 𝓢(CoordinateSpace n, ℂ)) (g_re g_im : CoordSmooth n)
    (hu : ∀ y, u y = (g_re y : ℂ) + Complex.I * (g_im y : ℂ))
    (α : Fin n → ℕ) (y : CoordinateSpace n) :
    ∂^{multiIndexDirs α} u y =
      (coordMultiDeriv n α g_re y : ℂ) + Complex.I * (coordMultiDeriv n α g_im y : ℂ) :=
  iteratedLineDerivOp_multiIndexDirs_eq_multiIndexDeriv
    (coordDeriv n) (commute_coordDeriv n) (fun j f z ↦ coordDeriv_apply_apply n j f z)
    u g_re g_im hu α y

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Local coordinate matrix coefficient `localCoeff OV OW D i · · α` as a smooth compactly
supported map `CoordinateSpace n → (ℂ^{rV} →L[ℂ] ℂ^{rW})`. -/
def localCoeffCLM (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (α : Fin (Module.finrank ℝ E) → ℕ) :
    CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ G)) :=
  matrixCLM (fun b a y ↦ localCoeff OV OW D i b a α y)

@[simp]
theorem localCoeffCLM_apply (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (α : Fin (Module.finrank ℝ E) → ℕ)
    (y : CoordinateSpace (Module.finrank ℝ E))
    (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) (b : Fin (Module.finrank ℝ G)) :
    (localCoeffCLM OV OW D i α y v).ofLp b =
      ∑ a : Fin (Module.finrank ℝ F), ((localCoeff OV OW D i b a α y : ℝ) : ℂ) * v.ofLp a :=
  matrixCLM_apply (fun b a y ↦ localCoeff OV OW D i b a α y) y v b

/-- Smoothness of the chartwise matrix coefficient operator `localCoeffCLM OV OW D i α`. -/
theorem contDiff_localCoeffCLM (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (α : Fin (Module.finrank ℝ E) → ℕ) :
    ContDiff ℝ ∞ (localCoeffCLM OV OW D i α) :=
  contDiff_matrixCLM _ fun b a ↦ contMDiff_iff_contDiff.mp (localCoeff OV OW D i b a α).contMDiff

/-- Compact spatial support of `localCoeffCLM OV OW D i α` inside `closedBall 0 (A.radius i)`. -/
theorem hasCompactSupport_localCoeffCLM (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (α : Fin (Module.finrank ℝ E) → ℕ) :
    HasCompactSupport (localCoeffCLM OV OW D i α) :=
  hasCompactSupport_matrixCLM _ ⟨closedBall 0 (A.radius i), isCompact_closedBall _ _, fun b a ↦
    (tsupport_localCoeff_subset_ball OV OW D i b a α).trans ball_subset_closedBall⟩

/-- Chartwise order-`d` classical symbol of `D` in chart `i`, supported in `ball 0 (A.radius i)`. -/
def localOpSymbol (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) :
    ClassicalSymbol (Module.finrank ℝ E)
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ G))) (d : ℝ) :=
  diffOpClassicalSymbol (localCoeffCLM OV OW D i) (contDiff_localCoeffCLM OV OW D i) d

/-- Compact spatial support of `localOpSymbol OV OW D i`. -/
theorem hasCompactSpatialSupport_localOpSymbol (OV : OrthoFrame A F V) (OW : OrthoFrame A G W)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) :
    (localOpSymbol OV OW D i).toSymbol.HasCompactSpatialSupport :=
  hasCompactSpatialSupport_diffOpClassicalSymbol (localCoeffCLM OV OW D i)
    (contDiff_localCoeffCLM OV OW D i) (hasCompactSupport_localCoeffCLM OV OW D i) d

/-- Full symbol coefficient expansion of `localOpSymbol OV OW D i` at `(x, ξ)`. -/
theorem coefficient_localOpSymbol (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m)
    (p : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E)) :
    (localOpSymbol OV OW D i).toSymbol.coefficient p =
      ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) k,
          (∏ t : Fin (multiIndexList α).length,
            (Complex.I * (⟪p.2, multiIndexDirs α t⟫ : ℂ))) •
            localCoeffCLM OV OW D i α p.1 :=
  coefficient_diffOpClassicalSymbol (localCoeffCLM OV OW D i)
    (contDiff_localCoeffCLM OV OW D i) d p

/-- Exact quantization formula for `localOpSymbol` on Schwartz functions. -/
theorem quantizeSchwartzValue_localOpSymbol (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    quantizeSchwartzValue (localOpSymbol OV OW D i).toSymbol.coefficient u y =
      ∑ k ∈ Finset.range (d + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) k,
          localCoeffCLM OV OW D i α y (∂^{multiIndexDirs α} u y) :=
  quantizeSchwartzValue_diffOpClassicalSymbol (localCoeffCLM OV OW D i)
    (contDiff_localCoeffCLM OV OW D i) d u y

/-- Principal symbol of `localOpSymbol` away from `ξ = 0` keeps only degree-`d` terms. -/
theorem coefficient_principal_localOpSymbol_of_ne_zero (OV : OrthoFrame A F V)
    (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
    {ξ : CoordinateSpace (Module.finrank ℝ E)} (hξ : ξ ≠ 0) :
    (localOpSymbol OV OW D i).principal.coefficient (y, ξ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (Module.finrank ℝ E))) d,
        (Complex.I ^ d * ∏ j : Fin (Module.finrank ℝ E), ((ξ.ofLp j : ℝ) : ℂ) ^ (α j)) •
          localCoeffCLM OV OW D i α y :=
  coefficient_principal_diffOpClassicalSymbol_of_ne_zero (localCoeffCLM OV OW D i)
    (contDiff_localCoeffCLM OV OW D i) d y hξ

/-- Positive-definiteness of the principal symbol of a symmetric positive Laplacian of order `2d`
at points `y ∈ ball 0 (A.radius i)` with `A.η i (A.csymm i y) = 1`. -/
theorem re_inner_principal_localOpSymbol_pos [BoundarylessManifold I M]
    (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (A.radius i)) (hη : A.η i (A.csymm i y) = 1)
    {ξ : CoordinateSpace (Module.finrank ℝ E)} (hξ : ξ ≠ 0)
    {v : EuclideanSpace ℂ (Fin (Module.finrank ℝ F))} (hv : v ≠ 0) :
    0 < (inner ℂ v ((localOpSymbol O O L i).principal.coefficient (y, ξ) v)).re := by
  let x := A.csymm i y
  have hx_dom : x ∈ A.dom i := by
    rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y, hy, rfl⟩
  have hx_big : x ∈ A.bigDom i := A.dom_subset_bigDom i hx_dom
  have hev : (A.cmap i ∘ A.csymm i) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact A.cmap_csymm
      (ball_subset_closedBall (ball_subset_ball (by have := A.radius_pos i; linarith) hz))
  have hcs : MDifferentiableAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I (A.csymm i) y :=
    (A.csymm_eq i ▸ contMDiffAt_centeredChartSymm I isOpen_ball
      (fun _ hz ↦ A.target_subset_domBall i hz) hy).mdifferentiableAt (by simp)
  have hcm : MDifferentiableAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) (A.cmap i) x :=
    (A.cmap_eq i ▸ contMDiffAt_centeredChart I
      (A.bigDom_subset_source i hx_big)).mdifferentiableAt (by simp)
  let ξM : TangentSpace I x →L[ℝ] ℝ :=
    (innerSL ℝ ξ).comp (mfderiv I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) (A.cmap i) x)
  have hξM_ne : ξM ≠ 0 := covectorPullback_ne_zero_of_chart_inv hev hcs hcm hξ
  let σM : V x →ₗ[ℝ] V x :=
    bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξM
  refine re_inner_principal_matrixDiffOp_pos (O.fiberInner x)
    (O.fiberInner_add_left x) (O.fiberInner_smul_left x) (O.fiberInner_symm x)
    (O.frame i x) (O.frame_orthonormal i x hx_big) σM (hL_pos x ξM · hξM_ne)
    (fun α b a y ↦ localCoeff O O L i b a α y)
    (fun α b a ↦ contMDiff_iff_contDiff.mp (localCoeff O O L i b a α).contMDiff)
    hξ (fun b a ↦ ?_) hv
  rw [sum_localCoeff_top_eq_bundlePrincipalSymbol O O L i b a hy hη ξ, O.frameCoord_def]

omit [T2Space M] [IsManifold I ∞ M] in
/-- Smooth compactly supported cutoff `κ : CoordinateSpace n → ℝ` with values in `[0, 1]`,
identically `1` near `tsupport (A.chartWeight i)`, and `tsupport κ ⊆ {y ∈ ball 0 (A.radius i) |
A.η i (A.csymm i y) = 1}`. -/
theorem exists_chartWeight_eta_cutoff (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ κ : CoordinateSpace (Module.finrank ℝ E) → ℝ,
      ContDiff ℝ ∞ κ ∧
      (∀ y, κ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport (A.chartWeight i)), κ y = 1) ∧
      tsupport κ ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} := by
  let W_open : Set (CoordinateSpace (Module.finrank ℝ E)) :=
    interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1}
  have hsub : tsupport (A.chartWeight i) ⊆ W_open := by
    intro y hy
    have hy_ball : y ∈ ball 0 (A.radius i) := A.tsupport_chartWeight_subset i hy
    have hy2 : y ∈ ball 0 (2 * A.radius i) :=
      ball_subset_ball (by have := A.radius_pos i; linarith) hy_ball
    have hcs_cont : ContinuousAt (A.csymm i) y :=
      (A.csymm_eq i ▸ continuousOn_centeredChartSymm I
        (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt (isOpen_ball.mem_nhds hy2)
    have hγ_mem : A.csymm i y ∈ tsupport (A.γ i : M → ℝ) := by
      by_contra hnot
      have hev : ∀ᶠ z in 𝓝 y, A.chartWeight i z = 0 := by
        filter_upwards [isOpen_ball.mem_nhds hy_ball,
          hcs_cont.preimage_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp hnot)] with z hzb hzγ
        rw [A.chartWeight_def, Set.indicator_of_mem hzb, show A.γ i (A.csymm i z) = 0 from hzγ,
          zero_mul]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hy
    have hη_nhds : ∀ᶠ x in 𝓝 (A.csymm i y), A.η i x = 1 :=
      (eventually_nhdsSet_iff_forall.mp (A.η_eq_one_nhds i)) _ hγ_mem
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [isOpen_ball.mem_nhds hy_ball, hcs_cont.preimage_mem_nhds hη_nhds] with z hzb hzη
    exact ⟨hzb, hzη⟩
  exact exists_smooth_cutoff_of_subset_interior (isClosed_tsupport (A.chartWeight i)) hsub

/-- **Globally elliptic extension** of a chartwise positive symmetric Laplacian `L` of order `2d`,
matching `localOpSymbol O O L i` on a neighborhood of `tsupport (A.chartWeight i)`. -/
theorem exists_elliptic_extension_laplacian [BoundarylessManifold I M]
    (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) :
    ∃ a_ext : ClassicalSymbol (Module.finrank ℝ E)
        (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
        (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((d + d : ℕ) : ℝ),
      a_ext.IsElliptic ∧
      ∀ x ∈ tsupport (A.chartWeight i), ∀ᶠ y in 𝓝 x, ∀ ξ,
        (localOpSymbol O O L i).toSymbol.coefficient (y, ξ) =
          a_ext.toSymbol.coefficient (y, ξ) := by
  obtain ⟨κ, _, _, hκ_one, hκ_ts⟩ := exists_chartWeight_eta_cutoff A i
  refine exists_elliptic_extension_of_re_inner_pos (localCoeffCLM O O L i)
    (contDiff_localCoeffCLM O O L i)
    (S := {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1})
    (isClosed_tsupport (A.chartWeight i))
    (fun y hy ↦ mem_interior_iff_mem_nhds.mpr ?_) ?_
  · filter_upwards [(eventually_nhdsSet_iff_forall.mp hκ_one) y hy] with z hz
    exact hκ_ts (subset_tsupport κ (by simp [hz]))
  · intro y hy ξ hξ v hv
    exact re_inner_principal_localOpSymbol_pos O L hL_pos i hy.1 hy.2 hξ hv

end LocalEllipticSymbols

end PaperLib.Geometry.IndexTheory
