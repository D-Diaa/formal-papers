module

public import PaperLib.Geometry.Riemannian.NashKuiperCorrugation
public import PaperLib.Geometry.Riemannian.NashKuiperStep
public import PaperLib.Geometry.Riemannian.NashKuiperSmooth

import TauCeti.Geometry.Manifold.PartitionOfUnity.Square

/-!
# Adapted Atlases and Primitive Manifold Steps for the Nash-Kuiper Theorem

This file constructs finite adapted atlases on a compact boundaryless Riemannian manifold
with respect to a smooth strictly short embedding, and lifts the Euclidean primitive
corrugation step to a primitive step on the manifold.

## Main definitions

* `TauCeti.NashKuiper.defectQuad`, `TauCeti.NashKuiper.defectBilin`: the metric defect
  quadratic and bilinear forms `‖v‖ ^ 2 - ‖df v‖ ^ 2` and `⟪v, w⟫ - ⟪df v, df w⟫`.
* `TauCeti.NashKuiper.AdaptedAtlas`: a finite smooth atlas with linear orthonormalizing
  chart maps and a square-root partition of unity such that the pullback metric defect is
  uniformly close to the Euclidean inner product on each chart ball.

## Main results

* `TauCeti.NashKuiper.exists_orthonormalize_posDef`: orthonormalizes a positive definite
  symmetric bilinear form on a finite-dimensional real vector space.
* `TauCeti.NashKuiper.exists_adaptedAtlas`: existence of an adapted atlas for a smooth
  strictly short embedding of a compact nonempty boundaryless Riemannian manifold.
* `TauCeti.NashKuiper.exists_manifoldPrimitiveStep`: performs a localized primitive
  corrugation step in a single chart of an adapted atlas while preserving smoothness,
  injectivity, and controlled metric defect estimates.
-/

public section

open Bundle Filter Function Manifold Metric Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold Topology
noncomputable section

namespace TauCeti
namespace NashKuiper

section DefectForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Metric defect quadratic form. -/
def defectQuad (f : M → F) (x : M) (v : TangentSpace I x) : ℝ :=
  ‖v‖ ^ 2 - ‖mvfderiv I f x v‖ ^ 2

/-- Metric defect bilinear form. -/
def defectBilin (f : M → F) (x : M) (v w : TangentSpace I x) : ℝ :=
  inner ℝ v w - inner ℝ (mvfderiv I f x v) (mvfderiv I f x w)

theorem defectQuad_apply (f : M → F) (x : M) (v : TangentSpace I x) :
    defectQuad I f x v = ‖v‖ ^ 2 - ‖mvfderiv I f x v‖ ^ 2 := by rfl

theorem defectBilin_apply (f : M → F) (x : M) (v w : TangentSpace I x) :
    defectBilin I f x v w = inner ℝ v w - inner ℝ (mvfderiv I f x v) (mvfderiv I f x w) := by rfl

theorem defectBilin_self (f : M → F) (x : M) (v : TangentSpace I x) :
    defectBilin I f x v v = defectQuad I f x v := by
  rw [defectBilin_apply, defectQuad_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem defectBilin_symm (f : M → F) (x : M) (v w : TangentSpace I x) :
    defectBilin I f x v w = defectBilin I f x w v :=
  congrArg₂ (· - ·) (real_inner_comm _ _) (real_inner_comm _ _)

theorem defectBilin_polar (f : M → F) (x : M) (v w : TangentSpace I x) :
    defectBilin I f x v w =
      (defectQuad I f x (v + w) - defectQuad I f x (v - w)) / 4 := by
  simp only [defectBilin_apply, defectQuad_apply, map_add, map_sub, norm_add_sq_real,
    norm_sub_sq_real]
  ring

theorem defectQuad_le_norm_sq (f : M → F) (x : M) (v : TangentSpace I x) :
    defectQuad I f x v ≤ ‖v‖ ^ 2 :=
  sub_le_self _ (sq_nonneg _)

theorem defectQuad_pos_of_strictlyShort {f : M → F}
    (hf : IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < defectQuad I f x v := by
  rw [defectQuad_apply, sub_pos, ← norm_mfderiv_eq_norm_mvfderiv]
  have := hf.isStrictlyShortMap.norm_mfderiv_lt x hv; gcongr

theorem defectQuad_nonneg_of_short {f : M → F}
    (hf : IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f) (x : M) (v : TangentSpace I x) :
    0 ≤ defectQuad I f x v :=
  (eq_or_ne v 0).elim
    (fun h ↦ by rw [h, defectQuad_apply, map_zero, norm_zero, norm_zero, sub_self]) fun h ↦
    (defectQuad_pos_of_strictlyShort I hf x h).le

private theorem cont_bilin [I.Boundaryless] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) 1 g) (u v : E) :
    ContinuousOn
      (fun z ↦ defectBilin I g ((extChartAt I p).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z v))
      (extChartAt I p).target := by
  have ho := isOpen_extChartAt_target (I := I) p
  have hs := contMDiffOn_extChartAt_symm (I := I) (n := 1) p
  have hf := (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hs)).continuousOn_fderiv_of_isOpen
    ho le_rfl
  have hq (w : E) : ContinuousOn
      (fun z ↦ defectQuad I g ((extChartAt I p).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z w)) (extChartAt I p).target :=
    (((hs.continuousOn_norm_mfderiv_apply le_rfl ho).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, trivial⟩).pow 2).sub <|
      ((hf.clm_apply (continuousOn_const (c := w))).norm.pow 2).congr fun z hz ↦
        congrArg (‖·‖ ^ 2)
          (fderiv_comp_extChartAt_symm_eq_mvfderiv hz (hg.mdifferentiable one_ne_zero _) w).symm
  exact (((hq (u + v)).sub (hq (u - v))).div_const 4).congr fun z _ ↦ by
    dsimp only [Pi.sub_apply]; rw [defectBilin_polar]
    congr 2 <;> [exact congrArg _ (map_add (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z) _ _).symm;
      exact congrArg _ (map_sub (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z) _ _).symm]

end DefectForms

/-- Every positive definite symmetric bilinear form on a finite-dimensional real vector space
is pulled back from the standard inner product on `EuclideanSpace ℝ (Fin n)` via a continuous
linear equivalence. -/
theorem exists_orthonormalize_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v, B u v = B v u)
    (hB_pos : ∀ u, u ≠ 0 → 0 < B u u) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ u v : E, inner ℝ (L u) (L v) = B u v := by
  subst hdim
  let c : InnerProductSpace.Core ℝ E := ⟨⟨⟨(B · ·)⟩, fun _ _ ↦ hB_symm _ _,
    fun u ↦ (eq_or_ne u 0).elim (fun h ↦ by simp [h]) fun h ↦ (hB_pos u h).le,
    by simp, by simp⟩, fun u h ↦ by_contra fun hu ↦ (hB_pos u hu).ne' h⟩
  have h [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
      ∃ L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ∀ u v, inner ℝ (L u) (L v) = inner ℝ u v :=
    let e := (stdOrthonormalBasis ℝ E).repr; ⟨e.toLinearEquiv, e.inner_map_map⟩
  obtain ⟨L, hL⟩ := @h (@InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ c)
    (InnerProductSpace.ofCore c.toCore) _
  exact ⟨L.toContinuousLinearEquiv, hL⟩

/-- Finite adapted Nash-Kuiper atlas. -/
structure AdaptedAtlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (n : ℕ) {N : ℕ} (f₀ : M → EuclideanSpace ℝ (Fin N)) where
  /-- Chart count. -/
  m : ℕ
  hm : 0 < m
  /-- Chart centers. -/
  center : Fin m → M
  /-- Orthonormalizing maps. -/
  linEquiv : Fin m → (E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- Outer radii. -/
  radius : Fin m → ℝ
  /-- Inner radii. -/
  rInner : Fin m → ℝ
  hrInner_pos : ∀ i, 0 < rInner i
  hrInner_lt : ∀ i, rInner i < radius i
  /-- Sqrt partition of unity. -/
  psi : Fin m → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯
  hpsi_nn : ∀ i x, 0 ≤ psi i x
  hpsi_sum_sq : ∀ x, ∑ i : Fin m, (psi i x) ^ 2 = 1
  hball_sub : ∀ i,
    Metric.ball (linEquiv i (extChartAt I (center i) (center i))) (radius i) ⊆
      linEquiv i '' (extChartAt I (center i)).target
  hsupp_sub : ∀ i,
    tsupport (psi i) ⊆
      (extChartAt I (center i)).source ∩
        (fun x ↦ linEquiv i (extChartAt I (center i) x)) ⁻¹'
          Metric.ball (linEquiv i (extChartAt I (center i) (center i))) (rInner i)
  hdefect_close : ∀ i,
    ∀ y ∈ Metric.ball (linEquiv i (extChartAt I (center i) (center i))) (radius i),
    ∀ a b : Fin n,
      |defectBilin I f₀
          ((extChartAt I (center i)).symm ((linEquiv i).symm y))
          (mfderiv 𝓘(ℝ, E) I (extChartAt I (center i)).symm ((linEquiv i).symm y)
            ((linEquiv i).symm (EuclideanSpace.basisFun (Fin n) ℝ a)))
          (mfderiv 𝓘(ℝ, E) I (extChartAt I (center i)).symm ((linEquiv i).symm y)
            ((linEquiv i).symm (EuclideanSpace.basisFun (Fin n) ℝ b))) -
        (if a = b then (1 : ℝ) else 0)| ≤ 1 / (8 * (n : ℝ))

namespace AdaptedAtlas

section Accessors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {n N : ℕ} {f₀ : M → EuclideanSpace ℝ (Fin N)}

/-- Forward adapted chart. -/
def chart (A : AdaptedAtlas I n f₀) (i : Fin A.m) (x : M) : EuclideanSpace ℝ (Fin n) :=
  A.linEquiv i (extChartAt I (A.center i) x)

/-- Inverse adapted chart. -/
def chartSymm (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n)) : M :=
  (extChartAt I (A.center i)).symm ((A.linEquiv i).symm y)

/-- Chart origin. -/
def origin (A : AdaptedAtlas I n f₀) (i : Fin A.m) : EuclideanSpace ℝ (Fin n) :=
  A.chart i (A.center i)

/-- Outer chart ball. -/
def ball (A : AdaptedAtlas I n f₀) (i : Fin A.m) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (A.origin i) (A.radius i)

/-- Closed inner chart ball. -/
def closedInner (A : AdaptedAtlas I n f₀) (i : Fin A.m) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall (A.origin i) (A.rInner i)

/-- Chart domain. -/
def chartDom (A : AdaptedAtlas I n f₀) (i : Fin A.m) : Set M :=
  (extChartAt I (A.center i)).source ∩ A.chart i ⁻¹' A.ball i

/-- Chart differential. -/
def dChart (A : AdaptedAtlas I n f₀) (i : Fin A.m) (x : M) (v : TangentSpace I x) :
    EuclideanSpace ℝ (Fin n) :=
  A.linEquiv i (mvfderiv I (extChartAt I (A.center i)) x v)

/-- Inverse chart differential. -/
def dChartSymm (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) : TangentSpace I (A.chartSymm i y) :=
  mfderiv 𝓘(ℝ, E) I (extChartAt I (A.center i)).symm ((A.linEquiv i).symm y)
    ((A.linEquiv i).symm w)

/-- Partition function in chart. -/
def psiChart (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Set.indicator (A.ball i) (fun z ↦ A.psi i (A.chartSymm i z)) y

theorem closedInner_subset_ball (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    A.closedInner i ⊆ A.ball i :=
  closedBall_subset_ball (A.hrInner_lt i)

theorem isOpen_ball (A : AdaptedAtlas I n f₀) (i : Fin A.m) : IsOpen (A.ball i) :=
  Metric.isOpen_ball

theorem defectBilin_close (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) (a b : Fin n) :
    |defectBilin I f₀ (A.chartSymm i y)
        (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ a))
        (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ b)) -
      (if a = b then (1 : ℝ) else 0)| ≤ 1 / (8 * (n : ℝ)) :=
  A.hdefect_close i y hy a b

theorem symm_mem_target (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) :
    (A.linEquiv i).symm y ∈ (extChartAt I (A.center i)).target := by
  obtain ⟨_, hz, rfl⟩ := A.hball_sub i hy; simpa using hz

theorem chartSymm_chart (A : AdaptedAtlas I n f₀) (i : Fin A.m) {x : M}
    (hx : x ∈ (extChartAt I (A.center i)).source) :
    A.chartSymm i (A.chart i x) = x := by
  simp only [chartSymm, chart, (A.linEquiv i).symm_apply_apply]
  exact (extChartAt I (A.center i)).left_inv hx

theorem chart_chartSymm (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) :
    A.chart i (A.chartSymm i y) = y := by
  simp only [chart, chartSymm, (extChartAt I (A.center i)).right_inv (A.symm_mem_target i hy),
    (A.linEquiv i).apply_symm_apply]

theorem chartSymm_mem_source (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) :
    A.chartSymm i y ∈ (extChartAt I (A.center i)).source :=
  (extChartAt I (A.center i)).map_target (A.symm_mem_target i hy)

theorem chartSymm_mem_chartDom (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) :
    A.chartSymm i y ∈ A.chartDom i :=
  ⟨A.chartSymm_mem_source i hy, by simpa [A.chart_chartSymm i hy]⟩

private theorem cont_ch (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    ContinuousOn (A.chart i) (extChartAt I (A.center i)).source :=
  (A.linEquiv i).continuous.comp_continuousOn (continuousOn_extChartAt _)

theorem isOpen_chartDom (A : AdaptedAtlas I n f₀) (i : Fin A.m) : IsOpen (A.chartDom i) :=
  (A.cont_ch i).isOpen_inter_preimage (isOpen_extChartAt_source _) Metric.isOpen_ball

theorem tsupport_psi_subset_chartDom (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    tsupport (A.psi i) ⊆ A.chartDom i := fun _ hx ↦
  ⟨(A.hsupp_sub i hx).1, ball_subset_ball (A.hrInner_lt i).le (A.hsupp_sub i hx).2⟩

theorem chart_image_tsupport_subset_ball (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    A.chart i '' tsupport (A.psi i) ⊆ A.ball i :=
  fun _ ⟨_, hx, h⟩ ↦ h ▸ (A.tsupport_psi_subset_chartDom i hx).2

theorem isCompact_chart_image_tsupport [CompactSpace M] (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    IsCompact (A.chart i '' tsupport (A.psi i)) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn <|
    (A.cont_ch i).mono fun _ hx ↦ (A.hsupp_sub i hx).1

theorem chart_injOn_chartDom (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    Set.InjOn (A.chart i) (A.chartDom i) := fun _ h₁ _ h₂ h ↦ by
  simpa [A.chartSymm_chart i h₁.1, A.chartSymm_chart i h₂.1] using congrArg (A.chartSymm i) h

theorem chartSymm_injOn_ball (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    Set.InjOn (A.chartSymm i) (A.ball i) := fun _ h₁ _ h₂ h ↦ by
  simpa [A.chart_chartSymm i h₁, A.chart_chartSymm i h₂] using congrArg (A.chart i) h

theorem contMDiffOn_chart [IsManifold I ∞ M] (A : AdaptedAtlas I n f₀)
    (i : Fin A.m) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (A.chart i) (A.chartDom i) :=
  (A.linEquiv i).contDiff.contMDiff.comp_contMDiffOn <|
    (contMDiffOn_extChartAt (I := I) (x := A.center i)).mono fun _ h ↦
      extChartAt_source I (A.center i) ▸ h.1

theorem contMDiffOn_chartSymm [IsManifold I ∞ M] (A : AdaptedAtlas I n f₀)
    (i : Fin A.m) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (A.chartSymm i) (A.ball i) :=
  (contMDiffOn_extChartAt_symm _).comp (A.linEquiv i).symm.contDiff.contMDiff.contMDiffOn
    fun _ ↦ A.symm_mem_target i

theorem contDiffOn_comp_chartSymm [IsManifold I ∞ M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
    ContDiffOn ℝ ∞ (g ∘ A.chartSymm i) (A.ball i) :=
  contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (A.contMDiffOn_chartSymm i))

theorem psiChart_comp_chart (A : AdaptedAtlas I n f₀) (i : Fin A.m) {x : M}
    (hx : x ∈ A.chartDom i) : A.psiChart i (A.chart i x) = A.psi i x := by
  have h : A.chart i x ∈ A.ball i := hx.2
  rw [psiChart, indicator_of_mem h, A.chartSymm_chart i hx.1]

theorem psiChart_eq_zero_of_notMem (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ A.chart i '' tsupport (A.psi i)) :
    A.psiChart i y = 0 := by
  by_cases h : y ∈ A.ball i
  · rw [psiChart, indicator_of_mem h]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨_, hm, A.chart_chartSymm i h⟩
  · simp [psiChart, h]

theorem psiChart_nonneg (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ A.psiChart i y := by
  by_cases h : y ∈ A.ball i <;> simp [psiChart, h, A.hpsi_nn]

theorem psiChart_le_one (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n)) :
    A.psiChart i y ≤ 1 := by
  by_cases h : y ∈ A.ball i
  · rw [psiChart, indicator_of_mem h]
    nlinarith [A.hpsi_nn i (A.chartSymm i y), A.hpsi_sum_sq (A.chartSymm i y),
      Finset.single_le_sum (f := fun j ↦ A.psi j (A.chartSymm i y) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)]
  · simp [psiChart, h]

theorem contDiff_psiChart [IsManifold I ∞ M] [CompactSpace M]
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) :
    ContDiff ℝ ∞ (A.psiChart i) :=
  contMDiff_iff_contDiff.1 <| contMDiff_of_contMDiffOn_of_zero_outside Metric.isOpen_ball
    (A.isCompact_chart_image_tsupport i).isClosed (A.chart_image_tsupport_subset_ball i)
    (contMDiffOn_iff_contDiffOn.2 <| (A.contDiffOn_comp_chartSymm i (A.psi i).contMDiff).congr
      fun _ h ↦ indicator_of_mem h _)
    fun _ ↦ A.psiChart_eq_zero_of_notMem i

private theorem fd_symm [I.Boundaryless] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {g : M → F} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (A.chartSymm i y)) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (g ∘ A.chartSymm i) y w =
      fderiv ℝ (g ∘ (extChartAt I (A.center i)).symm) ((A.linEquiv i).symm y)
        ((A.linEquiv i).symm w) :=
  congrArg (· w) ((mdifferentiableAt_iff_differentiableAt.1 <| hg.comp ((A.linEquiv i).symm y) <|
    ((contMDiffOn_extChartAt_symm _).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (A.symm_mem_target i hy))).mdifferentiableAt
      one_ne_zero).hasFDerivAt.comp y (A.linEquiv i).symm.hasFDerivAt).fderiv

theorem fderiv_comp_chartSymm [I.Boundaryless] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {g : M → F} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (A.chartSymm i y)) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (g ∘ A.chartSymm i) y w = mvfderiv I g (A.chartSymm i y) (A.dChartSymm i y w) := by
  rw [A.fd_symm i hy hg]
  exact fderiv_comp_extChartAt_symm_eq_mvfderiv (A.symm_mem_target i hy) hg _

theorem mvfderiv_eq_fderiv_comp_chartSymm [I.Boundaryless] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    {g : M → F} {x : M} (hx : x ∈ A.chartDom i)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (v : TangentSpace I x) :
    mvfderiv I g x v = fderiv ℝ (g ∘ A.chartSymm i) (A.chart i x) (A.dChart i x v) := by
  rw [A.fd_symm i hx.2 (by rwa [A.chartSymm_chart i hx.1])]
  simp only [chart, dChart, (A.linEquiv i).symm_apply_apply]
  exact mvfderiv_eq_fderiv_comp_extChartAt_symm hx.1 hg v

theorem dChartSymm_zero (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n)) :
    A.dChartSymm i y 0 = 0 := by
  simp only [dChartSymm, map_zero]; exact map_zero _

theorem dChartSymm_add (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y u v : EuclideanSpace ℝ (Fin n)) :
    A.dChartSymm i y (u + v) = A.dChartSymm i y u + A.dChartSymm i y v := by
  simp only [dChartSymm, map_add]; exact map_add _ _ _

theorem dChartSymm_smul (A : AdaptedAtlas I n f₀) (i : Fin A.m) (y : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    A.dChartSymm i y (c • u) = c • A.dChartSymm i y u := by
  simp only [dChartSymm, map_smul]; exact map_smul _ _ _

theorem dChartSymm_sum {ι : Type*} (A : AdaptedAtlas I n f₀) (i : Fin A.m)
    (y : EuclideanSpace ℝ (Fin n)) (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin n)) :
    A.dChartSymm i y (∑ a ∈ s, g a) = ∑ a ∈ s, A.dChartSymm i y (g a) := by
  simp only [dChartSymm, map_sum]; exact map_sum _ _ _

theorem defectBilin_chartSymm_eq_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) (g : M → F) (y u v : EuclideanSpace ℝ (Fin n)) :
    defectBilin I g (A.chartSymm i y) (A.dChartSymm i y u) (A.dChartSymm i y v) =
      ∑ a : Fin n, ∑ b : Fin n,
        defectBilin I g (A.chartSymm i y)
          (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ a))
          (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ b)) * u a * v b := by
  have hT w : A.dChartSymm i y w =
      ∑ a, w a • A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ a) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [A.dChartSymm_sum, A.dChartSymm_smul]
  rw [defectBilin_apply, hT u, hT v, map_sum, map_sum]
  simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← Finset.sum_sub_distrib, defectBilin_apply]
  congr 1; ext; congr 1; ext; ring

theorem defectQuad_chartSymm_eq_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) (g : M → F) (y w : EuclideanSpace ℝ (Fin n)) :
    defectQuad I g (A.chartSymm i y) (A.dChartSymm i y w) =
      ∑ a : Fin n, ∑ b : Fin n,
        defectBilin I g (A.chartSymm i y)
          (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ a))
          (A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ b)) * w a * w b := by
  rw [← defectBilin_self]; exact A.defectBilin_chartSymm_eq_sum i g y w w

theorem defectQuad_chartSymm_bounds (A : AdaptedAtlas I n f₀) (hn : 0 < n) (i : Fin A.m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) (w : EuclideanSpace ℝ (Fin n)) :
    (7 / 8 : ℝ) * ‖w‖ ^ 2 ≤ defectQuad I f₀ (A.chartSymm i y) (A.dChartSymm i y w) ∧
    defectQuad I f₀ (A.chartSymm i y) (A.dChartSymm i y w) ≤ (9 / 8 : ℝ) * ‖w‖ ^ 2 := by
  have h : |defectQuad I f₀ (A.chartSymm i y) (A.dChartSymm i y w) - ‖w‖ ^ 2| ≤
      (1 / 8 : ℝ) * ‖w‖ ^ 2 := by
    have hs : ∑ a, ∑ b, (|w a| ^ 2 + |w b| ^ 2) = 2 * n * ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Real.norm_eq_abs, two_mul, add_mul]
    have hnw a : ‖w a‖ ^ 2 = ∑ b, (if a = b then (1 : ℝ) else 0) * w a * w b := by
      simp [Real.norm_eq_abs, sq]
    conv_lhs =>
      rw [A.defectQuad_chartSymm_eq_sum, EuclideanSpace.norm_sq_eq]
      simp only [hnw, ← Finset.sum_sub_distrib, ← sub_mul]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun b _ ↦
        show _ ≤ (1 / (8 * (n : ℝ))) * ((|w a| ^ 2 + |w b| ^ 2) / 2) by
          rw [abs_mul, abs_mul, mul_assoc]
          gcongr
          · exact A.defectBilin_close i hy a b
          · nlinarith [sq_nonneg (|w a| - |w b|)]).trans ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [hs]
    nlinarith [one_div_mul_cancel (show (8 * (n : ℝ)) ≠ 0 by positivity)]
  constructor <;> linarith [abs_le.1 h]

theorem defectQuad_dChart_eq [I.Boundaryless] [IsManifold I 1 M]
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) {x : M} (hx : x ∈ A.chartDom i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : M → F}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (v : TangentSpace I x) :
    defectQuad I g (A.chartSymm i (A.chart i x)) (A.dChartSymm i (A.chart i x) (A.dChart i x v)) =
      defectQuad I g x v := by
  rw [defectQuad_apply, defectQuad_apply,
    ← A.fderiv_comp_chartSymm i hx.2 (by rwa [A.chartSymm_chart i hx.1]),
    ← A.mvfderiv_eq_fderiv_comp_chartSymm i hx hg v]
  congr 2
  have h1 (z : E) (hz : z = extChartAt I (A.center i) x) :
      ‖mfderiv 𝓘(ℝ, E) I (extChartAt I (A.center i)).symm z
        ((A.linEquiv i).symm (A.dChart i x v))‖ = ‖v‖ := by
    subst hz; simp only [dChart, (A.linEquiv i).symm_apply_apply]
    exact norm_mfderiv_extChartAt_symm_comp hx.1 v
  exact h1 _ ((A.linEquiv i).symm_apply_apply _)

theorem defectQuad_bounds [I.Boundaryless] [IsManifold I 1 M]
    (A : AdaptedAtlas I n f₀) (hn : 0 < n) (i : Fin A.m) {x : M} (hx : x ∈ A.chartDom i)
    (hf₀ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f₀ x) (v : TangentSpace I x) :
    (7 / 8 : ℝ) * ‖A.dChart i x v‖ ^ 2 ≤ defectQuad I f₀ x v ∧
    defectQuad I f₀ x v ≤ (9 / 8 : ℝ) * ‖A.dChart i x v‖ ^ 2 :=
  A.defectQuad_dChart_eq i hx hf₀ v ▸ A.defectQuad_chartSymm_bounds hn i hx.2 _

theorem norm_dChart_le [I.Boundaryless] [IsManifold I 1 M]
    (A : AdaptedAtlas I n f₀) (hn : 0 < n) (i : Fin A.m) {x : M} (hx : x ∈ A.chartDom i)
    (hf₀ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f₀ x) (v : TangentSpace I x) :
    ‖A.dChart i x v‖ ≤ 2 * ‖v‖ := by
  nlinarith [(A.defectQuad_bounds hn i hx hf₀ v).1, defectQuad_le_norm_sq I f₀ x v,
    norm_nonneg (A.dChart i x v), norm_nonneg v]

theorem continuousOn_defectBilin_chartSymm [I.Boundaryless] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) 1 g)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn
      (fun y ↦ defectBilin I g (A.chartSymm i y) (A.dChartSymm i y u) (A.dChartSymm i y v))
      (A.ball i) :=
  (cont_bilin I (A.center i) hg ((A.linEquiv i).symm u)
    ((A.linEquiv i).symm v)).comp (A.linEquiv i).symm.continuous.continuousOn
    fun _ ↦ A.symm_mem_target i

end Accessors

end AdaptedAtlas

/-- Every smooth strictly short embedding of a compact nonempty boundaryless Riemannian manifold
admits a finite adapted Nash-Kuiper atlas. -/
theorem exists_adaptedAtlas
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [Nonempty M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    {f₀ : M → EuclideanSpace ℝ (Fin N)}
    (hf₀_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f₀)
    (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀) :
    Nonempty (AdaptedAtlas I n f₀) := by
  classical
  let φ (p : M) := extChartAt I p
  have hn0 (p : M) := (isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target p)
  let T p := mfderiv 𝓘(ℝ, E) I (φ p).symm (φ p p)
  let B p : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    ((innerₗ _).comp (T p).toLinearMap).compl₂ (T p).toLinearMap -
      ((innerₗ _).comp (mvfderiv I f₀ _ ∘L T p).toLinearMap).compl₂
        (mvfderiv I f₀ _ ∘L T p).toLinearMap
  have hL p := exists_orthonormalize_posDef hdim (B p)
    (fun _ _ ↦ defectBilin_symm I f₀ _ _ _) fun u hu ↦ by
      rw [show B p u u = defectQuad I f₀ _ (T p u) from defectBilin_self I f₀ _ (T p u)]
      exact defectQuad_pos_of_strictlyShort I hf₀ _ fun h0 ↦ hu <| by
        have h1 := fderiv_comp_extChartAt_symm_eq_mvfderiv (mem_extChartAt_target p)
          (mdifferentiableAt_extChartAt
            (extChartAt_source I p ▸ (φ p).map_target (mem_extChartAt_target p))) u
        rw [EventuallyEq.fderiv_eq (eventually_of_mem (hn0 p) fun _ ↦ (φ p).right_inv :
          (φ p ∘ (φ p).symm) =ᶠ[𝓝 _] id), fderiv_id, h0, map_zero] at h1
        exact h1
  let L p := (hL p).choose
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hR1 p := Metric.mem_nhds_iff.1 <| (L p).symm.continuous.continuousAt.eventually <| by
    rw [(L p).symm_apply_apply]
    exact Eventually.and (hn0 p) <| eventually_all.2 fun q : Fin n × Fin n ↦
      ((cont_bilin I p (hf₀_sm.of_le (by simp)) ((L p).symm (e q.1))
        ((L p).symm (e q.2))).continuousAt (hn0 p)).eventually
        (closedBall_mem_nhds _ (ε := 1 / (8 * (n : ℝ))) (by positivity))
  let R p := (hR1 p).choose
  have hR p : 0 < R p := (hR1 p).choose_spec.1
  let U p := (φ p).source ∩
    (fun x ↦ L p (φ p x)) ⁻¹' ball (L p (φ p p)) (R p / 2)
  have hU p : IsOpen (U p) :=
    ((L p).continuous.comp_continuousOn (continuousOn_extChartAt p)).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
    mem_iUnion.2 ⟨x, mem_extChartAt_source x, mem_ball_self (half_pos (hR x))⟩
  let c : Fin s.card → M := fun i ↦ (s.equivFin.symm i).1
  have hc x : ∃ i, x ∈ U (c i) :=
    let ⟨y, hy, h⟩ := mem_iUnion₂.1 (hs (mem_univ x)); ⟨s.equivFin ⟨y, hy⟩, by simpa [c] using h⟩
  obtain ⟨ρ, hρ, psi, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate_sq
    (I := I) isClosed_univ (U ∘ c) (fun i ↦ hU (c i)) fun x _ ↦ mem_iUnion.2 (hc x)
  exact ⟨⟨s.card, Nonempty.elim ‹_› fun x ↦ (hc x).choose.pos,
    c, L ∘ c, R ∘ c, fun i ↦ R (c i) / 2, fun i ↦ half_pos (hR (c i)),
    fun i ↦ half_lt_self (hR (c i)), psi, fun i x ↦ (hp i x).1,
    fun x ↦ by
      simpa [finsum_eq_sum_of_fintype, fun i ↦ (hp i x).2] using ρ.sum_eq_one (mem_univ x),
    fun i y hy ↦ ⟨(L (c i)).symm y, ((hR1 (c i)).choose_spec.2 hy).1,
      (L (c i)).apply_symm_apply y⟩,
    fun i ↦ (closure_mono fun _ h ↦ by simpa [(hp i _).2] using h).trans (hρ i),
    fun i y hy a b ↦ by
      have hz := ((hR1 (c i)).choose_spec.2 hy).2 (a, b)
      rw [Real.dist_eq] at hz
      exact (show B (c i) ((L (c i)).symm (e a)) ((L (c i)).symm (e b)) =
        if a = b then 1 else 0 from ((hL (c i)).choose_spec _ _).symm.trans
          (by simp [L, orthonormal_iff_ite.1 e.orthonormal])) ▸ hz⟩⟩

/-- Lifts a Euclidean primitive corrugation step into a single chart of an adapted atlas,
preserving smoothness and injectivity while adding an approximate rank-one metric increment. -/
theorem exists_manifoldPrimitiveStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (hn : 0 < n) (hN : n + 1 ≤ N)
    {f₀ : M → EuclideanSpace ℝ (Fin N)}
    (hf₀_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f₀)
    (hf₀_ss : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀)
    (A : AdaptedAtlas I n f₀) (i : Fin A.m) (p : Fin n × Fin n)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hf_inj : Injective f)
    {c_min c_lb : ℝ} (hc_pos : 0 < c_min) (hc_lt : c_min < c_lb)
    (hf_lb : ∀ y ∈ A.ball i, ∀ w, c_lb * ‖w‖ ≤ ‖fderiv ℝ (f ∘ A.chartSymm i) y w‖)
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha_sm : ContDiff ℝ ∞ a)
    (ha_supp : tsupport a ⊆ A.chart i '' tsupport (A.psi i))
    (ha_nn : ∀ y, 0 ≤ a y)
    {M_a : ℝ} (hMa_nn : 0 ≤ M_a)
    (hMa_small : M_a ≤ c_min / (16 * (2 : ℝ) ^ n))
    (ha_bd : ∀ y, a y ≤ M_a)
    {ν τ η : ℝ} (hν : 0 < ν) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ f_new : M → EuclideanSpace ℝ (Fin N),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f_new ∧
      (∀ x, x ∉ tsupport (A.psi i) → f_new x = f x) ∧
      Injective f_new ∧
      (∀ x, ‖f_new x - f x‖ < ν) ∧
      (∀ x (v : TangentSpace I x),
        ‖mvfderiv I f_new x v - mvfderiv I f x v‖ ≤
          ((2 : ℝ) ^ n * ((3 / 2 : ℝ) * M_a) + η) * 2 * ‖v‖) ∧
      (∀ x (v : TangentSpace I x),
        let a_man : ℝ := Set.indicator (A.chartDom i) (fun z ↦ a (A.chart i z)) x
        |‖mvfderiv I f_new x v‖ ^ 2 - ‖mvfderiv I f x v‖ ^ 2 -
            a_man ^ 2 * inner ℝ (rankOneDir p) (A.dChart i x v) ^ 2| ≤
          ((M_a ^ 2 / (4 * c_min ^ 2)) * a_man ^ 2 + τ) * (8 / 7 : ℝ) * defectQuad I f₀ x v) ∧
      (∀ x (v : TangentSpace I x),
        ‖mvfderiv I f x v‖ ^ 2 - τ * (8 / 7 : ℝ) * defectQuad I f₀ x v ≤
          ‖mvfderiv I f_new x v‖ ^ 2) := by
  classical
  let Q := householderUnit hn (rankOneDir p)
  have hQ w : (Q.symm w) ⟨0, hn⟩ = inner ℝ (rankOneDir p) w := by
    rw [← EuclideanSpace.inner_basisFun_real, real_inner_comm, ← Q.inner_map_map,
      householderUnit_basis_zero hn _ (norm_rankOneDir p), Q.apply_symm_apply]
  let K := tsupport (A.psi i)
  let B := Q ⁻¹' A.ball i
  have hB : IsOpen B := isOpen_ball.preimage Q.continuous
  have hK : IsCompact (Q.symm '' (A.chart i '' K)) :=
    (A.isCompact_chart_image_tsupport i).image Q.symm.continuous
  have fd {g : _ → EuclideanSpace ℝ (Fin N)} {s} (ho : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
      (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {z} (hz : L z ∈ s) w :
      fderiv ℝ (g ∘ L) z w = fderiv ℝ g (L z) (L w) :=
    congrArg (· w) (((hg.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds hz)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  let U := (extChartAt I (A.center i)).source ∩ A.chart i ⁻¹' ball (A.origin i) (A.rInner i)
  have hU : IsOpen U :=
    (A.cont_ch i).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  obtain ⟨δ, hδ, hth⟩ :=
    ((isClosed_tsupport _).isCompact.image hf_sm.continuous).exists_thickening_subset_open
      (hU.isClosed_compl.isCompact.image hf_sm.continuous).isClosed.isOpen_compl
      fun _ ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩ ↦ hy (hf_inj (hfy.trans hfx.symm) ▸ A.hsupp_sub i hx)
  obtain ⟨u, us, uo, ui, u0, u1, uq, ul⟩ :=
    exists_euclideanPrimitiveStep hn hN hB hK
      ((isCompact_closedBall _ _).image Q.symm.continuous)
      (by rintro _ ⟨_, h, rfl⟩; simpa [B] using A.chart_image_tsupport_subset_ball i h)
      (by rintro _ ⟨_, h, rfl⟩; simpa [B] using A.closedInner_subset_ball i h)
      ((A.contDiffOn_comp_chartSymm i hf_sm).comp Q.contDiff.contDiffOn fun _ h ↦ h)
      (by
        rintro _ ⟨_, h₁, rfl⟩ _ ⟨_, h₂, rfl⟩ h
        rw [A.chartSymm_injOn_ball i (A.closedInner_subset_ball i h₁)
          (A.closedInner_subset_ball i h₂) (hf_inj (by simpa using h))])
      hc_pos hc_lt
      (fun z hz w ↦ by
        rw [fd isOpen_ball (A.contDiffOn_comp_chartSymm i hf_sm) Q hz, ← Q.norm_map w]
        exact hf_lb _ hz _)
      (ha_sm.comp Q.contDiff)
      (closure_minimal (fun z hz ↦ ⟨Q z, ha_supp (subset_tsupport a hz), Q.symm_apply_apply z⟩)
        hK.isClosed)
      (fun z ↦ ha_nn (Q z)) hMa_nn hMa_small (fun z ↦ ha_bd (Q z)) (lt_min hν hδ) hτ hη
  let g x := if x ∈ A.chartDom i then u (Q.symm (A.chart i x)) else f x
  have ho : ∀ x ∉ K, g x = f x := fun x hx ↦ by
    dsimp only [g]; split_ifs with h
    · rw [uo _ fun ⟨_, ⟨_, h', he'⟩, he⟩ ↦ hx (A.chart_injOn_chartDom i
        (A.tsupport_psi_subset_chartDom i h') h (he'.trans (Q.symm.injective he)) ▸ h')]
      simp [A.chartSymm_chart i h.1]
    · rfl
  have h0 {x} (hx : x ∉ A.chartDom i) : g =ᶠ[𝓝 x] f := eventually_of_mem
    ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦
      hx (A.tsupport_psi_subset_chartDom i h)) ho
  have hs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g := fun x ↦
    if hx : x ∈ A.chartDom i then
      let hD := (A.isOpen_chartDom i).mem_nhds hx
      (((contMDiffOn_iff_contDiffOn.2 us).comp
        (Q.symm.contDiff.contMDiff.comp_contMDiffOn (A.contMDiffOn_chart i))
        fun _ h ↦ by simpa [B] using h.2).contMDiffAt hD).congr_of_eventuallyEq
        (eventually_of_mem hD fun _ h ↦ by simp [g, h])
    else (hf_sm x).congr_of_eventuallyEq (h0 hx)
  have hC (x) : ‖g x - f x‖ < min ν δ := by
    dsimp only [g]; split_ifs with h
    · simpa [A.chartSymm_chart i h.1] using u0 (Q.symm (A.chart i x))
    · simpa using lt_min hν hδ
  have hi : Injective g := by
    have hD : U ⊆ A.chartDom i := fun _ h ↦ ⟨h.1, ball_subset_ball (A.hrInner_lt i).le h.2⟩
    have h1 {x y} (hy : y ∉ U) (hxy : g x = g y) : x = y := by
      rw [ho y fun h ↦ hy (A.hsupp_sub i h)] at hxy
      exact if hx : x ∈ K then (hth (mem_thickening_iff.2 ⟨f x, ⟨x, hx, rfl⟩, by
        simpa [dist_eq_norm, hxy] using (hC x).trans_le (min_le_right _ _)⟩)
        ⟨y, hy, rfl⟩).elim else hf_inj (ho x hx ▸ hxy)
    exact fun x y hxy ↦ if hx : x ∈ U then if hy : y ∈ U then
      A.chart_injOn_chartDom i (hD hx) (hD hy) <| Q.symm.injective <|
        ui ⟨_, ball_subset_closedBall hx.2, rfl⟩ ⟨_, ball_subset_closedBall hy.2, rfl⟩
          (by simpa [g, hD hx, hD hy] using hxy)
      else h1 hy hxy else (h1 hx hxy.symm).symm
  refine ⟨g, hs, ho, hi, fun x ↦ (hC x).trans_le (min_le_left _ _), ?_⟩
  simp only [← forall_and]
  intro x v
  by_cases hx : x ∈ A.chartDom i
  · let z := Q.symm (A.chart i x)
    let w := Q.symm (A.dChart i x v)
    have hz : Q.symm (A.chart i x) ∈ B := by simpa [B] using hx.2
    have he : (g ∘ A.chartSymm i) =ᶠ[𝓝 (A.chart i x)] (u ∘ Q.symm) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx.2) fun y hy ↦ by
        simp [g, A.chartSymm_mem_chartDom i hy, A.chart_chartSymm i hy]
    have h2 : mvfderiv I f x v = fderiv ℝ ((f ∘ A.chartSymm i) ∘ Q) z w := by
      rw [A.mvfderiv_eq_fderiv_comp_chartSymm i hx (hf_sm.mdifferentiable (by simp) x),
        fd isOpen_ball (A.contDiffOn_comp_chartSymm i hf_sm) Q hz]
      simp [w]
    have hl : (7 / 8 : ℝ) * ‖w‖ ^ 2 ≤ defectQuad I f₀ x v := (Q.symm.norm_map _).symm ▸
      (A.defectQuad_bounds hn i hx (hf₀_sm.mdifferentiable (by simp) x) v).1
    have hd : ‖w‖ ≤ 2 * ‖v‖ := (Q.symm.norm_map _).symm ▸
      A.norm_dChart_le hn i hx (hf₀_sm.mdifferentiable (by simp) x) v
    rw [A.mvfderiv_eq_fderiv_comp_chartSymm i hx (hs.mdifferentiable (by simp) x), he.fderiv_eq,
      fd hB us Q.symm hz (A.dChart i x v), h2]
    refine ⟨?_, ?_, by nlinarith [ul z hz w]⟩
    · rw [← sub_apply]
      let df := fderiv ℝ u z - fderiv ℝ ((f ∘ A.chartSymm i) ∘ Q) z
      nlinarith [u1 z hz, df.le_opNorm w, norm_nonneg w, norm_nonneg df]
    · rw [indicator_of_mem hx]
      have hq := uq z hz w
      dsimp only [comp_apply, z] at hq
      rw [Q.apply_symm_apply, hQ] at hq
      nlinarith [show (0 : ℝ) ≤ (M_a ^ 2 / (4 * c_min ^ 2)) * a (A.chart i x) ^ 2 + τ by
        positivity]
  · rw [(h0 hx).mvfderiv_eq]
    have := defectQuad_nonneg_of_short I hf₀_ss x v
    exact ⟨by rw [sub_self, norm_zero]; positivity,
      (show _ ≤ (0 : ℝ) by simp [hx]).trans (by positivity), by nlinarith⟩

end NashKuiper
end TauCeti

end
