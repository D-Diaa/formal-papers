module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

public section

open Bundle Filter Finset Function Manifold Metric Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold Topology
noncomputable section

namespace TauCeti
namespace NashKuiper

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma evS {f : M → F} {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (f ∘ (extChartAt I x₀).symm) ∘ extChartAt I x₀ =ᶠ[𝓝 x] f :=
  eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun y hy ↦ by
    rw [comp_apply, comp_apply, (extChartAt I x₀).left_inv hy]

private lemma smS {x₀ : M} {y : E} (a : ℝ) (w : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (a • w) =
      a • mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w :=
  (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).map_smul a w

private lemma pBd {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (h : ∀ x ∈ K, 0 < f x) :
    ∃ c C, 0 < c ∧ 0 < C ∧ (∀ x ∈ K, c ≤ f x ∧ f x ≤ C) ∧ ((∀ x ∈ K, f x < 1) → C < 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, 1 / 2, by positivity, by positivity, by simp, fun _ ↦ by linarith⟩
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hf
    obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hf
    exact ⟨f p, f q, h p hp, h q hq, fun x hx ↦ ⟨hmin hx, hmax hx⟩, fun h1 ↦ h1 q hq⟩

private lemma iSm {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ x, 0 < f x) :
    ∃ c > 0, ∀ x ∈ s, c ≤ f x := by
  have hs : 0 ≤ ∑ x ∈ s, (f x)⁻¹ := sum_nonneg fun x _ ↦ inv_nonneg.mpr (hf x).le
  refine ⟨(1 + ∑ x ∈ s, (f x)⁻¹)⁻¹, by positivity, fun x hx ↦ ?_⟩
  have := single_le_sum (fun y _ ↦ inv_nonneg.mpr (hf y).le) hx
  rw [inv_le_comm₀ (by positivity) (hf x)]; linarith

private lemma bCv [CompactSpace M] {P : Set M → Prop} {Q : Prop}
    (k : ∀ (s : Finset M) (U : M → Set M),
      (∀ x, IsOpen (U x)) → (∀ x, ∃ y ∈ s, x ∈ U y) → (∀ x, P (U x)) → Q)
    (h : ∀ x : M, ∃ r > 0,
      P ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r)) : Q := by
  choose r hr hP using h
  let U x := (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (r x)
  have ho x : IsOpen (U x) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_extChartAt_source x, mem_ball_self (hr x)⟩
  exact k s U ho (fun x ↦ by simpa using hs (mem_univ x)) hP

theorem contMDiff_of_contMDiffOn_of_zero_outside {n : ℕ∞ω} {U S : Set M}
    (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U) {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) (hzero : ∀ x, x ∉ S → f x = 0) :
    ContMDiff I 𝓘(ℝ, F) n f := by
  intro x
  by_cases hx : x ∈ U
  · exact hf.contMDiffAt (hU.mem_nhds hx)
  · exact (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (eventually_of_mem (hS.isOpen_compl.mem_nhds fun h ↦ hx (hSU h)) hzero)

private lemma mvF [IsManifold I 1 M] {f : M → F} {x₀ x : M} {L : E →L[ℝ] F}
    (hx : x ∈ (extChartAt I x₀).source)
    (h : HasFDerivAt (f ∘ (extChartAt I x₀).symm) L (extChartAt I x₀ x))
    (v : TangentSpace I x) :
    mvfderiv I f x v = L (mvfderiv I (extChartAt I x₀) x v) := by
  have hc := mvfderiv_comp_hasFDerivAt h
    (mdifferentiableAt_extChartAt ((extChartAt_source I x₀).symm ▸ hx)) v
  rwa [(evS hx).mvfderiv_eq] at hc

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma dST {g : M → F} {x₀ : M} {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g ((extChartAt I x₀).symm y)) :
    DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) y :=
  mdifferentiableAt_iff_differentiableAt.mp
    (hg.comp y ((mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt
      (by simp [I.range_eq_univ])))

private lemma dS {g : M → F} {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) :=
  dST ((extChartAt I x₀).map_source hx) (by rwa [(extChartAt I x₀).left_inv hx])

private lemma ijS {x₀ : M} {y : E} (hy : y ∈ (extChartAt I x₀).target) {w : E}
    (hw : mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w = 0) : w = 0 := by
  have h := congrArg (fun T ↦ T (w : TangentSpace 𝓘(ℝ, E) y))
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy)
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  have h' : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) = w := h
  rw [hw, map_zero] at h'
  exact h'.symm

private lemma cFS {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (x₀ : M) :
    ContinuousOn (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀).target :=
  (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm x₀))).continuousOn_fderiv_of_isOpen
    (isOpen_extChartAt_target x₀) le_rfl

theorem mvfderiv_eq_fderiv_comp_extChartAt_symm {f : M → F} {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)
        (mvfderiv I (extChartAt I x₀) x v) :=
  mvF hx (dS hx hf).hasFDerivAt v

theorem fderiv_comp_extChartAt_symm_eq_mvfderiv {f : M → F} {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x₀).symm y)) (w : E) :
    fderiv ℝ (f ∘ (extChartAt I x₀).symm) y w =
      mvfderiv I f ((extChartAt I x₀).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) := by
  let w₀ : TangentSpace 𝓘(ℝ, E) y := w
  have h := mvfderiv_comp_apply y hf
    ((mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt (by simp [I.range_eq_univ])) w₀
  rwa [mvfderiv_eq_fderiv_apply] at h

theorem mvfderiv_smul_apply {a : M → ℝ} {g : M → F} {x : M}
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ a z • g z) x v =
      (mvfderiv I a x v) • g x + a x • mvfderiv I g x v := by
  have hx := mem_extChartAt_source (I := I) x
  rw [mvF (f := fun z ↦ a z • g z) hx ((dS hx ha).hasFDerivAt.smul (dS hx hg).hasFDerivAt) v,
    mvfderiv_eq_fderiv_comp_extChartAt_symm hx ha v,
    mvfderiv_eq_fderiv_comp_extChartAt_symm hx hg v]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, comp_apply,
    (extChartAt I x).left_inv hx, add_comm]

theorem mvfderiv_sub_apply {f g : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ f z - g z) x v = mvfderiv I f x v - mvfderiv I g x v := by
  have hx := mem_extChartAt_source (I := I) x
  rw [mvF (f := fun z ↦ f z - g z) hx ((dS hx hf).hasFDerivAt.sub (dS hx hg).hasFDerivAt) v,
    sub_apply, mvfderiv_eq_fderiv_comp_extChartAt_symm hx hf v,
    mvfderiv_eq_fderiv_comp_extChartAt_symm hx hg v]

theorem norm_mfderiv_extChartAt_symm_comp
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) (v : TangentSpace I x) :
    ‖mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x)
      (mvfderiv I (extChartAt I x₀) x v)‖ = ‖v‖ := by
  have h := congrArg (fun T ↦ T v) (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx)
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  congr 1; rw [(extChartAt I x₀).left_inv hx]

theorem exists_compact_chart_norm_bounds [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x₀ : M) {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (extChartAt I x₀).source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x ∈ K, ∀ v : TangentSpace I x,
        c * ‖mvfderiv I (extChartAt I x₀) x v‖ ≤ ‖v‖ ∧
        ‖v‖ ≤ C * ‖mvfderiv I (extChartAt I x₀) x v‖) ∧
      (∀ y ∈ extChartAt I x₀ '' K, ∀ w : E,
        c * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w‖ ∧
        ‖mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w‖ ≤ C * ‖w‖) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let φ := extChartAt I x₀
  have hKs : φ '' K ⊆ φ.target := image_subset_iff.mpr fun x hx ↦ φ.map_source (hKsub hx)
  obtain ⟨c, C, hc, hC, hS, _⟩ := pBd
    ((hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKsub)).prod
      (isCompact_sphere (0 : E) 1))
    (((contMDiffOn_extChartAt_symm x₀).continuousOn_norm_mfderiv_apply le_rfl
      (isOpen_extChartAt_target x₀)).mono (prod_mono hKs (subset_univ _)))
    fun p hp ↦ norm_pos_iff.mpr fun h0 ↦ by
      have h2 := hp.2; rw [ijS (hKs hp.1) h0] at h2; simp at h2
  have hb : ∀ y ∈ φ '' K, ∀ w : E,
      c * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, E) I φ.symm y w‖ ∧
      ‖mfderiv 𝓘(ℝ, E) I φ.symm y w‖ ≤ C * ‖w‖ := fun y hy w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [show mfderiv 𝓘(ℝ, E) I φ.symm y (0 : E) = 0 from map_zero _]; simp
    · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have ⟨h1, h2⟩ := hS (y, ‖w‖⁻¹ • w) ⟨hy, by simp [norm_smul, inv_mul_cancel₀ hw0.ne']⟩
      rw [smS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le)] at h1 h2
      rw [le_inv_mul_iff₀ hw0, mul_comm] at h1
      rw [inv_mul_le_iff₀ hw0, mul_comm] at h2
      exact ⟨h1, h2⟩
  refine ⟨c, C, hc, hC, fun x hx v ↦ ?_, hb⟩
  have h := hb (φ x) ⟨x, hx, rfl⟩ (mvfderiv I φ x v)
  rwa [norm_mfderiv_extChartAt_symm_comp (hKsub hx) v] at h

theorem exists_closedBall_chart_norm_bounds [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x₀ : M) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      Metric.closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      (∀ x ∈ (extChartAt I x₀).source,
        extChartAt I x₀ x ∈ Metric.closedBall (extChartAt I x₀ x₀) r →
        ∀ v : TangentSpace I x,
          c * ‖mvfderiv I (extChartAt I x₀) x v‖ ≤ ‖v‖ ∧
          ‖v‖ ≤ C * ‖mvfderiv I (extChartAt I x₀) x v‖) ∧
      (∀ y ∈ Metric.closedBall (extChartAt I x₀ x₀) r, ∀ w : E,
        c * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w‖ ∧
        ‖mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w‖ ≤ C * ‖w‖) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let φ := extChartAt I x₀
  obtain ⟨δ, hδ, hb⟩ :=
    isOpen_iff.mp (isOpen_extChartAt_target x₀) (φ x₀) (mem_extChartAt_target x₀)
  have hKs : closedBall (φ x₀) (δ / 2) ⊆ φ.target :=
    (closedBall_subset_ball (by linarith)).trans hb
  obtain ⟨c, C, hc, hC, hb, hs⟩ := exists_compact_chart_norm_bounds x₀
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hKs))
    (image_subset_iff.mpr fun _ hy ↦ φ.map_target (hKs hy))
  exact ⟨δ / 2, c, C, half_pos hδ, hc, hC, hKs,
    fun x hx hφ v ↦ hb x ⟨φ x, hφ, φ.left_inv hx⟩ v,
    fun y hy w ↦ hs y ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.right_inv (hKs hy)⟩ w⟩

theorem exists_global_mvfderiv_bound [FiniteDimensional ℝ E] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ ≤ L * ‖v‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine bCv (I := I)
    (P := fun U ↦ ∃ L ≥ 0, ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I f x v‖ ≤ L * ‖v‖)
    (fun s U _ hs hP ↦ ?_) ?_
  · choose L hL hb using hP
    refine ⟨∑ x ∈ s, L x, sum_nonneg fun x _ ↦ hL x, fun x v ↦ ?_⟩
    obtain ⟨x₀, hx₀, hxU⟩ := hs x
    exact (hb x₀ x hxU v).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun x _ ↦ hL x) hx₀) (norm_nonneg v))
  intro x₀
  let φ := extChartAt I x₀
  obtain ⟨r, c, _, hr, hc, _, hKs, hb, _⟩ := exists_closedBall_chart_norm_bounds (I := I) x₀
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (φ x₀) r).exists_isMaxOn
    ⟨φ x₀, mem_closedBall_self hr.le⟩ ((cFS hf x₀).mono hKs).norm
  refine ⟨r, hr, c⁻¹ * ‖fderiv ℝ (f ∘ φ.symm) y‖, by positivity, fun x hx v ↦ ?_⟩
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm hx.1 (hf.mdifferentiable one_ne_zero x) v]
  have h1 := ((fderiv ℝ (f ∘ φ.symm) (φ x)).le_opNorm (mvfderiv I φ x v)).trans
    (mul_le_mul_of_nonneg_right (hy (ball_subset_closedBall hx.2)) (norm_nonneg _))
  have h2 : ‖mvfderiv I φ x v‖ ≤ c⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ hc]; exact (hb x hx.1 (ball_subset_closedBall hx.2) v).1
  nlinarith [norm_nonneg (fderiv ℝ (f ∘ φ.symm) y)]

theorem mvfderiv_finset_sum_apply {ι : Type*} (s : Finset ι) {g : ι → M → F} {x : M}
    (hg : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, F) (g i) x) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ ∑ i ∈ s, g i z) x v = ∑ i ∈ s, mvfderiv I (g i) x v := by
  have hx := mem_extChartAt_source (I := I) x
  rw [mvF (f := fun z ↦ ∑ i ∈ s, g i z) hx
      (HasFDerivAt.fun_sum fun i hi ↦ (dS hx (hg i hi)).hasFDerivAt) v, sum_apply]
  exact sum_congr rfl fun i hi ↦
    (mvfderiv_eq_fderiv_comp_extChartAt_symm hx (hg i hi) v).symm

end

section

theorem exists_contDiff_approx_c0_on_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContinuousOn f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  obtain ⟨g, _, _, _, hg, hl⟩ :=
    (contDiffOn_zero.mpr hf).exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv
      hU hK hKU
  obtain ⟨n, hn⟩ := (tendstoUniformlyOn_iff.mp (hl 0 le_rfl) ε hε).exists
  refine ⟨g n, (hg n).1.of_le (by simp), fun x hx ↦ lt_of_le_of_lt ?_
    (by simpa [dist_eq_norm] using hn x hx)⟩
  simpa [iteratedFDeriv_zero_apply, norm_sub_rev] using
    (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 (g n) x).le_opNorm Fin.elim0

theorem exists_contDiff_approx_c1_on_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x ∈ K, ‖g x - f x‖ < ε) ∧
      (∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) := by
  obtain ⟨g, _, _, _, hg, hl⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  obtain ⟨n, hn0, hn1⟩ := ((tendstoUniformlyOn_iff.mp (hl 0 (by simp)) ε hε).and
    (tendstoUniformlyOn_iff.mp (hl 1 le_rfl) ε hε)).exists
  refine ⟨g n, (hg n).1.of_le (by simp), fun x hx ↦ lt_of_le_of_lt ?_
    (by simpa [dist_eq_norm] using hn0 x hx), fun x hx ↦ lt_of_le_of_lt ?_
    (by simpa [dist_eq_norm] using hn1 x hx)⟩
  · simpa [iteratedFDeriv_zero_apply, norm_sub_rev] using
      (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 (g n) x).le_opNorm Fin.elim0
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa [iteratedFDeriv_one_apply, norm_sub_rev] using
      (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g n) x).le_opNorm (fun _ ↦ v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem exists_contMDiff_approx_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧
      (∀ x : M, ‖g x - f x‖ < δ₀) ∧
      (∀ x (v : TangentSpace I x), ‖mvfderiv I g x v - mvfderiv I f x v‖ ≤ δ₁ * ‖v‖) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (extChartAt I x).source)
    isOpen_extChartAt_source fun x _ ↦ mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : s ↦ (extChartAt I i.1).source) (fun i ↦ isOpen_extChartAt_source i.1) fun x _ ↦
      by simpa using hs (mem_univ x)
  suffices ∀ i : s, ∃ gi : M → F, ContMDiff I 𝓘(ℝ, F) ∞ gi ∧
      ∀ x, ‖gi x - ρ i x • f x‖ ≤ ρ i x * (δ₀ / 2) ∧
        ∀ v : TangentSpace I x,
          ‖mvfderiv I (fun z ↦ gi z - ρ i z • f z) x v‖ ≤ (δ₁ / (s.card + 1)) * ‖v‖ by
    choose gi hgi hb using this
    have h1 x : ∑ i : s, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
    have hsub z : (∑ i : s, gi i z) - f z = ∑ i : s, (gi i z - ρ i z • f z) := by
      simp only [sum_sub_distrib, ← sum_smul, h1 z, one_smul]
    refine ⟨fun x ↦ ∑ i : s, gi i x, ContMDiff.sum fun i _ ↦ hgi i, fun x ↦ ?_, fun x v ↦ ?_⟩
    · refine (hsub x ▸ norm_sum_le ..).trans_lt <| (sum_le_sum fun i _ ↦ (hb i x).1).trans_lt ?_
      rw [← sum_mul, h1 x]; linarith
    · rw [← mvfderiv_sub_apply ((ContMDiff.sum fun i _ ↦ hgi i).mdifferentiable (by simp) x)
          (hf.mdifferentiable one_ne_zero x) v, funext hsub,
        mvfderiv_finset_sum_apply Finset.univ (g := fun i z ↦ gi i z - ρ i z • f z)
          (fun i _ ↦ ((hgi i).mdifferentiable (by simp) x).sub
            (((ρ i).contMDiff.mdifferentiable (by simp) x).smul
              (hf.mdifferentiable one_ne_zero x))) v]
      refine (norm_sum_le ..).trans <| (sum_le_sum fun i _ ↦ (hb i x).2 v).trans ?_
      rw [show ∑ _ : s, δ₁ / (s.card + 1) * ‖v‖ = s.card * (δ₁ / (s.card + 1) * ‖v‖) by simp,
        show (s.card : ℝ) * (δ₁ / (s.card + 1) * ‖v‖) = s.card * (δ₁ * ‖v‖) / (s.card + 1) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
  intro i
  let φ := extChartAt I i.1
  obtain ⟨c, _, hc, _, hb, _⟩ :=
    exists_compact_chart_norm_bounds i.1 (isClosed_tsupport _).isCompact (hρ i)
  obtain ⟨L, hLn, hL⟩ := exists_global_mvfderiv_bound ((ρ i).contMDiff.of_le (by simp))
  let η : ℝ := min (δ₀ / 2) (δ₁ / (s.card + 1) * c / (L * c + 1))
  obtain ⟨h, hh, hc0, hc1⟩ := exists_contDiff_approx_c1_on_compact (isOpen_extChartAt_target i.1)
    ((isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt i.1).mono (hρ i)))
    (image_subset_iff.mpr fun _ hx ↦ φ.map_source (hρ i hx))
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm i.1)))
    (ε := η) (lt_min (half_pos hδ₀) (by positivity))
  refine ⟨fun z ↦ ρ i z • h (φ z), ρ.contMDiff_smul fun x hx ↦
    hh.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' ((extChartAt_source I i.1).symm ▸ hρ i hx)), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (ρ i)
  · have hx0 : x ∈ (extChartAt I i.1).source := hρ i hx
    have hv : ‖h (φ x) - f x‖ < η := by
      have h1 := hc0 (φ x) ⟨x, hx, rfl⟩; rwa [comp_apply, φ.left_inv hx0] at h1
    refine ⟨by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]; exact
      mul_le_mul_of_nonneg_left (hv.le.trans (min_le_left _ _)) (ρ.nonneg i x), fun v ↦ ?_⟩
    have h2 := hf.mdifferentiable one_ne_zero x
    have hφ := mdifferentiableAt_extChartAt (I := I) ((extChartAt_source I i.1).symm ▸ hx0)
    have h1 : MDifferentiableAt I 𝓘(ℝ, F) (h ∘ φ) x :=
      (hh.contMDiff.mdifferentiable (by simp) _).comp x hφ
    have hd : MDifferentiableAt I 𝓘(ℝ, F) (fun z ↦ (h ∘ φ) z - f z) x := h1.sub h2
    rw [show (fun z ↦ ρ i z • h (φ z) - ρ i z • f z) = fun z ↦ ρ i z • ((h ∘ φ) z - f z) from
      funext fun _ ↦ (smul_sub ..).symm,
      mvfderiv_smul_apply ((ρ i).contMDiff.mdifferentiable (by simp) x) hd v,
      mvfderiv_sub_apply h1 h2 v, mvfderiv_eq_fderiv_comp_extChartAt_symm hx0 h2 v,
      mvfderiv_comp_hasFDerivAt (hh.differentiable (by simp) _).hasFDerivAt hφ v, ← sub_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
    have h3 := mul_le_mul (hL x v) hv.le (norm_nonneg _) (by positivity)
    have h4 := (mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one i x)).trans <|
      ((fderiv ℝ h (φ x) - fderiv ℝ (f ∘ φ.symm) (φ x)).le_opNorm (mvfderiv I φ x v)).trans
        (mul_le_mul_of_nonneg_right (hc1 (φ x) ⟨x, hx, rfl⟩).le (norm_nonneg _))
    have hη : η * (L * c + 1) ≤ δ₁ / (s.card + 1) * c :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    dsimp only [comp_apply]
    nlinarith [(hb x hx v).1, norm_nonneg v, norm_nonneg (h (φ x) - f x)]
  · refine ⟨by simp [image_eq_zero_of_notMem_tsupport hx], fun v ↦ ?_⟩
    rw [EventuallyEq.mvfderiv_eq (f := 0) (eventually_of_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz]),
      mvfderiv_zero, zero_apply, norm_zero]
    positivity

omit [T2Space M] in
theorem exists_strictlyShort_constants {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f₀ : M → F} (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f₀) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ C₀ < 1 ∧
      ∀ x (v : TangentSpace I x),
        c₀ * ‖v‖ ≤ ‖mvfderiv I f₀ x v‖ ∧ ‖mvfderiv I f₀ x v‖ ≤ C₀ * ‖v‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hfc := hf₀.isSmoothEmbedding.contMDiff
  have hfm := hfc.mdifferentiable one_ne_zero
  refine bCv (I := I)
    (P := fun U ↦ ∃ c C : ℝ, 0 < c ∧ C < 1 ∧ ∀ x ∈ U, ∀ v : TangentSpace I x,
      c * ‖v‖ ≤ ‖mvfderiv I f₀ x v‖ ∧ ‖mvfderiv I f₀ x v‖ ≤ C * ‖v‖)
    (fun s U _ hs hP ↦ ?_) ?_
  · choose cl Cl hc hC hb using hP
    obtain ⟨c₀, hc₀, hc⟩ := iSm s hc
    obtain ⟨d, hd, hC⟩ := iSm s fun x ↦ sub_pos.mpr (hC x)
    refine ⟨c₀, 1 - d, hc₀, by linarith, fun x v ↦ ?_⟩
    obtain ⟨x₀, hx₀, hxU⟩ := hs x
    have h1 := hC x₀ hx₀
    exact ⟨(mul_le_mul_of_nonneg_right (hc x₀ hx₀) (norm_nonneg v)).trans (hb x₀ x hxU v).1,
      (hb x₀ x hxU v).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩
  intro x₀
  let φ := extChartAt I x₀
  obtain ⟨r, _, C, hr, _, hC, hKs, hb, _⟩ := exists_closedBall_chart_norm_bounds (I := I) x₀
  have hne : ∀ p ∈ closedBall (φ x₀) r ×ˢ sphere (0 : E) 1,
      mfderiv 𝓘(ℝ, E) I φ.symm p.1 p.2 ≠ 0 := fun p hp h0 ↦ by
    have h2 := hp.2; rw [ijS (hKs hp.1) h0] at h2; simp at h2
  obtain ⟨c, C, hc, _, hS, hC1⟩ := pBd
    (f := fun p : E × E ↦
      ‖fderiv ℝ (f₀ ∘ φ.symm) p.1 p.2‖ / ‖mfderiv 𝓘(ℝ, E) I φ.symm p.1 p.2‖)
    ((isCompact_closedBall _ _).prod (isCompact_sphere (0 : E) 1))
    (((((cFS hfc x₀).mono hKs).comp continuousOn_fst
      fun _ ↦ And.left).clm_apply continuousOn_snd).norm.div
      (((contMDiffOn_extChartAt_symm x₀).continuousOn_norm_mfderiv_apply le_rfl
        (isOpen_extChartAt_target x₀)).mono (prod_mono hKs (subset_univ _)))
      fun p hp ↦ norm_ne_zero_iff.mpr (hne p hp))
    fun p hp ↦ by
      rw [fderiv_comp_extChartAt_symm_eq_mvfderiv (hKs hp.1) (hfm _) p.2,
        ← norm_mfderiv_eq_norm_mvfderiv]
      exact div_pos (norm_pos_iff.mpr fun h0 ↦ hne p hp <|
        hf₀.isSmoothEmbedding.isImmersion.mfderiv_injective one_ne_zero _
          (h0.trans (map_zero _).symm)) (norm_pos_iff.mpr (hne p hp))
  refine ⟨r, hr, c, C, hc, hC1 fun p hp ↦ by
    rw [fderiv_comp_extChartAt_symm_eq_mvfderiv (hKs hp.1) (hfm _) p.2,
      ← norm_mfderiv_eq_norm_mvfderiv, div_lt_one (norm_pos_iff.mpr (hne p hp))]
    exact hf₀.isStrictlyShortMap.norm_mfderiv_lt _ (hne p hp), fun x hx v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, norm_zero (E := F)]; simp
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := mvfderiv I φ x v
    have hw0 : 0 < ‖w‖ := by nlinarith [(hb x hx.1 (ball_subset_closedBall hx.2) v).2]
    have ⟨h1, h2⟩ := hS (φ x, ‖w‖⁻¹ • w)
      ⟨ball_subset_closedBall hx.2, by simp [norm_smul, inv_mul_cancel₀ hw0.ne']⟩
    rw [map_smul, smS, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le),
      mul_div_mul_left _ _ (by positivity),
      ← mvfderiv_eq_fderiv_comp_extChartAt_symm hx.1 (hfm x) v,
      norm_mfderiv_extChartAt_symm_comp hx.1 v] at h1 h2
    exact ⟨(le_div_iff₀ hv0).mp h1, (div_le_iff₀ hv0).mp h2⟩

omit [T2Space M] in
theorem exists_c1_injective_radius {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ : M → F} (hf₀ : IsSmoothEmbedding I 𝓘(ℝ, F) 1 f₀) :
    ∃ δ₀ δ₁ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧
      ∀ g : M → F, ContMDiff I 𝓘(ℝ, F) 1 g →
        (∀ x, ‖g x - f₀ x‖ < δ₀) →
        (∀ x (v : TangentSpace I x), ‖mvfderiv I g x v - mvfderiv I f₀ x v‖ ≤ δ₁ * ‖v‖) →
        Injective g := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hfc := hf₀.contMDiff
  refine bCv (I := I)
    (P := fun W ↦ ∃ δ₁ > 0, ∀ g : M → F, ContMDiff I 𝓘(ℝ, F) 1 g →
      (∀ x (v : TangentSpace I x), ‖mvfderiv I g x v - mvfderiv I f₀ x v‖ ≤ δ₁ * ‖v‖) → InjOn g W)
    (fun s W ho hs hP ↦ ?_) ?_
  · choose δl hδl hj using hP
    obtain ⟨δ₁, hδ₁, hδ⟩ := iSm s hδl
    obtain ⟨d, _, hd, _, hf, _⟩ := pBd
      ((isOpen_biUnion fun x _ ↦ (ho x).prod (ho x)).isClosed_compl.isCompact)
      (show Continuous fun p : M × M ↦ ‖f₀ p.1 - f₀ p.2‖ by
        have := hfc.continuous; fun_prop).continuousOn
      fun p hp ↦ norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
        obtain ⟨x₀, hx₀, hxW⟩ := hs p.1
        exact hp (mem_biUnion hx₀ ⟨hxW, hf₀.isEmbedding.injective h ▸ hxW⟩)
    refine ⟨d / 2, δ₁, half_pos hd, hδ₁, fun g hg hc0 hc1 x₁ x₂ hgx ↦ ?_⟩
    by_cases hp : ∃ x ∈ s, x₁ ∈ W x ∧ x₂ ∈ W x
    · obtain ⟨x₀, hx₀, h1, h2⟩ := hp
      exact hj x₀ g hg (fun x v ↦ (hc1 x v).trans
        (mul_le_mul_of_nonneg_right (hδ x₀ hx₀) (norm_nonneg v))) h1 h2 hgx
    · have h1 := norm_sub_le (g x₁ - f₀ x₁) (g x₂ - f₀ x₂)
      rw [show g x₁ - f₀ x₁ - (g x₂ - f₀ x₂) = -(f₀ x₁ - f₀ x₂) by rw [hgx]; abel, norm_neg] at h1
      linarith [(hf (x₁, x₂) (by simpa using hp)).1, hc0 x₁, hc0 x₂]
  intro x₀
  let φ := extChartAt I x₀
  obtain ⟨r1, _, C, hr1, _, hC, hKs, _, hs⟩ := exists_closedBall_chart_norm_bounds (I := I) x₀
  let T := fderiv ℝ (f₀ ∘ φ.symm) (φ x₀)
  obtain ⟨c, _, hc, _, hT, _⟩ := pBd (isCompact_sphere (0 : E) 1)
    T.continuous.norm.continuousOn fun w hw ↦ by
      rw [fderiv_comp_extChartAt_symm_eq_mvfderiv (mem_extChartAt_target x₀)
        (hfc.mdifferentiable one_ne_zero _) w]
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have := ijS (mem_extChartAt_target x₀) <|
        hf₀.isImmersion.mfderiv_injective one_ne_zero _ (h0.trans (map_zero _).symm)
      simp [this] at hw
  obtain ⟨r0, hr0, hrc⟩ := continuousAt_iff.mp ((cFS hfc x₀).continuousAt
    ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))) (c / 4) (by positivity)
  let r := min r1 r0
  refine ⟨r, lt_min hr1 hr0, c / (4 * C), by positivity, fun g hg hc1 x₁ hx₁ x₂ hx₂ hgx ↦ ?_⟩
  have hBK : ball (φ x₀) r ⊆ closedBall (φ x₀) r1 :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hBs := hBK.trans hKs
  let h (y : E) := (g ∘ φ.symm) y - T y
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := h) (C := c / 2)
    (fun y hy ↦ ((dST (hBs hy) (hg.mdifferentiable one_ne_zero _)).hasFDerivAt.sub
      T.hasFDerivAt).hasFDerivWithinAt)
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      refine (dist_triangle _ (fderiv ℝ (f₀ ∘ φ.symm) y) _).trans ?_
      rw [dist_eq_norm]
      have h1 : ‖fderiv ℝ (g ∘ φ.symm) y - fderiv ℝ (f₀ ∘ φ.symm) y‖ ≤ c / 4 :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          rw [sub_apply, fderiv_comp_extChartAt_symm_eq_mvfderiv (hBs hy)
              (hg.mdifferentiable one_ne_zero _) w,
            fderiv_comp_extChartAt_symm_eq_mvfderiv (hBs hy)
              (hfc.mdifferentiable one_ne_zero _) w]
          exact (hc1 _ _).trans <|
            (mul_le_mul_of_nonneg_left (hs y (hBK hy) w).2 (by positivity)).trans_eq
              (by field_simp [hC.ne'])
      linarith [hrc ((mem_ball.mp hy).trans_le (min_le_right _ _))])
    (convex_ball (φ x₀) r) hx₁.2 hx₂.2
  let d := φ x₂ - φ x₁
  rw [show h (φ x₂) - h (φ x₁) = -T d by
    simp only [h, d, comp_apply, φ.left_inv hx₁.1, φ.left_inv hx₂.1, hgx, map_sub]; abel,
    norm_neg] at hm
  rcases eq_or_ne d 0 with h0 | hd
  · rw [← φ.left_inv hx₁.1, ← sub_eq_zero.mp h0, φ.left_inv hx₂.1]
  · have hw0 : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have h1 := (hT (‖d‖⁻¹ • d) (by simp [norm_smul, inv_mul_cancel₀ hw0.ne'])).1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le),
      le_inv_mul_iff₀ hw0] at h1
    nlinarith

theorem exists_contMDiff_isStrictlyShortEmbedding_approx {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f₀ : M → F} (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧
      IsStrictlyShortEmbedding I 𝓘(ℝ, F) 1 g ∧
      ∀ x : M, dist (g x) (f₀ x) < ε := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨c₀, C₀, hc₀, hC₀, hs⟩ := exists_strictlyShort_constants hf₀
  obtain ⟨δ₀, δ₁, hδ₀, hδ₁, hj⟩ := exists_c1_injective_radius hf₀.isSmoothEmbedding
  obtain ⟨g, hg, hc0, hc1⟩ := exists_contMDiff_approx_one hf₀.isSmoothEmbedding.contMDiff
    (lt_min hε hδ₀) (lt_min hδ₁ (lt_min (half_pos hc₀) (half_pos (sub_pos.mpr hC₀))))
  have hg1 : ContMDiff I 𝓘(ℝ, F) 1 g := hg.of_le (by simp)
  refine ⟨g, hg, isStrictlyShortEmbedding_iff.mpr
    ⟨(hg1.isImmersion_of_injective_mfderiv le_rfl ?_).isSmoothEmbedding_of_isProperMap
      (hj g hg1 (fun x ↦ (hc0 x).trans_le (min_le_right _ _)) fun x v ↦
        (hc1 x v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)))
      hg1.continuous.isProperMap, fun x v hv ↦ ?_⟩,
    fun x ↦ (dist_eq_norm ..).trans_lt ((hc0 x).trans_le (min_le_left _ _))⟩
  · intro x v w he
    refine sub_eq_zero.mp <| norm_eq_zero.mp <| ?_
    have h0 : ‖mvfderiv I g x (v - w)‖ = 0 := by
      rw [← norm_mfderiv_eq_norm_mvfderiv, map_sub, he]; simp
    have h2 := norm_le_insert' (mvfderiv I f₀ x (v - w)) (mvfderiv I g x (v - w))
    rw [norm_sub_rev] at h2
    nlinarith [(hs x (v - w)).1, hc1 x (v - w), norm_nonneg (v - w),
      min_le_right δ₁ (min (c₀ / 2) ((1 - C₀) / 2)), min_le_left (c₀ / 2) ((1 - C₀) / 2)]
  · rw [norm_mfderiv_eq_norm_mvfderiv]
    nlinarith [(hs x v).2, hc1 x v, norm_le_insert' (mvfderiv I g x v) (mvfderiv I f₀ x v),
      norm_pos_iff.mpr hv, min_le_right δ₁ (min (c₀ / 2) ((1 - C₀) / 2)),
      min_le_right (c₀ / 2) ((1 - C₀) / 2)]

end

theorem exists_contMDiff_one_limit_of_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℕ → M → F} (hf : ∀ k, ContMDiff I 𝓘(ℝ, F) 1 (f k))
    {a b : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha : Summable a)
    (hb_nn : ∀ k, 0 ≤ b k) (hb : Summable b)
    (hc0 : ∀ k x, ‖f (k + 1) x - f k x‖ ≤ a k)
    (hc1 : ∀ k x (v : TangentSpace I x),
      ‖mvfderiv I (f (k + 1)) x v - mvfderiv I (f k) x v‖ ≤ b k * ‖v‖) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) 1 g ∧
      (∀ m x, ‖g x - f m x‖ ≤ ∑' k, a (k + m)) ∧
      (∀ x (v : TangentSpace I x),
        Tendsto (fun k ↦ mvfderiv I (f k) x v) atTop (𝓝 (mvfderiv I g x v))) := by
  have _ := ha_nn
  let df k x := f (k + 1) x - f k x
  let g x := f 0 x + ∑' k, df k x
  have hs x : Summable fun k ↦ ‖df k x‖ :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hc0 k x
  suffices ∀ x₀ : M, ContMDiffAt I 𝓘(ℝ, F) 1 g x₀ ∧
      ∀ v : TangentSpace I x₀,
        Tendsto (fun k ↦ mvfderiv I (f k) x₀ v) atTop (𝓝 (mvfderiv I g x₀ v)) from
    ⟨g, fun x ↦ (this x).1, fun m x ↦ by
      rw [show g x - f m x = ∑' k, df (k + m) x by
        dsimp only [g]
        rw [← (hs x).of_norm.sum_add_tsum_nat_add m, sum_range_sub (f · x) m]; abel]
      have h' := (summable_nat_add_iff m).mpr (hs x)
      exact (norm_tsum_le_tsum_norm h').trans <|
        h'.tsum_le_tsum (fun k ↦ hc0 (k + m) x) ((summable_nat_add_iff m).mpr ha),
      fun x v ↦ (this x).2 v⟩
  intro x₀
  let φ := extChartAt I x₀
  obtain ⟨r, _, C, hr, _, hC, hKs, _, hsy⟩ := exists_closedBall_chart_norm_bounds (I := I) x₀
  let B := ball (φ x₀) r
  have hBs : B ⊆ φ.target := ball_subset_closedBall.trans hKs
  let Fk k y := fderiv ℝ (f k ∘ φ.symm) y
  let L y := Fk 0 y + ∑' k, (Fk (k + 1) y - Fk k y)
  have hLu : TendstoUniformlyOn Fk L atTop B :=
    (TendstoUniformlyOn.add (fun _ h ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity h)
      (tendstoUniformlyOn_tsum_nat (hb.mul_right C) fun k y hy ↦
        ContinuousLinearMap.opNorm_le_bound _ (by have := hb_nn k; positivity) fun w ↦ by
          rw [sub_apply, fderiv_comp_extChartAt_symm_eq_mvfderiv (hBs hy)
              ((hf (k + 1)).mdifferentiable one_ne_zero _) w,
            fderiv_comp_extChartAt_symm_eq_mvfderiv (hBs hy)
              ((hf k).mdifferentiable one_ne_zero _) w]
          exact (hc1 k _ _).trans <|
            (mul_le_mul_of_nonneg_left (hsy y (ball_subset_closedBall hy) w).2
              (hb_nn k)).trans_eq (by ring))).congr
      (.of_forall fun m y _ ↦ by
        dsimp only [Pi.add_apply]; rw [sum_range_sub (Fk · y) m, add_sub_cancel])
  have hd : ∀ y ∈ B, HasFDerivAt (g ∘ φ.symm) (L y) y := fun y hy ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hLu
      (fun k z hz ↦ (dST (hBs hz) ((hf k).mdifferentiable one_ne_zero _)).hasFDerivAt)
      (fun z _ ↦ (tendsto_const_nhds.add (hs (φ.symm z)).of_norm.hasSum.tendsto_sum_nat).congr
        fun m ↦ by rw [sum_range_sub (f · (φ.symm z)) m, add_sub_cancel]; rfl) hy
  have hB : φ x₀ ∈ B := mem_ball_self hr
  refine ⟨((contDiffAt_one_iff.mpr ⟨L, B, isOpen_ball.mem_nhds hB, hLu.continuousOn <|
      .of_forall fun k ↦ (cFS (hf k) x₀).mono hBs, hd⟩).contMDiffAt.comp x₀
      contMDiffAt_extChartAt).congr_of_eventuallyEq
      (evS (mem_extChartAt_source x₀)).symm, fun v ↦ ?_⟩
  rw [mvF (mem_extChartAt_source x₀) (hd (φ x₀) hB) v]
  exact (((ContinuousLinearMap.apply ℝ F _).continuous.tendsto _).comp
    (hLu.tendsto_at hB)).congr fun k ↦
    (mvfderiv_eq_fderiv_comp_extChartAt_symm (mem_extChartAt_source x₀)
      ((hf k).mdifferentiable one_ne_zero x₀) v).symm

end NashKuiper
end TauCeti

end
