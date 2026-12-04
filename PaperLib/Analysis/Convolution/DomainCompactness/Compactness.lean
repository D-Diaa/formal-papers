module

public import PaperLib.Analysis.Convolution.DomainCompactness.OpenBox
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.Lp.Operator.Compact
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Compactness of Spatial Domain Convolution Operators and Finite-Rank Projector Splitting

This module establishes compactness of spatial domain convolution operators on bounded open and
bounded measurable subsets $\Omega \subseteq E$ of a finite-dimensional real inner product space
$E$: continuity on $\overline{\Omega}$ and Arzelà--Ascoli compactness of
$\mathcal{K}_{\Omega, \infty} \colon L^\infty(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ via
$L^1(E)$ translation continuity, norm-limit $L^2(\Omega) \to L^2(\Omega)$ compactness of
`MeasureTheory.domainConvL2CLM`, open-box specializations using
`MeasureTheory.HasBoundedKernelSlice` (and `Function.Even` in $L^2$), and finite-rank orthogonal
projector norm-square splitting for compact Hilbert-space operators.

## Main declarations

- `MeasureTheory.continuousOn_closure_domainConv`, `MeasureTheory.domainConvTopLinearMap`,
  `MeasureTheory.domainConvTopLinearMap_apply`, `MeasureTheory.norm_domainConvTopLinearMap_le`,
  `MeasureTheory.domainConvTopCLM`, `MeasureTheory.domainConvTopCLM_def`,
  `MeasureTheory.domainConvTopCLM_apply`: continuous linear operator
  $L^\infty(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ and uniform norm bound.
- `MeasureTheory.isCompactOperator_domainConvTopCLM`,
  `MeasureTheory.isCompactOperator_domainConvL2CLM`: compactness on
  $L^\infty(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ and $L^2(\Omega) \to L^2(\Omega)$.
- `MeasureTheory.isCompactOperator_domainConvTopCLM_euclideanOpenBox`,
  `MeasureTheory.isCompactOperator_domainConvL2CLM_euclideanOpenBox`: open-box compactness
  specializations.
- `IsCompactOperator.exists_finiteDimensional_norm_sq_le_add_starProjection`: finite-rank
  orthogonal projector norm-square splitting for compact Hilbert-space operators.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section DomainCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_pos_integral_abs_add_sub_lt {f : E → ℝ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ → ∫ z, |f (z + h) - f z| < ε := by
  have hcont : Continuous fun h : E ↦ ∫ z : E, |f (z + h) - f z| :=
    ((hf.continuous_integral_norm_translate_sub 0).comp continuous_neg).congr fun h ↦
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sub_neg_eq_add, Real.norm_eq_abs])
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have h0 := hδ (by simpa [dist_zero_right] using hh)
  simp only [add_zero, sub_self, abs_zero, integral_zero, Real.dist_eq, sub_zero] at h0
  exact (le_abs_self _).trans_lt h0

private lemma integrableOn_and_abs_domainConv_le_of_mem_closure {k : E → ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hk : IntegrableOn k (Ω - Ω) volume) {v : E → ℝ}
    (hv : MemLp v ⊤ (volume.restrict Ω)) {M : ℝ} (hM : 0 ≤ M)
    (hv_ae : ∀ᵐ y ∂volume.restrict Ω, |v y| ≤ M) {x : E} (hx : x ∈ closure Ω) :
    IntegrableOn (fun y ↦ k (x - y) * v y) Ω volume ∧
      |domainConv k Ω v x| ≤ (∫ z in Ω - Ω, |k z|) * M := by
  have himg : (fun y ↦ x - y) '' Ω ⊆ Ω - Ω := by
    rw [← closure_sub_self_eq hΩ_open]; rintro _ ⟨y, hy, rfl⟩; exact sub_mem_sub hx hy
  obtain ⟨hk_x, hk_le⟩ := integrableOn_and_setIntegral_abs_le_of_image_sub hk himg
  have h_dom : ∀ᵐ y ∂volume.restrict Ω, ‖k (x - y) * v y‖ ≤ ‖k (x - y)‖ * M :=
    hv_ae.mono fun y hy ↦ by
      rw [norm_mul, Real.norm_eq_abs (v y)]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hint_kv : IntegrableOn (fun y ↦ k (x - y) * v y) Ω volume :=
    (hk_x.norm.mul_const M).mono' (hk_x.aestronglyMeasurable.mul hv.aestronglyMeasurable) h_dom
  refine ⟨hint_kv, ?_⟩
  calc
    |domainConv k Ω v x| ≤ ∫ y in Ω, ‖k (x - y) * v y‖ := by
      rw [domainConv_apply, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, ‖k (x - y)‖ * M := integral_mono_ae hint_kv.norm (hk_x.norm.mul_const M) h_dom
    _ = (∫ y in Ω, |k (x - y)|) * M := by
      simpa [Real.norm_eq_abs] using integral_mul_const M (fun y ↦ ‖k (x - y)‖)
    _ ≤ (∫ z in Ω - Ω, |k z|) * M := mul_le_mul_of_nonneg_right hk_le hM

private lemma exists_pos_abs_domainConv_sub_lt_of_mem_closure {k : E → ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hk : IntegrableOn k (Ω - Ω) volume) {M : ℝ} (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {v : E → ℝ}, MemLp v ⊤ (volume.restrict Ω) →
      eLpNorm v ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal M →
      ∀ {x₁ x₂ : E}, x₁ ∈ closure Ω → x₂ ∈ closure Ω →
      ‖x₁ - x₂‖ < δ → |domainConv k Ω v x₁ - domainConv k Ω v x₂| < ε := by
  let k₀ : E → ℝ := (Ω - Ω).indicator k
  have hk₀_int : Integrable k₀ volume := hk.integrable_indicator hΩ_open.sub_left.measurableSet
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_integral_abs_add_sub_lt hk₀_int (ε := ε / (M + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun {v} hv hv_le {x₁ x₂} hx₁ hx₂ hnorm ↦ ?_⟩
  have hv_ae := ae_abs_le_of_eLpNorm_top_le hv hM hv_le
  have h1 := (integrableOn_and_abs_domainConv_le_of_mem_closure hΩ_open hk hv hM hv_ae hx₁).1
  have h2 := (integrableOn_and_abs_domainConv_le_of_mem_closure hΩ_open hk hv hM hv_ae hx₂).1
  have hsub_int : IntegrableOn (fun y ↦ (k (x₁ - y) - k (x₂ - y)) * v y) Ω volume :=
    (h1.sub h2).congr_fun (fun _ _ ↦ (sub_mul _ _ _).symm) hΩ_open.measurableSet
  have hf_int : Integrable (fun z ↦ |k₀ (z + (x₁ - x₂)) - k₀ z|) volume := by
    simpa [Real.norm_eq_abs] using ((hk₀_int.comp_add_right (x₁ - x₂)).sub hk₀_int).norm
  have h_k₀_diff : Integrable (fun y ↦ |k₀ ((x₂ - y) + (x₁ - x₂)) - k₀ (x₂ - y)|) volume :=
    hf_int.comp_sub_left x₂
  calc
    |domainConv k Ω v x₁ - domainConv k Ω v x₂|
      = ‖∫ y in Ω, (k (x₁ - y) - k (x₂ - y)) * v y‖ := by
      rw [← Real.norm_eq_abs, domainConv_apply, domainConv_apply, ← integral_sub h1 h2]
      exact congrArg norm (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))
    _ ≤ ∫ y in Ω, ‖(k (x₁ - y) - k (x₂ - y)) * v y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, |k₀ ((x₂ - y) + (x₁ - x₂)) - k₀ (x₂ - y)| * M := by
      refine integral_mono_ae hsub_int.norm (h_k₀_diff.integrableOn.mul_const M) ?_
      filter_upwards [hv_ae, ae_restrict_mem hΩ_open.measurableSet] with y hy hyΩ
      have hm₁ : x₁ - y ∈ Ω - Ω := by rw [← closure_sub_self_eq hΩ_open]; exact sub_mem_sub hx₁ hyΩ
      have hm₂ : x₂ - y ∈ Ω - Ω := by rw [← closure_sub_self_eq hΩ_open]; exact sub_mem_sub hx₂ hyΩ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, show (x₂ - y) + (x₁ - x₂) = x₁ - y by abel]
      simp only [k₀, indicator_of_mem hm₁, indicator_of_mem hm₂]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = (∫ y in Ω, |k₀ ((x₂ - y) + (x₁ - x₂)) - k₀ (x₂ - y)|) * M := integral_mul_const M _
    _ ≤ (∫ z, |k₀ (z + (x₁ - x₂)) - k₀ z|) * M :=
      mul_le_mul_of_nonneg_right ((setIntegral_le_integral h_k₀_diff
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq
        (integral_sub_left_eq_self (fun z ↦ |k₀ (z + (x₁ - x₂)) - k₀ z|) volume x₂)) hM
    _ ≤ (ε / (M + 1)) * M := mul_le_mul_of_nonneg_right (hδ (x₁ - x₂) hnorm).le hM
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith

/-- For open $\Omega \subseteq E$, $k \in L^1(\Omega - \Omega)$, and $v \in L^\infty(\Omega)$,
`MeasureTheory.domainConv` is continuous on $\overline{\Omega}$. -/
theorem continuousOn_closure_domainConv {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hk : IntegrableOn k (Ω - Ω) volume) {v : E → ℝ} (hv : MemLp v ⊤ (volume.restrict Ω)) :
    ContinuousOn (domainConv k Ω v) (closure Ω) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_abs_domainConv_sub_lt_of_mem_closure hΩ_open hk ENNReal.toReal_nonneg hε
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  exact hδ hv (ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne).ge hy hx
    (by simpa [dist_eq_norm] using hdist)

private lemma abs_domainConv_le_of_mem_closure {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hk : IntegrableOn k (Ω - Ω) volume) (u : Lp ℝ ⊤ (volume.restrict Ω))
    {x : E} (hx : x ∈ closure Ω) :
    |domainConv k Ω u x| ≤ (∫ z in Ω - Ω, |k z|) * ‖u‖ := by
  have hu_le : eLpNorm (u : E → ℝ) ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
  exact (integrableOn_and_abs_domainConv_le_of_mem_closure hΩ_open hk (Lp.memLp u)
    (norm_nonneg u) (ae_abs_le_of_eLpNorm_top_le (Lp.memLp u) (norm_nonneg u) hu_le) hx).2

/-- Underlying linear map from $L^\infty(\Omega)$ to $C(\overline{\Omega}, \mathbb{R})$ when
$\Omega \subseteq E$ is open and $k \in L^1(\Omega - \Omega)$. -/
def domainConvTopLinearMap {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hk : IntegrableOn k (Ω - Ω) volume) :
    Lp ℝ ⊤ (volume.restrict Ω) →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun u := ⟨fun x ↦ domainConv k Ω u x.1,
    (continuousOn_closure_domainConv hΩ_open hk (Lp.memLp u)).comp_continuous
      continuous_subtype_val fun x ↦ x.2⟩
  map_add' u v := by
    ext x; dsimp only [ContinuousMap.add_apply, ContinuousMap.coe_mk]
    rw [domainConv_congr_ae (Lp.coeFn_add u v) x.1]
    have h_int : ∀ w : Lp ℝ ⊤ (volume.restrict Ω),
        IntegrableOn (fun y ↦ k (x.1 - y) * w y) Ω volume := fun w ↦ by
      have hw_le : eLpNorm (w : E → ℝ) ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal ‖w‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_lt_top.ne]
      exact (integrableOn_and_abs_domainConv_le_of_mem_closure hΩ_open hk (Lp.memLp w)
        (norm_nonneg w) (ae_abs_le_of_eLpNorm_top_le (Lp.memLp w) (norm_nonneg w) hw_le) x.2).1
    simp only [domainConv_apply, Pi.add_apply, mul_add]
    exact integral_add (h_int u) (h_int v)
  map_smul' c u := by
    ext x; dsimp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    rw [domainConv_congr_ae (Lp.coeFn_smul c u) x.1, domainConv_smul_right]; rfl

/-- Pointwise evaluation of `MeasureTheory.domainConvTopLinearMap` on $\overline{\Omega}$. -/
@[simp, grind =]
lemma domainConvTopLinearMap_apply {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hk : IntegrableOn k (Ω - Ω) volume) (u : Lp ℝ ⊤ (volume.restrict Ω)) (x : closure Ω) :
    domainConvTopLinearMap hΩ_open hk u x = domainConv k Ω u x.1 := by rfl

/-- Uniform norm bound on `MeasureTheory.domainConvTopLinearMap` on bounded open $\Omega$. -/
theorem norm_domainConvTopLinearMap_le {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk : IntegrableOn k (Ω - Ω) volume)
    (u : Lp ℝ ⊤ (volume.restrict Ω)) :
    let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
    ‖domainConvTopLinearMap hΩ_open hk u‖ ≤ (∫ z in Ω - Ω, |k z|) * ‖u‖ := by
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
  rw [ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg u))]
  intro x; simpa [Real.norm_eq_abs] using abs_domainConv_le_of_mem_closure hΩ_open hk u x.2

/-- Continuous linear spatial convolution operator
$\mathcal{K}_{\Omega, \infty} \colon L^\infty(\Omega) \to C(\overline{\Omega}, \mathbb{R})$ on a
bounded open domain $\Omega \subseteq E$ for $k \in L^1(\Omega - \Omega)$. -/
def domainConvTopCLM {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk : IntegrableOn k (Ω - Ω) volume) :
    Lp ℝ ⊤ (volume.restrict Ω) →L[ℝ] C(closure Ω, ℝ) :=
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
  LinearMap.mkContinuous (domainConvTopLinearMap hΩ_open hk) (∫ z in Ω - Ω, |k z|)
    (norm_domainConvTopLinearMap_le hΩ_open hΩ_bdd hk)

/-- Definitional formula for `MeasureTheory.domainConvTopCLM`. -/
lemma domainConvTopCLM_def {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk : IntegrableOn k (Ω - Ω) volume) :
    domainConvTopCLM hΩ_open hΩ_bdd hk =
      let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
      LinearMap.mkContinuous (domainConvTopLinearMap hΩ_open hk) (∫ z in Ω - Ω, |k z|)
        (norm_domainConvTopLinearMap_le hΩ_open hΩ_bdd hk) := by rfl

/-- Pointwise evaluation of `MeasureTheory.domainConvTopCLM` on $\overline{\Omega}$. -/
@[simp, grind =]
lemma domainConvTopCLM_apply {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk : IntegrableOn k (Ω - Ω) volume)
    (u : Lp ℝ ⊤ (volume.restrict Ω)) (x : closure Ω) :
    domainConvTopCLM hΩ_open hΩ_bdd hk u x = domainConv k Ω u x.1 := by rfl

/-- Compactness of $\mathcal{K}_{\Omega, \infty} \colon L^\infty(\Omega) \to
C(\overline{\Omega}, \mathbb{R})$ on any bounded open domain $\Omega \subseteq E$ when
$k \in L^1(\Omega - \Omega)$, proved via $L^1(E)$ translation continuity and Arzelà--Ascoli. -/
theorem isCompactOperator_domainConvTopCLM {k : E → ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk : IntegrableOn k (Ω - Ω) volume) :
    IsCompactOperator (domainConvTopCLM hΩ_open hΩ_bdd hk) := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
  let T := domainConvTopCLM hΩ_open hΩ_bdd hk
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : Lp ℝ ⊤ (volume.restrict Ω) →ₗ[ℝ] C(closure Ω, ℝ)) zero_lt_one).mpr ?_
  let e := (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ).toHomeomorph
  have he_apply : ∀ (f : C(closure Ω, ℝ)) (x : closure Ω), (e f) x = f x := fun _ _ ↦ rfl
  rw [← e.isCompact_image, e.image_closure]
  let C₀ : ℝ := ∫ z in Ω - Ω, |k z|
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ abs_nonneg _
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) C₀)
    (isCompact_closedBall 0 C₀) (e '' (T '' closedBall 0 1)) ?_ ?_
  · rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hu
    rw [mem_closedBall_zero_iff, he_apply, domainConvTopCLM_apply, Real.norm_eq_abs]
    exact (abs_domainConv_le_of_mem_closure hΩ_open hk u x.2).trans
      ((mul_le_mul_of_nonneg_left hu_norm hC₀_nn).trans_eq (mul_one C₀))
  · intro x₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      exists_pos_abs_domainConv_sub_lt_of_mem_closure hΩ_open hk zero_le_one hε
    refine ⟨δ, hδ_pos, fun x hx ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hu
    have hu_le1 : eLpNorm (u : E → ℝ) ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal 1 := by
      rw [Lp.norm_def] at hu_norm
      exact (ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal hu_norm)
    rw [Real.dist_eq, he_apply, he_apply, domainConvTopCLM_apply, domainConvTopCLM_apply]
    exact hδ (Lp.memLp u) hu_le1 x₀.2 x.2
      (by rw [dist_comm] at hx; simpa [Subtype.dist_eq, dist_eq_norm] using hx)

private lemma exists_even_integrable_extension_of_integrableOn_sub {k : E → ℝ} {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) (hk_int : IntegrableOn k (Ω - Ω) volume) :
    ∃ (k_ext : E → ℝ) (hk_ext_even : k_ext.Even) (hk_ext_slice : HasBoundedKernelSlice k_ext Ω),
      Integrable k_ext volume ∧
        domainConvL2CLM hk_even hk = domainConvL2CLM hk_ext_even hk_ext_slice := by
  let S : Set E := toMeasurable volume (Ω - Ω) ∩ -toMeasurable volume (Ω - Ω)
  have hS_meas : MeasurableSet S :=
    (measurableSet_toMeasurable volume (Ω - Ω)).inter
      (measurableSet_toMeasurable volume (Ω - Ω)).neg
  have h_sub_S : Ω - Ω ⊆ S := subset_inter (subset_toMeasurable volume (Ω - Ω)) fun z ↦ by
    rintro ⟨x, hx, y, hy, rfl⟩; rw [Set.mem_neg, neg_sub]
    exact subset_toMeasurable volume (Ω - Ω) (sub_mem_sub hy hx)
  have hS_neg : ∀ z : E, -z ∈ S ↔ z ∈ S := fun z ↦ by simp [S, Set.mem_neg, and_comm]
  have hk_tm : IntegrableOn k (toMeasurable volume (Ω - Ω)) volume := by
    rwa [IntegrableOn, Measure.restrict_toMeasurable (hΩ_bdd.sub hΩ_bdd).measure_lt_top.ne]
  let k_ext : E → ℝ := S.indicator k
  have hk_ext_int : Integrable k_ext volume :=
    (hk_tm.mono_set inter_subset_left).integrable_indicator hS_meas
  have hk_ext_even : k_ext.Even := fun z ↦ by
    dsimp only [k_ext]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem ((hS_neg z).mpr hz), indicator_of_mem hz, hk_even.eq]
    · rw [indicator_of_notMem (mt (hS_neg z).mp hz), indicator_of_notMem hz]
  have hk_ext_slice : HasBoundedKernelSlice k_ext Ω := hk_ext_int.hasBoundedKernelSlice Ω
  refine ⟨k_ext, hk_ext_even, hk_ext_slice, hk_ext_int, ?_⟩
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_domainConvL2CLM hk_even hk u,
    coeFn_domainConvL2CLM hk_ext_even hk_ext_slice u, ae_restrict_mem hΩ_meas] with x hx₁ hx₂ hxΩ
  rw [hx₁, hx₂, domainConv_apply, domainConv_apply, ← integral_indicator hΩ_meas,
    ← integral_indicator hΩ_meas]
  refine congrArg (integral volume) (funext fun y ↦ ?_)
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    simp only [k_ext, indicator_of_mem (h_sub_S (Set.sub_mem_sub hxΩ hy))]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

private lemma exists_even_continuous_l1_approx {k_ext : E → ℝ} {Ω : Set E}
    (hk_ext_even : k_ext.Even) (hk_ext_slice : HasBoundedKernelSlice k_ext Ω)
    (hk_ext_int : Integrable k_ext volume) {η : ℝ} (hη : 0 < η) :
    ∃ (g : E → ℝ) (hg_even : g.Even) (hg_slice : HasBoundedKernelSlice g Ω),
      Continuous g ∧
        ‖domainConvL2CLM hk_ext_even hk_ext_slice - domainConvL2CLM hg_even hg_slice‖ ≤ η := by
  obtain ⟨g₀, _, hg₀_approx, hg₀_cont, hg₀_int⟩ :=
    hk_ext_int.exists_hasCompactSupport_integral_sub_le (ε := η) hη
  let g : E → ℝ := fun z ↦ (g₀ z + g₀ (-z)) / 2
  have hg_cont : Continuous g := (hg₀_cont.add (hg₀_cont.comp continuous_neg)).div_const 2
  have hg_even : g.Even := fun z ↦ by dsimp [g]; rw [neg_neg, add_comm]
  have hg_int : Integrable g volume := (hg₀_int.add hg₀_int.comp_neg).div_const 2
  have hg_slice : HasBoundedKernelSlice g Ω := hg_int.hasBoundedKernelSlice Ω
  have hkg_even : (k_ext - g).Even :=
    fun _ ↦ by simp only [Pi.sub_apply, hk_ext_even.eq, hg_even.eq]
  have hkg_int : Integrable (k_ext - g) volume := hk_ext_int.sub hg_int
  have hkg_slice : HasBoundedKernelSlice (k_ext - g) Ω := hkg_int.hasBoundedKernelSlice Ω
  have h1 : Integrable (fun z ↦ ‖k_ext z - g₀ z‖) volume := (hk_ext_int.sub hg₀_int).norm
  have hkg_l1 : ∫ z, |(k_ext - g) z| ≤ η :=
    calc
      ∫ z, |(k_ext - g) z| ≤ ∫ z, ((‖k_ext z - g₀ z‖ + ‖k_ext (-z) - g₀ (-z)‖) / 2) :=
        integral_mono (by simpa [Real.norm_eq_abs] using hkg_int.norm)
          ((h1.add h1.comp_neg).div_const 2) fun z ↦ by
            have heq : (k_ext - g) z = ((k_ext z - g₀ z) + (k_ext (-z) - g₀ (-z))) / 2 := by
              dsimp [g]; rw [hk_ext_even.eq]; ring
            rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num, Real.norm_eq_abs, Real.norm_eq_abs]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
      _ = ∫ z, ‖k_ext z - g₀ z‖ := by
        rw [integral_div, integral_add h1 h1.comp_neg,
          integral_neg_eq_self (fun z ↦ ‖k_ext z - g₀ z‖) volume, add_self_div_two]
      _ ≤ η := hg₀_approx
  refine ⟨g, hg_even, hg_slice, hg_cont, ?_⟩
  have hT_sub : domainConvL2CLM hk_ext_even hk_ext_slice - domainConvL2CLM hg_even hg_slice =
      domainConvL2CLM hkg_even hkg_slice := by
    rw [domainConvL2CLM_def, domainConvL2CLM_def,
      TauCeti.integralOperatorLp_sub
        (hK := (aestronglyMeasurable_kernel_smul_id hk_ext_slice.aestronglyMeasurable Ω).sub
          (aestronglyMeasurable_kernel_smul_id hg_slice.aestronglyMeasurable Ω))
        (hA := (ae_lintegral_enorm_kernel_smul_id_row_le hkg_slice.ae_integrableOn
          hkg_slice.ae_integral_abs_le_sliceBound).mono fun x hx ↦ by
            simpa only [Pi.sub_apply, sub_smul] using hx)
        (hB := (ae_lintegral_enorm_kernel_smul_id_col_le hkg_even hkg_slice.ae_integrableOn
          hkg_slice.ae_integral_abs_le_sliceBound).mono fun y hy ↦ by
            simpa only [Pi.sub_apply, sub_smul] using hy)]
    refine ContinuousLinearMap.ext fun u ↦ TauCeti.integralOperatorLp_eq_iff.2 ?_
    filter_upwards [coeFn_domainConvL2CLM hkg_even hkg_slice u] with x hx
    rw [hx, domainConv_apply]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sub_mul])
  rw [hT_sub]
  refine (norm_domainConvL2CLM_le hkg_even hkg_slice
    (integral_nonneg fun _ ↦ abs_nonneg _) (Eventually.of_forall fun x ↦ ?_)).trans hkg_l1
  have h_abs : Integrable (fun z ↦ |(k_ext - g) z|) volume := by
    simpa [Real.norm_eq_abs] using hkg_int.norm
  exact (setIntegral_le_integral (h_abs.comp_sub_left x)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq
    (integral_sub_left_eq_self (fun z ↦ |(k_ext - g) z|) volume x)

private lemma isCompactOperator_domainConvL2CLM_of_continuous {g : E → ℝ} {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hg_even : g.Even)
    (hg_slice : HasBoundedKernelSlice g Ω) (hg_cont : Continuous g) :
    IsCompactOperator (domainConvL2CLM hg_even hg_slice) := by
  let s : Set E := closure Ω
  have hs : IsCompact s := hΩ_bdd.isCompact_closure
  let K_g : E × E → ℝ →L[ℝ] ℝ := fun p ↦ g (p.1 - p.2) • ContinuousLinearMap.id ℝ ℝ
  let K_s : E → E → ℝ →L[ℝ] ℝ := fun x y ↦ (s ×ˢ s).indicator K_g (x, y)
  have hcont_g : Continuous K_g :=
    (hg_cont.comp (continuous_fst.sub continuous_snd)).smul continuous_const
  have hKc : ContinuousOn (Function.uncurry K_s) (s ×ˢ s) :=
    hcont_g.continuousOn.congr fun p hp ↦ indicator_of_mem hp _
  have hK0 : ∀ x y, (x, y) ∉ s ×ˢ s → K_s x y = 0 := fun x y h ↦ indicator_of_notMem h _
  have hKm : AEStronglyMeasurable (Function.uncurry K_s)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hcont_g.aestronglyMeasurable.indicator (isClosed_closure.prod isClosed_closure).measurableSet
  have hle_pt : ∀ x y : E, ‖K_s x y‖ₑ ≤ ‖g (x - y) • ContinuousLinearMap.id ℝ ℝ‖ₑ := fun x y ↦ by
    dsimp only [K_s]
    by_cases h : (x, y) ∈ s ×ˢ s
    · simp [K_g, indicator_of_mem h]
    · rw [indicator_of_notMem h, eNorm_zero]; exact zero_le
  have hA : ∀ᵐ x ∂volume.restrict Ω, ∫⁻ y, ‖K_s x y‖ₑ ∂volume.restrict Ω ≤ hg_slice.sliceBound :=
    (ae_lintegral_enorm_kernel_smul_id_row_le hg_slice.ae_integrableOn
      hg_slice.ae_integral_abs_le_sliceBound).mono fun x hx ↦
      (lintegral_mono fun y ↦ hle_pt x y).trans hx
  have hB : ∀ᵐ y ∂volume.restrict Ω, ∫⁻ x, ‖K_s x y‖ₑ ∂volume.restrict Ω ≤ hg_slice.sliceBound :=
    (ae_lintegral_enorm_kernel_smul_id_col_le hg_even hg_slice.ae_integrableOn
      hg_slice.ae_integral_abs_le_sliceBound).mono fun y hy ↦
      (lintegral_mono fun x ↦ hle_pt x y).trans hy
  have heq : domainConvL2CLM hg_even hg_slice = TauCeti.integralOperatorLp K_s 2 hKm hA hB := by
    refine ContinuousLinearMap.ext fun u ↦ (TauCeti.integralOperatorLp_eq_iff.2 ?_).symm
    filter_upwards [coeFn_domainConvL2CLM hg_even hg_slice u, ae_restrict_mem hΩ_meas]
      with x hx hxΩ
    rw [hx, domainConv_apply]
    refine integral_congr_ae ((ae_restrict_mem hΩ_meas).mono fun y hyΩ ↦ ?_)
    dsimp only
    have hxy : (x, y) ∈ s ×ˢ s := ⟨subset_closure hxΩ, subset_closure hyΩ⟩
    rw [show K_s x y = K_g (x, y) from indicator_of_mem hxy K_g]
    simp [K_g]
  rw [heq]
  exact TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn hs hs hKc hK0

/-- Compactness of $\mathcal{K}_\Omega \colon L^2(\Omega) \to L^2(\Omega)$ on any bounded
measurable domain $\Omega \subseteq E$ when $k$ is even, satisfies
`MeasureTheory.HasBoundedKernelSlice`, and belongs to $L^1(\Omega - \Omega)$. -/
theorem isCompactOperator_domainConvL2CLM {k : E → ℝ} {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hk_even : k.Even) (hk : HasBoundedKernelSlice k Ω)
    (hk_int : IntegrableOn k (Ω - Ω) volume) :
    IsCompactOperator (domainConvL2CLM hk_even hk) := by
  obtain ⟨k_ext, hk_ext_even, hk_ext_slice, hk_ext_int, hT_eq⟩ :=
    exists_even_integrable_extension_of_integrableOn_sub hΩ_meas hΩ_bdd hk_even hk hk_int
  rw [hT_eq]
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨g, hg_even, hg_slice, hg_cont, h_diff⟩ :=
    exists_even_continuous_l1_approx hk_ext_even hk_ext_slice hk_ext_int (half_pos hε)
  refine ⟨domainConvL2CLM hg_even hg_slice,
    isCompactOperator_domainConvL2CLM_of_continuous hΩ_meas hΩ_bdd hg_even hg_slice hg_cont, ?_⟩
  rw [dist_eq_norm]; exact h_diff.trans_lt (half_lt_self hε)

end DomainCompactness

section OpenBoxCompactness

variable {d : ℕ}

/-- On any nonempty open box $\Omega = \prod_{i=1}^d (a_i, b_i)$,
`MeasureTheory.HasBoundedKernelSlice` alone suffices for compactness of
`MeasureTheory.domainConvTopCLM`. -/
theorem isCompactOperator_domainConvTopCLM_euclideanOpenBox {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) :
    IsCompactOperator
      (domainConvTopCLM (isOpen_euclideanOpenBox a b) (isBounded_euclideanOpenBox a b)
        (integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox hab hk)) :=
  isCompactOperator_domainConvTopCLM (isOpen_euclideanOpenBox a b)
    (isBounded_euclideanOpenBox a b)
    (integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox hab hk)

/-- On any nonempty open box $\Omega = \prod_{i=1}^d (a_i, b_i)$, `Function.Even` and
`MeasureTheory.HasBoundedKernelSlice` alone suffice for compactness of
`MeasureTheory.domainConvL2CLM` on $L^2(\Omega)$. -/
theorem isCompactOperator_domainConvL2CLM_euclideanOpenBox {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_even : k.Even) (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) :
    IsCompactOperator (domainConvL2CLM hk_even hk) :=
  isCompactOperator_domainConvL2CLM (isOpen_euclideanOpenBox a b).measurableSet
    (isBounded_euclideanOpenBox a b) hk_even hk
    (integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox hab hk)

end OpenBoxCompactness

end MeasureTheory

namespace IsCompactOperator

/-- Finite-rank orthogonal projector norm-square splitting for compact Hilbert-space operators:
for any compact continuous linear operator $T \colon H \to H'$ between real Hilbert spaces and any
$\varepsilon > 0$, there exists a finite-dimensional closed subspace $W \subseteq H$ such that
$\|T v\|^2 \le \varepsilon \|v\|^2 + \|T\|^2 \|P_W v\|^2$ for every $v \in H$. -/
theorem exists_finiteDimensional_norm_sq_le_add_starProjection
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {T : H →L[ℝ] H'} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ClosedSubmodule ℝ H, FiniteDimensional ℝ W ∧
      ∀ v : H, ‖T v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 + ‖T‖ ^ 2 * ‖(W : Submodule ℝ H).starProjection v‖ ^ 2 := by
  obtain ⟨t, ht_fin, ht_sub⟩ :=
    (Metric.totallyBounded_iff.mp (hT.isCompact_closure_image_closedBall 1).totallyBounded)
      (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  let Y : Submodule ℝ H' := Submodule.span ℝ t
  have : FiniteDimensional ℝ Y := Module.Finite.span_of_finite ℝ ht_fin
  let W₀ : Submodule ℝ H := Y.map (T.adjoint : H' →ₗ[ℝ] H)
  have hW₀_fin : FiniteDimensional ℝ W₀ := inferInstance
  refine ⟨⟨W₀, W₀.isClosed_of_finiteDimensional⟩, hW₀_fin, fun v ↦ ?_⟩
  change ‖T v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 + ‖T‖ ^ 2 * ‖W₀.starProjection v‖ ^ 2
  have h_orth_le : ‖Yᗮ.starProjection (T v)‖ ^ 2 ≤ ε * ‖v‖ ^ 2 := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : H := (‖v‖⁻¹ : ℝ) • v
      have hu_mem : u ∈ closedBall (0 : H) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hTu_mem : T u ∈ ⋃ y ∈ t, ball y (Real.sqrt ε) :=
        ht_sub (subset_closure ⟨u, hu_mem, rfl⟩)
      simp only [mem_iUnion, exists_prop] at hTu_mem
      rcases hTu_mem with ⟨y, hyt, hy_dist⟩
      have hy0 : Yᗮ.starProjection y = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.subset_span hyt)
      have h_proj_u : ‖Yᗮ.starProjection (T u)‖ ≤ Real.sqrt ε :=
        calc
          ‖Yᗮ.starProjection (T u)‖ = ‖Yᗮ.starProjection (T u - y)‖ := by
            rw [map_sub, hy0, sub_zero]
          _ ≤ ‖T u - y‖ := Yᗮ.norm_starProjection_apply_le (T u - y)
          _ ≤ Real.sqrt ε := (mem_ball_iff_norm.mp hy_dist).le
      have h_scale : Yᗮ.starProjection (T v) = ‖v‖ • Yᗮ.starProjection (T u) := by
        simp [u, map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      calc
        ‖Yᗮ.starProjection (T v)‖ ^ 2 = (‖v‖ * ‖Yᗮ.starProjection (T u)‖) ^ 2 := by
          rw [h_scale, norm_smul, Real.norm_of_nonneg hv_pos.le]
        _ ≤ (‖v‖ * Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h_proj_u hv_pos.le) 2
        _ = ε * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le, mul_comm]
  have h_proj_le : ‖Y.starProjection (T v)‖ ≤ ‖T‖ * ‖W₀.starProjection v‖ := by
    let z : H := v - W₀.starProjection v
    have hz_orth : z ∈ W₀ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hPY_z : Y.starProjection (T z) = 0 := by
      let y₀ : H' := Y.starProjection (T z)
      have hy₀_mem : y₀ ∈ Y := Submodule.starProjection_apply_mem Y (T z)
      have h_in0 : ⟪T.adjoint y₀, z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal W₀ z).mp hz_orth _ ⟨y₀, hy₀_mem, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left] at h_in0
      have h_sq0 : ‖y₀‖ ^ 2 = 0 := by
        have h1 : ⟪y₀, T z⟫_ℝ = ⟪y₀, y₀⟫_ℝ := by
          simpa [y₀, Submodule.starProjection_eq_self_iff.mpr hy₀_mem, real_inner_comm] using
            (Y.inner_starProjection_left_eq_right (T z) y₀).symm
        rw [← real_inner_self_eq_norm_sq, ← h1, h_in0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq0)
    have h_eq : Y.starProjection (T v) = Y.starProjection (T (W₀.starProjection v)) := by
      have hv_split : v = W₀.starProjection v + z := by simp [z]
      conv_lhs => rw [hv_split, map_add, map_add, hPY_z, add_zero]
    calc
      ‖Y.starProjection (T v)‖ = ‖Y.starProjection (T (W₀.starProjection v))‖ := by rw [h_eq]
      _ ≤ ‖T (W₀.starProjection v)‖ := Y.norm_starProjection_apply_le _
      _ ≤ ‖T‖ * ‖W₀.starProjection v‖ := T.le_opNorm _
  calc
    ‖T v‖ ^ 2 = ‖Y.starProjection (T v)‖ ^ 2 + ‖Yᗮ.starProjection (T v)‖ ^ 2 :=
      Y.norm_sq_eq_add_norm_sq_starProjection (T v)
    _ ≤ (‖T‖ * ‖W₀.starProjection v‖) ^ 2 + ε * ‖v‖ ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) h_proj_le 2) h_orth_le
    _ = ε * ‖v‖ ^ 2 + ‖T‖ ^ 2 * ‖W₀.starProjection v‖ ^ 2 := by ring

end IsCompactOperator
