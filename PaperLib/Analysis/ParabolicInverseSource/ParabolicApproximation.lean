module

public import PaperLib.Analysis.ParabolicInverseSource.LionsMagenesTrace

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import PaperLib.Analysis.ParabolicInverseSource.DirichletApproximation
import PaperLib.Analysis.PDE.HestenesPoissonExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Globally $C^2$ Space--Time Homogeneous Dirichlet Approximation for Strong $H^{2,1}$ Solutions

Given a smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) with
Gauss--Green bundle $D$, $a < b$, and any strong parabolic Sobolev Dirichlet function
`TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z`, this module constructs a sequence of
globally $C^2(\mathbb{R}^n \times \mathbb{R})$ functions $v_k$ satisfying exact homogeneous
Dirichlet boundary conditions $v_k = 0$ on $\partial\Omega \times [a, b]$ and converging to $z$:
* in $L^2(a, b; L^2(\Omega))$ for $v_k$, $\nabla_x v_k$, $\partial_t v_k$, and $\Delta_x v_k$,
* in $L^2(a, b; L^2(\partial\Omega))$ for the normal trace $\langle \nabla_x v_k, \nu \rangle$,
* and in $H^1(\Omega)$ at both temporal endpoints $t \in \{a, b\}$.

## Main declarations

* `ParabolicInverseSource.exists_contDiff_two_parabolic_approx`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TopologicalSpace (Opens)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

namespace ParabolicInverseSource

section ParabolicApprox

variable {n : ℕ}

private lemma exists_nonneg_bound_on_compact_pa {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ p ∈ K, |f p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | h_ne
  · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn h_ne hf.abs.continuousOn
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

private lemma contDiff_memLp_bulk_pa {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → V} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure h_emp
    exact MemLp.of_bound hf.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn h_ne hf.norm.continuousOn
    refine MemLp.of_bound hf.measurable.aestronglyMeasurable (max 0 ‖f x₀‖) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr
        (Eventually.of_forall fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)))

private lemma contDiff_memLp_bdry_pa {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∃ M ≥ 0, ∀ x ∈ frontier Ω, |f x| ≤ M) :
    MemLp f 2 D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin_bd, hcompl_zero, _, _, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin_bd
  obtain ⟨M, _, hM⟩ := hf_bd
  refine MemLp.of_bound hf_meas.aestronglyMeasurable M ?_
  filter_upwards [ae_iff.mpr hcompl_zero] with x hx_fr
  rw [Real.norm_eq_abs]
  exact hM x hx_fr

private lemma continuous_fderivDivergence_pa
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiff ℝ 1 W) :
    Continuous (fderivDivergence W) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrable_prod_Ioc_of_integrableOn_Icc_pa {X W : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a b : ℝ} {f : X × ℝ → W} [NormedAddCommGroup W]
    (hf : IntegrableOn f (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    Integrable f (μ.prod (volume.restrict (Set.Ioc a b))) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  exact hf.mono_set (Set.prod_mono_right Set.Ioc_subset_Icc_self)

private lemma memLp_rect_sum_pa {Ω : Set (EuclideanSpace ℝ (Fin n))} {a' b' : ℝ}
    {N : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {B : Fin N → Set ℝ}
    (hf_m : ∀ i, Measurable (f i)) (hf_mem : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (hB_m : ∀ i, MeasurableSet (B i)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i : Fin N, f i p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2)
      2 ((volume.restrict Ω).prod (volume.restrict (Set.Icc a' b'))) := by
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hi2 : MemLp (fun τ : ℝ ↦ (B i).indicator (fun _ ↦ (1 : ℝ)) τ) 2
      (volume.restrict (Set.Icc a' b')) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc a' b')) := ⟨by simp⟩
    refine MemLp.of_bound (measurable_const.indicator (hB_m i)).aestronglyMeasurable 1
      (Eventually.of_forall fun τ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases h : τ ∈ B i <;> simp [h]
  have hi_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      f i p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
    ((hf_m i).comp measurable_fst).mul ((measurable_const.indicator (hB_m i)).comp measurable_snd)
  rw [memLp_two_iff_integrable_sq hi_m.aestronglyMeasurable]
  refine (((hf_mem i).norm.integrable_sq).mul_prod hi2.norm.integrable_sq).mono'
    (hi_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
    sq_abs]

private lemma hasDerivAt_kerConv1D {a' b' : ℝ} (hab' : a' ≤ b') {ker : ℝ → ℝ}
    (hker : ContDiff ℝ 1 ker) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a' b') (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in a'..b', ker (s - τ) * g τ)
      (∫ τ in a'..b', deriv ker (t - τ) * g τ) t := by
  let μ_I : Measure ℝ := volume.restrict (Set.Ioc a' b')
  have hfin_I : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  have hderiv_cont : Continuous (deriv ker) := hker.continuous_deriv le_rfl
  obtain ⟨M_d, _, hMd_bd⟩ := exists_nonneg_bound_on_compact_pa
    (isCompact_Icc (a := (t - 1) - b') (b := (t + 1) - a')) hderiv_cont
  have hg_I : Integrable g μ_I := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mp hg
  have hker_sub : Continuous (fun τ ↦ ker (t - τ)) :=
    hker.continuous.comp (continuous_const.sub continuous_id)
  have hker_meas : ∀ s : ℝ, AEStronglyMeasurable (fun τ ↦ ker (s - τ) * g τ) μ_I := fun s ↦
    ((hker.continuous.comp
      (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul
      hg_I.aestronglyMeasurable
  have hker_int : Integrable (fun τ ↦ ker (t - τ) * g τ) μ_I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mp
      (hg.continuousOn_mul hker_sub.continuousOn)
  have hdk_meas : AEStronglyMeasurable (fun τ ↦ deriv ker (t - τ) * g τ) μ_I :=
    ((hderiv_cont.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul
      hg_I.aestronglyMeasurable
  have h_bound : ∀ᵐ τ ∂μ_I, ∀ s ∈ Metric.ball t 1,
      ‖deriv ker (s - τ) * g τ‖ ≤ M_d * ‖g τ‖ := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ s hs ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hbd : |deriv ker (s - τ)| ≤ M_d :=
      hMd_bd (s - τ) ⟨by linarith [hs.1, hτ.2], by linarith [hs.2, hτ.1]⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have h_diff : ∀ᵐ τ ∂μ_I, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r ↦ ker (r - τ) * g τ) (deriv ker (s - τ) * g τ) s := by
    refine Eventually.of_forall fun τ s _ ↦ ?_
    have h1 : HasDerivAt (fun r ↦ ker (r - τ)) (deriv ker (s - τ)) s := by
      have hd_ker : HasDerivAt ker (deriv ker (s - τ)) (s - τ) :=
        ((hker.differentiable one_ne_zero).differentiableAt).hasDerivAt
      simpa only [Function.comp_def, mul_one] using
        hd_ker.comp s ((hasDerivAt_id' s).sub_const τ)
    exact h1.mul_const (g τ)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall hker_meas) hker_int hdk_meas h_bound
    (hg_I.norm.const_mul M_d) h_diff).2
  simpa only [μ_I, intervalIntegral.integral_of_le hab'] using hres

private lemma contDiff_kerConv1D_of_smooth {m : ℕ} {a' b' : ℝ} (hab' : a' ≤ b') {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a' b') :
    ∀ {ker : ℝ → ℝ}, ContDiff ℝ ∞ ker →
      ContDiff ℝ m (fun t ↦ ∫ τ in a'..b', ker (t - τ) * g τ) := by
  induction m with
  | zero =>
    intro ker hker
    simp only [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (hasDerivAt_kerConv1D hab' (hker.of_le (by simp)) hg t).continuousAt
  | succ m ih =>
    intro ker hker
    have hker1 : ContDiff ℝ 1 ker := hker.of_le (by simp)
    have hd_iff := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (m : ℕ∞ω))
      (f := fun t ↦ ∫ τ in a'..b', ker (t - τ) * g τ)
    refine hd_iff.mpr ⟨fun t ↦ (hasDerivAt_kerConv1D hab' hker1 hg t).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    have hderiv_eq : deriv (fun t ↦ ∫ τ in a'..b', ker (t - τ) * g τ) =
        fun t ↦ ∫ τ in a'..b', deriv ker (t - τ) * g τ :=
      funext fun t ↦ (hasDerivAt_kerConv1D hab' hker1 hg t).deriv
    rw [hderiv_eq]
    exact ih ((contDiff_infty_iff_deriv.mp hker).2)

private lemma exists_testFunction_approx_memLp
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {r : ℝ} (hr : 0 < r) :
    ∃ ψ : 𝓓((⟨Ω, hΩ_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∫ x in Ω, ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x - f x) ^ 2) < r ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ_open⟩
  let f_lp : Lp ℝ 2 (volume.restrict Ωo) := hf.toLp f
  have hdense := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ωo)
  obtain ⟨y, ⟨u, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ f_lp) (r / 2) (half_pos hr)
  have hu_mem : (u : TauCeti.W1p volume Ωo 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  obtain ⟨w, ⟨ψ, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hu_mem (r / 2) (half_pos hr)
  refine ⟨ψ, ?_⟩
  have hval_le : ‖TauCeti.testFunctionLp (mu := volume) 2 ψ - TauCeti.W1p0.valueL u‖ < r / 2 := by
    have heq : TauCeti.testFunctionLp (mu := volume) 2 ψ - TauCeti.W1p0.valueL u =
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 ψ -
          (u : TauCeti.W1p volume Ωo 2)) := by
      rw [TauCeti.W1p0.valueL_apply,
        ← TauCeti.W1p.value_ofTestFunctionₗ (mu := volume) (Omega := Ωo) (p := 2) ψ,
        ← TauCeti.W1p.valueL_apply (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 ψ),
        ← TauCeti.W1p.valueL_apply (u : TauCeti.W1p volume Ωo 2),
        ← map_sub, TauCeti.W1p.valueL_apply]
    rw [heq]
    refine (TauCeti.W1p.norm_value_le _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]; exact hw_dist
  have hu_lt : ‖TauCeti.W1p0.valueL u - f_lp‖ < r / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hu_dist
  have hnorm_lt : ‖TauCeti.testFunctionLp (mu := volume) 2 ψ - f_lp‖ < r := by
    calc ‖TauCeti.testFunctionLp (mu := volume) 2 ψ - f_lp‖
        ≤ ‖TauCeti.testFunctionLp (mu := volume) 2 ψ - TauCeti.W1p0.valueL u‖ +
            ‖TauCeti.W1p0.valueL u - f_lp‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r / 2 + r / 2 := add_lt_add hval_le hu_lt
      _ = r := add_halves r
  have hint_eq : (∫ x in Ω, ((ψ : E → ℝ) x - f x) ^ 2) =
      ‖TauCeti.testFunctionLp (mu := volume) 2 ψ - f_lp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.testFunctionLp (mu := volume) 2 ψ - f_lp)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.testFunctionLp (mu := volume) 2 ψ) f_lp,
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 ψ,
      hf.coeFn_toLp] with x hx_sub hx_ψ hx_f
    rw [hx_sub, Pi.sub_apply, hx_ψ, hx_f, Real.norm_eq_abs, sq_abs]
  rw [hint_eq]
  exact pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero

private def rectListEvalPA (L : List (ℝ × Set (EuclideanSpace ℝ (Fin n)) × Set ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (L.map fun q ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
    q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)).sum

private lemma rectListEvalPA_eq_fin_sum
    (L : List (ℝ × Set (EuclideanSpace ℝ (Fin n)) × Set ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    rectListEvalPA L p =
      ∑ i : Fin L.length, (L[i].1 * L[i].2.1.indicator (fun _ ↦ (1 : ℝ)) p.1) *
        L[i].2.2.indicator (fun _ ↦ (1 : ℝ)) p.2 := by
  induction L with
  | nil => simp [rectListEvalPA]
  | cons q rest ih =>
    simp only [rectListEvalPA, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    change q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2) + rectListEvalPA rest p =
      q.1 * q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 * q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2 +
        ∑ i : Fin rest.length, (rest[i].1 * rest[i].2.1.indicator (fun _ ↦ (1 : ℝ)) p.1) *
          rest[i].2.2.indicator (fun _ ↦ (1 : ℝ)) p.2
    rw [ih]; ring

private lemma exists_testFunction_rect_approx
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a' b' : ℝ} (ha'b' : a' ≤ b') {G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hG_meas : Measurable G)
    (hG_sq : IntegrableOn (fun p ↦ G p ^ 2)
      (Set.univ ×ˢ Set.Icc a' b') ((volume.restrict Ω).prod volume))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (ψ : Fin N → 𝓓((⟨Ω, hΩ_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
      (B : Fin N → Set ℝ),
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Icc a' b') ∧
      (∫ τ in a'..b', ∫ x in Ω,
        (G (x, τ) - ∑ i : Fin N, (ψ i : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (B i).indicator (fun _ ↦ (1 : ℝ)) τ) ^ 2) < δ := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ_Ω : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ_Ω :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  let μ_sub : Measure (E × ℝ) := μ_Ω.prod (volume.restrict (Set.Icc a' b'))
  have hμsub_fin : IsFiniteMeasure μ_sub := inferInstance
  have hμs : μ_sub = (μ_Ω.prod volume).restrict (Set.univ ×ˢ Set.Icc a' b') := by
    dsimp only [μ_sub]
    conv_lhs => rw [← Measure.restrict_univ (μ := μ_Ω)]
    rw [Measure.prod_restrict]
  have hG_memLp : MemLp G 2 μ_sub := by
    rw [memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable, hμs]
    exact hG_sq
  have hS_gen : (Prod.instMeasurableSpace : MeasurableSpace (E × ℝ)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {A : Set E | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    generateFrom_prod.symm
  have hS_pi : IsPiSystem
      (Set.image2 (· ×ˢ ·) {A : Set E | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    isPiSystem_prod
  have hS_cover : IsCountablySpanning
      (Set.image2 (· ×ˢ ·) {A : Set E | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
      fun _ ↦ ⟨Set.univ, by simp, Set.univ, by simp, rfl⟩,
      (Set.iUnion_const (Set.univ ×ˢ Set.univ)).trans Set.univ_prod_univ⟩
  have hdense := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    (μ := μ_sub) hS_gen hS_pi hS_cover fun s _ ↦ measure_ne_top μ_sub s
  let indSet : Set (Lp ℝ 2 μ_sub) :=
    {g : Lp ℝ 2 μ_sub | ∃ s, ∃ (hs : s ∈ Set.image2 (· ×ˢ ·)
      {A : Set E | MeasurableSet A} {B : Set ℝ | MeasurableSet B}),
      g = indicatorConstLp 2 (hS_gen ▸ MeasurableSpace.measurableSet_generateFrom hs)
        (measure_ne_top μ_sub s) 1}
  have hspan_rep : ∀ h_lp : Lp ℝ 2 μ_sub, h_lp ∈ Submodule.span ℝ indSet →
      ∃ L : List (ℝ × Set E × Set ℝ),
        (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ t.2.2 ⊆ Set.Icc a' b') ∧
        (h_lp : E × ℝ → ℝ) =ᵐ[μ_sub] rectListEvalPA L := by
    intro h_lp hh_mem
    refine Submodule.span_induction (p := fun (u : Lp ℝ 2 μ_sub) _ ↦
      ∃ L : List (ℝ × Set E × Set ℝ),
        (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ t.2.2 ⊆ Set.Icc a' b') ∧
        (u : E × ℝ → ℝ) =ᵐ[μ_sub] rectListEvalPA L) ?_ ?_ ?_ ?_ hh_mem
    · rintro g ⟨s, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      refine ⟨[(1, A, B ∩ Set.Icc a' b')], fun t ht ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at ht; rw [ht]
        exact ⟨hA, hB.inter measurableSet_Icc, Set.inter_subset_right⟩
      · have hprod_ae : ∀ᵐ p ∂μ_sub, p.2 ∈ Set.Icc a' b' := by
          have h1 : μ_sub (Set.univ ×ˢ (Set.Icc a' b')ᶜ) = 0 := by simp [μ_sub, Measure.prod_prod]
          rw [ae_iff]
          exact measure_mono_null
            (fun p (hp : ¬p.2 ∈ Set.Icc a' b') ↦ show p ∈ Set.univ ×ˢ (Set.Icc a' b')ᶜ from
              ⟨Set.mem_univ p.1, hp⟩) h1
        filter_upwards [indicatorConstLp_coeFn (c := (1 : ℝ)), hprod_ae] with p hp_ind hp_Icc
        rw [hp_ind]
        by_cases hx : p.1 ∈ A <;> by_cases ht : p.2 ∈ B <;>
          simp [rectListEvalPA, hx, ht, hp_Icc]
    · exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ_sub] with p hp
        simp only [hp, Pi.zero_apply, rectListEvalPA, List.map_nil, List.sum_nil]⟩
    · rintro u v _ _ ⟨L₁, hL₁, hu⟩ ⟨L₂, hL₂, hv⟩
      refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hL₁ t) (hL₂ t), ?_⟩
      filter_upwards [Lp.coeFn_add u v, hu, hv] with p hp hpu hpv
      simp only [Pi.add_apply, hp, hpu, hpv, rectListEvalPA, List.map_append, List.sum_append]
    · rintro r u _ ⟨L, hL, hu⟩
      refine ⟨L.map (fun q ↦ (r * q.1, q.2.1, q.2.2)),
        fun t ht ↦ by rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩; exact hL q hq, ?_⟩
      filter_upwards [Lp.coeFn_smul r u, hu] with p hp hpu
      rw [hp, Pi.smul_apply, smul_eq_mul, hpu]
      dsimp only [rectListEvalPA]; rw [List.map_map]
      have hcomp : (fun x : ℝ × Set E × Set ℝ ↦ (r * x.1) *
            (x.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 * x.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) =
          fun x ↦ r * (x.1 * (x.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            x.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) := funext fun x ↦ by ring
      rw [Function.comp_def, hcomp, List.sum_map_mul_left]
  let δ₁ : ℝ := Real.sqrt (δ / 4)
  have hδ₁ : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  have hmem_cl : hG_memLp.toLp G ∈ closure ((Submodule.span ℝ indSet :
      Submodule ℝ (Lp ℝ 2 μ_sub)) : Set (Lp ℝ 2 μ_sub)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  obtain ⟨h_lp, hh_span, hh_dist⟩ := Metric.mem_closure_iff.mp hmem_cl δ₁ hδ₁
  obtain ⟨L, hL_props, hL_ae⟩ := hspan_rep h_lp hh_span
  let N : ℕ := L.length
  let c : Fin N → ℝ := fun i ↦ L[i].1
  let A : Fin N → Set E := fun i ↦ L[i].2.1
  let B : Fin N → Set ℝ := fun i ↦ L[i].2.2
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ (hL_props L[i] (List.getElem_mem ..)).1
  have hB_props : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Icc a' b' := fun i ↦
    (hL_props L[i] (List.getElem_mem ..)).2
  let f : Fin N → E → ℝ := fun i x ↦ c i * (A i).indicator (fun _ ↦ (1 : ℝ)) x
  have hf_mem : ∀ i, MemLp (f i) 2 μ_Ω := fun i ↦ by
    have hm : Measurable (f i) :=
      measurable_const.mul (measurable_const.indicator (hA_meas i))
    refine MemLp.of_bound hm.aestronglyMeasurable |c i| (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ A i <;> simp [hx]
  let r₂ : ℝ := Real.sqrt (δ / (4 * ((N : ℝ) + 1) ^ 2 * ((b' - a') + 1)))
  have hr₂ : 0 < r₂ :=
    Real.sqrt_pos.mpr (div_pos hδ (by have := sub_nonneg.mpr ha'b'; positivity))
  have hex_ψ : ∀ i : Fin N, ∃ ψ : 𝓓((⟨Ω, hΩ_open⟩ : Opens E), ℝ),
      (∫ x in Ω, ((ψ : E → ℝ) x - f i x) ^ 2) < r₂ ^ 2 := fun i ↦
    exists_testFunction_approx_memLp hΩ_open (hf_mem i) hr₂
  choose ψ hψ_lt using hex_ψ
  refine ⟨N, ψ, B, hB_props, ?_⟩
  let Q : E × ℝ → ℝ := fun p ↦
    ∑ i : Fin N, f i p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2
  let P : E × ℝ → ℝ := fun p ↦
    ∑ i : Fin N, (ψ i : E → ℝ) p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hQ_eq : Q = rectListEvalPA L := funext fun p ↦ (rectListEvalPA_eq_fin_sum L p).symm
  have hGQ_eq : (∫ p, (G p - Q p) ^ 2 ∂μ_sub) = ‖hG_memLp.toLp G - h_lp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (hG_memLp.toLp G - h_lp)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hG_memLp.toLp G) h_lp, hG_memLp.coeFn_toLp, hL_ae]
      with p hp_sub hp_G hp_L
    rw [hp_sub, Pi.sub_apply, hp_G, hp_L, ← hQ_eq, Real.norm_eq_abs, sq_abs]
  have hGQ_lt : (∫ p, (G p - Q p) ^ 2 ∂μ_sub) < δ / 4 := by
    rw [hGQ_eq]
    have hnorm : ‖hG_memLp.toLp G - h_lp‖ < δ₁ := by rw [← dist_eq_norm]; exact hh_dist
    calc ‖hG_memLp.toLp G - h_lp‖ ^ 2 < δ₁ ^ 2 :=
          pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero
      _ = δ / 4 := Real.sq_sqrt (by positivity)
  have hP_meas : Measurable P := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((ψ i).contDiff.continuous.measurable.comp measurable_fst).mul
      ((measurable_const.indicator (hB_props i).1).comp measurable_snd)
  have hQ_meas : Measurable Q := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hf_m : Measurable (f i) :=
      measurable_const.mul (measurable_const.indicator (hA_meas i))
    exact (hf_m.comp measurable_fst).mul
      ((measurable_const.indicator (hB_props i).1).comp measurable_snd)
  have hP_mem : MemLp P 2 μ_sub := memLp_rect_sum_pa
    (fun i ↦ (ψ i).contDiff.continuous.measurable)
    (fun i ↦ contDiff_memLp_bulk_pa hΩ_bdd (ψ i).contDiff.continuous)
    (fun i ↦ (hB_props i).1)
  have hQ_mem : MemLp Q 2 μ_sub := memLp_rect_sum_pa
    (fun i ↦ measurable_const.mul (measurable_const.indicator (hA_meas i)))
    hf_mem (fun i ↦ (hB_props i).1)
  have hPQ_sq : Integrable (fun p ↦ (P p - Q p) ^ 2) μ_sub := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hP_mem.sub hQ_mem).norm.integrable_sq
  have hψf_mem : ∀ i, MemLp (fun x ↦ (ψ i : E → ℝ) x - f i x) 2 μ_Ω := fun i ↦
    (contDiff_memLp_bulk_pa hΩ_bdd (ψ i).contDiff.continuous).sub (hf_mem i)
  have hψf_sq_int : Integrable (fun x ↦ ∑ i : Fin N, ((ψ i : E → ℝ) x - f i x) ^ 2) μ_Ω :=
    integrable_finsetSum Finset.univ fun i _ ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using (hψf_mem i).norm.integrable_sq
  have hdom_int : Integrable (fun p : E × ℝ ↦
      ((N : ℝ) * ∑ i : Fin N, ((ψ i : E → ℝ) p.1 - f i p.1) ^ 2) * (1 : ℝ)) μ_sub :=
    (hψf_sq_int.const_mul (N : ℝ)).mul_prod (integrable_const (1 : ℝ))
  have hPQ_pt : ∀ p : E × ℝ,
      (P p - Q p) ^ 2 ≤ ((N : ℝ) * ∑ i : Fin N, ((ψ i : E → ℝ) p.1 - f i p.1) ^ 2) * 1 := by
    intro ⟨x, τ⟩
    have hsub : P (x, τ) - Q (x, τ) = ∑ i : Fin N,
        (((ψ i : E → ℝ) x - f i x) * (B i).indicator (fun _ ↦ (1 : ℝ)) τ) := by
      dsimp only [P, Q]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsub, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
      (fun i ↦ ((ψ i : E → ℝ) x - f i x) * (B i).indicator (fun _ ↦ (1 : ℝ)) τ)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (Nat.cast_nonneg N))
    rw [mul_pow]
    have hind : (B i).indicator (fun _ ↦ (1 : ℝ)) τ ^ 2 ≤ 1 := by
      by_cases h : τ ∈ B i <;> simp [h]
    exact mul_le_of_le_one_right (sq_nonneg _) hind
  have hPQ_le : (∫ p, (P p - Q p) ^ 2 ∂μ_sub) ≤ δ / 4 := by
    have hmono := integral_mono hPQ_sq hdom_int hPQ_pt
    have hprod_val : ∫ p : E × ℝ,
        ((N : ℝ) * ∑ i : Fin N, ((ψ i : E → ℝ) p.1 - f i p.1) ^ 2) * (1 : ℝ) ∂μ_sub =
        ((N : ℝ) * ∑ i : Fin N, ∫ x in Ω, ((ψ i : E → ℝ) x - f i x) ^ 2) * (b' - a') := by
      rw [MeasureTheory.integral_prod_mul
        (f := fun x ↦ (N : ℝ) * ∑ i : Fin N, ((ψ i : E → ℝ) x - f i x) ^ 2)
        (g := fun _ : ℝ ↦ (1 : ℝ))]
      congr 1
      · rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using (hψf_mem i).norm.integrable_sq]
      · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ha'b',
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hprod_val] at hmono
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · have h0 : (N : ℝ) = 0 := by exact_mod_cast hN0
      rw [h0, zero_mul, zero_mul] at hmono
      exact hmono.trans (by positivity)
    · have hsum_lt : (∑ i : Fin N, ∫ x in Ω, ((ψ i : E → ℝ) x - f i x) ^ 2) <
          (N : ℝ) * r₂ ^ 2 := by
        have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN_pos⟩⟩) (fun i _ ↦ hψ_lt i)
        simpa [Finset.sum_const, nsmul_eq_mul] using hlt
      have hba : 0 ≤ b' - a' := sub_nonneg.mpr ha'b'
      have hr2_sq : r₂ ^ 2 = δ / (4 * ((N : ℝ) + 1) ^ 2 * ((b' - a') + 1)) :=
        Real.sq_sqrt (by positivity)
      have hcoef : (N : ℝ) ^ 2 * (b' - a') ≤ ((N : ℝ) + 1) ^ 2 * ((b' - a') + 1) :=
        mul_le_mul (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith) (by linarith) hba
          (by positivity)
      have h1 : (∫ p, (P p - Q p) ^ 2 ∂μ_sub) ≤ ((N : ℝ) ^ 2 * (b' - a')) * r₂ ^ 2 :=
        hmono.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_lt.le (Nat.cast_nonneg N)) hba).trans_eq (by ring))
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
      rw [hr2_sq] at h2; refine h2.trans_eq ?_
      have hN1 : ((N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hb1 : (b' - a') + 1 ≠ 0 := by positivity
      field_simp [hN1, hb1]
  have hGP_sq : Integrable (fun p ↦ (G p - P p) ^ 2) μ_sub := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hG_memLp.sub hP_mem).norm.integrable_sq
  have hGQ_sq : Integrable (fun p ↦ (G p - Q p) ^ 2) μ_sub := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hG_memLp.sub hQ_mem).norm.integrable_sq
  have hGP_le : (∫ p, (G p - P p) ^ 2 ∂μ_sub) ≤
      2 * (∫ p, (G p - Q p) ^ 2 ∂μ_sub) + 2 * (∫ p, (P p - Q p) ^ 2 ∂μ_sub) := by
    have hsum_int : Integrable (fun p ↦ 2 * (G p - Q p) ^ 2 + 2 * (P p - Q p) ^ 2) μ_sub :=
      (hGQ_sq.const_mul 2).add (hPQ_sq.const_mul 2)
    have hmono := integral_mono hGP_sq hsum_int fun p ↦ by
      nlinarith [sq_nonneg ((G p - Q p) + (P p - Q p))]
    rwa [integral_add (hGQ_sq.const_mul 2) (hPQ_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
  have hint_rew : (∫ τ in a'..b', ∫ x in Ω, (G (x, τ) - P (x, τ)) ^ 2) =
      ∫ p, (G p - P p) ^ 2 ∂μ_sub := by
    have hμ_eq : μ_sub = μ_Ω.prod (volume.restrict (Set.Ioc a' b')) := by
      dsimp only [μ_sub]; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [hμ_eq] at hGP_sq ⊢
    rw [intervalIntegral.integral_of_le ha'b', ← MeasureTheory.integral_prod_symm _ hGP_sq]
  rw [hint_rew]
  linarith [hGP_le, hGQ_lt, hPQ_le]

private lemma laplacian_finset_sum_mul {N : ℕ} (s : Finset (Fin N)) (c : Fin N → ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ ∑ i ∈ s, c i * U i y) x = ∑ i ∈ s, c i * Δ (U i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs_cd : ContDiff ℝ 2 (fun y ↦ ∑ j ∈ s, c j * U j y) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (hU j)
    have heq : (fun y ↦ ∑ j ∈ insert i s, c j * U j y) =
        (fun y ↦ c i * U i y) + (fun y ↦ ∑ j ∈ s, c j * U j y) := by
      ext y; exact Finset.sum_insert hi
    rw [heq, (contDiff_const.mul (hU i)).contDiffAt.laplacian_add hs_cd.contDiffAt,
      ih, Finset.sum_insert hi]
    congr 1
    rw [show (fun y ↦ c i * U i y) = c i • U i from rfl,
      InnerProductSpace.laplacian_smul (𝕜 := ℝ) (c i) (hU i).contDiffAt, smul_eq_mul]

private lemma deriv_finset_sum_mul {N : ℕ} (s : Finset (Fin N))
    (c : Fin N → ℝ → ℝ) (hc : ∀ i, Differentiable ℝ (c i)) (u : Fin N → ℝ) (t : ℝ) :
    deriv (fun τ ↦ ∑ i ∈ s, c i τ * u i) t = ∑ i ∈ s, deriv (c i) t * u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs_diff : DifferentiableAt ℝ (fun τ ↦ ∑ j ∈ s, c j τ * u j) t :=
      DifferentiableAt.fun_sum fun j _ ↦ (hc j t).mul_const (u j)
    have heq : (fun τ ↦ ∑ j ∈ insert i s, c j τ * u j) =
        (fun τ ↦ c i τ * u i) + (fun τ ↦ ∑ j ∈ s, c j τ * u j) := by
      ext τ; exact Finset.sum_insert hi
    rw [heq, deriv_add ((hc i t).mul_const (u i)) hs_diff, ih, Finset.sum_insert hi,
      deriv_mul_const (hc i t)]

private lemma contDiff_two_dirichlet_weak_identities
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_fr : ∀ x ∈ frontier Ω, u x = 0) :
    (∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪gradient u x, W x⟫_ℝ) ∧
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in Ω, (Δ u x * ψ x + ⟪gradient u x, gradient ψ x⟫_ℝ) =
        ∫ x, ψ x * ⟪gradient u x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, _, hcompl_zero, _, _, hdiv_thm⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hgu1 : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (m := 1) le_rfl)
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  refine ⟨fun W hW ↦ ?_, fun ψ hψ ↦ ?_⟩
  · let F : E → E := fun x ↦ u x • W x
    have hgg := (hdiv_thm F (hu1.smul hW)).2.2
    have hrhs0 : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
      have hcongr : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
          ∫ _ in frontier Ω, (0 : ℝ) ∂D.boundaryMeasure :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
          simp [F, hu_fr x hx]
      rw [hcongr, integral_zero]
    have hdiv_F : fderivDivergence F = fun x ↦
        ⟪gradient u x, W x⟫_ℝ + u x * fderivDivergence W x :=
      funext fun x ↦ TauCeti.PDE.fderivDivergence_smul_eq hu1 hW x
    rw [hdiv_F] at hgg
    have hint1 : IntegrableOn (fun x ↦ ⟪gradient u x, W x⟫_ℝ) Ω volume :=
      (((hu1.continuous_gradient one_ne_zero).inner hW.continuous).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have hint2 : IntegrableOn (fun x ↦ u x * fderivDivergence W x) Ω volume :=
      ((hu1.continuous.mul (continuous_fderivDivergence_pa hW)).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    rw [hrhs0, integral_add hint1 hint2] at hgg
    linarith
  · let F : E → E := fun x ↦ ψ x • gradient u x
    have hgg := (hdiv_thm F (hψ.smul hgu1)).2.2
    have hdiv_F : ∀ x, fderivDivergence F x =
        Δ u x * ψ x + ⟪gradient u x, gradient ψ x⟫_ℝ := fun x ↦ by
      rw [TauCeti.PDE.fderivDivergence_smul_eq hψ hgu1 x,
        TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hu x, real_inner_comm]
      ring
    simp_rw [hdiv_F] at hgg
    have hres_fr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
    rw [hgg, hres_fr]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [F, real_inner_smul_left]

private lemma approx_ker_sq_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {a b : ℝ} (hab : a < b) {ker : ℝ → ℝ} (hker : Continuous ker) {M_k : ℝ}
    (hMk_bd : ∀ t ∈ Set.Icc a b, ∀ τ ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2),
      |ker (t - τ)| ≤ M_k)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hw_meas : Measurable w)
    (hw_sq : IntegrableOn (fun p ↦ w p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) ((volume.restrict Ω).prod volume))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {K_t : EuclideanSpace ℝ (Fin n) → ℝ}
    (hKt_mem : MemLp K_t 2 (volume.restrict Ω))
    (hKt_ae : K_t =ᵐ[volume.restrict Ω] fun x ↦
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ker (t - τ) * w (x, τ)) :
    (∫ x in Ω, K_t x ^ 2) ≤
      (2 * (b - a)) * M_k ^ 2 *
        ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ∫ x in Ω, w (x, τ) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have hb'a'_eq : b' - a' = 2 * (b - a) := by dsimp only [a', b']; ring
  let μ_Ω : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ_Ω :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hw_prod :
      Integrable (fun p : E × ℝ ↦ w p ^ 2) (μ_Ω.prod (volume.restrict (Set.Ioc a' b'))) :=
    integrable_prod_Ioc_of_integrableOn_Icc_pa hw_sq
  have hw_x_ii : ∀ᵐ x ∂μ_Ω,
      IntervalIntegrable (fun τ ↦ w (x, τ) ^ 2) volume a' b' ∧
      IntervalIntegrable (fun τ ↦ w (x, τ)) volume a' b' := by
    have hind : Integrable (fun p : E × ℝ ↦ (Set.univ ×ˢ Set.Icc a' b').indicator
        (fun q ↦ w q ^ 2) p) (μ_Ω.prod volume) := by
      rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
      exact hw_sq
    filter_upwards [hind.prod_right_ae] with x hx
    have heq : (Set.Icc a' b').indicator (fun τ ↦ w (x, τ) ^ 2) =
        fun τ ↦ (Set.univ ×ˢ Set.Icc a' b').indicator (fun q ↦ w q ^ 2) (x, τ) := by
      ext τ; by_cases h : τ ∈ Set.Icc a' b' <;>
        simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and, h, ↓reduceIte]
    have hx_icc : IntegrableOn (fun τ ↦ w (x, τ) ^ 2) (Set.Icc a' b') volume :=
      (integrable_indicator_iff measurableSet_Icc).mp (heq ▸ hx)
    have h2 : IntervalIntegrable (fun τ ↦ w (x, τ) ^ 2) volume a' b' :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr
        (hx_icc.mono_set Set.Ioc_subset_Icc_self)
    have hx_meas : AEStronglyMeasurable (fun τ ↦ w (x, τ)) (volume.restrict (Set.Ioc a' b')) :=
      (hw_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a' b')) := ⟨by simp⟩
    have h2_int : Integrable (fun τ ↦ w (x, τ) ^ 2) (volume.restrict (Set.Ioc a' b')) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp h2
    have h1 : Integrable (fun τ ↦ w (x, τ)) (volume.restrict (Set.Ioc a' b')) :=
      (integrable_norm_iff hx_meas).mp
        (((memLp_two_iff_integrable_sq hx_meas.norm).mpr
          (by simpa only [Real.norm_eq_abs, sq_abs] using h2_int)).integrable one_le_two)
    exact ⟨h2, (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr h1⟩
  have hx_int : Integrable (fun x ↦ ∫ τ in a'..b', w (x, τ) ^ 2) μ_Ω := by
    simpa only [intervalIntegral.integral_of_le ha'b'] using hw_prod.integral_prod_left
  have hKt_sq_int : Integrable (fun x ↦ K_t x ^ 2) μ_Ω := by
    simpa only [Real.norm_eq_abs, sq_abs] using hKt_mem.norm.integrable_sq
  have hmono : (∫ x in Ω, K_t x ^ 2) ≤
      (2 * (b - a)) * M_k ^ 2 * ∫ x in Ω, ∫ τ in a'..b', w (x, τ) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae hKt_sq_int (hx_int.const_mul _) ?_
    filter_upwards [hKt_ae, hw_x_ii] with x hx_eq ⟨hx2_ii, hx1_ii⟩
    rw [hx_eq]
    have hker_cont : Continuous (fun τ ↦ ker (t - τ)) :=
      hker.comp (continuous_const.sub continuous_id)
    have hprod_ii : IntervalIntegrable (fun τ ↦ ker (t - τ) * w (x, τ)) volume a' b' :=
      hx1_ii.continuousOn_mul hker_cont.continuousOn
    have hprod2_ii : IntervalIntegrable (fun τ ↦ (ker (t - τ) * w (x, τ)) ^ 2) volume a' b' := by
      refine (hx2_ii.const_mul (M_k ^ 2)).mono_fun'
        (((hker_cont.measurable.mul (hw_meas.comp
          (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
      rw [uIoc_of_le ha'b'] at hτ
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have hk2 : ker (t - τ) ^ 2 ≤ M_k ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMk_bd t ht τ (Set.Ioc_subset_Icc_self hτ)) 2
      exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    have hcs := sq_intervalIntegral_le_mul_integral_sq ha'b' hprod_ii hprod2_ii
    rw [hb'a'_eq] at hcs
    have hint_le : (∫ τ in a'..b', (ker (t - τ) * w (x, τ)) ^ 2) ≤
        M_k ^ 2 * ∫ τ in a'..b', w (x, τ) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ha'b' hprod2_ii (hx2_ii.const_mul _) fun τ hτ ↦ ?_
      rw [mul_pow]
      have hk2 : ker (t - τ) ^ 2 ≤ M_k ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMk_bd t ht τ hτ) 2
      exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    calc (∫ τ in a'..b', ker (t - τ) * w (x, τ)) ^ 2
        ≤ (2 * (b - a)) * ∫ τ in a'..b', (ker (t - τ) * w (x, τ)) ^ 2 := hcs
      _ ≤ (2 * (b - a)) * (M_k ^ 2 * ∫ τ in a'..b', w (x, τ) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by linarith)
      _ = (2 * (b - a)) * M_k ^ 2 * ∫ τ in a'..b', w (x, τ) ^ 2 := by ring
  have hswap : (∫ x in Ω, ∫ τ in a'..b', w (x, τ) ^ 2) =
      ∫ τ in a'..b', ∫ x in Ω, w (x, τ) ^ 2 := by
    simp_rw [intervalIntegral.integral_of_le ha'b']
    exact MeasureTheory.integral_integral_swap hw_prod
  rwa [hswap] at hmono

private lemma ker_diff_elliptic_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {a b : ℝ} (hab : a < b) {C_bulk C_tr : ℝ} (hC_bulk : 0 ≤ C_bulk) (hC_tr : 0 ≤ C_tr)
    (h_ell_all : ∀ (u L h : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      MemLp L 2 (volume.restrict Ω) → MemLp h 2 D.boundaryMeasure →
      (∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
        ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) →
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
        ∫ x in Ω, (L x * ψ x + ⟪g x, gradient ψ x⟫_ℝ) =
          ∫ x, ψ x * h x ∂D.boundaryMeasure) →
      ((∫ x in Ω, u x ^ 2) + (∫ x in Ω, ‖g x‖ ^ 2) ≤ C_bulk * (∫ x in Ω, L x ^ 2)) ∧
      ((∫ x, h x ^ 2 ∂D.boundaryMeasure) ≤ C_tr * (∫ x in Ω, L x ^ 2)))
    {ker : ℝ → ℝ} (hker : Continuous ker) {M_k : ℝ}
    (hMk_bd : ∀ s ∈ Set.Icc a b,
      ∀ τ ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2), |ker (s - τ)| ≤ M_k)
    {L_fold P : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw_meas : Measurable (fun p ↦ L_fold p - P p))
    (hw_sq : IntegrableOn (fun p ↦ (L_fold p - P p) ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2))
      ((volume.restrict Ω).prod volume))
    (hLF_ii : ∀ᵐ x ∂(volume.restrict Ω),
      IntervalIntegrable (fun τ ↦ L_fold (x, τ)) volume
        (a - (b - a) / 2) (b + (b - a) / 2))
    (hP_ii : ∀ x, IntervalIntegrable (fun τ ↦ P (x, τ)) volume
      (a - (b - a) / 2) (b + (b - a) / 2))
    {t : ℝ} (ht : t ∈ Set.Icc a b)
    {conv_z conv_L conv_h : EuclideanSpace ℝ (Fin n) → ℝ}
    {conv_g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcz_mem : MemLp conv_z 2 (volume.restrict Ω))
    (hcg_mem : MemLp conv_g 2 (volume.restrict Ω))
    (hcL_mem : MemLp conv_L 2 (volume.restrict Ω))
    (hch_mem : MemLp conv_h 2 D.boundaryMeasure)
    (hc_ibp : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, conv_z x * fderivDivergence W x = -∫ x in Ω, ⟪conv_g x, W x⟫_ℝ)
    (hc_green : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      ∫ x in Ω, (conv_L x * φ x + ⟪conv_g x, gradient φ x⟫_ℝ) =
        ∫ x, φ x * conv_h x ∂D.boundaryMeasure)
    (hcL_eq : ∀ x ∈ Ω, conv_L x =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ker (t - τ) * L_fold (x, τ))
    {v_t : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cd : ContDiff ℝ 2 v_t) (hv_fr : ∀ x ∈ frontier Ω, v_t x = 0)
    (hΔv_eq : ∀ x ∈ Ω, Δ v_t x =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ker (t - τ) * P (x, τ)) :
    ((∫ x in Ω, (conv_z x - v_t x) ^ 2) +
      (∫ x in Ω, ‖conv_g x - gradient v_t x‖ ^ 2) ≤ C_bulk * ((2 * (b - a)) * M_k ^ 2) *
        ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          ∫ x in Ω, (L_fold (x, τ) - P (x, τ)) ^ 2) ∧
    ((∫ x in Ω, (conv_L x - Δ v_t x) ^ 2) ≤ ((2 * (b - a)) * M_k ^ 2) *
        ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          ∫ x in Ω, (L_fold (x, τ) - P (x, τ)) ^ 2) ∧
    ((∫ x, (conv_h x - ⟪gradient v_t x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure) ≤
      C_tr * ((2 * (b - a)) * M_k ^ 2) *
        ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          ∫ x in Ω, (L_fold (x, τ) - P (x, τ)) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ_Ω : Measure E := volume.restrict Ω
  have hmeas_ν : Measurable D.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.1
  have hunit_ν : ∀ x ∈ frontier Ω, ‖D.outwardNormal x‖ = 1 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.1
  let u_t : E → ℝ := fun x ↦ conv_z x - v_t x
  let g_t : E → E := fun x ↦ conv_g x - gradient v_t x
  let L_t : E → ℝ := fun x ↦ conv_L x - Δ v_t x
  let h_t : E → ℝ := fun x ↦ conv_h x - ⟪gradient v_t x, D.outwardNormal x⟫_ℝ
  have hv_mem : MemLp v_t 2 μ_Ω := contDiff_memLp_bulk_pa hΩ.isBounded hv_cd.continuous
  have hgv_mem : MemLp (gradient v_t) 2 μ_Ω :=
    contDiff_memLp_bulk_pa hΩ.isBounded (hv_cd.continuous_gradient two_ne_zero)
  have hΔv_mem : MemLp (Δ v_t) 2 μ_Ω :=
    contDiff_memLp_bulk_pa hΩ.isBounded hv_cd.continuous_laplacian
  have hbd_mem : MemLp (fun x ↦ ⟪gradient v_t x, D.outwardNormal x⟫_ℝ) 2 D.boundaryMeasure := by
    have hgv_cont := hv_cd.continuous_gradient two_ne_zero
    obtain ⟨M_g, hMg_nn, hMg_bd⟩ := exists_nonneg_bound_on_compact_pa
      hΩ.isBounded.isCompact_closure hgv_cont.norm
    refine contDiff_memLp_bdry_pa hGG
      (continuous_inner.measurable.comp (hgv_cont.measurable.prodMk hmeas_ν))
      ⟨M_g, hMg_nn, fun x hx ↦ ?_⟩
    have h1 : |⟪gradient v_t x, D.outwardNormal x⟫_ℝ| ≤
        ‖gradient v_t x‖ * ‖D.outwardNormal x‖ := abs_real_inner_le_norm _ _
    rw [hunit_ν x hx, mul_one] at h1
    exact h1.trans ((le_abs_self _).trans (hMg_bd x (frontier_subset_closure hx)))
  have hu_mem := hcz_mem.sub hv_mem
  have hg_mem := hcg_mem.sub hgv_mem
  have hL_mem := hcL_mem.sub hΔv_mem
  have hh_mem := hch_mem.sub hbd_mem
  obtain ⟨hv_ibp, hv_green⟩ := contDiff_two_dirichlet_weak_identities hΩ.isBounded hGG hv_cd hv_fr
  have hu_ibp : ∀ W : E → E, ContDiff ℝ 1 W →
      ∫ x in Ω, u_t x * fderivDivergence W x = -∫ x in Ω, ⟪g_t x, W x⟫_ℝ := fun W hW ↦ by
    have hdW_m := contDiff_memLp_bulk_pa hΩ.isBounded (continuous_fderivDivergence_pa hW)
    have hW_m := contDiff_memLp_bulk_pa hΩ.isBounded hW.continuous
    have hcW : Integrable (fun x ↦ conv_z x * fderivDivergence W x) μ_Ω :=
      hcz_mem.integrable_mul hdW_m
    have hvW : Integrable (fun x ↦ v_t x * fderivDivergence W x) μ_Ω :=
      hv_mem.integrable_mul hdW_m
    have h1 : (∫ x in Ω, u_t x * fderivDivergence W x) =
        (∫ x in Ω, conv_z x * fderivDivergence W x) -
          ∫ x in Ω, v_t x * fderivDivergence W x := by
      rw [← integral_sub hcW hvW]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [u_t]; ring)
    have hcgW : Integrable (fun x ↦ ⟪conv_g x, W x⟫_ℝ) μ_Ω :=
      hcg_mem.integrable_inner (𝕜 := ℝ) hW_m
    have hgvW : Integrable (fun x ↦ ⟪gradient v_t x, W x⟫_ℝ) μ_Ω :=
      hgv_mem.integrable_inner (𝕜 := ℝ) hW_m
    have h2 : (∫ x in Ω, ⟪g_t x, W x⟫_ℝ) =
        (∫ x in Ω, ⟪conv_g x, W x⟫_ℝ) - ∫ x in Ω, ⟪gradient v_t x, W x⟫_ℝ := by
      rw [← integral_sub hcgW hgvW]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [g_t]; rw [inner_sub_left])
    rw [h1, h2, hc_ibp W hW, hv_ibp W hW]
    ring
  have hu_green : ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
      ∫ x in Ω, (L_t x * φ x + ⟪g_t x, gradient φ x⟫_ℝ) =
        ∫ x, φ x * h_t x ∂D.boundaryMeasure := fun φ hφ ↦ by
    have hφ_m := contDiff_memLp_bulk_pa hΩ.isBounded hφ.continuous
    have hgφ_m := contDiff_memLp_bulk_pa hΩ.isBounded (hφ.continuous_gradient one_ne_zero)
    have hφ_bd : MemLp φ 2 D.boundaryMeasure := by
      obtain ⟨M_φ, hMφ_nn, hMφ_bd⟩ := exists_nonneg_bound_on_compact_pa
        hΩ.isBounded.isCompact_closure hφ.continuous
      exact contDiff_memLp_bdry_pa hGG hφ.continuous.measurable
        ⟨M_φ, hMφ_nn, fun x hx ↦ hMφ_bd x (frontier_subset_closure hx)⟩
    have hc_int : Integrable (fun x ↦ conv_L x * φ x + ⟪conv_g x, gradient φ x⟫_ℝ) μ_Ω :=
      (hcL_mem.integrable_mul hφ_m).add (hcg_mem.integrable_inner (𝕜 := ℝ) hgφ_m)
    have hv_int : Integrable (fun x ↦ Δ v_t x * φ x + ⟪gradient v_t x, gradient φ x⟫_ℝ) μ_Ω :=
      (hΔv_mem.integrable_mul hφ_m).add (hgv_mem.integrable_inner (𝕜 := ℝ) hgφ_m)
    have h1 : (∫ x in Ω, (L_t x * φ x + ⟪g_t x, gradient φ x⟫_ℝ)) =
        (∫ x in Ω, (conv_L x * φ x + ⟪conv_g x, gradient φ x⟫_ℝ)) -
          ∫ x in Ω, (Δ v_t x * φ x + ⟪gradient v_t x, gradient φ x⟫_ℝ) := by
      rw [← integral_sub hc_int hv_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [L_t, g_t]; rw [inner_sub_left]; ring)
    have hch_int : Integrable (fun x ↦ φ x * conv_h x) D.boundaryMeasure :=
      hφ_bd.integrable_mul hch_mem
    have hbd_int : Integrable (fun x ↦ φ x * ⟪gradient v_t x, D.outwardNormal x⟫_ℝ)
        D.boundaryMeasure := hφ_bd.integrable_mul hbd_mem
    have h2 : (∫ x, φ x * h_t x ∂D.boundaryMeasure) =
        (∫ x, φ x * conv_h x ∂D.boundaryMeasure) -
          ∫ x, φ x * ⟪gradient v_t x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
      rw [← integral_sub hch_int hbd_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [h_t]; ring)
    rw [h1, h2, hc_green φ hφ, hv_green φ hφ]
  have hLt_ae : L_t =ᵐ[μ_Ω] fun x ↦
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ker (t - τ) * (L_fold (x, τ) - P (x, τ)) := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hLF_ii] with x hxΩ hx_ii
    have hker_cont : Continuous (fun τ ↦ ker (t - τ)) :=
      hker.comp (continuous_const.sub continuous_id)
    have h1 := hx_ii.continuousOn_mul hker_cont.continuousOn
    have h2 := (hP_ii x).continuousOn_mul hker_cont.continuousOn
    dsimp only [L_t]
    rw [hcL_eq x hxΩ, hΔv_eq x hxΩ, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hLt_le := approx_ker_sq_bound hΩ.isBounded hab hker hMk_bd
    hw_meas hw_sq ht hL_mem hLt_ae
  obtain ⟨hbulk_t, htr_t⟩ := h_ell_all u_t L_t h_t g_t hu_mem hg_mem hL_mem hh_mem hu_ibp hu_green
  exact ⟨hbulk_t.trans ((mul_le_mul_of_nonneg_left hLt_le hC_bulk).trans_eq (by ring)), hLt_le,
    htr_t.trans ((mul_le_mul_of_nonneg_left hLt_le hC_tr).trans_eq (by ring))⟩

private lemma memLp_prod_Ioc_of_integrableOn_Icc_pa {X V : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {a b : ℝ} {F : X × ℝ → V} (hF_m : Measurable F)
    (hF_sq : IntegrableOn (fun p ↦ ‖F p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    MemLp F 2 (μ.prod (volume.restrict (Set.Ioc a b))) :=
  (memLp_two_iff_integrable_sq_norm hF_m.aestronglyMeasurable).mpr
    (integrable_prod_Ioc_of_integrableOn_Icc_pa hF_sq)

private lemma box_integral_lt_of_slice_le {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {a b B η : ℝ} (hab : a < b) {F₁ F₂ : X × ℝ → V}
    (hF₁_m : Measurable F₁) (hF₂_m : Measurable F₂)
    (hF₁_sq : IntegrableOn (fun p ↦ ‖F₁ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hF₂_sq : IntegrableOn (fun p ↦ ‖F₂ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hslice : ∀ t ∈ Set.Icc a b, (∫ x, ‖F₂ (x, t) - F₁ (x, t)‖ ^ 2 ∂μ) ≤ B)
    (hB_lt : (b - a) * B < η) :
    (∫ t in a..b, ∫ x, ‖F₁ (x, t) - F₂ (x, t)‖ ^ 2 ∂μ) < η := by
  let μ_box := μ.prod (volume.restrict (Set.Ioc a b))
  have hF₁ := memLp_prod_Ioc_of_integrableOn_Icc_pa hF₁_m hF₁_sq
  have hF₂ := memLp_prod_Ioc_of_integrableOn_Icc_pa hF₂_m hF₂_sq
  have h12_prod : Integrable (fun p : X × ℝ ↦ ‖F₁ p - F₂ p‖ ^ 2) μ_box :=
    (hF₁.sub hF₂).norm.integrable_sq
  have h12_ii : IntervalIntegrable (fun t ↦ ∫ x, ‖F₁ (x, t) - F₂ (x, t)‖ ^ 2 ∂μ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr h12_prod.integral_prod_right
  have hmono := intervalIntegral.integral_mono_on hab.le h12_ii intervalIntegrable_const
    fun t ht ↦ by simpa only [norm_sub_rev] using hslice t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans_lt hB_lt

private lemma box_sq_add_lt {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {a b η : ℝ} (hab : a ≤ b) {F₁ F₂ F₃ : X × ℝ → V}
    (hF₁_m : Measurable F₁) (hF₂_m : Measurable F₂) (hF₃_m : Measurable F₃)
    (hF₁_sq : IntegrableOn (fun p ↦ ‖F₁ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hF₂_sq : IntegrableOn (fun p ↦ ‖F₂ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hF₃_sq : IntegrableOn (fun p ↦ ‖F₃ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (h12 : (∫ t in a..b, ∫ x, ‖F₁ (x, t) - F₂ (x, t)‖ ^ 2 ∂μ) < η / 4)
    (h23 : (∫ t in a..b, ∫ x, ‖F₂ (x, t) - F₃ (x, t)‖ ^ 2 ∂μ) < η / 4) :
    (∫ t in a..b, ∫ x, ‖F₁ (x, t) - F₃ (x, t)‖ ^ 2 ∂μ) < η := by
  let μ_box := μ.prod (volume.restrict (Set.Ioc a b))
  have hF₁ := memLp_prod_Ioc_of_integrableOn_Icc_pa hF₁_m hF₁_sq
  have hF₂ := memLp_prod_Ioc_of_integrableOn_Icc_pa hF₂_m hF₂_sq
  have hF₃ := memLp_prod_Ioc_of_integrableOn_Icc_pa hF₃_m hF₃_sq
  have h12_p : Integrable (fun p : X × ℝ ↦ ‖F₁ p - F₂ p‖ ^ 2) μ_box :=
    (hF₁.sub hF₂).norm.integrable_sq
  have h23_p : Integrable (fun p : X × ℝ ↦ ‖F₂ p - F₃ p‖ ^ 2) μ_box :=
    (hF₂.sub hF₃).norm.integrable_sq
  have h13_p : Integrable (fun p : X × ℝ ↦ ‖F₁ p - F₃ p‖ ^ 2) μ_box :=
    (hF₁.sub hF₃).norm.integrable_sq
  have hle_p : ∫ p, ‖F₁ p - F₃ p‖ ^ 2 ∂μ_box ≤
      2 * ∫ p, ‖F₁ p - F₂ p‖ ^ 2 ∂μ_box + 2 * ∫ p, ‖F₂ p - F₃ p‖ ^ 2 ∂μ_box := by
    have hsum : Integrable (fun p ↦ 2 * ‖F₁ p - F₂ p‖ ^ 2 + 2 * ‖F₂ p - F₃ p‖ ^ 2) μ_box :=
      (h12_p.const_mul 2).add (h23_p.const_mul 2)
    have hm := integral_mono h13_p hsum fun p ↦ by
      have htri : ‖F₁ p - F₃ p‖ ≤ ‖F₁ p - F₂ p‖ + ‖F₂ p - F₃ p‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hsq : ‖F₁ p - F₃ p‖ ^ 2 ≤ (‖F₁ p - F₂ p‖ + ‖F₂ p - F₃ p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖F₁ p - F₂ p‖ - ‖F₂ p - F₃ p‖)]
    rw [integral_add (h12_p.const_mul 2) (h23_p.const_mul 2),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hsw : ∀ {G : X × ℝ → V}, Integrable (fun p ↦ ‖G p‖ ^ 2) μ_box →
      ∫ p, ‖G p‖ ^ 2 ∂μ_box = ∫ t in a..b, ∫ x, ‖G (x, t)‖ ^ 2 ∂μ := fun hG ↦ by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_prod_symm _ hG]
  rw [hsw (G := fun p ↦ F₁ p - F₃ p) h13_p, hsw (G := fun p ↦ F₁ p - F₂ p) h12_p,
    hsw (G := fun p ↦ F₂ p - F₃ p) h23_p] at hle_p
  linarith

private lemma slice_sq_add_lt {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {η : ℝ} {f₁ f₂ f₃ : X → V}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (hf₃ : MemLp f₃ 2 μ)
    (h12 : (∫ x, ‖f₁ x - f₂ x‖ ^ 2 ∂μ) < η / 4)
    (h23 : (∫ x, ‖f₂ x - f₃ x‖ ^ 2 ∂μ) < η / 4) :
    (∫ x, ‖f₁ x - f₃ x‖ ^ 2 ∂μ) < η := by
  have h12_i : Integrable (fun x ↦ ‖f₁ x - f₂ x‖ ^ 2) μ := (hf₁.sub hf₂).norm.integrable_sq
  have h23_i : Integrable (fun x ↦ ‖f₂ x - f₃ x‖ ^ 2) μ := (hf₂.sub hf₃).norm.integrable_sq
  have h13_i : Integrable (fun x ↦ ‖f₁ x - f₃ x‖ ^ 2) μ := (hf₁.sub hf₃).norm.integrable_sq
  have hsum : Integrable (fun x ↦ 2 * ‖f₁ x - f₂ x‖ ^ 2 + 2 * ‖f₂ x - f₃ x‖ ^ 2) μ :=
    (h12_i.const_mul 2).add (h23_i.const_mul 2)
  have hm := integral_mono h13_i hsum fun x ↦ by
    have htri : ‖f₁ x - f₃ x‖ ≤ ‖f₁ x - f₂ x‖ + ‖f₂ x - f₃ x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsq : ‖f₁ x - f₃ x‖ ^ 2 ≤ (‖f₁ x - f₂ x‖ + ‖f₂ x - f₃ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f₁ x - f₂ x‖ - ‖f₂ x - f₃ x‖)]
  rw [integral_add (h12_i.const_mul 2) (h23_i.const_mul 2),
    integral_const_mul, integral_const_mul] at hm
  linarith

private lemma exists_v_slice_approx_pa {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {a b : ℝ} (hab : a < b) {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {K : ℝ → ℝ} (hK_cd : ContDiff ℝ ∞ K) (ε η : ℝ) (hη : 0 < η) :
    ∃ (v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (B_s : ℝ),
      ContDiff ℝ 2 v ∧ (∀ t, ∀ x ∈ frontier Ω, v (x, t) = 0) ∧
      B_s < η / 4 ∧ (b - a) * B_s < η / 4 ∧
      ∀ t ∈ Set.Icc a b,
        ((∫ x in Ω, (timeFoldConv K a b ε z (x, t) - v (x, t)) ^ 2) ≤ B_s) ∧
        ((∫ x in Ω, ‖timeFoldConv K a b ε
            (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t) -
          gradient (fun y ↦ v (y, t)) x‖ ^ 2) ≤ B_s) ∧
        ((∫ x in Ω, (timeFoldConv K a b ε
            (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t) -
          Δ (fun y ↦ v (y, t)) x) ^ 2) ≤ B_s) ∧
        ((∫ x, (timeFoldConv K a b ε
            (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t) -
          ⟪gradient (fun y ↦ v (y, t)) x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure) ≤ B_s) ∧
        ((∫ x in Ω, (timeFoldDerivConv K a b ε z (x, t) -
          deriv (fun τ ↦ v (x, τ)) t) ^ 2) ≤ B_s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  let μ_Ω : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ_Ω :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  let gF : E × ℝ → E := fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1
  let LF : E × ℝ → ℝ := fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1
  obtain ⟨hz_sq, hg_sq, _, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  obtain ⟨hh_meas, hh_sq⟩ := strongH21_bdry_sq_integrableOn hGG hz
  obtain ⟨C_bulk, hC_bulk_pos, hbulk_all⟩ := elliptic_h1_energy_le_of_green hn hΩ hGG
  obtain ⟨C_tr, hC_tr_pos, htr_all⟩ := boundary_norm_gradient_sq_le_of_green hn hΩ hGG
  have hker_cd : ContDiff ℝ ∞ (scaledMollifier K ε) := contDiff_scaledMollifier hK_cd ε
  have hker1 : ContDiff ℝ 1 (scaledMollifier K ε) := hker_cd.of_le (by simp)
  obtain ⟨M_k, _, hMk_bd⟩ := exists_nonneg_bound_on_compact_pa
    (isCompact_Icc (a := a - b') (b := b - a')) hker_cd.continuous
  obtain ⟨M_dk, _, hMdk_bd⟩ := exists_nonneg_bound_on_compact_pa
    (isCompact_Icc (a := a - b') (b := b - a')) (hker1.continuous_deriv le_rfl)
  let A_k : ℝ := (2 * (b - a)) * M_k ^ 2
  let A_dk : ℝ := (2 * (b - a)) * M_dk ^ 2
  let M_0 : ℝ := max 1 (max (C_bulk * A_k) (max A_k (max (C_tr * A_k) (C_bulk * A_dk))))
  have hM0_pos : 0 < M_0 := zero_lt_one.trans_le (le_max_left _ _)
  let K_max : ℝ := M_0 * max 1 (b - a)
  have hKmax_pos : 0 < K_max := mul_pos hM0_pos (zero_lt_one.trans_le (le_max_left _ _))
  let δ_L : ℝ := (η / 4) / K_max
  have hδL_pos : 0 < δ_L := div_pos (by positivity) hKmax_pos
  let L_fold : E × ℝ → ℝ := fun p ↦ LF (p.1, foldTime a b p.2)
  have hL_fold_meas : Measurable L_fold :=
    hz.measurable_laplacian.comp
      (measurable_fst.prodMk ((continuous_foldTime hab).measurable.comp measurable_snd))
  have hL_fold_sq : IntegrableOn (fun p ↦ L_fold p ^ 2)
      (Set.univ ×ˢ Set.Icc a' b') (μ_Ω.prod volume) := by
    simpa only [L_fold, Real.norm_eq_abs, sq_abs] using
      (integrableOn_sq_foldTime hab hz.measurable_laplacian hΔ_sq).1
  obtain ⟨N, ψ, B, hB_props, hLP_lt⟩ := exists_testFunction_rect_approx hΩ.isOpen hΩ.isBounded
    ha'b' hL_fold_meas hL_fold_sq hδL_pos
  have hex_U : ∀ i : Fin N, ∃ U : E → ℝ,
      ContDiff ℝ 2 U ∧ (∀ x ∈ frontier Ω, U x = 0) ∧ (∀ x ∈ Ω, Δ U x = (ψ i : E → ℝ) x) :=
    fun i ↦ PaperLib.PDE.exists_contDiff_two_dirichlet_poisson_extension hn hΩ (ψ i)
  choose U hU_cd hU_fr hU_Δ using hex_U
  let c : Fin N → ℝ → ℝ := fun i t ↦
    ∫ τ in a'..b', scaledMollifier K ε (t - τ) * (B i).indicator (fun _ ↦ (1 : ℝ)) τ
  have hB_ii : ∀ i : Fin N,
      IntervalIntegrable (fun τ ↦ (B i).indicator (fun _ ↦ (1 : ℝ)) τ) volume a' b' := fun i ↦ by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a' b')) := ⟨by simp⟩
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr ?_
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.indicator (hB_props i).1).aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases h : τ ∈ B i <;> simp [h]
  have hc_cd : ∀ i : Fin N, ContDiff ℝ 2 (c i) := fun i ↦
    contDiff_kerConv1D_of_smooth ha'b' (hB_ii i) hker_cd
  have hc_deriv : ∀ i : Fin N, ∀ t, deriv (c i) t =
      ∫ τ in a'..b', deriv (scaledMollifier K ε) (t - τ) *
        (B i).indicator (fun _ ↦ (1 : ℝ)) τ := fun i t ↦
    (hasDerivAt_kerConv1D ha'b' hker1 (hB_ii i) t).deriv
  let v : E × ℝ → ℝ := fun p ↦ ∑ i : Fin N, c i p.2 * U i p.1
  have hv_cd : ContDiff ℝ 2 v := ContDiff.sum fun i _ ↦
    ((hc_cd i).comp contDiff_snd).mul ((hU_cd i).comp contDiff_fst)
  have hv_fr : ∀ t, ∀ x ∈ frontier Ω, v (x, t) = 0 := fun t x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [hU_fr i x hx, mul_zero]
  let P : E × ℝ → ℝ := fun p ↦
    ∑ i : Fin N, (ψ i : E → ℝ) p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hP_meas : Measurable P := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((ψ i).contDiff.continuous.measurable.comp measurable_fst).mul
      ((measurable_const.indicator (hB_props i).1).comp measurable_snd)
  have hP_sq : IntegrableOn (fun p ↦ P p ^ 2) (Set.univ ×ˢ Set.Icc a' b') (μ_Ω.prod volume) := by
    let μ_sub := μ_Ω.prod (volume.restrict (Set.Icc a' b'))
    have hμs : μ_sub = (μ_Ω.prod volume).restrict (Set.univ ×ˢ Set.Icc a' b') := by
      dsimp only [μ_sub]
      conv_lhs => rw [← Measure.restrict_univ (μ := μ_Ω)]
      rw [Measure.prod_restrict]
    have hP_mem : MemLp P 2 μ_sub := memLp_rect_sum_pa
      (fun i ↦ (ψ i).contDiff.continuous.measurable)
      (fun i ↦ contDiff_memLp_bulk_pa hΩ.isBounded (ψ i).contDiff.continuous)
      (fun i ↦ (hB_props i).1)
    rw [IntegrableOn, ← hμs]
    simpa only [Real.norm_eq_abs, sq_abs] using hP_mem.norm.integrable_sq
  let w_LP : E × ℝ → ℝ := fun p ↦ L_fold p - P p
  have hw_meas : Measurable w_LP := hL_fold_meas.sub hP_meas
  have hw_sq : IntegrableOn (fun p ↦ w_LP p ^ 2) (Set.univ ×ˢ Set.Icc a' b') (μ_Ω.prod volume) := by
    refine ((hL_fold_sq.const_mul 2).add (hP_sq.const_mul 2)).mono'
      (hw_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply, w_LP]; nlinarith [sq_nonneg (L_fold p + P p)]
  let err_LP : ℝ := ∫ τ in a'..b', ∫ x in Ω, w_LP (x, τ) ^ 2
  have herr_LP_nn : 0 ≤ err_LP := intervalIntegral.integral_nonneg ha'b' fun _ _ ↦
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  let B_s : ℝ := M_0 * err_LP
  have herr_pos_mul : K_max * err_LP < η / 4 := calc
    K_max * err_LP < K_max * δ_L := mul_lt_mul_of_pos_left hLP_lt hKmax_pos
    _ = η / 4 := mul_div_cancel₀ (η / 4) hKmax_pos.ne'
  have hBs_lt : B_s < η / 4 := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hM0_pos.le (le_max_left _ _)) herr_LP_nn).trans_lt herr_pos_mul
  have hba_Bs_lt : (b - a) * B_s < η / 4 := by
    have hle : (b - a) * M_0 ≤ K_max := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM0_pos.le
    rw [show (b - a) * B_s = ((b - a) * M_0) * err_LP by dsimp only [B_s]; ring]
    exact (mul_le_mul_of_nonneg_right hle herr_LP_nn).trans_lt herr_pos_mul
  have hv_slice_cd : ∀ t, ContDiff ℝ 2 (fun y ↦ v (y, t)) := fun t ↦ by
    dsimp only [v]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hU_cd i)
  have hΔ_ker_fn : ∀ (ker : ℝ → ℝ) (hker_c : Continuous ker) (t x : _) (_hx : x ∈ Ω),
      Δ (fun y ↦ ∑ i : Fin N, (∫ τ in a'..b', ker (t - τ) *
          (B i).indicator (fun _ ↦ (1 : ℝ)) τ) * U i y) x =
        ∫ τ in a'..b', ker (t - τ) * P (x, τ) := by
    intro ker hker_c t x hx
    have h1 : Δ (fun y ↦ ∑ i : Fin N, (∫ τ in a'..b', ker (t - τ) *
          (B i).indicator (fun _ ↦ (1 : ℝ)) τ) * U i y) x =
        ∑ i : Fin N, (∫ τ in a'..b', ker (t - τ) *
          (B i).indicator (fun _ ↦ (1 : ℝ)) τ) * (ψ i : E → ℝ) x := by
      rw [laplacian_finset_sum_mul Finset.univ _ U hU_cd x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hU_Δ i x hx]
    rw [h1]
    have hker_cont : Continuous (fun τ ↦ ker (t - τ)) :=
      hker_c.comp (continuous_const.sub continuous_id)
    have hterm_ii : ∀ i : Fin N, IntervalIntegrable
        (fun τ ↦ ker (t - τ) * ((ψ i : E → ℝ) x * (B i).indicator (fun _ ↦ (1 : ℝ)) τ))
        volume a' b' := fun i ↦
      ((hB_ii i).const_mul ((ψ i : E → ℝ) x)).continuousOn_mul hker_cont.continuousOn
        |>.congr (fun τ _ ↦ by ring)
    have hsum_eq : (∑ i : Fin N, (∫ τ in a'..b', ker (t - τ) *
          (B i).indicator (fun _ ↦ (1 : ℝ)) τ) * (ψ i : E → ℝ) x) =
        ∑ i : Fin N, ∫ τ in a'..b', ker (t - τ) *
          ((ψ i : E → ℝ) x * (B i).indicator (fun _ ↦ (1 : ℝ)) τ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hsum_eq, ← intervalIntegral.integral_finsetSum fun i _ ↦ hterm_ii i]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [P]; rw [Finset.mul_sum]
  have hΔv_eq : ∀ t, ∀ x ∈ Ω,
      Δ (fun y ↦ v (y, t)) x = ∫ τ in a'..b', scaledMollifier K ε (t - τ) * P (x, τ) :=
    fun t x hx ↦ hΔ_ker_fn (scaledMollifier K ε) hker_cd.continuous t x hx
  let dtv_slice : ℝ → E → ℝ := fun t x ↦ ∑ i : Fin N, deriv (c i) t * U i x
  have hdtv_eq : ∀ t x, deriv (fun τ ↦ v (x, τ)) t = dtv_slice t x := fun t x ↦
    deriv_finset_sum_mul Finset.univ c (fun i ↦ (hc_cd i).differentiable (by simp))
      (fun i ↦ U i x) t
  have hdtv_slice_cd : ∀ t, ContDiff ℝ 2 (dtv_slice t) := fun t ↦
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hU_cd i)
  have hdtv_slice_fr : ∀ t, ∀ x ∈ frontier Ω, dtv_slice t x = 0 := fun t x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [hU_fr i x hx, mul_zero]
  have hΔdtv_eq : ∀ t, ∀ x ∈ Ω, Δ (dtv_slice t) x =
      ∫ τ in a'..b', deriv (scaledMollifier K ε) (t - τ) * P (x, τ) := fun t x hx ↦ by
    have hrew : dtv_slice t = fun y ↦ ∑ i : Fin N, (∫ τ in a'..b',
        deriv (scaledMollifier K ε) (t - τ) * (B i).indicator (fun _ ↦ (1 : ℝ)) τ) * U i y :=
      funext fun y ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hc_deriv i t]
    rw [hrew]
    exact hΔ_ker_fn (deriv (scaledMollifier K ε)) (hker1.continuous_deriv le_rfl) t x hx
  have hLF_fold_ii : ∀ᵐ x ∂μ_Ω, IntervalIntegrable (fun τ ↦ L_fold (x, τ)) volume a' b' :=
    (integrableOn_sq_foldTime hab hz.measurable_laplacian hΔ_sq).2.mono fun _ h ↦ h.2
  have hP_ii : ∀ x, IntervalIntegrable (fun τ ↦ P (x, τ)) volume a' b' := fun x ↦
    (IntervalIntegrable.sum Finset.univ fun i _ ↦
      (hB_ii i).const_mul ((ψ i : E → ℝ) x)).congr fun _ _ ↦ by
        simp only [P, Finset.sum_apply]
  let h_ell_all : ∀ (u L h : E → ℝ) (g : E → E), MemLp u 2 (volume.restrict Ω) →
      MemLp g 2 (volume.restrict Ω) → MemLp L 2 (volume.restrict Ω) →
      MemLp h 2 D.boundaryMeasure →
      (∀ W : E → E, ContDiff ℝ 1 W →
        ∫ x in Ω, u x * fderivDivergence W x = -∫ x in Ω, ⟪g x, W x⟫_ℝ) →
      (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → ∫ x in Ω, (L x * ψ x + ⟪g x, gradient ψ x⟫_ℝ) =
        ∫ x, ψ x * h x ∂D.boundaryMeasure) →
      ((∫ x in Ω, u x ^ 2) + (∫ x in Ω, ‖g x‖ ^ 2) ≤ C_bulk * (∫ x in Ω, L x ^ 2)) ∧
      ((∫ x, h x ^ 2 ∂D.boundaryMeasure) ≤ C_tr * (∫ x in Ω, L x ^ 2)) :=
    fun u L h g hu hg hL hh hibp hgr ↦
      ⟨hbulk_all u L h g hu hg hL hh hibp hgr, htr_all u L h g hu hg hL hh hibp hgr⟩
  refine ⟨v, B_s, hv_cd, hv_fr, hBs_lt, hba_Bs_lt, fun t ht ↦ ?_⟩
  have h1 := ker_diff_elliptic_bound hΩ hGG hab hC_bulk_pos.le hC_tr_pos.le h_ell_all
    hker_cd.continuous
    (fun s hs τ hτ ↦ hMk_bd (s - τ) ⟨by dsimp only [a', b']; linarith [hs.1, hτ.2],
      by dsimp only [a', b']; linarith [hs.2, hτ.1]⟩)
    hw_meas hw_sq hLF_fold_ii hP_ii ht
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε hz.measurable hz_sq t)
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε hz.measurable_gradient hg_sq t)
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε hz.measurable_laplacian hΔ_sq t)
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε hh_meas hh_sq t)
    (timeFoldConv_strongH21_div_ibp hΩ.isBounded hab hK_cd.continuous ε hz t)
    (timeFoldConv_strongH21_green hΩ.isBounded hGG hab hK_cd.continuous ε hz t)
    (fun x _ ↦ by simp only [timeFoldConv_apply, smul_eq_mul, L_fold, LF])
    (hv_slice_cd t) (hv_fr t) (hΔv_eq t)
  have h2 := ker_diff_elliptic_bound hΩ hGG hab hC_bulk_pos.le hC_tr_pos.le h_ell_all
    (hker1.continuous_deriv le_rfl)
    (fun s hs τ hτ ↦ hMdk_bd (s - τ) ⟨by dsimp only [a', b']; linarith [hs.1, hτ.2],
      by dsimp only [a', b']; linarith [hs.2, hτ.1]⟩)
    hw_meas hw_sq hLF_fold_ii hP_ii ht
    (memLp_timeFoldDerivConv_slice (hK_cd.of_le (by simp)) hab ε hz.measurable hz_sq t)
    (memLp_timeFoldDerivConv_slice (hK_cd.of_le (by simp)) hab ε hz.measurable_gradient hg_sq t)
    (memLp_timeFoldDerivConv_slice (hK_cd.of_le (by simp)) hab ε hz.measurable_laplacian hΔ_sq t)
    (memLp_timeFoldDerivConv_slice (hK_cd.of_le (by simp)) hab ε hh_meas hh_sq t)
    (timeFoldDerivConv_strongH21_div_ibp hΩ.isBounded hab (hK_cd.of_le (by simp)) ε hz t)
    (timeFoldDerivConv_strongH21_green hΩ.isBounded hGG hab (hK_cd.of_le (by simp)) ε hz t)
    (fun x _ ↦ by simp only [timeFoldDerivConv_apply, smul_eq_mul, L_fold, LF])
    (hdtv_slice_cd t) (hdtv_slice_fr t) (hΔdtv_eq t)
  have hmul : ∀ {C : ℝ}, C ≤ M_0 → C * err_LP ≤ B_s := fun hle ↦
    mul_le_mul_of_nonneg_right hle herr_LP_nn
  have hdtu_le : (∫ x in Ω, (timeFoldDerivConv K a b ε z (x, t) -
      deriv (fun τ ↦ v (x, τ)) t) ^ 2) ≤ C_bulk * A_dk * err_LP := by
    have hnn : 0 ≤ ∫ x in Ω, ‖timeFoldDerivConv K a b ε gF (x, t) -
        gradient (dtv_slice t) x‖ ^ 2 :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simpa only [hdtv_eq, err_LP, w_LP] using (le_add_of_nonneg_right hnn).trans h2.1
  have hu_nn : 0 ≤ ∫ x in Ω, (timeFoldConv K a b ε z (x, t) - v (x, t)) ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hg_nn : 0 ≤ ∫ x in Ω, ‖timeFoldConv K a b ε gF (x, t) -
      gradient (fun y ↦ v (y, t)) x‖ ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hCk_le : C_bulk * A_k * err_LP ≤ B_s := hmul (le_max_of_le_right (le_max_left _ _))
  refine ⟨((le_add_of_nonneg_right hg_nn).trans h1.1).trans hCk_le,
    ((le_add_of_nonneg_left hu_nn).trans h1.1).trans hCk_le,
    h1.2.1.trans (hmul (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
    h1.2.2.trans (hmul (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))),
    hdtu_le.trans (hmul (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _)))))⟩

private lemma approx_real_box_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b B_s η : ℝ} (hab : a < b) {F₁ F₂ F₃ : X × ℝ → ℝ}
    (hF₁_m : Measurable F₁) (hF₂_m : Measurable F₂) (hF₃_m : Measurable F₃)
    (hF₁_sq : IntegrableOn (fun p ↦ ‖F₁ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hF₂_sq : IntegrableOn (fun p ↦ ‖F₂ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hF₃_sq : IntegrableOn (fun p ↦ ‖F₃ p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hslice : ∀ t ∈ Set.Icc a b, (∫ x, (F₂ (x, t) - F₁ (x, t)) ^ 2 ∂μ) ≤ B_s)
    (hB_lt : (b - a) * B_s < η / 4)
    (h23 : (∫ t in a..b, ∫ x, (F₂ (x, t) - F₃ (x, t)) ^ 2 ∂μ) < η / 4) :
    (∫ t in a..b, ∫ x, (F₁ (x, t) - F₃ (x, t)) ^ 2 ∂μ) < η := by
  have h1 := box_integral_lt_of_slice_le (μ := μ) hab hF₁_m hF₂_m hF₁_sq hF₂_sq
    (fun t ht ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hslice t ht) hB_lt
  simpa only [Real.norm_eq_abs, sq_abs] using box_sq_add_lt hab.le hF₁_m hF₂_m hF₃_m
    hF₁_sq hF₂_sq hF₃_sq h1 (by simpa only [Real.norm_eq_abs, sq_abs] using h23)

private lemma exists_mollifier_eps_pa
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {a b : ℝ} (hab : a < b) {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ K ∧
      (∫ t in a..b, ∫ x in Ω, (timeFoldConv K a b ε z (x, t) - z (x, t)) ^ 2) < η / 4 ∧
      (∫ t in a..b, ∫ x in Ω, ‖timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t) -
        gradient (fun y ↦ z (y, t)) x‖ ^ 2) < η / 4 ∧
      (∫ t in a..b, ∫ x in Ω,
        (timeFoldDerivConv K a b ε z (x, t) - deriv (fun τ ↦ z (x, τ)) t) ^ 2) < η / 4 ∧
      (∫ t in a..b, ∫ x in Ω, (timeFoldConv K a b ε
          (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t) -
        Δ (fun y ↦ z (y, t)) x) ^ 2) < η / 4 ∧
      (∫ t in a..b, ∫ x, (timeFoldConv K a b ε
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t) -
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure) < η / 4 ∧
      (∫ x in Ω, (timeFoldConv K a b ε z (x, a) - z (x, a)) ^ 2) < η / 4 ∧
      (∫ x in Ω, ‖timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, a) -
        gradient (fun y ↦ z (y, a)) x‖ ^ 2) < η / 4 ∧
      (∫ x in Ω, (timeFoldConv K a b ε z (x, b) - z (x, b)) ^ 2) < η / 4 ∧
      (∫ x in Ω, ‖timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, b) -
        gradient (fun y ↦ z (y, b)) x‖ ^ 2) < η / 4 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  obtain ⟨K, hK_cd, hK_nn, _, hK_supp, hK_int⟩ := exists_even_smooth_mollifier
  have hK2 : ContDiff ℝ 2 K := hK_cd.of_le (by simp)
  obtain ⟨hz_sq, hg_sq, hdtz_sq, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  obtain ⟨hh_meas, hh_sq⟩ := strongH21_bdry_sq_integrableOn hGG hz
  have hz_sq' : IntegrableOn (fun p ↦ z p ^ 2)
      (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hz_sq
  have hΔ_sq' : IntegrableOn (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1 ^ 2)
      (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hΔ_sq
  have hdtz_sq' : IntegrableOn (fun p ↦ deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2)
      (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hdtz_sq
  have hh_sq' : IntegrableOn (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1,
      D.outwardNormal p.1⟫_ℝ ^ 2) (Set.univ ×ˢ Set.Icc a b) (D.boundaryMeasure.prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hh_sq
  have hftc_ae := (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.2.2.2.1
  let ε_seq : ℕ → ℝ := fun m ↦ ((b - a) / 2) / ((m : ℝ) + 2)
  have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ by dsimp [ε_seq]; positivity
  have hε_lt : ∀ m, ε_seq m < (b - a) / 2 := fun m ↦ by
    dsimp [ε_seq]; refine div_lt_self (by linarith) ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hl_z := tendsto_timeFoldConv_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
    hz.measurable hz_sq' hε_pos hε_lt hε_lim
  have hl_g := tendsto_timeFoldConv_euclidean_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
    hz.measurable_gradient hg_sq hε_pos hε_lt hε_lim
  have hl_dt := tendsto_timeFoldDerivConv_L2_of_ftc hab (hK2.of_le one_le_two) hK_nn hK_supp
    hK_int (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.1 hdtz_sq' hftc_ae
    hε_pos hε_lt hε_lim
  have hl_L := tendsto_timeFoldConv_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
    hz.measurable_laplacian hΔ_sq' hε_pos hε_lt hε_lim
  have hl_h := tendsto_timeFoldConv_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
    hh_meas hh_sq' hε_pos hε_lt hε_lim
  obtain ⟨⟨hl_za, hl_ga⟩, ⟨hl_zb, hl_gb⟩⟩ := tendsto_timeFoldConv_endpoints_strongH21
    hΩ hGG hab hK2 hK_nn hK_supp hK_int hz hε_pos hε_lt hε_lim
  have hev : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ m in atTop, f m < η / 4 := fun h ↦
    (tendsto_order.mp h).2 (η / 4) (by positivity)
  obtain ⟨m₀, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ :=
    ((hev hl_z).and ((hev hl_g).and ((hev hl_dt).and ((hev hl_L).and ((hev hl_h).and
      ((hev hl_za).and ((hev hl_ga).and ((hev hl_zb).and (hev hl_gb))))))))).exists
  exact ⟨K, ε_seq m₀, hK_cd, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩

private lemma exists_contDiff_two_parabolic_approx_of_pos (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {a b : ℝ} (hab : a < b) {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {η : ℝ} (hη : 0 < η) :
    ∃ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContDiff ℝ 2 v ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ frontier Ω, v (x, t) = 0) ∧
      (∫ t in a..b, ∫ x in Ω, (v (x, t) - z (x, t)) ^ 2) < η ∧
      (∫ t in a..b, ∫ x in Ω,
        ‖gradient (fun y ↦ v (y, t)) x - gradient (fun y ↦ z (y, t)) x‖ ^ 2) < η ∧
      (∫ t in a..b, ∫ x in Ω,
        (deriv (fun τ ↦ v (x, τ)) t - deriv (fun τ ↦ z (x, τ)) t) ^ 2) < η ∧
      (∫ t in a..b, ∫ x in Ω,
        (Δ (fun y ↦ v (y, t)) x - Δ (fun y ↦ z (y, t)) x) ^ 2) < η ∧
      (∫ t in a..b, ∫ x,
        (⟪gradient (fun y ↦ v (y, t)) x, D.outwardNormal x⟫_ℝ -
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure) < η ∧
      (∫ x in Ω, (v (x, a) - z (x, a)) ^ 2) < η ∧
      (∫ x in Ω,
        ‖gradient (fun y ↦ v (y, a)) x - gradient (fun y ↦ z (y, a)) x‖ ^ 2) < η ∧
      (∫ x in Ω, (v (x, b) - z (x, b)) ^ 2) < η ∧
      (∫ x in Ω,
        ‖gradient (fun y ↦ v (y, b)) x - gradient (fun y ↦ z (y, b)) x‖ ^ 2) < η := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  obtain ⟨K, ε, hK_cd, hm_z, hm_g, hm_dt, hm_L, hm_h, hm_za, hm_ga, hm_zb, hm_gb⟩ :=
    exists_mollifier_eps_pa hΩ.isSmoothBoundedDomain hGG hab hz hη
  have hK1 : ContDiff ℝ 1 K := hK_cd.of_le (by simp)
  obtain ⟨hz_sq, hg_sq, hdtz_sq, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  obtain ⟨hh_meas, hh_sq⟩ := strongH21_bdry_sq_integrableOn hGG hz
  obtain ⟨v, B_s, hv_cd, hv_fr, hBs_lt, hba_Bs_lt, hslice_approx⟩ :=
    exists_v_slice_approx_pa hn hΩ hGG hab hz hK_cd ε η hη
  have hv_sh : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b v :=
    TauCeti.PDE.IsParabolicStrongH21Dirichlet.of_contDiff_two hΩ.isBounded hGG hv_cd
      (fun x hx _ _ ↦ hv_fr _ x hx)
  have hdtv_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ v (p.1, τ)) p.2) :=
    (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hv_sh).2.1
  have hdtz_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ z (p.1, τ)) p.2) :=
    (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.1
  obtain ⟨hv_sq, hgv_sq, hdtv_sq, hΔv_sq⟩ := strongH21_bulk_sq_integrableOn hv_sh
  obtain ⟨hhv_m, hhv_sq⟩ := strongH21_bdry_sq_integrableOn hGG hv_sh
  have hv_slice_cd : ∀ t, ContDiff ℝ 2 (fun y ↦ v (y, t)) := fun t ↦
    hv_cd.comp (contDiff_id.prodMk contDiff_const)
  have hslice_v_mem : ∀ t, MemLp (fun x ↦ v (x, t)) 2 (volume.restrict Ω) := fun t ↦
    contDiff_memLp_bulk_pa hΩ.isBounded (hv_slice_cd t).continuous
  have hslice_gv_mem : ∀ t,
      MemLp (fun x ↦ gradient (fun y ↦ v (y, t)) x) 2 (volume.restrict Ω) := fun t ↦
    contDiff_memLp_bulk_pa hΩ.isBounded ((hv_slice_cd t).continuous_gradient two_ne_zero)
  have hslice_z_mem : ∀ t ∈ Set.Icc a b,
      MemLp (fun x ↦ z (x, t)) 2 (volume.restrict Ω) := fun t ht ↦ by
    have hm : Measurable (fun x ↦ z (x, t)) :=
      hz.measurable.comp (measurable_id.prodMk measurable_const)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      ((TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.1 t ht).1
  have hslice_gz_mem : ∀ t ∈ Set.Icc a b,
      MemLp (fun x ↦ gradient (fun y ↦ z (y, t)) x) 2 (volume.restrict Ω) := fun t ht ↦ by
    have hm : Measurable (fun x ↦ gradient (fun y ↦ z (y, t)) x) :=
      hz.measurable_gradient.comp (measurable_id.prodMk measurable_const)
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
    exact ((TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.1 t ht).2
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have h_ep : ∀ {t : ℝ}, t ∈ Set.Icc a b →
      (∫ x in Ω, (timeFoldConv K a b ε z (x, t) - z (x, t)) ^ 2) < η / 4 →
      (∫ x in Ω, ‖timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t) -
        gradient (fun y ↦ z (y, t)) x‖ ^ 2) < η / 4 →
      (∫ x in Ω, (v (x, t) - z (x, t)) ^ 2) < η ∧
      (∫ x in Ω, ‖gradient (fun y ↦ v (y, t)) x - gradient (fun y ↦ z (y, t)) x‖ ^ 2) < η :=
    fun {t} ht hmt_z hmt_g ↦ ⟨by
      have h1 : (∫ x in Ω, ‖v (x, t) - timeFoldConv K a b ε z (x, t)‖ ^ 2) < η / 4 := by
        simpa only [Real.norm_eq_abs, sq_abs, sub_sq_comm] using
          (hslice_approx t ht).1.trans_lt hBs_lt
      simpa only [Real.norm_eq_abs, sq_abs] using slice_sq_add_lt (hslice_v_mem t)
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε hz.measurable hz_sq t)
        (hslice_z_mem t ht) h1 (by simpa only [Real.norm_eq_abs, sq_abs] using hmt_z),
      slice_sq_add_lt (hslice_gv_mem t)
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε hz.measurable_gradient hg_sq t)
        (hslice_gz_mem t ht) (by simpa only [norm_sub_rev] using
          (hslice_approx t ht).2.1.trans_lt hBs_lt) hmt_g⟩
  refine ⟨v, hv_cd, fun t _ x hx ↦ hv_fr t x hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine approx_real_box_lt (μ := volume.restrict Ω) (B_s := B_s) (η := η)
      (F₁ := v) (F₂ := timeFoldConv K a b ε z) (F₃ := z)
      hab hv_sh.measurable (measurable_timeFoldConv hK_cd.continuous hab ε hz.measurable)
      hz.measurable hv_sq (integrableOn_sq_timeFoldConv hK_cd.continuous hab ε hz.measurable hz_sq)
      hz_sq (fun t ht ↦ (hslice_approx t ht).1) hba_Bs_lt hm_z
  · have h1 : (∫ t in a..b, ∫ x in Ω,
        ‖gradient (fun y ↦ v (y, t)) x - timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t)‖ ^ 2) < η / 4 := by
      refine box_integral_lt_of_slice_le (μ := volume.restrict Ω)
        (V := EuclideanSpace ℝ (Fin n)) (B := B_s) (η := η / 4)
        (F₁ := fun p ↦ gradient (fun y ↦ v (y, p.2)) p.1)
        (F₂ := timeFoldConv K a b ε (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1))
        hab hv_sh.measurable_gradient
        (measurable_timeFoldConv hK_cd.continuous hab ε hz.measurable_gradient) hgv_sq
        (integrableOn_sq_timeFoldConv hK_cd.continuous hab ε hz.measurable_gradient hg_sq)
        ?_ hba_Bs_lt
      intro t ht; exact (hslice_approx t ht).2.1
    refine box_sq_add_lt (μ := volume.restrict Ω) (V := EuclideanSpace ℝ (Fin n)) (η := η)
      (F₁ := fun p ↦ gradient (fun y ↦ v (y, p.2)) p.1)
      (F₂ := timeFoldConv K a b ε (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1))
      (F₃ := fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1)
      hab.le hv_sh.measurable_gradient
      (measurable_timeFoldConv hK_cd.continuous hab ε hz.measurable_gradient)
      hz.measurable_gradient hgv_sq
      (integrableOn_sq_timeFoldConv hK_cd.continuous hab ε hz.measurable_gradient hg_sq) hg_sq
      h1 hm_g
  · refine approx_real_box_lt (μ := volume.restrict Ω) (B_s := B_s) (η := η)
      (F₁ := fun p ↦ deriv (fun τ ↦ v (p.1, τ)) p.2) (F₂ := timeFoldDerivConv K a b ε z)
      (F₃ := fun p ↦ deriv (fun τ ↦ z (p.1, τ)) p.2)
      hab hdtv_m (measurable_timeFoldDerivConv hK1 hab ε hz.measurable) hdtz_m
      hdtv_sq (integrableOn_sq_timeFoldDerivConv hK1 hab ε hz.measurable hz_sq)
      hdtz_sq (fun t ht ↦ (hslice_approx t ht).2.2.2.2) hba_Bs_lt hm_dt
  · refine approx_real_box_lt (μ := volume.restrict Ω) (B_s := B_s) (η := η)
      (F₁ := fun p ↦ Δ (fun y ↦ v (y, p.2)) p.1)
      (F₂ := timeFoldConv K a b ε (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1))
      (F₃ := fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1)
      hab hv_sh.measurable_laplacian
      (measurable_timeFoldConv hK_cd.continuous hab ε hz.measurable_laplacian)
      hz.measurable_laplacian hΔv_sq
      (integrableOn_sq_timeFoldConv hK_cd.continuous hab ε hz.measurable_laplacian hΔ_sq)
      hΔ_sq (fun t ht ↦ (hslice_approx t ht).2.2.1) hba_Bs_lt hm_L
  · refine approx_real_box_lt (μ := D.boundaryMeasure) (B_s := B_s) (η := η)
      (F₁ := fun p ↦ ⟪gradient (fun y ↦ v (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ)
      (F₂ := timeFoldConv K a b ε
        (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ))
      (F₃ := fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ)
      hab hhv_m (measurable_timeFoldConv hK_cd.continuous hab ε hh_meas) hh_meas hhv_sq
      (integrableOn_sq_timeFoldConv hK_cd.continuous hab ε hh_meas hh_sq) hh_sq
      (fun t ht ↦ (hslice_approx t ht).2.2.2.1) hba_Bs_lt hm_h
  · exact (h_ep ha_mem hm_za hm_ga).1
  · exact (h_ep ha_mem hm_za hm_ga).2
  · exact (h_ep hb_mem hm_zb hm_gb).1
  · exact (h_ep hb_mem hm_zb hm_gb).2

/-- **Global $C^2(\mathbb{R}^n \times \mathbb{R})$ homogeneous Dirichlet approximation of strong
$H^{2,1}$ parabolic functions.**
Given a smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) with
Gauss--Green boundary bundle $D$, $a < b$, and any `IsParabolicStrongH21Dirichlet Ω D a b z`, there
exists a sequence $v_k \in C^2(\mathbb{R}^n \times \mathbb{R})$ vanishing identically on
$\partial\Omega \times [a, b]$ and converging simultaneously to $z$:
* in $L^2(a, b; L^2(\Omega))$ for $v_k$, $\nabla_x v_k$, $\partial_t v_k$, and $\Delta_x v_k$,
* in $L^2(a, b; L^2(\partial\Omega))$ for the normal trace $\langle \nabla_x v_k, \nu \rangle$,
* and in $H^1(\Omega)$ at both temporal endpoints $t \in \{a, b\}$. -/
theorem exists_contDiff_two_parabolic_approx {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {D : GaussGreenBundle n} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {a b : ℝ} (hab : a < b) {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      (∀ k, ContDiff ℝ 2 (v k)) ∧
      (∀ k, ∀ t ∈ Set.Icc a b, ∀ x ∈ frontier Ω, v k (x, t) = 0) ∧
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω, (v k (x, t) - z (x, t)) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω,
        ‖gradient (fun y ↦ v k (y, t)) x - gradient (fun y ↦ z (y, t)) x‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω,
        (deriv (fun τ ↦ v k (x, τ)) t - deriv (fun τ ↦ z (x, τ)) t) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x in Ω,
        (Δ (fun y ↦ v k (y, t)) x - Δ (fun y ↦ z (y, t)) x) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in a..b, ∫ x,
        (⟪gradient (fun y ↦ v k (y, t)) x, D.outwardNormal x⟫_ℝ -
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ) ^ 2 ∂D.boundaryMeasure)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, (v k (x, a) - z (x, a)) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω,
        ‖gradient (fun y ↦ v k (y, a)) x - gradient (fun y ↦ z (y, a)) x‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, (v k (x, b) - z (x, b)) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω,
        ‖gradient (fun y ↦ v k (y, b)) x - gradient (fun y ↦ z (y, b)) x‖ ^ 2)
        atTop (𝓝 0) := by
  choose v hv_cd hv_fr h1 h2 h3 h4 h5 h6 h7 h8 h9 using
    fun k : ℕ ↦ exists_contDiff_two_parabolic_approx_of_pos hn hΩ hGG hab hz
      (η := 1 / ((k : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ {g : ℝ → ℝ}, (∀ t, 0 ≤ g t) → 0 ≤ ∫ t in a..b, g t := fun h ↦
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ h t
  have hsn : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, 0 ≤ ∫ x in Ω, f x ^ 2 := fun _ ↦
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hba : ∀ f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, 0 ≤ ∫ t in a..b, ∫ x in Ω, f t x ^ 2 :=
    fun f ↦ hb fun t ↦ hsn (f t)
  refine ⟨v, hv_cd, hv_fr,
    squeeze_zero (fun k ↦ hba _) (fun k ↦ (h1 k).le) hlim,
    squeeze_zero (fun k ↦ hb fun t ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)) (fun k ↦ (h2 k).le) hlim,
    squeeze_zero (fun k ↦ hba _) (fun k ↦ (h3 k).le) hlim,
    squeeze_zero (fun k ↦ hba _) (fun k ↦ (h4 k).le) hlim,
    squeeze_zero (fun k ↦ hb fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (h5 k).le) hlim,
    squeeze_zero (fun k ↦ hsn _) (fun k ↦ (h6 k).le) hlim,
    squeeze_zero (fun k ↦ hsn _) (fun k ↦ (h7 k).le) hlim,
    squeeze_zero (fun k ↦ hsn _) (fun k ↦ (h8 k).le) hlim,
    squeeze_zero (fun k ↦ hsn _) (fun k ↦ (h9 k).le) hlim⟩

end ParabolicApprox

end ParabolicInverseSource

end
