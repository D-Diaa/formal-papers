module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoKernel
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Compactness of $\nu^{-1/2} K \nu^{-1/2}$ on $L^2(\mathbb{R}^d)$

1. Hilbert–Schmidt integral operators `hsIntegralOp` for square-integrable kernels
   $k \in L^2(\mathbb{R}^d \times \mathbb{R}^d)$, their adjoints, and their compactness
   `isCompactOperator_hsIntegralOp` via Hilbert-basis finite-rank approximation.
2. Bounded self-adjoint operator `guoLinearKTilde` representing $\nu^{-1/2} K \nu^{-1/2}$ on
   $L^2(\mathbb{R}^d)$.
3. Angular cutoff truncation `symCutoffTrunc` and norm convergence showing
   `isCompactOperator_guoLinearKTilde`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

section HilbertSchmidtOperators

/-- Pointwise integral operator action $(T_k f)(v) = \int_{\mathbb{R}^d} k(v, v') f(v')\, dv'$.
-/
noncomputable def hsIntegralFun {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v' : EuclideanSpace ℝ (Fin d), k (v, v') * f v'

@[simp] lemma hsIntegralFun_zero_ker {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hsIntegralFun (fun _ ↦ 0) f v = 0 := by
  simp [hsIntegralFun]

lemma integral_sq_coe_l2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d), (f v) ^ 2) = ‖f‖ ^ 2 := by
  have h : ⟪f, f⟫ = ∫ a, ⟪f a, f a⟫ := MeasureTheory.L2.inner_def f f
  rw [real_inner_self_eq_norm_sq f] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hsIntegralFun_aestronglyMeasurable {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hk_meas : Measurable k)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    AEStronglyMeasurable (hsIntegralFun k f) volume ∧
      ∀ v, hsIntegralFun k f v = hsIntegralFun k ((Lp.aestronglyMeasurable f).mk f) v := by
  have hf_meas := Lp.aestronglyMeasurable f
  let f₀ := hf_meas.mk f
  have hf_ae : (⇑f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f₀ := hf_meas.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf_meas.stronglyMeasurable_mk.measurable
  have h_eq : ∀ v, hsIntegralFun k f v = hsIntegralFun k f₀ v := fun v ↦ by
    dsimp only [hsIntegralFun]
    exact integral_congr_ae (hf_ae.mono fun v' hv' ↦ by simp only [hv'])
  have hm_prod : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ k p * f₀ p.2) :=
    (hk_meas.mul (hf₀_meas.comp measurable_snd)).stronglyMeasurable
  have hm_int : StronglyMeasurable (fun v ↦ hsIntegralFun k f₀ v) :=
    hm_prod.integral_prod_right'
  refine ⟨hm_int.aestronglyMeasurable.congr (.of_forall fun v ↦ (h_eq v).symm), h_eq⟩

lemma memLp_hsIntegralFun {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (∀ᵐ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun v' ↦ k (v, v') * f v') volume ∧
      (hsIntegralFun k f v) ^ 2 ≤ (∫ v', (k (v, v')) ^ 2) * ‖f‖ ^ 2) ∧
      MemLp (hsIntegralFun k f) 2 volume ∧
      (∫ v, (hsIntegralFun k f v) ^ 2) ≤ (∫ p, (k p) ^ 2 ∂(volume.prod volume)) * ‖f‖ ^ 2 := by
  have hf_sq : Integrable (fun v' ↦ (f v') ^ 2) volume := (Lp.memLp f).integrable_sq
  have hf_meas := Lp.aestronglyMeasurable f
  have hT_meas := (hsIntegralFun_aestronglyMeasurable hk_meas f).1
  have hk_right := hk_sq.prod_right_ae
  have h_ae : ∀ᵐ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun v' ↦ k (v, v') * f v') volume ∧
      (hsIntegralFun k f v) ^ 2 ≤ (∫ v', (k (v, v')) ^ 2) * ‖f‖ ^ 2 := by
    filter_upwards [hk_right] with v hv
    have hm_slice : Measurable (fun v' ↦ k (v, v')) :=
      hk_meas.comp (measurable_const.prodMk measurable_id)
    have hint_prod : Integrable (fun v' ↦ k (v, v') * f v') volume := by
      refine (hv.add hf_sq).mono' (hm_slice.aestronglyMeasurable.mul hf_meas)
        (.of_forall fun v' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|k (v, v')| - |f v'|), sq_abs (k (v, v')), sq_abs (f v')]
    have hcs := integral_sq_mul_le hv hf_sq hint_prod
    rw [integral_sq_coe_l2 f] at hcs
    exact ⟨hint_prod, hcs⟩
  have hk_left : Integrable (fun v ↦ ∫ v', (k (v, v')) ^ 2) volume := hk_sq.integral_prod_left
  have h_dom_int : Integrable (fun v ↦ (∫ v', (k (v, v')) ^ 2) * ‖f‖ ^ 2) volume :=
    hk_left.mul_const _
  have hsq_int : Integrable (fun v ↦ (hsIntegralFun k f v) ^ 2) volume := by
    refine h_dom_int.mono' (hT_meas.pow 2) ?_
    filter_upwards [h_ae] with v hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hv.2
  have hMem : MemLp (hsIntegralFun k f) 2 volume :=
    (memLp_two_iff_integrable_sq hT_meas).mpr hsq_int
  have hnorm_le : (∫ v, (hsIntegralFun k f v) ^ 2) ≤
      (∫ p, (k p) ^ 2 ∂(volume.prod volume)) * ‖f‖ ^ 2 := by
    have h1 : (∫ v, (hsIntegralFun k f v) ^ 2) ≤
        ∫ v, (∫ v', (k (v, v')) ^ 2) * ‖f‖ ^ 2 :=
      integral_mono_ae hsq_int h_dom_int (h_ae.mono fun _ hv ↦ hv.2)
    rw [integral_mul_const, ← integral_prod _ hk_sq] at h1
    exact h1
  exact ⟨h_ae, hMem, hnorm_le⟩

/-- Underlying $L^2(\mathbb{R}^d)$ map for a Hilbert–Schmidt integral operator. -/
noncomputable def hsIntegralOpFun {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
  (memLp_hsIntegralFun hk_meas hk_sq f).2.1.toLp (hsIntegralFun k f)

lemma hsIntegralOpFun_apply_ae {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (hsIntegralOpFun hk_meas hk_sq f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      hsIntegralFun k f :=
  MemLp.coeFn_toLp (memLp_hsIntegralFun hk_meas hk_sq f).2.1

/-- Hilbert–Schmidt integral operator on $L^2(\mathbb{R}^d)$ induced by a square-integrable
kernel $k \in L^2(\mathbb{R}^d \times \mathbb{R}^d)$. -/
noncomputable def hsIntegralOp {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume)) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  let lm : (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
    { toFun := hsIntegralOpFun hk_meas hk_sq
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        have h_ae_f := (memLp_hsIntegralFun hk_meas hk_sq f).1
        have h_ae_g := (memLp_hsIntegralFun hk_meas hk_sq g).1
        have h_coe_fg := hsIntegralOpFun_apply_ae hk_meas hk_sq (f + g)
        have h_coe_f := hsIntegralOpFun_apply_ae hk_meas hk_sq f
        have h_coe_g := hsIntegralOpFun_apply_ae hk_meas hk_sq g
        have h_add_coe := Lp.coeFn_add (hsIntegralOpFun hk_meas hk_sq f)
          (hsIntegralOpFun hk_meas hk_sq g)
        filter_upwards [h_ae_f, h_ae_g, h_coe_fg, h_coe_f, h_coe_g, h_add_coe] with
          v hvf hvg hcfg hcf hcg hadd
        rw [hcfg, hadd]
        dsimp only [Pi.add_apply]
        rw [hcf, hcg]
        dsimp only [hsIntegralFun]
        have h_eq_in : (fun v' ↦ k (v, v') * (f + g) v') =ᵐ[volume]
            fun v' ↦ k (v, v') * f v' + k (v, v') * g v' := by
          filter_upwards [Lp.coeFn_add f g] with v' hv'
          dsimp only [Pi.add_apply] at hv' ⊢
          rw [hv', mul_add]
        rw [integral_congr_ae h_eq_in, integral_add hvf.1 hvg.1]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h_coe_cf := hsIntegralOpFun_apply_ae hk_meas hk_sq (c • f)
        have h_coe_f := hsIntegralOpFun_apply_ae hk_meas hk_sq f
        have h_smul_coe := Lp.coeFn_smul c (hsIntegralOpFun hk_meas hk_sq f)
        filter_upwards [h_coe_cf, h_coe_f, h_smul_coe] with v hccf hcf hsm
        rw [RingHom.id_apply, hccf, hsm]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [hcf]
        dsimp only [hsIntegralFun]
        have h_eq_in : (fun v' ↦ k (v, v') * (c • f) v') =ᵐ[volume]
            fun v' ↦ c * (k (v, v') * f v') := by
          filter_upwards [Lp.coeFn_smul c f] with v' hv'
          dsimp only [Pi.smul_apply, smul_eq_mul] at hv' ⊢
          rw [hv']; ring
        rw [integral_congr_ae h_eq_in, integral_const_mul] }
  lm.mkContinuous (Real.sqrt (∫ p, (k p) ^ 2 ∂(volume.prod volume))) fun f ↦ by
    have hmem := memLp_hsIntegralFun hk_meas hk_sq f
    have hnorm_sq : ‖hsIntegralOpFun hk_meas hk_sq f‖ ^ 2 = ∫ v, (hsIntegralFun k f v) ^ 2 := by
      rw [← integral_sq_coe_l2 (hsIntegralOpFun hk_meas hk_sq f)]
      refine integral_congr_ae ?_
      filter_upwards [hsIntegralOpFun_apply_ae hk_meas hk_sq f] with v hv
      rw [hv]
    have hI_nn : 0 ≤ ∫ p, (k p) ^ 2 ∂(volume.prod volume) :=
      integral_nonneg fun p ↦ sq_nonneg (k p)
    have hbd_sq : ‖lm f‖ ^ 2 ≤
        (Real.sqrt (∫ p, (k p) ^ 2 ∂(volume.prod volume)) * ‖f‖) ^ 2 := by
      change ‖hsIntegralOpFun hk_meas hk_sq f‖ ^ 2 ≤ _
      rw [hnorm_sq, mul_pow, Real.sq_sqrt hI_nn]
      exact hmem.2.2
    have h_abs : |‖lm f‖| ≤ |Real.sqrt (∫ p, (k p) ^ 2 ∂(volume.prod volume)) * ‖f‖| :=
      sq_le_sq.mp hbd_sq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h_abs

lemma hsIntegralOp_apply_ae {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (hsIntegralOp hk_meas hk_sq f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      hsIntegralFun k f := by
  simpa only [hsIntegralOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using
    hsIntegralOpFun_apply_ae hk_meas hk_sq f

lemma inner_hsIntegralOp {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (g f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    ⟪g, hsIntegralOp hk_meas hk_sq f⟫ =
      ⟪hsIntegralOp (hk_meas.comp measurable_swap) hk_sq.swap g, f⟫ := by
  let kAdj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ k (p.2, p.1)
  have hkAdj_meas : Measurable kAdj := hk_meas.comp measurable_swap
  have hkAdj_sq : Integrable (fun p ↦ (kAdj p) ^ 2) (volume.prod volume) := hk_sq.swap
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ g p.1 * k p * f p.2
  have hg_meas := Lp.aestronglyMeasurable g
  have hf_meas := Lp.aestronglyMeasurable f
  have hg_sq : Integrable (fun v ↦ (g v) ^ 2) volume := (Lp.memLp g).integrable_sq
  have hf_sq : Integrable (fun v' ↦ (f v') ^ 2) volume := (Lp.memLp f).integrable_sq
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((hg_meas.comp_fst).mul hk_meas.aestronglyMeasurable).mul hf_meas.comp_snd
  have hF_int : Integrable F (volume.prod volume) := by
    refine ((hg_sq.mul_prod hf_sq).add hk_sq).mono' hF_meas (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [F, Pi.add_apply]
    have hab : |g p.1 * k p * f p.2| = |g p.1 * f p.2| * |k p| := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    rw [hab]
    nlinarith [sq_nonneg (|g p.1 * f p.2| - |k p|), sq_abs (g p.1 * f p.2), sq_abs (k p),
      show (g p.1 * f p.2) ^ 2 = (g p.1) ^ 2 * (f p.2) ^ 2 by ring]
  have hL : ⟪g, hsIntegralOp hk_meas hk_sq f⟫ = ∫ p, F p ∂(volume.prod volume) := by
    rw [MeasureTheory.L2.inner_def, integral_prod F hF_int]
    refine integral_congr_ae ?_
    filter_upwards [hsIntegralOp_apply_ae hk_meas hk_sq f] with v hv
    simp only [RCLike.inner_apply, conj_trivial, hv, hsIntegralFun, F]
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun v' ↦ by ring)
  have hR : ⟪hsIntegralOp hkAdj_meas hkAdj_sq g, f⟫ =
      ∫ v', ∫ v, F (v, v') := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsIntegralOp_apply_ae hkAdj_meas hkAdj_sq g] with v' hv'
    simp only [RCLike.inner_apply, conj_trivial, hv', hsIntegralFun, kAdj, F]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ by ring)
  rw [hL, hR, integral_prod_symm F hF_int]

private lemma integrable_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (ha_int.add hs_int).congr (.of_forall fun x ↦ by
      simp only [Pi.add_apply, Finset.sum_insert ha])

private lemma integral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_eq : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, hs_eq]

private lemma summable_hsAdjoint_hilbertBasis {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    {w : Type*} (b : HilbertBasis w ℝ (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ)) :
    Summable (fun i : w ↦
      ‖hsIntegralOp (hk_meas.comp measurable_swap) hk_sq.swap (b i)‖ ^ 2) := by
  let TAdj := hsIntegralOp (hk_meas.comp measurable_swap) hk_sq.swap
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ∫ p, (k p) ^ 2 ∂(volume.prod volume))
    fun s ↦ ?_
  have hk_left : ∀ᵐ v' : EuclideanSpace ℝ (Fin d),
      Integrable (fun v ↦ (k (v, v')) ^ 2) volume := hk_sq.prod_left_ae
  have hs_ae : ∀ᵐ v' : EuclideanSpace ℝ (Fin d), ∀ i ∈ s,
      (TAdj (b i) : EuclideanSpace ℝ (Fin d) → ℝ) v' =
        hsIntegralFun (fun p ↦ k (p.2, p.1)) (b i) v' :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ ↦
      hsIntegralOp_apply_ae (hk_meas.comp measurable_swap) hk_sq.swap (b i)
  have h_pt : ∀ᵐ v' : EuclideanSpace ℝ (Fin d),
      ∑ i ∈ s, (TAdj (b i) v') ^ 2 ≤ ∫ v, (k (v, v')) ^ 2 := by
    filter_upwards [hk_left, hs_ae] with v' hv' hsi
    have hm_slice : AEStronglyMeasurable (fun v ↦ k (v, v')) volume :=
      (hk_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hmem : MemLp (fun v ↦ k (v, v')) 2 volume :=
      (memLp_two_iff_integrable_sq hm_slice).mpr hv'
    let kSlice : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ := hmem.toLp (fun v ↦ k (v, v'))
    have hk_coe : (kSlice : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ k (v, v') :=
      MemLp.coeFn_toLp hmem
    have h_inner_eq : ∀ i ∈ s, ⟪b i, kSlice⟫ = TAdj (b i) v' := fun i hi ↦ by
      rw [hsi i hi, MeasureTheory.L2.inner_def]
      dsimp only [hsIntegralFun]
      refine integral_congr_ae ?_
      filter_upwards [hk_coe] with v hv
      simp only [RCLike.inner_apply, conj_trivial, hv]
    have h_bessel := b.orthonormal.sum_inner_products_le kSlice (s := s)
    have h_sum_eq : ∑ i ∈ s, ‖⟪b i, kSlice⟫‖ ^ 2 = ∑ i ∈ s, (TAdj (b i) v') ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h_inner_eq i hi, Real.norm_eq_abs, sq_abs]
    have hkSlice_norm : ‖kSlice‖ ^ 2 = ∫ v, (k (v, v')) ^ 2 := by
      rw [← integral_sq_coe_l2 kSlice]
      exact integral_congr_ae (hk_coe.mono fun v hv ↦ by dsimp only; rw [hv])
    rw [h_sum_eq, hkSlice_norm] at h_bessel
    exact h_bessel
  have h_int_lhs : Integrable (fun v' ↦ ∑ i ∈ s, (TAdj (b i) v') ^ 2) volume :=
    integrable_finset_sum_fun s fun i _ ↦ (Lp.memLp (TAdj (b i))).integrable_sq
  have h_int_rhs : Integrable (fun v' ↦ ∫ v, (k (v, v')) ^ 2) volume :=
    hk_sq.integral_prod_right
  calc ∑ i ∈ s, ‖TAdj (b i)‖ ^ 2
      = ∑ i ∈ s, ∫ v', (TAdj (b i) v') ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (integral_sq_coe_l2 (TAdj (b i))).symm
    _ = ∫ v', ∑ i ∈ s, (TAdj (b i) v') ^ 2 :=
          (integral_finset_sum_fun s fun i _ ↦ (Lp.memLp (TAdj (b i))).integrable_sq).symm
    _ ≤ ∫ v', ∫ v, (k (v, v')) ^ 2 := integral_mono_ae h_int_lhs h_int_rhs h_pt
    _ = ∫ p, (k p) ^ 2 ∂(volume.prod volume) := (integral_prod_symm _ hk_sq).symm

theorem isCompactOperator_hsIntegralOp {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume)) :
    IsCompactOperator (⇑(hsIntegralOp hk_meas hk_sq)) := by
  classical
  let E2 := EuclideanSpace ℝ (Fin d) →₂[volume] ℝ
  let T : E2 →L[ℝ] E2 := hsIntegralOp hk_meas hk_sq
  let TAdj : E2 →L[ℝ] E2 := hsIntegralOp (hk_meas.comp measurable_swap) hk_sq.swap
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ E2
  have h_summable : Summable (fun i : w ↦ ‖TAdj (b i)‖ ^ 2) :=
    summable_hsAdjoint_hilbertBasis hk_meas hk_sq b
  let rankOne (i : w) : E2 →L[ℝ] E2 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).comp (innerSL ℝ (b i))
  have h_rankOne_compact : ∀ i : w, IsCompactOperator (⇑(rankOne i)) := fun i ↦
    (isCompactOperator_of_locallyCompactSpace_rng
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))).comp_clm _
  let proj (s : Finset w) : E2 →L[ℝ] E2 := ∑ i ∈ s, rankOne i
  have h_proj_compact : ∀ s : Finset w, IsCompactOperator (⇑(proj s)) := fun s ↦ by
    dsimp only [proj]
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      have heq : (⇑(0 : E2 →L[ℝ] E2)) = (0 : E2 → E2) := rfl
      rw [heq]
      exact (isCompactOperator_zero : IsCompactOperator (0 : E2 → E2))
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h_rankOne_compact a).add ih
  let approx (s : Finset w) : E2 →L[ℝ] E2 := (proj s).comp T
  have h_approx_compact : ∀ s : Finset w, IsCompactOperator (⇑(approx s)) := fun s ↦
    (h_proj_compact s).comp_clm T
  let tailSum (s : Finset w) : ℝ := ∑' i : w, if i ∈ s then 0 else ‖TAdj (b i)‖ ^ 2
  have h_tail_summable : ∀ s : Finset w,
      Summable (fun i : w ↦ if i ∈ s then 0 else ‖TAdj (b i)‖ ^ 2) := fun s ↦
    h_summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have h_tail_eq : ∀ s : Finset w,
      tailSum s = (∑' i : w, ‖TAdj (b i)‖ ^ 2) - ∑ i ∈ s, ‖TAdj (b i)‖ ^ 2 := fun s ↦ by
    let headFn : w → ℝ := fun i ↦ if i ∈ s then ‖TAdj (b i)‖ ^ 2 else 0
    have h_head_summable : Summable headFn :=
      h_summable.of_nonneg_of_le (fun i ↦ by dsimp only [headFn]; split_ifs <;> positivity)
        (fun i ↦ by dsimp only [headFn]; split_ifs <;> first | exact le_rfl | positivity)
    have h_sum_head : ∑' i : w, headFn i = ∑ i ∈ s, ‖TAdj (b i)‖ ^ 2 := by
      have h_tend : Tendsto (fun t : Finset w ↦ ∑ i ∈ t, headFn i) atTop
          (𝓝 (∑ i ∈ s, ‖TAdj (b i)‖ ^ 2)) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
        symm
        calc ∑ i ∈ t, headFn i
            = ∑ i ∈ s, headFn i :=
                (Finset.sum_subset hst fun i _ hi ↦ by simp [headFn, hi]).symm
          _ = ∑ i ∈ s, ‖TAdj (b i)‖ ^ 2 :=
                Finset.sum_congr rfl fun i hi ↦ by simp [headFn, hi]
      exact HasSum.tsum_eq h_tend
    have h_add : (fun i : w ↦ headFn i + (if i ∈ s then 0 else ‖TAdj (b i)‖ ^ 2)) =
        fun i ↦ ‖TAdj (b i)‖ ^ 2 := by
      ext i; dsimp only [headFn]; split_ifs <;> ring
    have h_tsum := (h_head_summable.hasSum.add (h_tail_summable s).hasSum).tsum_eq
    rw [h_sum_head] at h_tsum
    simp_rw [h_add] at h_tsum
    linarith
  have h_tail_tendsto : Tendsto tailSum atTop (𝓝 0) := by
    have h_has : Tendsto (fun s : Finset w ↦ ∑ i ∈ s, ‖TAdj (b i)‖ ^ 2) atTop
        (𝓝 (∑' i : w, ‖TAdj (b i)‖ ^ 2)) := h_summable.hasSum
    have h_sub := (tendsto_const_nhds (x := ∑' i : w, ‖TAdj (b i)‖ ^ 2)).sub h_has
    rw [sub_self] at h_sub
    exact h_sub.congr fun s ↦ (h_tail_eq s).symm
  have h_op_bound : ∀ s : Finset w, ‖T - approx s‖ ≤ Real.sqrt (tailSum s) := fun s ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    have h_ortho : ∀ j i : w, ⟪b j, b i⟫ = if j = i then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have h_coord : ∀ j : w,
        ⟪b j, (T - approx s) f⟫ = if j ∈ s then 0 else ⟪TAdj (b j), f⟫ := fun j ↦ by
      rw [sub_apply, inner_sub_right]
      simp only [approx, ContinuousLinearMap.comp_apply, proj,
        FunLike.coe_sum, Finset.sum_apply, rankOne,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
      rw [inner_sum]
      simp_rw [inner_smul_right, h_ortho j]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (fun h ↦ absurd hj h)]
        simp [hj]
      · rw [Finset.sum_eq_zero (fun i hi ↦ by
          have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
          simp [hij]), sub_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
          inner_hsIntegralOp hk_meas hk_sq (b j) f]
    have h_parseval := (b.hasSum_inner_mul_inner ((T - approx s) f) ((T - approx s) f)).tsum_eq
    rw [real_inner_self_eq_norm_sq] at h_parseval
    have h_term_eq : (fun j : w ↦ ⟪(T - approx s) f, b j⟫ * ⟪b j, (T - approx s) f⟫) =
        fun j : w ↦ if j ∈ s then 0 else ⟪TAdj (b j), f⟫ ^ 2 := by
      ext j
      have hc1 : ⟪(T - approx s) f, b j⟫ = ⟪b j, (T - approx s) f⟫ := real_inner_comm _ _
      rw [hc1, h_coord j]
      split_ifs <;> ring
    have h_summable_rhs : Summable (fun j : w ↦ (if j ∈ s then 0 else ‖TAdj (b j)‖ ^ 2) *
        ‖f‖ ^ 2) := (h_tail_summable s).mul_right (‖f‖ ^ 2)
    have h_summable_lhs : Summable (fun j : w ↦ if j ∈ s then 0 else ⟪TAdj (b j), f⟫ ^ 2) := by
      have h1 := b.summable_inner_mul_inner ((T - approx s) f) ((T - approx s) f)
      rwa [h_term_eq] at h1
    have h_sq_bd : ‖(T - approx s) f‖ ^ 2 ≤ tailSum s * ‖f‖ ^ 2 := by
      rw [← h_parseval, h_term_eq]
      calc ∑' j : w, (if j ∈ s then 0 else ⟪TAdj (b j), f⟫ ^ 2)
          ≤ ∑' j : w, (if j ∈ s then 0 else ‖TAdj (b j)‖ ^ 2) * ‖f‖ ^ 2 := by
            refine h_summable_lhs.tsum_le_tsum (fun j ↦ ?_) h_summable_rhs
            by_cases hj : j ∈ s
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              have hcs := abs_real_inner_le_norm (TAdj (b j)) f
              have hsq : |⟪TAdj (b j), f⟫| ^ 2 ≤ (‖TAdj (b j)‖ * ‖f‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hcs 2
              rwa [sq_abs, mul_pow] at hsq
        _ = tailSum s * ‖f‖ ^ 2 := tsum_mul_right
    have h_tail_nn : 0 ≤ tailSum s :=
      tsum_nonneg fun j ↦ by split_ifs <;> positivity
    have h_sq_bd2 : ‖(T - approx s) f‖ ^ 2 ≤ (Real.sqrt (tailSum s) * ‖f‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt h_tail_nn]
    have h_abs := sq_le_sq.mp h_sq_bd2
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h_abs
  have h_norm_tendsto : Tendsto (fun s : Finset w ↦ ‖approx s - T‖) atTop (𝓝 0) := by
    have h_sqrt : Tendsto (fun s : Finset w ↦ Real.sqrt (tailSum s)) atTop (𝓝 0) := by
      have h1 := continuous_sqrt.continuousAt.tendsto.comp h_tail_tendsto
      rwa [Real.sqrt_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
      (fun s ↦ norm_nonneg _) fun s ↦ ?_
    rw [norm_sub_rev]
    exact h_op_bound s
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr h_norm_tendsto)
    (Eventually.of_forall h_approx_compact)

end HilbertSchmidtOperators

section CompactnessOfGuoK

/-- Pointwise $\nu(v)^{-1/2}$ weight used to conjugate $K$ onto $L^2(\mathbb{R}^d)$. -/
noncomputable def invSqrtNu (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt (guoCollisionFreq d γ b v))⁻¹

@[simp] lemma invSqrtNu_nonneg (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ invSqrtNu d γ b v :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma invSqrtNu_pos {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (v : EuclideanSpace ℝ (Fin d)) :
    0 < invSqrtNu d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : 0 < guoCollisionFreq d γ b v :=
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
  exact inv_pos.mpr (Real.sqrt_pos.mpr hν_pos)

lemma invSqrtNu_sq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (v : EuclideanSpace ℝ (Fin d)) :
    (invSqrtNu d γ b v) ^ 2 = (guoCollisionFreq d γ b v)⁻¹ := by
  have hnn : 0 ≤ guoCollisionFreq d γ b v := by
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    exact le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) γ)) (hbd v).1
  dsimp only [invSqrtNu]
  rw [inv_pow, Real.sq_sqrt hnn]

lemma measurable_invSqrtNu {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) :
    Measurable (invSqrtNu d γ b) :=
  ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.sqrt).inv

lemma exists_invSqrtNu_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ Cν : ℝ, 0 < Cν ∧ ∀ v : EuclideanSpace ℝ (Fin d), invSqrtNu d γ b v ≤ Cν := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine ⟨(Real.sqrt ν₀)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hν₀), fun v ↦ ?_⟩
  have hpow : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  have hν_lb : ν₀ ≤ guoCollisionFreq d γ b v := by
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left hpow hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbd v).1
  dsimp only [invSqrtNu]
  exact inv_anti₀ (Real.sqrt_pos.mpr hν₀) (Real.sqrt_le_sqrt hν_lb)

lemma guoNuMem_invSqrtNu_mul {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    guoNuMem d γ b (fun v ↦ invSqrtNu d γ b v * f v) ∧
      guoNuNormSq d γ b (fun v ↦ invSqrtNu d γ b v * f v) = ‖f‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun v ↦ invSqrtNu d γ b v * f v) volume :=
    (measurable_invSqrtNu hγ₀ hγ₁ b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have heq : (fun v ↦ guoCollisionFreq d γ b v * (invSqrtNu d γ b v * f v) ^ 2) =
      fun v ↦ (f v) ^ 2 := by
    ext v
    have hpos : 0 < guoCollisionFreq d γ b v := by
      obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
      exact lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    field_simp [hpos.ne']
  have hint : Integrable (fun v ↦ guoCollisionFreq d γ b v * (invSqrtNu d γ b v * f v) ^ 2)
      volume := by
    rw [heq]; exact (Lp.memLp f).integrable_sq
  refine ⟨⟨hm, hint⟩, ?_⟩
  rw [guoNuNormSq_def, heq, integral_sq_coe_l2 f]

lemma integrable_sq_nuWeightedKernel {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hk_meas : Measurable k)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hk_bd : ∀ v v' : EuclideanSpace ℝ (Fin d),
      0 ≤ k (v, v') ∧
      k (v, v') ≤ C * ((1 + ‖v‖) ^ γ * Real.exp (-c * ‖v‖ ^ 2)) *
        ((1 + ‖v'‖) ^ γ * Real.exp (-c * ‖v'‖ ^ 2))) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2) ^ 2) (volume.prod volume) := by
  have hm_nu := measurable_invSqrtNu (d := d) hγ₀ hγ₁ b
  have hm_tilde : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2) :=
    ((hm_nu.comp measurable_fst).mul hk_meas).mul (hm_nu.comp measurable_snd)
  obtain ⟨Cν, hCν, hnu_le⟩ := exists_invSqrtNu_le hd hγ₀ hγ₁ hb
  have hint_g : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) ^ (2 * γ) * Real.exp (-(2 * c) * ‖v‖ ^ 2)) volume :=
    integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by positivity) (2 * γ)
  let M : ℝ := (C * Cν ^ 2 * (2 : ℝ) ^ (2 * γ)) ^ 2
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      M * ((1 + ‖p.1‖ ^ 2) ^ (2 * γ) * Real.exp (-(2 * c) * ‖p.1‖ ^ 2)) *
        ((1 + ‖p.2‖ ^ 2) ^ (2 * γ) * Real.exp (-(2 * c) * ‖p.2‖ ^ 2)))
      (volume.prod volume) :=
    (hint_g.const_mul M).mul_prod hint_g
  refine ⟨hm_tilde, hint_prod.mono' (hm_tilde.pow_const 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1_le : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖) ^ γ ≤ (2 : ℝ) ^ γ * (1 + ‖x‖ ^ 2) ^ γ := fun x ↦ by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (‖x‖ - 1)]) hγ₀
  have h_pt : 0 ≤ invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2 :=
    mul_nonneg (mul_nonneg (invSqrtNu_nonneg _ _ _ _) (hk_bd p.1 p.2).1)
      (invSqrtNu_nonneg _ _ _ _)
  have h_le : invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2 ≤
      C * Cν ^ 2 * (2 : ℝ) ^ (2 * γ) *
        ((1 + ‖p.1‖ ^ 2) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
        ((1 + ‖p.2‖ ^ 2) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2)) := by
    have hnu1 := hnu_le p.1
    have hnu2 := hnu_le p.2
    have hkbd := (hk_bd p.1 p.2).2
    have h11 := h1_le p.1
    have h12 := h1_le p.2
    have h2pow : (2 : ℝ) ^ γ * (2 : ℝ) ^ γ = (2 : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hstep1 : invSqrtNu d γ b p.1 * k p ≤
        Cν * (C * ((1 + ‖p.1‖) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
          ((1 + ‖p.2‖) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2))) :=
      mul_le_mul hnu1 hkbd (hk_bd p.1 p.2).1 hCν.le
    have hstep2 : invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2 ≤
        Cν * (C * ((1 + ‖p.1‖) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
          ((1 + ‖p.2‖) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2))) * Cν :=
      mul_le_mul hstep1 hnu2 (invSqrtNu_nonneg _ _ _ _) (by positivity)
    calc invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2
        ≤ Cν * (C * ((1 + ‖p.1‖) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
            ((1 + ‖p.2‖) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2))) * Cν := hstep2
      _ ≤ Cν * (C * (((2 : ℝ) ^ γ * (1 + ‖p.1‖ ^ 2) ^ γ) * Real.exp (-c * ‖p.1‖ ^ 2)) *
            (((2 : ℝ) ^ γ * (1 + ‖p.2‖ ^ 2) ^ γ) * Real.exp (-c * ‖p.2‖ ^ 2))) * Cν := by
          gcongr
      _ = C * Cν ^ 2 * ((2 : ℝ) ^ γ * (2 : ℝ) ^ γ) *
            ((1 + ‖p.1‖ ^ 2) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
            ((1 + ‖p.2‖ ^ 2) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2)) := by ring
      _ = _ := by rw [h2pow]
  have hsq := pow_le_pow_left₀ h_pt h_le 2
  have hpow2 : ∀ x : EuclideanSpace ℝ (Fin d),
      ((1 + ‖x‖ ^ 2) ^ γ * Real.exp (-c * ‖x‖ ^ 2)) ^ 2 =
        (1 + ‖x‖ ^ 2) ^ (2 * γ) * Real.exp (-(2 * c) * ‖x‖ ^ 2) := fun x ↦ by
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
    congr 2 <;> ring
  calc (invSqrtNu d γ b p.1 * k p * invSqrtNu d γ b p.2) ^ 2
      ≤ (C * Cν ^ 2 * (2 : ℝ) ^ (2 * γ) *
          ((1 + ‖p.1‖ ^ 2) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) *
          ((1 + ‖p.2‖ ^ 2) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2))) ^ 2 := hsq
    _ = M * (((1 + ‖p.1‖ ^ 2) ^ γ * Real.exp (-c * ‖p.1‖ ^ 2)) ^ 2) *
          (((1 + ‖p.2‖ ^ 2) ^ γ * Real.exp (-c * ‖p.2‖ ^ 2)) ^ 2) := by
        dsimp only [M]; ring
    _ = _ := by rw [hpow2 p.1, hpow2 p.2]

lemma memLp_mkWeightedL2OpFun {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    MemLp (fun v ↦ invSqrtNu d γ b v * Tfun (fun u ↦ invSqrtNu d γ b u * f u) v) 2 volume := by
  have hmem := hT_bd (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
  have hm : AEStronglyMeasurable
      (fun v ↦ invSqrtNu d γ b v * Tfun (fun u ↦ invSqrtNu d γ b u * f u) v) volume :=
    (measurable_invSqrtNu hγ₀ hγ₁ b).aestronglyMeasurable.mul hmem.1
  have hsq : Integrable
      (fun v ↦ (invSqrtNu d γ b v * Tfun (fun u ↦ invSqrtNu d γ b u * f u) v) ^ 2) volume := by
    refine hmem.2.1.congr (.of_forall fun v ↦ ?_)
    dsimp only
    rw [mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
  exact (memLp_two_iff_integrable_sq hm).mpr hsq

/-- Underlying $L^2(\mathbb{R}^d)$ map for $\nu^{-1/2} T \nu^{-1/2}$ from a weighted-$L^2$
bound. -/
noncomputable def mkWeightedL2OpFun {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
  (memLp_mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f).toLp _

lemma mkWeightedL2OpFun_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v * Tfun (fun u ↦ invSqrtNu d γ b u * f u) v :=
  MemLp.coeFn_toLp (memLp_mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f)

private lemma weighted_operator_congr_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ)
    (hT_add : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h₁ → guoNuMem d γ b h₂ →
      Tfun (h₁ + h₂) =ᵐ[volume] fun v ↦ Tfun h₁ v + Tfun h₂ v)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁ : guoNuMem d γ b h₁) (hh₂ : guoNuMem d γ b h₂)
    (hae : h₁ =ᵐ[volume] h₂) :
    Tfun h₁ =ᵐ[volume] Tfun h₂ := by
  let δ := h₁ - h₂
  have hδ_zero : δ =ᵐ[volume] 0 := by
    filter_upwards [hae] with v hv
    dsimp only [δ, Pi.sub_apply, Pi.zero_apply]
    linarith
  have hδ_nu : guoNuMem d γ b δ := hh₁.sub hd hγ₀ hγ₁ hb hh₂
  have hδ_nsq : guoNuNormSq d γ b δ = 0 := by
    rw [guoNuNormSq_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hδ_zero] with v hv
    dsimp only [Pi.zero_apply] at hv ⊢
    rw [hv, sq, mul_zero, mul_zero]
  have hbd := hT_bd hδ_nu
  have hint0 : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun δ v) ^ 2) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun v ↦ ?_)
    · calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun δ v) ^ 2)
          ≤ C ^ 2 * guoNuNormSq d γ b δ := hbd.2.2
        _ = 0 := by rw [hδ_nsq, mul_zero]
    · rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun v ↦ by
    rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)) hbd.2.1).mp hint0
  have hTδ : Tfun δ =ᵐ[volume] 0 := by
    filter_upwards [hae0] with v hv
    dsimp only [Pi.zero_apply] at hv ⊢
    have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
      rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
      exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
    rcases mul_eq_zero.mp hv with h1 | h2
    · exact absurd h1 hip.ne'
    · exact sq_eq_zero_iff.mp h2
  have hsplit : h₁ = h₂ + δ := by ext v; dsimp only [δ, Pi.add_apply, Pi.sub_apply]; ring
  filter_upwards [hT_add hh₂ hδ_nu, hTδ] with v hv1 hv2
  dsimp only [Pi.zero_apply] at hv2
  rw [hsplit, hv1, hv2, add_zero]

/-- Continuous linear operator $\nu^{-1/2} T \nu^{-1/2}$ on $L^2(\mathbb{R}^d)$ induced by a
linear operator $T$ bounded from $L^2_\nu$ to $L^2_{\nu^{-1}}$. -/
noncomputable def mkWeightedL2Op {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hT_add : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h₁ → guoNuMem d γ b h₂ →
      Tfun (h₁ + h₂) =ᵐ[volume] fun v ↦ Tfun h₁ v + Tfun h₂ v)
    (hT_smul : ∀ (c : ℝ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      Tfun (c • h) = fun v ↦ c * Tfun h v)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  let lm : (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
    { toFun := mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        let hf := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
        let hg := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb g).1
        let hfg := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb (f + g)).1
        let hs : EuclideanSpace ℝ (Fin d) → ℝ :=
          (fun v ↦ invSqrtNu d γ b v * f v) + (fun v ↦ invSqrtNu d γ b v * g v)
        have h_eq_in : (fun v ↦ invSqrtNu d γ b v * (f + g) v) =ᵐ[volume] hs := by
          filter_upwards [Lp.coeFn_add f g] with v hv
          dsimp only [hs, Pi.add_apply] at hv ⊢
          rw [hv]; ring
        have h_congr := weighted_operator_congr_ae hd hγ₀ hγ₁ hb Tfun C hT_add hT_bd hfg
          (hf.add hd hγ₀ hγ₁ hb hg) h_eq_in
        have h_add := hT_add hf hg
        have hc1 := mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd (f + g)
        have hc2 := mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd f
        have hc3 := mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd g
        have hc_add := Lp.coeFn_add (mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f)
          (mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd g)
        filter_upwards [hc1, hc2, hc3, hc_add, h_congr, h_add] with v h1 h2 h3 ha hco had
        rw [h1, ha]
        dsimp only [Pi.add_apply]
        rw [h2, h3, hco, had]
        ring
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        let hf := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
        let hcf := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb (c • f)).1
        have h_eq_in : (fun v ↦ invSqrtNu d γ b v * (c • f) v) =ᵐ[volume]
            (c • fun v ↦ invSqrtNu d γ b v * f v) := by
          filter_upwards [Lp.coeFn_smul c f] with v hv
          dsimp only [Pi.smul_apply, smul_eq_mul] at hv ⊢
          rw [hv]; ring
        have h_congr := weighted_operator_congr_ae hd hγ₀ hγ₁ hb Tfun C hT_add hT_bd hcf
          (hf.smul c) h_eq_in
        have hc1 := mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd (c • f)
        have hc2 := mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd f
        have hc_sm := Lp.coeFn_smul c (mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f)
        filter_upwards [hc1, hc2, hc_sm, h_congr] with v h1 h2 hsm hco
        rw [RingHom.id_apply, h1, hsm]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [h2, hco, hT_smul c (h := fun u ↦ invSqrtNu d γ b u * f u)]
        ring }
  lm.mkContinuous C fun f ↦ by
    have hmem := hT_bd (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
    have hnorm_sq : ‖mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f‖ ^ 2 ≤
        (C * ‖f‖) ^ 2 := by
      rw [← integral_sq_coe_l2]
      have h_eq : (fun v ↦ (mkWeightedL2OpFun hd hγ₀ hγ₁ hb Tfun C hT_bd f v) ^ 2) =ᵐ[volume]
          fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (Tfun (fun u ↦ invSqrtNu d γ b u * f u) v) ^ 2 := by
        filter_upwards [mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd f] with v hv
        rw [hv, mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
      rw [integral_congr_ae h_eq, mul_pow,
        ← (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).2]
      exact hmem.2.2
    have h_abs := sq_le_sq.mp hnorm_sq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hC (norm_nonneg _))] at h_abs

lemma mkWeightedL2Op_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hT_add : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h₁ → guoNuMem d γ b h₂ →
      Tfun (h₁ + h₂) =ᵐ[volume] fun v ↦ Tfun h₁ v + Tfun h₂ v)
    (hT_smul : ∀ (c : ℝ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      Tfun (c • h) = fun v ↦ c * Tfun h v)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (mkWeightedL2Op hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd f :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v * Tfun (fun u ↦ invSqrtNu d γ b u * f u) v := by
  simpa only [mkWeightedL2Op, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk] using mkWeightedL2OpFun_apply_ae hd hγ₀ hγ₁ hb Tfun C hT_bd f

lemma norm_mkWeightedL2Op_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hT_add : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h₁ → guoNuMem d γ b h₂ →
      Tfun (h₁ + h₂) =ᵐ[volume] fun v ↦ Tfun h₁ v + Tfun h₂ v)
    (hT_smul : ∀ (c : ℝ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      Tfun (c • h) = fun v ↦ c * Tfun h v)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h) :
    ‖mkWeightedL2Op hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  have hmem := hT_bd (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
  have hnorm_sq : ‖mkWeightedL2Op hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd f‖ ^ 2 ≤
      (C * ‖f‖) ^ 2 := by
    rw [← integral_sq_coe_l2]
    have h_eq : (fun v ↦ (mkWeightedL2Op hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd f v) ^ 2)
        =ᵐ[volume]
        fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (Tfun (fun u ↦ invSqrtNu d γ b u * f u) v) ^ 2 := by
      filter_upwards [mkWeightedL2Op_apply_ae hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd f]
        with v hv
      rw [hv, mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    rw [integral_congr_ae h_eq, mul_pow, ← (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).2]
    exact hmem.2.2
  have h_abs := sq_le_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hC (norm_nonneg _))] at h_abs

lemma mkWeightedL2Op_eq_hsIntegralOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (Tfun : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (C : ℝ) (hC : 0 ≤ C)
    (hT_add : ∀ {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h₁ → guoNuMem d γ b h₂ →
      Tfun (h₁ + h₂) =ᵐ[volume] fun v ↦ Tfun h₁ v + Tfun h₂ v)
    (hT_smul : ∀ (c : ℝ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      Tfun (c • h) = fun v ↦ c * Tfun h v)
    (hT_bd : ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (Tfun h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (Tfun h v) ^ 2) ≤ C ^ 2 * guoNuNormSq d γ b h)
    {k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_meas : Measurable k)
    (hk_sq : Integrable (fun p ↦ (k p) ^ 2) (volume.prod volume))
    (h_ker : ∀ {h0 : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable h0 → guoNuMem d γ b h0 →
      ∀ᵐ v : EuclideanSpace ℝ (Fin d),
        invSqrtNu d γ b v * Tfun h0 v = hsIntegralFun k (fun u ↦ (invSqrtNu d γ b u)⁻¹ * h0 u) v) :
    mkWeightedL2Op hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd =
      hsIntegralOp hk_meas hk_sq := by
  ext1 f
  refine Lp.ext ?_
  let f0 := (Lp.aestronglyMeasurable f).mk f
  have hf0_meas : Measurable f0 := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_ae : (⇑f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f0 :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  let h := fun v ↦ invSqrtNu d γ b v * f v
  let h0 := fun v ↦ invSqrtNu d γ b v * f0 v
  have hh0_meas : Measurable h0 := (measurable_invSqrtNu hγ₀ hγ₁ b).mul hf0_meas
  have hh_ae : h =ᵐ[volume] h0 := by
    filter_upwards [hf_ae] with v hv
    dsimp only [h, h0]; rw [hv]
  have hh_nu : guoNuMem d γ b h := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
  have hh0_nu : guoNuMem d γ b h0 := hh_nu.congr hh_ae
  have hT_congr := weighted_operator_congr_ae hd hγ₀ hγ₁ hb Tfun C hT_add hT_bd hh_nu hh0_nu hh_ae
  have h_inv_cancel : (fun u ↦ (invSqrtNu d γ b u)⁻¹ * h0 u) = f0 := by
    ext u
    have hpos := invSqrtNu_pos hd hγ₀ hγ₁ hb u
    dsimp only [h0]; field_simp [hpos.ne']
  have h1 := mkWeightedL2Op_apply_ae hd hγ₀ hγ₁ hb Tfun C hC hT_add hT_smul hT_bd f
  have h2 := hsIntegralOp_apply_ae hk_meas hk_sq f
  have h3 := h_ker hh0_meas hh0_nu
  filter_upwards [h1, h2, hT_congr, h3] with v hv1 hv2 hvc hv3
  rw [hv1, hv2, hvc, hv3, h_inv_cancel]
  dsimp only [hsIntegralFun]
  exact (integral_congr_ae (hf_ae.mono fun u hu ↦ by simp only [hu])).symm

lemma k2GainProf_smul_fun (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoLinearK2GainProf d γ φ (c • h) = fun v ↦ c * guoLinearK2GainProf d γ φ h v :=
  funext (guoLinearK2GainProf_smul d γ φ c h)

lemma k2StarProf_smul_fun (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoLinearK2StarProf d γ φ (c • h) = fun v ↦ c * guoLinearK2StarProf d γ φ h v :=
  funext (guoLinearK2StarProf_smul d γ φ c h)

lemma k1_smul_fun (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoLinearK1 d γ b (c • h) = fun v ↦ c * guoLinearK1 d γ b h v :=
  funext (guoLinearK1_smul d γ b c h)

/-- Conjugated gain operator $\nu^{-1/2} K_{2,1}^{(\varphi)} \nu^{-1/2}$ on $L^2(\mathbb{R}^d)$.
-/
noncomputable def k2GainTildeOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  mkWeightedL2Op hd hγ₀ hγ₁ hb (guoLinearK2GainProf d γ φ)
    (gradProfileL1Norm d φ / gradCutoffConst d b)
    (div_nonneg (gradProfileL1Norm_nonneg hd φ) (gradCutoffConst_pos hd hb).le)
    (fun h1 h2 ↦ guoLinearK2GainProf_add_ae hd hγ₀ hγ₁ hb hφ_meas hφ_even hφ_int h1 h2)
    (fun c h ↦ k2GainProf_smul_fun d γ φ c h)
    (fun hh ↦ by
      have r := integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb hφ_meas
        hφ_even hφ_int hh
      exact ⟨r.2.1, r.2.2.1, r.2.2.2⟩)

lemma k2GainTildeOp_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (k2GainTildeOp hd hγ₀ hγ₁ hb φ hφ_meas hφ_even hφ_int f :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v *
        guoLinearK2GainProf d γ φ (fun u ↦ invSqrtNu d γ b u * f u) v := by
  dsimp only [k2GainTildeOp]
  exact mkWeightedL2Op_apply_ae hd hγ₀ hγ₁ hb _ _ _ _ _ _ f

/-- Conjugated second gain operator $\nu^{-1/2} K_{2,2}^{(\varphi)} \nu^{-1/2}$ on
$L^2(\mathbb{R}^d)$. -/
noncomputable def k2StarTildeOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  mkWeightedL2Op hd hγ₀ hγ₁ hb (guoLinearK2StarProf d γ φ)
    (gradProfileL1Norm d φ / gradCutoffConst d b)
    (div_nonneg (gradProfileL1Norm_nonneg hd φ) (gradCutoffConst_pos hd hb).le)
    (fun h1 h2 ↦ guoLinearK2StarProf_add_ae hd hγ₀ hγ₁ hb hφ_meas hφ_int h1 h2)
    (fun c h ↦ k2StarProf_smul_fun d γ φ c h)
    (fun hh ↦ by
      have r := integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb hφ_meas hφ_int hh
      exact ⟨r.2.1, r.2.2.1, r.2.2.2⟩)

lemma k2StarTildeOp_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (k2StarTildeOp hd hγ₀ hγ₁ hb φ hφ_meas hφ_int f :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v *
        guoLinearK2StarProf d γ φ (fun u ↦ invSqrtNu d γ b u * f u) v := by
  dsimp only [k2StarTildeOp]
  exact mkWeightedL2Op_apply_ae hd hγ₀ hγ₁ hb _ _ _ _ _ _ f

/-- Conjugated loss operator $\nu^{-1/2} K_1 \nu^{-1/2}$ on $L^2(\mathbb{R}^d)$. -/
noncomputable def k1TildeOp {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  mkWeightedL2Op hd hγ₀ hγ₁ hb (guoLinearK1 d γ b)
    (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose
    (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.1
    (fun h1 h2 ↦ .of_forall (guoLinearK1_add hd hγ₀ hγ₁ hb h1 h2))
    (fun c h ↦ k1_smul_fun d γ b c h)
    (fun hh ↦ (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.2 hh)

lemma k1TildeOp_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (k1TildeOp hd hγ₀ hγ₁ hb f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v *
        guoLinearK1 d γ b (fun u ↦ invSqrtNu d γ b u * f u) v :=
  mkWeightedL2Op_apply_ae hd hγ₀ hγ₁ hb (guoLinearK1 d γ b)
    (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose
    (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.1
    (fun h1 h2 ↦ .of_forall (guoLinearK1_add hd hγ₀ hγ₁ hb h1 h2))
    (fun c h ↦ k1_smul_fun d γ b c h)
    (fun hh ↦ (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.2 hh) f

lemma symCutoffProfile_integrableOn {d : ℕ} {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) :
    IntegrableOn (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
  refine (isGradCutoffProfile_symCutoffProfile hb).1.congr
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s _ ↦ ?_))
  dsimp only
  rw [gradProfileWeight_def, abs_of_nonneg (symCutoffProfile_nonneg b s)]

/-- Conjugated integral collision operator $\tilde K = \nu^{-1/2} K \nu^{-1/2}$ on
$L^2(\mathbb{R}^d)$. -/
noncomputable def guoLinearKTilde {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :=
  k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
    (fun s ↦ symCutoffProfile_neg b s) (symCutoffProfile_integrableOn hb) +
  k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) -
  k1TildeOp hd hγ₀ hγ₁ hb

lemma guoLinearKTilde_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    (guoLinearKTilde hd hγ₀ hγ₁ hb f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v * guoLinearK d γ b (fun u ↦ invSqrtNu d γ b u * f u) v := by
  have h1 := k2GainTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffProfile b)
    (measurable_symCutoffProfile b) (fun s ↦ symCutoffProfile_neg b s)
    (symCutoffProfile_integrableOn hb) f
  have h2 := k2StarTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffProfile b)
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb) f
  have h3 := k1TildeOp_apply_ae hd hγ₀ hγ₁ hb f
  have hadd := Lp.coeFn_add
    (k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
      (fun s ↦ symCutoffProfile_neg b s) (symCutoffProfile_integrableOn hb) f)
    (k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) f)
  have hsub := Lp.coeFn_sub
    (k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
      (fun s ↦ symCutoffProfile_neg b s) (symCutoffProfile_integrableOn hb) f +
     k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) f)
    (k1TildeOp hd hγ₀ hγ₁ hb f)
  rw [guoLinearKTilde, sub_apply, add_apply]
  filter_upwards [h1, h2, h3, hadd, hsub] with v hv1 hv2 hv3 hva hvs
  rw [hvs]
  dsimp only [Pi.sub_apply]
  rw [hva]
  dsimp only [Pi.add_apply]
  rw [hv1, hv2, hv3, guoLinearK_def, guoLinearK2Gain_def, guoLinearK2Star_def]
  ring

theorem isSymm_guoLinearKTilde {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (g f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    ⟪guoLinearKTilde hd hγ₀ hγ₁ hb g, f⟫ = ⟪g, guoLinearKTilde hd hγ₀ hγ₁ hb f⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : (fun v ↦ ⟪guoLinearKTilde hd hγ₀ hγ₁ hb g v, f v⟫) =ᵐ[volume]
      fun v ↦ guoLinearK d γ b (fun u ↦ invSqrtNu d γ b u * g u) v *
        (invSqrtNu d γ b v * f v) := by
    filter_upwards [guoLinearKTilde_apply_ae hd hγ₀ hγ₁ hb g] with v hv
    simp only [RCLike.inner_apply, conj_trivial, hv]
    ring
  have h2 : (fun v ↦ ⟪g v, guoLinearKTilde hd hγ₀ hγ₁ hb f v⟫) =ᵐ[volume]
      fun v ↦ (invSqrtNu d γ b v * g v) *
        guoLinearK d γ b (fun u ↦ invSqrtNu d γ b u * f u) v := by
    filter_upwards [guoLinearKTilde_apply_ae hd hγ₀ hγ₁ hb f] with v hv
    simp only [RCLike.inner_apply, conj_trivial, hv]
    ring
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact integral_guoLinearK_mul_eq hd hγ₀ hγ₁ hb
    (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb g).1
    (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1

/-- Truncation of `symCutoffProfile b` supported away from grazing and head-on angles
$|s| \in [\frac{1}{4(n+1)}, 1 - \frac{1}{4(n+1)}]$ and capped in height by $n + 1$. -/
noncomputable def symCutoffTrunc (b : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if 1 / (4 * ((n : ℝ) + 1)) ≤ |s| ∧ |s| ≤ 1 - 1 / (4 * ((n : ℝ) + 1)) ∧
      symCutoffProfile b s ≤ (n : ℝ) + 1
  then symCutoffProfile b s else 0

lemma symCutoffTrunc_nonneg (b : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    0 ≤ symCutoffTrunc b n s := by
  dsimp only [symCutoffTrunc]
  split_ifs
  · exact symCutoffProfile_nonneg b s
  · exact le_rfl

lemma symCutoffTrunc_le_profile (b : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    symCutoffTrunc b n s ≤ symCutoffProfile b s := by
  dsimp only [symCutoffTrunc]
  split_ifs
  · exact le_rfl
  · exact symCutoffProfile_nonneg b s

lemma symCutoffTrunc_le_succ (b : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    symCutoffTrunc b n s ≤ (n : ℝ) + 1 := by
  dsimp only [symCutoffTrunc]
  split_ifs with h
  · exact h.2.2
  · positivity

lemma symCutoffTrunc_neg (b : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    symCutoffTrunc b n (-s) = symCutoffTrunc b n s := by
  dsimp only [symCutoffTrunc]
  simp only [abs_neg, symCutoffProfile_neg]

lemma measurable_symCutoffTrunc (b : ℝ → ℝ) (n : ℕ) :
    Measurable (symCutoffTrunc b n) := by
  have hm := measurable_symCutoffProfile b
  have hs : MeasurableSet {s : ℝ | 1 / (4 * ((n : ℝ) + 1)) ≤ |s| ∧
      |s| ≤ 1 - 1 / (4 * ((n : ℝ) + 1)) ∧ symCutoffProfile b s ≤ (n : ℝ) + 1} :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      ((measurableSet_le continuous_abs.measurable measurable_const).inter
        (measurableSet_le hm measurable_const))
  exact Measurable.ite hs hm measurable_const

lemma symCutoffTrunc_supp (b : ℝ → ℝ) (n : ℕ) (s : ℝ)
    (hs : |s| < 1 / (4 * ((n : ℝ) + 1)) ∨ 1 - 1 / (4 * ((n : ℝ) + 1)) < |s|) :
    symCutoffTrunc b n s = 0 := by
  dsimp only [symCutoffTrunc]
  split_ifs with h
  · rcases hs with h1 | h2 <;> linarith [h.1, h.2.1]
  · rfl

lemma measurable_gradProfileWeight (d : ℕ) :
    Measurable (gradProfileWeight d) := by
  have heq : gradProfileWeight d = fun s : ℝ ↦ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    funext (gradProfileWeight_def d)
  rw [heq]
  exact (measurable_const.sub (measurable_id.pow_const 2)).pow_const _

lemma integrableOn_symCutoffTrunc {d : ℕ} {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) (n : ℕ) :
    IntegrableOn (fun s ↦ |symCutoffTrunc b n s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
  refine (symCutoffProfile_integrableOn hb).mono' ?_ ?_
  · exact ((continuous_abs.measurable.comp (measurable_symCutoffTrunc b n)).mul
      (measurable_gradProfileWeight d)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_)
    have hw : 0 ≤ gradProfileWeight d s := gradProfileWeight_nonneg hs
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw),
      abs_of_nonneg (symCutoffTrunc_nonneg b n s),
      abs_of_nonneg (symCutoffProfile_nonneg b s)]
    exact mul_le_mul_of_nonneg_right (symCutoffTrunc_le_profile b n s) hw

private lemma integrableOn_symCutoff_sub {d : ℕ} {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) (n : ℕ) :
    IntegrableOn (fun s ↦ |symCutoffProfile b s - symCutoffTrunc b n s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
  refine ((symCutoffProfile_integrableOn hb).add
    (integrableOn_symCutoffTrunc hb n)).mono' ?_ ?_
  · exact ((continuous_abs.measurable.comp
      ((measurable_symCutoffProfile b).sub (measurable_symCutoffTrunc b n))).mul
        (measurable_gradProfileWeight d)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_)
    have hw : 0 ≤ gradProfileWeight d s := gradProfileWeight_nonneg hs
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw)]
    dsimp only [Pi.add_apply]
    nlinarith [abs_sub (symCutoffProfile b s) (symCutoffTrunc b n s)]

lemma tendsto_gradProfileL1Norm_sub_symCutoffTrunc {d : ℕ} {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) :
    Tendsto (fun n ↦ gradProfileL1Norm d (fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s))
      atTop (𝓝 0) := by
  have hint_dom := symCutoffProfile_integrableOn (d := d) hb
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s ↦ |symCutoffProfile b s - symCutoffTrunc b n s| * gradProfileWeight d s)
      (volume.restrict (Set.Icc (-1) 1)) := fun n ↦
    (integrableOn_symCutoff_sub hb n).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Icc (-1) 1)),
      ‖|symCutoffProfile b s - symCutoffTrunc b n s| * gradProfileWeight d s‖ ≤
        |symCutoffProfile b s| * gradProfileWeight d s := fun n ↦ by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_)
    have hw : 0 ≤ gradProfileWeight d s := gradProfileWeight_nonneg hs
    have hdiff_nn : 0 ≤ symCutoffProfile b s - symCutoffTrunc b n s :=
      sub_nonneg.mpr (symCutoffTrunc_le_profile b n s)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw),
      abs_of_nonneg hdiff_nn, abs_of_nonneg (symCutoffProfile_nonneg b s)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (symCutoffTrunc_nonneg b n s)) hw
  have hae_pts : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      s ∈ Set.Icc (-1 : ℝ) 1 ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 := by
    have hmem : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ∈ Set.Icc (-1 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have h0 : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ≠ 0 := by rw [ae_iff]; simp
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ≠ 1 := by rw [ae_iff]; simp
    have hm1 : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ≠ -1 := by rw [ae_iff]; simp
    filter_upwards [hmem, h0, h1, hm1] with s hs hs0 hs1 hsm1
    exact ⟨hs, hs0, hs1, hsm1⟩
  have h_lim : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      Tendsto (fun n ↦ |symCutoffProfile b s - symCutoffTrunc b n s| * gradProfileWeight d s)
        atTop (𝓝 0) := by
    filter_upwards [hae_pts] with s ⟨hsIcc, hs0, hs1, hsm1⟩
    have habs_pos : 0 < |s| := abs_pos.mpr hs0
    have habs_lt1 : |s| < 1 := by
      rw [abs_lt]
      rcases hsIcc with ⟨hle1, hle2⟩
      exact ⟨lt_of_le_of_ne hle1 hsm1.symm, lt_of_le_of_ne hle2 hs1⟩
    obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt (mul_pos (by norm_num : (0 : ℝ) < 4) habs_pos)
    obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt
      (mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr habs_lt1))
    obtain ⟨N3, hN3⟩ := exists_nat_gt (symCutoffProfile b s)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N1 (max N2 N3), fun n hn ↦ ?_⟩)
    have hn1 : (N1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (le_trans (le_max_left _ _) hn)
    have hn2 : (N2 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 : (N3 : ℝ) ≤ (n : ℝ) + 1 := by
      have : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      exact_mod_cast le_trans this (Nat.le_succ n)
    have hlow : 1 / (4 * ((n : ℝ) + 1)) ≤ |s| := by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn1
      have h4 : 1 / ((n : ℝ) + 1) < 4 * |s| := hdiv.trans_lt hN1
      rw [div_le_iff₀ (by positivity)]
      linarith [((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp h4)]
    have hhigh : |s| ≤ 1 - 1 / (4 * ((n : ℝ) + 1)) := by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn2
      have h4 : 1 / ((n : ℝ) + 1) < 4 * (1 - |s|) := hdiv.trans_lt hN2
      have hmul : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 - |s| := by
        rw [div_le_iff₀ (by positivity)]
        linarith [((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp h4)]
      linarith
    have hcap : symCutoffProfile b s ≤ (n : ℝ) + 1 := hN3.le.trans hn3
    have htr : symCutoffTrunc b n s = symCutoffProfile b s := by
      dsimp only [symCutoffTrunc]
      split_ifs with h
      · rfl
      · exact absurd ⟨hlow, hhigh, hcap⟩ h
    simp [htr]
  have h_int_tendsto := tendsto_integral_of_dominated_convergence
    (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s) hF_meas hint_dom h_bound h_lim
  rw [integral_zero] at h_int_tendsto
  have h_mul := h_int_tendsto.const_mul (sphereAxisConst d)
  rw [mul_zero] at h_mul
  refine h_mul.congr fun n ↦ ?_
  rw [gradProfileL1Norm_def]

private lemma k2Gain_kernel_bridge {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      invSqrtNu d γ b p.1 * carlemanKernel d γ ψ p.1 p.2 * invSqrtNu d γ b p.2) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (invSqrtNu d γ b p.1 * carlemanKernel d γ ψ p.1 p.2 * invSqrtNu d γ b p.2) ^ 2)
      (volume.prod volume) ∧
    ∀ {h0 : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable h0 → guoNuMem d γ b h0 →
      ∀ v : EuclideanSpace ℝ (Fin d),
        invSqrtNu d γ b v * guoLinearK2GainProf d γ ψ h0 v =
          hsIntegralFun (fun p ↦ invSqrtNu d γ b p.1 * carlemanKernel d γ ψ p.1 p.2 *
            invSqrtNu d γ b p.2) (fun u ↦ (invSqrtNu d γ b u)⁻¹ * h0 u) v := by
  obtain ⟨C_ker, cη, hC_ker, hcη, hker_bd⟩ := carlemanKernel_le_gaussian hd hγ₀ hη₀ hψ_meas
    hψ_bd hψ_supp
  have hm_ker : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      carlemanKernel d γ ψ p.1 p.2) := measurable_carlemanKernel d γ hψ_meas
  obtain ⟨hk_meas, hk_sq⟩ := integrable_sq_nuWeightedKernel hd hγ₀ hγ₁ hb hm_ker hC_ker hcη hker_bd
  refine ⟨hk_meas, hk_sq, fun {h0} hh0_meas hh0_nu v ↦ ?_⟩
  have hh0_l2 := hh0_nu.mem_l2 hd hγ₀ hγ₁ hb
  have hg_int : Integrable (fun v' : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) ^ 2) volume := by
    have hint := integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by positivity : 0 < 2 * cη)
      (2 * γ)
    refine (hint.const_mul ((2 : ℝ) ^ (2 * γ))).mono' ?_ (.of_forall fun v' ↦ ?_)
    · exact (((continuous_const.add continuous_norm).rpow_const
        (fun _ ↦ Or.inr hγ₀)).mul (Real.continuous_exp.comp (by fun_prop))).pow 2
        |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.rpow_two,
        ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
      have h1 : (1 + ‖v'‖) ^ (γ * 2) ≤ (2 : ℝ) ^ (2 * γ) * (1 + ‖v'‖ ^ 2) ^ (2 * γ) := by
        rw [mul_comm γ 2, ← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (by nlinarith [sq_nonneg (‖v'‖ - 1)]) (by positivity)
      have hexp : Real.exp ((2 : ℕ) * (-cη * ‖v'‖ ^ 2)) =
          Real.exp (-(2 * cη) * ‖v'‖ ^ 2) := by
        push_cast; congr 1; ring
      rw [hexp]
      calc (1 + ‖v'‖) ^ (γ * 2) * Real.exp (-(2 * cη) * ‖v'‖ ^ 2)
          ≤ ((2 : ℝ) ^ (2 * γ) * (1 + ‖v'‖ ^ 2) ^ (2 * γ)) *
              Real.exp (-(2 * cη) * ‖v'‖ ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (2 * γ) * ((1 + ‖v'‖ ^ 2) ^ (2 * γ) *
              Real.exp (-(2 * cη) * ‖v'‖ ^ 2)) := by ring
  have hint_v : Integrable (fun v' : EuclideanSpace ℝ (Fin d) ↦
      carlemanKernel d γ ψ v v' * h0 v') volume := by
    have hm_slice : Measurable (fun v' ↦ carlemanKernel d γ ψ v v' * h0 v') :=
      (hm_ker.comp (measurable_const.prodMk measurable_id)).mul hh0_meas
    let A : ℝ := C_ker * ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2))
    refine ((hg_int.add hh0_l2).const_mul A).mono' hm_slice.aestronglyMeasurable
      (.of_forall fun v' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_bd v v').1]
    have hAnn : 0 ≤ A := by positivity
    have h1 : carlemanKernel d γ ψ v v' * |h0 v'| ≤
        A * (((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) * |h0 v'|) := by
      calc carlemanKernel d γ ψ v v' * |h0 v'|
          ≤ (A * ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) * |h0 v'| :=
            mul_le_mul_of_nonneg_right (hker_bd v v').2 (abs_nonneg _)
        _ = _ := by ring
    have h2 : ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) * |h0 v'| ≤
        ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) ^ 2 + (h0 v') ^ 2 := by
      nlinarith [sq_nonneg ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2) - |h0 v'|),
        sq_abs (h0 v')]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hAnn)
  rw [guoLinearK2GainProf_eq_integral_carlemanKernel hd hγ₀ hη₀ hψ_meas hψ_bd hψ_even hψ_supp
    hh0_meas hint_v, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v' ↦ ?_)
  have hp := invSqrtNu_pos hd hγ₀ hγ₁ hb v'
  field_simp [hp.ne']

lemma isCompactOperator_k2GainTildeOp_of_supp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0)
    (hψ_int : IntegrableOn (fun s ↦ |ψ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    IsCompactOperator ⇑(k2GainTildeOp hd hγ₀ hγ₁ hb ψ hψ_meas hψ_even hψ_int) := by
  obtain ⟨hk_meas, hk_sq, hbridge⟩ := k2Gain_kernel_bridge hd hγ₀ hγ₁ hb hη₀ hψ_meas hψ_bd
    hψ_even hψ_supp
  have heq : k2GainTildeOp hd hγ₀ hγ₁ hb ψ hψ_meas hψ_even hψ_int =
      hsIntegralOp hk_meas hk_sq := by
    dsimp only [k2GainTildeOp]
    exact mkWeightedL2Op_eq_hsIntegralOp hd hγ₀ hγ₁ hb _ _ _ _ _ _ hk_meas hk_sq
      fun hh0_meas hh0_nu ↦ .of_forall (hbridge hh0_meas hh0_nu)
  rw [heq]
  exact isCompactOperator_hsIntegralOp hk_meas hk_sq

lemma isCompactOperator_k2StarTildeOp_of_supp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {η M : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 4) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0)
    (hψ_int : IntegrableOn (fun s ↦ |ψ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume) :
    IsCompactOperator ⇑(k2StarTildeOp hd hγ₀ hγ₁ hb ψ hψ_meas hψ_int) := by
  obtain ⟨hη2_pos, _, hst_bd, hst_supp⟩ := starToGainProfile_support_bound (d := d) hη₀ hη₁
    hψ_bd hψ_supp
  have hst_meas := measurable_starToGainProfile (d := d) hψ_meas
  have hst_even : ∀ s, starToGainProfile d ψ (-s) = starToGainProfile d ψ s :=
    starToGainProfile_neg d ψ
  obtain ⟨hk_meas, hk_sq, hbridge⟩ := k2Gain_kernel_bridge hd hγ₀ hγ₁ hb hη2_pos hst_meas hst_bd
    hst_even hst_supp
  have heq : k2StarTildeOp hd hγ₀ hγ₁ hb ψ hψ_meas hψ_int = hsIntegralOp hk_meas hk_sq := by
    dsimp only [k2StarTildeOp]
    exact mkWeightedL2Op_eq_hsIntegralOp hd hγ₀ hγ₁ hb _ _ _ _ _ _ hk_meas hk_sq
      fun {h0} hh0_meas hh0_nu ↦ .of_forall fun v ↦ by
        rw [guoLinearK2StarProf_eq_guoLinearK2GainProf hd γ hψ_meas hψ_even hh0_meas v]
        exact hbridge hh0_meas hh0_nu v
  rw [heq]
  exact isCompactOperator_hsIntegralOp hk_meas hk_sq

lemma isCompactOperator_k1TildeOp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    IsCompactOperator ⇑(k1TildeOp hd hγ₀ hγ₁ hb) := by
  obtain ⟨C₁, hC₁, hker_bd⟩ := k1Kernel_le_gaussian hd hγ₀ hb
  have hm_ker := measurable_k1Kernel d γ b
  obtain ⟨hk_meas, hk_sq⟩ := integrable_sq_nuWeightedKernel hd hγ₀ hγ₁ hb hm_ker hC₁
    (by norm_num : (0 : ℝ) < 1 / 4) hker_bd
  have heq : k1TildeOp hd hγ₀ hγ₁ hb = hsIntegralOp hk_meas hk_sq :=
    mkWeightedL2Op_eq_hsIntegralOp hd hγ₀ hγ₁ hb (guoLinearK1 d γ b)
      (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose
      (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.1
      (fun h1 h2 ↦ .of_forall (guoLinearK1_add hd hγ₀ hγ₁ hb h1 h2))
      (fun c h ↦ k1_smul_fun d γ b c h)
      (fun hh ↦ (integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb).choose_spec.2 hh)
      hk_meas hk_sq fun {h0} _ _ ↦ .of_forall fun v ↦ by
        rw [guoLinearK1_eq_integral_k1Kernel d γ b h0 v, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun v' ↦ ?_)
        have hp := invSqrtNu_pos hd hγ₀ hγ₁ hb v'
        field_simp [hp.ne']
  rw [heq]
  exact isCompactOperator_hsIntegralOp hk_meas hk_sq

theorem isCompactOperator_guoLinearKTilde {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    IsCompactOperator ⇑(guoLinearKTilde hd hγ₀ hγ₁ hb) := by
  have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
  have hφ_meas := measurable_symCutoffProfile b
  have hφ_even : ∀ s, symCutoffProfile b (-s) = symCutoffProfile b s := symCutoffProfile_neg b
  have hφ_int := symCutoffProfile_integrableOn (d := d) hb
  have h_tend0 : Tendsto (fun n ↦
      gradProfileL1Norm d (fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s) /
        gradCutoffConst d b) atTop (𝓝 0) := by
    have h1 := (tendsto_gradProfileL1Norm_sub_symCutoffTrunc hb).div_const (gradCutoffConst d b)
    rwa [zero_div] at h1
  have h_gain_compact : IsCompactOperator
      ⇑(k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even hφ_int) := by
    let G (n : ℕ) := k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffTrunc b n)
      (measurable_symCutoffTrunc b n) (symCutoffTrunc_neg b n) (integrableOn_symCutoffTrunc hb n)
    have hG_compact : ∀ n : ℕ, IsCompactOperator ⇑(G n) := fun n ↦
      isCompactOperator_k2GainTildeOp_of_supp hd hγ₀ hγ₁ hb
        (by positivity : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)))
        (measurable_symCutoffTrunc b n)
        (fun s ↦ ⟨symCutoffTrunc_nonneg b n s, symCutoffTrunc_le_succ b n s⟩)
        (symCutoffTrunc_neg b n) (symCutoffTrunc_supp b n) (integrableOn_symCutoffTrunc hb n)
    have h_diff_norm : ∀ n : ℕ,
        ‖G n - k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even hφ_int‖ ≤
          gradProfileL1Norm d (fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s) /
            gradCutoffConst d b := fun n ↦ by
      rw [norm_sub_rev]
      let δ := fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s
      have hδ_meas : Measurable δ := hφ_meas.sub (measurable_symCutoffTrunc b n)
      have hδ_even : ∀ s, δ (-s) = δ s := fun s ↦ by
        dsimp only [δ]; rw [hφ_even s, symCutoffTrunc_neg b n s]
      have hδ_int := integrableOn_symCutoff_sub hb n
      have h_op_eq : k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even hφ_int -
          G n = k2GainTildeOp hd hγ₀ hγ₁ hb δ hδ_meas hδ_even hδ_int := by
        ext1 f
        refine Lp.ext ?_
        have h1 := k2GainTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even
          hφ_int f
        have h2 := k2GainTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffTrunc b n)
          (measurable_symCutoffTrunc b n) (symCutoffTrunc_neg b n)
          (integrableOn_symCutoffTrunc hb n) f
        have h3 := k2GainTildeOp_apply_ae hd hγ₀ hγ₁ hb δ hδ_meas hδ_even hδ_int f
        have hsub := Lp.coeFn_sub
          (k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even hφ_int f) (G n f)
        have hprof := guoLinearK2GainProf_sub_profile_ae hd hγ₀ hγ₁ hb hφ_meas
          (measurable_symCutoffTrunc b n) hφ_even (symCutoffTrunc_neg b n) hφ_int
          (integrableOn_symCutoffTrunc hb n) (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
        rw [sub_apply]
        filter_upwards [h1, h2, h3, hsub, hprof] with v hv1 hv2 hv3 hvs hvp
        rw [hvs]
        dsimp only [Pi.sub_apply]
        rw [hv1, hv2, hv3]
        change invSqrtNu d γ b v * _ - invSqrtNu d γ b v * _ = invSqrtNu d γ b v * _
        rw [show δ = symCutoffProfile b - symCutoffTrunc b n from rfl, hvp]
        ring
      rw [h_op_eq]
      exact norm_mkWeightedL2Op_le hd hγ₀ hγ₁ hb _ _ _ _ _ _
    have h_norm_tend0 : Tendsto (fun n ↦
        ‖G n - k2GainTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_even hφ_int‖)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend0
        (fun _ ↦ norm_nonneg _) h_diff_norm
    exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr h_norm_tend0)
      (Eventually.of_forall hG_compact)
  have h_star_compact : IsCompactOperator
      ⇑(k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int) := by
    let S (n : ℕ) := k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffTrunc b n)
      (measurable_symCutoffTrunc b n) (integrableOn_symCutoffTrunc hb n)
    have hS_compact : ∀ n : ℕ, IsCompactOperator ⇑(S n) := fun n ↦
      isCompactOperator_k2StarTildeOp_of_supp hd hγ₀ hγ₁ hb
        (by positivity : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)))
        (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith)
        (measurable_symCutoffTrunc b n)
        (fun s ↦ ⟨symCutoffTrunc_nonneg b n s, symCutoffTrunc_le_succ b n s⟩)
        (symCutoffTrunc_neg b n) (symCutoffTrunc_supp b n) (integrableOn_symCutoffTrunc hb n)
    have h_diff_norm : ∀ n : ℕ,
        ‖S n - k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int‖ ≤
          gradProfileL1Norm d (fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s) /
            gradCutoffConst d b := fun n ↦ by
      rw [norm_sub_rev]
      let δ := fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s
      have hδ_meas : Measurable δ := hφ_meas.sub (measurable_symCutoffTrunc b n)
      have hδ_int := integrableOn_symCutoff_sub hb n
      have h_op_eq : k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int -
          S n = k2StarTildeOp hd hγ₀ hγ₁ hb δ hδ_meas hδ_int := by
        ext1 f
        refine Lp.ext ?_
        have h1 := k2StarTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int f
        have h2 := k2StarTildeOp_apply_ae hd hγ₀ hγ₁ hb (symCutoffTrunc b n)
          (measurable_symCutoffTrunc b n) (integrableOn_symCutoffTrunc hb n) f
        have h3 := k2StarTildeOp_apply_ae hd hγ₀ hγ₁ hb δ hδ_meas hδ_int f
        have hsub := Lp.coeFn_sub
          (k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int f) (S n f)
        have hprof := guoLinearK2StarProf_sub_profile_ae hd hγ₀ hγ₁ hb hφ_meas
          (measurable_symCutoffTrunc b n) hφ_int (integrableOn_symCutoffTrunc hb n)
          (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
        rw [sub_apply]
        filter_upwards [h1, h2, h3, hsub, hprof] with v hv1 hv2 hv3 hvs hvp
        rw [hvs]
        dsimp only [Pi.sub_apply]
        rw [hv1, hv2, hv3]
        change invSqrtNu d γ b v * _ - invSqrtNu d γ b v * _ = invSqrtNu d γ b v * _
        rw [show δ = symCutoffProfile b - symCutoffTrunc b n from rfl, hvp]
        ring
      rw [h_op_eq]
      exact norm_mkWeightedL2Op_le hd hγ₀ hγ₁ hb _ _ _ _ _ _
    have h_norm_tend0 : Tendsto (fun n ↦
        ‖S n - k2StarTildeOp hd hγ₀ hγ₁ hb (symCutoffProfile b) hφ_meas hφ_int‖)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend0
        (fun _ ↦ norm_nonneg _) h_diff_norm
    exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr h_norm_tend0)
      (Eventually.of_forall hS_compact)
  exact (h_gain_compact.add h_star_compact).sub (isCompactOperator_k1TildeOp hd hγ₀ hγ₁ hb)

end CompactnessOfGuoK

end MeasureTheory
