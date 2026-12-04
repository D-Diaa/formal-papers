module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.Schmidt
public import PaperLib.MeasureTheory.OptimalTransport.CostRegularizedTransport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

import PaperLib.MeasureTheory.OptimalTransport.EntropicMongeRate
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Convergence

/-!
# Linear Optimal Transport Stability and Minimizing Subsequences

Paper-independent stability results for linear-transform ground costs $c_M(x, y) = -\langle M x,
y \rangle$ and zero-temperature convergence of minimizing sequences for linear cost-regularized
optimal transport:

- Openness of row surjectivity for matrices under convergence
  (`MeasureTheory.surjective_toEuclideanLin_eventually_of_tendsto`).
- Unconditional $L^2(\alpha)$ convergence of optimal Monge maps for linear ground costs when
  $M_k \to M_0$ and $M_0$ has full row rank
  (`MeasureTheory.tendsto_l2_optimalTransportMap_of_tendsto_surjective_linearMap`).
- Extraction of a zero-temperature convergent minimizing subsequence $(\pi_{\varphi(k)},
  M_{\varphi(k)}) \to (\pi_0, M_0)$ for linear cost-regularized optimal transport under a
  continuous quadratic-coercive regularizer `R`
  (`MeasureTheory.exists_tendsto_subseq_linearCostRegularized_minimizer`).

## Main declarations

- `MeasureTheory.surjective_toEuclideanLin_eventually_of_tendsto`
- `MeasureTheory.tendsto_l2_optimalTransportMap_of_tendsto_surjective_linearMap`
- `MeasureTheory.exists_tendsto_subseq_linearCostRegularized_minimizer`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace MeasureTheory

section LinearOptimalTransport

/-- Openness of row surjectivity: if $M_k \to M_0$ in $\mathbb{R}^{d_y \times d_x}$ and
$M_0$ induces a surjective linear map $\mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$, then $M_k$
also induces a surjective linear map for all sufficiently large $k$. -/
theorem surjective_toEuclideanLin_eventually_of_tendsto {dx dy : ℕ}
    (M_seq : ℕ → Matrix (Fin dy) (Fin dx) ℝ) (M_0 : Matrix (Fin dy) (Fin dx) ℝ)
    (hM : Tendsto M_seq atTop (𝓝 M_0))
    (hsurj : Function.Surjective M_0.toEuclideanLin) :
    ∀ᶠ k in atTop, Function.Surjective (M_seq k).toEuclideanLin := by
  choose x_sec hx_sec using fun i : Fin dy ↦ hsurj (EuclideanSpace.single i 1)
  let R_mat : Matrix (Fin dx) (Fin dy) ℝ := Matrix.of fun j i ↦ (x_sec i).ofLp j
  have hMR : M_0 * R_mat = 1 := by
    ext i₁ i₂
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin dy) ↦ v.ofLp i₁) (hx_sec i₂)
    have hlhs : (M_0.toEuclideanLin (x_sec i₂)).ofLp i₁ = (M_0 * R_mat) i₁ i₂ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        R_mat]
    have hrhs : (EuclideanSpace.single i₂ (1 : ℝ)).ofLp i₁ =
        (1 : Matrix (Fin dy) (Fin dy) ℝ) i₁ i₂ := by
      by_cases h : i₁ = i₂ <;> simp [EuclideanSpace.single, Matrix.one_apply, h]
    linarith [hval]
  have hdet_cont : Continuous (fun A : Matrix (Fin dy) (Fin dx) ℝ ↦ (A * R_mat).det) :=
    Continuous.matrix_det (continuous_id.matrix_mul continuous_const)
  have hdet_lim : Tendsto (fun k ↦ (M_seq k * R_mat).det) atTop (𝓝 1) := by
    have h1 : (M_0 * R_mat).det = 1 := by rw [hMR, Matrix.det_one]
    rw [← h1]
    exact hdet_cont.continuousAt.tendsto.comp hM
  have hev_ne : ∀ᶠ k in atTop, (M_seq k * R_mat).det ≠ 0 :=
    (Metric.tendsto_nhds.mp hdet_lim 1 zero_lt_one).mono fun k hk h0 ↦ by
      rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_one] at hk
      exact lt_irrefl 1 hk
  filter_upwards [hev_ne] with k hk_det
  intro y
  have hunit : IsUnit (M_seq k * R_mat).det := Ne.isUnit hk_det
  let Q : Matrix (Fin dy) (Fin dy) ℝ := (M_seq k * R_mat)⁻¹
  refine ⟨(R_mat * Q).toEuclideanLin y, ?_⟩
  have hlin : (M_seq k).toEuclideanLin ((R_mat * Q).toEuclideanLin y) =
      ((M_seq k * R_mat) * Q).toEuclideanLin y := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hlin, Matrix.mul_nonsing_inv _ hunit]
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private theorem tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hsum : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using hf'.add hsum

private theorem isRealOptimalCoupling_neg_inner_iff_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace (E × E)]
    {μ ν : Measure E} (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (π : Measure (E × E)) :
    MeasureTheory.IsRealOptimalCoupling (fun z : E × E ↦ -⟪z.1, z.2⟫) π μ ν ↔
      TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        π μ ν := by
  have hint : ∀ σ, TauCeti.IsCoupling σ μ ν → Integrable (fun z : E × E ↦ -⟪z.1, z.2⟫) σ :=
    fun σ hσ ↦ (hσ.integrable_inner hμ hν).neg
  have h_eqv : MeasureTheory.IsRealOptimalCoupling (fun z : E × E ↦ -⟪z.1, z.2⟫) π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧
        ∀ σ, TauCeti.IsCoupling σ μ ν →
          ∫ z, (-⟪z.1, z.2⟫) ∂π ≤ ∫ z, (-⟪z.1, z.2⟫) ∂σ := by
    rw [MeasureTheory.isRealOptimalCoupling_iff]
    refine ⟨fun ⟨hπ, _, heq⟩ ↦ ⟨hπ, fun σ hσ ↦ EReal.coe_le_coe_iff.mp
        (heq ▸ MeasureTheory.realTransportInf_le hσ)⟩,
      fun ⟨hπ, hmin⟩ ↦ ⟨hπ, hint π hπ, le_antisymm
        (MeasureTheory.le_realTransportInf fun σ hσ ↦ EReal.coe_le_coe_iff.mpr (hmin σ hσ))
        (MeasureTheory.realTransportInf_le hπ)⟩⟩
  rw [h_eqv, TauCeti.isOptimalCoupling_iff]
  refine and_congr_right fun hπ ↦ ?_
  set C : ℝ := (∫ x, ‖x‖ ^ 2 ∂μ + ∫ y, ‖y‖ ^ 2 ∂ν) / 2
  have hformula : ∀ σ, TauCeti.IsCoupling σ μ ν →
      (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂σ) =
        ENNReal.ofReal (C + ∫ z, -⟪z.1, z.2⟫ ∂σ) ∧
        0 ≤ C + ∫ z, -⟪z.1, z.2⟫ ∂σ := by
    intro σ hσ
    have h1 := hσ.lintegral_norm_sub_sq_div_two hμ hν
    have h2 := hσ.integral_inner_le hμ hν
    rw [integral_neg]
    refine ⟨?_, by dsimp [C]; linarith⟩
    convert h1 using 2
  refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · obtain ⟨heqπ, _⟩ := hformula π hπ
    obtain ⟨heqσ, hnonnegσ⟩ := hformula σ hσ
    rw [heqπ, heqσ, ENNReal.ofReal_le_ofReal_iff hnonnegσ]
    linarith [h σ hσ]
  · obtain ⟨heqπ, _⟩ := hformula π hπ
    obtain ⟨heqσ, hnonnegσ⟩ := hformula σ hσ
    have hle := h σ hσ
    rw [heqπ, heqσ, ENNReal.ofReal_le_ofReal_iff hnonnegσ] at hle
    linarith

private theorem linear_inner_abs_le_sum {dx dy : ℕ}
    {R₁ R₂ : ℝ} (_hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (M : Matrix (Fin dy) (Fin dx) ℝ)
    {x : EuclideanSpace ℝ (Fin dx)} {y : EuclideanSpace ℝ (Fin dy)}
    (hx : ‖x‖ ≤ R₁) (hy : ‖y‖ ≤ R₂) :
    |-⟪M.toEuclideanLin x, y⟫| ≤ (∑ i : Fin dy, ∑ j : Fin dx, |M i j|) * (R₂ * R₁) := by
  rw [abs_neg]
  have hexp : ⟪M.toEuclideanLin x, y⟫ =
      ∑ i : Fin dy, ∑ j : Fin dx, M i j * (y.ofLp i * x.ofLp j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (M.toEuclideanLin x).ofLp i = ∑ j : Fin dx, M i j * x.ofLp j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]
    rw [hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_mul]
  calc
    |∑ i : Fin dy, ∑ j : Fin dx, M i j * (y.ofLp i * x.ofLp j)|
        ≤ ∑ i : Fin dy, ∑ j : Fin dx, |M i j * (y.ofLp i * x.ofLp j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin dy, (∑ j : Fin dx, |M i j|) * (R₂ * R₁) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ((PiLp.norm_apply_le y i).trans hy)
          ((PiLp.norm_apply_le x j).trans hx) (abs_nonneg _) hR₂)
        (abs_nonneg _)

private theorem integrable_neg_inner_linear {dx dy : ℕ}
    {α : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure α]
    {K₁ : Set (EuclideanSpace ℝ (Fin dx))} (hK₁ : IsCompact K₁) (hαK₁ : α K₁ᶜ = 0)
    {β : Measure (EuclideanSpace ℝ (Fin dy))}
    {K₂ : Set (EuclideanSpace ℝ (Fin dy))} (hK₂ : IsCompact K₂) (hβK₂ : β K₂ᶜ = 0)
    (M : Matrix (Fin dy) (Fin dx) ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hγ : TauCeti.IsCoupling γ α β) :
    Integrable (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      -⟪M.toEuclideanLin z.1, z.2⟫) γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hK₁.isBounded.exists_pos_norm_le
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hαK₁)
  have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hβK₂)
  refine (integrable_const ((∑ i : Fin dy, ∑ j : Fin dx, |M i j|) * (R₂ * R₁))).mono'
    (((LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).comp
      continuous_fst).inner continuous_snd).neg.aestronglyMeasurable ?_
  filter_upwards [h1, h2] with ⟨x, y⟩ hx hy
  rw [Real.norm_eq_abs]
  exact linear_inner_abs_le_sum hR₁_pos.le hR₂_pos.le M (hR₁ x hx) (hR₂ y hy)

private theorem abs_integral_neg_inner_linear_sub_le {dx dy : ℕ}
    {α : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure α]
    {K₁ : Set (EuclideanSpace ℝ (Fin dx))} (hK₁ : IsCompact K₁) (hαK₁ : α K₁ᶜ = 0)
    {β : Measure (EuclideanSpace ℝ (Fin dy))}
    {K₂ : Set (EuclideanSpace ℝ (Fin dy))} (hK₂ : IsCompact K₂) (hβK₂ : β K₂ᶜ = 0)
    {R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁) (hR₁ : ∀ x ∈ K₁, ‖x‖ ≤ R₁)
    (hR₂_pos : 0 < R₂) (hR₂ : ∀ y ∈ K₂, ‖y‖ ≤ R₂)
    (M M_0 : Matrix (Fin dy) (Fin dx) ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hγ : TauCeti.IsCoupling γ α β) :
    |∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂γ - ∫ z, -⟪M_0.toEuclideanLin z.1, z.2⟫ ∂γ| ≤
      (∑ i : Fin dy, ∑ j : Fin dx, |M i j - M_0 i j|) * (R₂ * R₁) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have ha := integrable_neg_inner_linear hK₁ hαK₁ hK₂ hβK₂ M hγ
  have hb := integrable_neg_inner_linear hK₁ hαK₁ hK₂ hβK₂ M_0 hγ
  have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hαK₁)
  have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hβK₂)
  rw [← integral_sub ha hb, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ z, ‖-⟪M.toEuclideanLin z.1, z.2⟫ - -⟪M_0.toEuclideanLin z.1, z.2⟫‖ ∂γ
        ≤ ∫ _, (∑ i : Fin dy, ∑ j : Fin dx, |M i j - M_0 i j|) * (R₂ * R₁) ∂γ := by
      refine integral_mono_ae (ha.sub hb).norm (integrable_const _) ?_
      filter_upwards [h1, h2] with ⟨x, y⟩ hx hy
      have heq : -⟪M.toEuclideanLin x, y⟫ - -⟪M_0.toEuclideanLin x, y⟫ =
          -⟪(M - M_0).toEuclideanLin x, y⟫ := by
        have hlin : (M - M_0).toEuclideanLin x = M.toEuclideanLin x - M_0.toEuclideanLin x := by
          ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin]
        rw [hlin, inner_sub_left]
        ring
      rw [heq, Real.norm_eq_abs]
      simpa using linear_inner_abs_le_sum hR₁_pos.le hR₂_pos.le (M - M_0) (hR₁ x hx) (hR₂ y hy)
    _ = (∑ i : Fin dy, ∑ j : Fin dx, |M i j - M_0 i j|) * (R₂ * R₁) := by simp

private theorem isOptimalCoupling_map_prodMap_of_linear_optimal
    {dx dy : ℕ} {α : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure α]
    {K₁ : Set (EuclideanSpace ℝ (Fin dx))} (hK₁ : IsCompact K₁) (hαK₁ : α K₁ᶜ = 0)
    {β : Measure (EuclideanSpace ℝ (Fin dy))} [IsProbabilityMeasure β]
    {K₂ : Set (EuclideanSpace ℝ (Fin dy))} (hK₂ : IsCompact K₂) (hβK₂ : β K₂ᶜ = 0)
    (M : Matrix (Fin dy) (Fin dx) ℝ)
    {π : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hπ_opt : IsRealOptimalCoupling
      (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
        -⟪M.toEuclideanLin z.1, z.2⟫) π α β) :
    TauCeti.IsOptimalCoupling
      (fun p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 2))
      (π.map (Prod.map M.toEuclideanLin id)) (α.map M.toEuclideanLin) β := by
  let L := M.toEuclideanLin
  have hL_cont : Continuous (L : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)) :=
    LinearMap.continuous_of_finiteDimensional L
  have hL_meas : Measurable (L : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)) :=
    hL_cont.measurable
  let μ : Measure (EuclideanSpace ℝ (Fin dy)) := α.map L
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hL_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμK : μ (L '' K₁)ᶜ = 0 := by
    rw [Measure.map_apply hL_meas (hK₁.image hL_cont).measurableSet.compl]
    exact measure_mono_null
      (show L ⁻¹' (L '' K₁)ᶜ ⊆ K₁ᶜ from fun x hx hmem ↦ hx (mem_image_of_mem L hmem)) hαK₁
  obtain ⟨R₁, _, hR₁⟩ := (hK₁.image hL_cont).isBounded.exists_pos_norm_le
  obtain ⟨R₂, _, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  have hμ_lp : MemLp id 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id R₁ ?_
    filter_upwards [mem_ae_iff.mpr hμK] with u hu
    exact hR₁ u hu
  have hβ_lp : MemLp id 2 β := by
    refine MemLp.of_bound aestronglyMeasurable_id R₂ ?_
    filter_upwards [mem_ae_iff.mpr hβK₂] with v hv
    exact hR₂ v hv
  rw [← isRealOptimalCoupling_neg_inner_iff_sq hμ_lp hβ_lp]
  rw [MeasureTheory.isRealOptimalCoupling_iff]
  have hσ_coup : TauCeti.IsCoupling (π.map (Prod.map L id)) μ β :=
    hπ_opt.toIsCoupling.map_left hL_meas
  have hσ_int : Integrable (fun p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) ↦
      -⟪p.1, p.2⟫) (π.map (Prod.map L id)) :=
    (hσ_coup.integrable_inner hμ_lp hβ_lp).neg
  refine ⟨hσ_coup, hσ_int, ?_⟩
  refine le_antisymm ?_ (MeasureTheory.realTransportInf_le hσ_coup)
  refine MeasureTheory.le_realTransportInf fun τ hτ ↦ EReal.coe_le_coe_iff.mpr ?_
  have : IsProbabilityMeasure τ := hτ.isProbabilityMeasure
  let ρ₁ : Measure (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx)) :=
    α.map fun x ↦ (L x, x)
  have hρ₁_meas : Measurable (fun x ↦ (L x, x)) := hL_meas.prodMk measurable_id
  have hρ₁_fst : ρ₁.fst = τ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hρ₁_meas, hτ.fst_eq]
    rfl
  obtain ⟨γ, hγ1, hγ2⟩ := Measure.exists_glue_of_fst_eq ρ₁ hρ₁_fst
  let π' : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    γ.map fun w ↦ (w.2.1, w.2.2)
  have hπ'_meas : Measurable (fun w : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dy) ↦ (w.2.1, w.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hπ'_coup : TauCeti.IsCoupling π' α β := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hπ'_meas]
      have heq1 : (Prod.fst ∘ fun w : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx) ×
          EuclideanSpace ℝ (Fin dy) ↦ (w.2.1, w.2.2)) =
          Prod.snd ∘ Prod.map id Prod.fst := rfl
      rw [heq1, ← Measure.map_map measurable_snd ((measurable_id).prodMap measurable_fst), hγ1,
        ← Measure.snd, Measure.snd, Measure.map_map measurable_snd hρ₁_meas]
      exact Measure.map_id
    · rw [Measure.snd, Measure.map_map measurable_snd hπ'_meas]
      have heq2 : (Prod.snd ∘ fun w : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx) ×
          EuclideanSpace ℝ (Fin dy) ↦ (w.2.1, w.2.2)) =
          Prod.snd ∘ Prod.map id Prod.snd := rfl
      rw [heq2, ← Measure.map_map measurable_snd ((measurable_id).prodMap measurable_snd), hγ2,
        ← Measure.snd, hτ.snd_eq]
  have hae_glue : ∀ᵐ w ∂γ, w.1 = L w.2.1 := by
    let G : Set (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx)) :=
      {q | q.1 = L q.2}
    have hG_closed : IsClosed G := isClosed_eq continuous_fst (hL_cont.comp continuous_snd)
    have hρ₁_G : ρ₁ Gᶜ = 0 := by
      rw [Measure.map_apply hρ₁_meas hG_closed.measurableSet.compl]
      simp [G]
    have hmap_γ : γ ((Prod.map id Prod.fst) ⁻¹' Gᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_id.prodMap measurable_fst)
        hG_closed.measurableSet.compl, hγ1, hρ₁_G]
    exact mem_ae_iff.mpr hmap_γ
  have hpush_π' : π'.map (Prod.map L id) = τ := by
    rw [Measure.map_map (hL_meas.prodMap measurable_id) hπ'_meas]
    calc
      γ.map ((Prod.map L id) ∘ fun w ↦ (w.2.1, w.2.2))
          = γ.map (Prod.map id Prod.snd) := by
        refine Measure.map_congr ?_
        filter_upwards [hae_glue] with w hw
        exact Prod.ext hw.symm rfl
      _ = τ := hγ2
  have hint_sm : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) ↦ -⟪p.1, p.2⟫) :=
    (continuous_fst.inner continuous_snd).neg.stronglyMeasurable
  rw [integral_map (hL_meas.prodMap measurable_id).aemeasurable hint_sm.aestronglyMeasurable]
  have hτ_eq : ∫ p, -⟪p.1, p.2⟫ ∂τ = ∫ z, -⟪L z.1, z.2⟫ ∂π' := by
    rw [← hpush_π', integral_map (hL_meas.prodMap measurable_id).aemeasurable
      hint_sm.aestronglyMeasurable]
    rfl
  rw [hτ_eq]
  exact EReal.coe_le_coe_iff.mp (hπ_opt.integral_eq ▸ MeasureTheory.realTransportInf_le hπ'_coup)

/-- $L^2(\alpha)$ convergence of optimal Monge maps $T_k \to T_0$ for linear ground costs
$-\langle M_k x, y\rangle$ whenever $M_k \to M_0$, $M_0$ has full row rank (surjective), $\alpha$
and $\beta$ have compact support, and $\alpha \ll \mathrm{vol}$. -/
theorem tendsto_l2_optimalTransportMap_of_tendsto_surjective_linearMap {dx dy : ℕ}
    {α : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure α]
    {K₁ : Set (EuclideanSpace ℝ (Fin dx))} (hK₁ : IsCompact K₁) (hαK₁ : α K₁ᶜ = 0)
    (hα_ac : α ≪ MeasureTheory.volume)
    {β : Measure (EuclideanSpace ℝ (Fin dy))} [IsProbabilityMeasure β]
    {K₂ : Set (EuclideanSpace ℝ (Fin dy))} (hK₂ : IsCompact K₂) (hβK₂ : β K₂ᶜ = 0)
    (M_seq : ℕ → Matrix (Fin dy) (Fin dx) ℝ) (M_0 : Matrix (Fin dy) (Fin dx) ℝ)
    (hM : Tendsto M_seq atTop (𝓝 M_0))
    (hM0_surj : Function.Surjective M_0.toEuclideanLin)
    (T_seq : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (T_0 : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (hT_meas : ∀ k, Measurable (T_seq k)) (hT0_meas : Measurable T_0)
    (hT_law : ∀ k, α.map (T_seq k) = β) (hT0_law : α.map T_0 = β)
    (hT_opt : ∀ k, IsRealOptimalCoupling
      (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
        -⟪(M_seq k).toEuclideanLin z.1, z.2⟫)
      (TauCeti.graphPlan (T_seq k) α) α β)
    (hT0_opt : IsRealOptimalCoupling
      (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
        -⟪M_0.toEuclideanLin z.1, z.2⟫)
      (TauCeti.graphPlan T_0 α) α β) :
    Tendsto (fun k ↦ ∫ x, ‖T_seq k x - T_0 x‖ ^ 2 ∂α) atTop (𝓝 0) := by
  let L_0 := M_0.toEuclideanLin
  have hL0_cont : Continuous (L_0 : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)) :=
    LinearMap.continuous_of_finiteDimensional L_0
  have hL0_meas : Measurable (L_0 : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)) :=
    hL0_cont.measurable
  let μ_0 : Measure (EuclideanSpace ℝ (Fin dy)) := α.map L_0
  have : IsProbabilityMeasure μ_0 :=
    ⟨by rw [Measure.map_apply hL0_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ0_ac : μ_0 ≪ MeasureTheory.volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    rw [Measure.map_apply hL0_meas hs]
    refine hα_ac ?_
    let K_ker := LinearMap.ker L_0
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl K_ker
    have hLU_inj : Function.Injective (L_0.domRestrict U) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      have hmem : (u : EuclideanSpace ℝ (Fin dx)) ∈ K_ker ⊓ U :=
        ⟨LinearMap.mem_ker.mp hu, u.2⟩
      rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hLU_surj : Function.Surjective (L_0.domRestrict U) := by
      intro w
      obtain ⟨x, hx⟩ := hM0_surj w
      let p := (Submodule.prodEquivOfIsCompl K_ker U hU).symm x
      have hp_eq : (p.1 : EuclideanSpace ℝ (Fin dx)) + p.2 = x :=
        (Submodule.prodEquivOfIsCompl K_ker U hU).apply_symm_apply x
      have hk0 : L_0 p.1 = 0 := p.1.2
      have hsum : L_0 p.1 + L_0 p.2 = w := by rw [← map_add, hp_eq, hx]
      exact ⟨p.2, by simpa [hk0] using hsum⟩
    let eU := LinearEquiv.ofBijective (L_0.domRestrict U) ⟨hLU_inj, hLU_surj⟩
    let e := ((LinearEquiv.refl ℝ K_ker).prodCongr eU.symm).trans
      (Submodule.prodEquivOfIsCompl K_ker U hU)
    have he_spec : ∀ p : K_ker × EuclideanSpace ℝ (Fin dy), L_0 (e p) = p.2 := by
      rintro ⟨k, w⟩
      have hk0 : L_0 k = 0 := k.2
      have hw : L_0 ((eU.symm w : U) : EuclideanSpace ℝ (Fin dx)) = w := eU.apply_symm_apply w
      change L_0 ((k : EuclideanSpace ℝ (Fin dx)) + eU.symm w) = w
      rw [map_add, hk0, zero_add, hw]
    let μ_ker : Measure K_ker := Measure.addHaar
    let ν₀ : Measure (EuclideanSpace ℝ (Fin dx)) := (μ_ker.prod MeasureTheory.volume).map e
    have he_cont : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    have he_symm_cont : Continuous e.symm :=
      LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap
    have hν₀_haar : Measure.IsAddHaarMeasure ν₀ :=
      (e.toAddEquiv : K_ker × EuclideanSpace ℝ (Fin dy) ≃+
        EuclideanSpace ℝ (Fin dx)).isAddHaarMeasure_map
        (μ_ker.prod MeasureTheory.volume) he_cont he_symm_cont
    have hpre : e ⁻¹' (L_0 ⁻¹' s) = univ ×ˢ s := by ext p; simp [he_spec]
    have hν₀_zero : ν₀ (L_0 ⁻¹' s) = 0 := by
      rw [Measure.map_apply he_cont.measurable (hs.preimage hL0_meas), hpre,
        Measure.prod_prod, hvol, mul_zero]
    exact Measure.absolutelyContinuous_isAddHaarMeasure MeasureTheory.volume ν₀ hν₀_zero
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hK₁.isBounded.exists_pos_norm_le
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  have hμ0_supp : μ_0 (L_0 '' K₁)ᶜ = 0 := by
    rw [Measure.map_apply hL0_meas (hK₁.image hL0_cont).measurableSet.compl]
    exact measure_mono_null
      (show L_0 ⁻¹' (L_0 '' K₁)ᶜ ⊆ K₁ᶜ from fun x hx hmem ↦ hx (mem_image_of_mem L_0 hmem)) hαK₁
  have hfin_quad : TauCeti.transportCost
      (fun p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 2)) μ_0 β ≠ ∞ := by
    obtain ⟨RL, _, hRL⟩ := (hK₁.image hL0_cont).isBounded.exists_pos_norm_le
    have hprod := TauCeti.isCoupling_prod μ_0 β
    have hle : ∀ᵐ p ∂(μ_0.prod β),
        ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 2) ≤ ENNReal.ofReal ((RL + R₂) ^ 2 / 2) := by
      have h1 : ∀ᵐ p ∂(μ_0.prod β), p.1 ∈ L_0 '' K₁ :=
        ae_of_ae_map measurable_fst.aemeasurable
          (by rw [← Measure.fst, hprod.fst_eq]; exact mem_ae_iff.mpr hμ0_supp)
      have h2 : ∀ᵐ p ∂(μ_0.prod β), p.2 ∈ K₂ :=
        ae_of_ae_map measurable_snd.aemeasurable
          (by rw [← Measure.snd, hprod.snd_eq]; exact mem_ae_iff.mpr hβK₂)
      filter_upwards [h1, h2] with p hp1 hp2
      apply ENNReal.ofReal_le_ofReal
      have hn : ‖p.1 - p.2‖ ≤ RL + R₂ :=
        (norm_sub_le p.1 p.2).trans (add_le_add (hRL p.1 hp1) (hR₂ p.2 hp2))
      nlinarith [norm_nonneg (p.1 - p.2)]
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (RL + R₂) ^ 2 / 2))
      ((TauCeti.transportCost_le_lintegral hprod _).trans
        ((lintegral_mono_ae hle).trans_eq (by simp)))
  obtain ⟨u₀, _, _, _, _, hS₀_opt, _, _⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient
      (ρ := MeasureTheory.volume) hμ0_ac hfin_quad
  let S₀ : EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy) := ∇ fun y ↦ (u₀ y).toReal
  have hS₀_meas : Measurable S₀ := TauCeti.measurable_gradient _
  have hS₀_plan : TauCeti.IsOptimalCoupling
      (fun p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 2))
      (TauCeti.graphPlan S₀ μ_0) μ_0 β :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hS₀_opt.toHasLaw
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).mp hS₀_opt
  let α_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx)) := ⟨α, inferInstance⟩
  let β_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin dy)) := ⟨β, inferInstance⟩
  let γ_seq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    fun k ↦ ⟨TauCeti.graphPlan (T_seq k) α, inferInstance⟩
  let π₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    ⟨TauCeti.graphPlan T_0 α, inferInstance⟩
  have hpush_eq_graphS₀ : ∀ π : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
      IsRealOptimalCoupling
        (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦ -⟪L_0 z.1, z.2⟫)
        π α β →
      π = TauCeti.graphPlan (S₀ ∘ L_0) α := by
    intro π hπ
    have hσ_opt := isOptimalCoupling_map_prodMap_of_linear_optimal hK₁ hαK₁ hK₂ hβK₂ M_0 hπ
    have hσ_eq : π.map (Prod.map L_0 id) = TauCeti.graphPlan S₀ μ_0 :=
      hσ_opt.unique hμ0_ac hS₀_plan hfin_quad
    have hae_graph := TauCeti.ae_snd_eq_graphPlan (μ := μ_0) hS₀_meas.aemeasurable
    rw [← hσ_eq] at hae_graph
    have hae_eq : ∀ᵐ z ∂π, z.2 = (S₀ ∘ L_0) z.1 := by
      have hmeas_diag : MeasurableSet
          {p : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) | p.2 = S₀ p.1} :=
        measurableSet_eq_fun measurable_snd (hS₀_meas.comp measurable_fst)
      exact ae_of_ae_map (hL0_meas.prodMap measurable_id).aemeasurable
        (ae_iff.mpr (by simpa [ae_iff] using hae_graph))
    rw [← hπ.toIsCoupling.fst_eq]
    exact TauCeti.eq_graphPlan_of_ae_snd_eq (hS₀_meas.comp hL0_meas).aemeasurable hae_eq
  have hπ₀_eq : π₀.toMeasure = TauCeti.graphPlan (S₀ ∘ L_0) α :=
    hpush_eq_graphS₀ (TauCeti.graphPlan T_0 α) hT0_opt
  have hγ_weak : Tendsto γ_seq atTop (𝓝 π₀) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hK_coup : IsCompact
        {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) |
          TauCeti.IsCoupling π.toMeasure α β} :=
      TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace α_p β_p
    have hmem : ∀ k, γ_seq (ns k) ∈
        {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) |
          TauCeti.IsCoupling π.toMeasure α β} := fun k ↦ (hT_opt (ns k)).toIsCoupling
    obtain ⟨π_lim, hπ_lim_coup, φ, hφ_mono, hφ_tendsto⟩ := hK_coup.tendsto_subseq hmem
    have hsup_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
        TauCeti.IsCoupling γ α β → ∀ᵐ z ∂γ, z ∈ K₁ ×ˢ K₂ := by
      intro γ hγ
      have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ := ae_of_ae_map measurable_fst.aemeasurable
        (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hαK₁)
      have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ := ae_of_ae_map measurable_snd.aemeasurable
        (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hβK₂)
      exact h1.and h2
    let B₀ : ℝ := (∑ i : Fin dy, ∑ j : Fin dx, |M_0 i j|) * (R₂ * R₁)
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    let c₀_bc : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun z ↦ max (-B₀) (min (-⟪L_0 z.1, z.2⟫) B₀),
          continuous_const.max
            ((Continuous.inner (𝕜 := ℝ) (hL0_cont.comp continuous_fst) continuous_snd).neg.min
              continuous_const)⟩
        (2 * B₀) fun z y ↦ by
          have hz : max (-B₀) (min (-⟪L_0 z.1, z.2⟫) B₀) ∈ Set.Icc (-B₀) B₀ :=
            ⟨le_max_left _ _, max_le (by linarith [hB₀_nn]) (min_le_right _ _)⟩
          have hy : max (-B₀) (min (-⟪L_0 y.1, y.2⟫) B₀) ∈ Set.Icc (-B₀) B₀ :=
            ⟨le_max_left _ _, max_le (by linarith [hB₀_nn]) (min_le_right _ _)⟩
          change dist (max (-B₀) (min (-⟪L_0 z.1, z.2⟫) B₀))
            (max (-B₀) (min (-⟪L_0 y.1, y.2⟫) B₀)) ≤ 2 * B₀
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
    have hc₀_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
        TauCeti.IsCoupling γ α β → ∫ z, c₀_bc z ∂γ = ∫ z, -⟪L_0 z.1, z.2⟫ ∂γ := by
      intro γ hγ
      refine integral_congr_ae ?_
      filter_upwards [hsup_eq γ hγ] with ⟨x, y⟩ ⟨hx, hy⟩
      have hab : |-⟪L_0 x, y⟫| ≤ B₀ :=
        linear_inner_abs_le_sum hR₁_pos.le hR₂_pos.le M_0 (hR₁ x hx) (hR₂ y hy)
      obtain ⟨h1, h2⟩ := abs_le.mp hab
      simp [c₀_bc, min_eq_left h2, max_eq_right h1]
    have hlim_opt : IsRealOptimalCoupling
        (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦ -⟪L_0 z.1, z.2⟫)
        π_lim.toMeasure α β := by
      rw [MeasureTheory.isRealOptimalCoupling_iff]
      refine ⟨hπ_lim_coup, integrable_neg_inner_linear hK₁ hαK₁ hK₂ hβK₂ M_0 hπ_lim_coup, ?_⟩
      refine le_antisymm ?_ (MeasureTheory.realTransportInf_le hπ_lim_coup)
      refine MeasureTheory.le_realTransportInf fun σ hσ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hM_sub : Tendsto (fun k ↦ (∑ i : Fin dy, ∑ j : Fin dx,
          |M_seq (ns (φ k)) i j - M_0 i j|) * (R₂ * R₁)) atTop (𝓝 0) := by
        have hsum0 : Tendsto (fun k ↦ ∑ i : Fin dy, ∑ j : Fin dx,
            |M_seq (ns (φ k)) i j - M_0 i j|) atTop (𝓝 0) := by
          refine tendsto_sum_zero_of_forall Finset.univ _ fun i _ ↦
            tendsto_sum_zero_of_forall Finset.univ _ fun j _ ↦ ?_
          have hcomp := hM.comp (hns.comp hφ_mono.tendsto_atTop)
          have hij : Tendsto (fun k ↦ M_seq (ns (φ k)) i j) atTop (𝓝 (M_0 i j)) :=
            (continuous_apply_apply i j).continuousAt.tendsto.comp hcomp
          simpa using (hij.sub (tendsto_const_nhds (x := M_0 i j))).abs
        simpa using hsum0.mul_const (R₂ * R₁)
      have hc₀_lim : Tendsto (fun k ↦ ∫ z, -⟪L_0 z.1, z.2⟫ ∂(γ_seq (ns (φ k))).toMeasure)
          atTop (𝓝 (∫ z, -⟪L_0 z.1, z.2⟫ ∂π_lim.toMeasure)) := by
        have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) c₀_bc
        rw [hc₀_eq _ hπ_lim_coup] at ht
        have heq_f : (fun k ↦ ∫ z, c₀_bc z ∂(γ_seq (ns (φ k)) :
            Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))) =
            (fun k ↦ ∫ z, -⟪L_0 z.1, z.2⟫ ∂(γ_seq (ns (φ k))).toMeasure) := by
          funext k
          exact hc₀_eq _ (hT_opt (ns (φ k))).toIsCoupling
        exact heq_f ▸ ht
      have hdiff_lim : Tendsto (fun k ↦
          ∫ z, -⟪(M_seq (ns (φ k))).toEuclideanLin z.1, z.2⟫ ∂(γ_seq (ns (φ k))).toMeasure -
            ∫ z, -⟪L_0 z.1, z.2⟫ ∂(γ_seq (ns (φ k))).toMeasure) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp hM_sub ε hε)] with k hk
        rw [Real.dist_eq, sub_zero]
        have h1 := abs_integral_neg_inner_linear_sub_le hK₁ hαK₁ hK₂ hβK₂
          hR₁_pos hR₁ hR₂_pos hR₂ (M_seq (ns (φ k))) M_0 (hT_opt (ns (φ k))).toIsCoupling
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity))] at hk
        exact h1.trans_lt hk
      have hlhs_lim : Tendsto (fun k ↦
          ∫ z, -⟪(M_seq (ns (φ k))).toEuclideanLin z.1, z.2⟫ ∂(γ_seq (ns (φ k))).toMeasure)
          atTop (𝓝 (∫ z, -⟪L_0 z.1, z.2⟫ ∂π_lim.toMeasure)) := by
        simpa [sub_add_cancel] using hdiff_lim.add hc₀_lim
      have hrhs_lim : Tendsto (fun k ↦
          ∫ z, -⟪(M_seq (ns (φ k))).toEuclideanLin z.1, z.2⟫ ∂σ)
          atTop (𝓝 (∫ z, -⟪L_0 z.1, z.2⟫ ∂σ)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp hM_sub ε hε)] with k hk
        have h1 := abs_integral_neg_inner_linear_sub_le hK₁ hαK₁ hK₂ hβK₂
          hR₁_pos hR₁ hR₂_pos hR₂ (M_seq (ns (φ k))) M_0 hσ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity))] at hk
        exact h1.trans_lt hk
      have hle_k : ∀ k, ∫ z, -⟪(M_seq (ns (φ k))).toEuclideanLin z.1, z.2⟫
            ∂(γ_seq (ns (φ k))).toMeasure ≤
          ∫ z, -⟪(M_seq (ns (φ k))).toEuclideanLin z.1, z.2⟫ ∂σ := fun k ↦
        EReal.coe_le_coe_iff.mp
          ((hT_opt (ns (φ k))).integral_eq ▸ MeasureTheory.realTransportInf_le hσ)
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hle_k)
    have hlim_eq : π_lim.toMeasure = TauCeti.graphPlan (S₀ ∘ L_0) α :=
      hpush_eq_graphS₀ π_lim.toMeasure hlim_opt
    have hprob_eq : π_lim = π₀ := Subtype.ext (hlim_eq.trans hπ₀_eq.symm)
    exact ⟨φ, hprob_eq ▸ hφ_tendsto⟩
  have hγ_map : Tendsto
      (fun k ↦ α_p.map fun x ↦ (x, T_seq k x))
      atTop (𝓝 (α_p.map fun x ↦ (x, T_0 x))) := by
    have h1 : (fun k ↦ α_p.map fun x ↦ (x, T_seq k x)) = γ_seq := by
      funext k
      exact Subtype.ext (TauCeti.toMeasure_map_prodMk_self (T_seq k) α_p)
    have h2 : α_p.map (fun x ↦ (x, T_0 x)) = π₀ :=
      Subtype.ext (TauCeti.toMeasure_map_prodMk_self T_0 α_p)
    rwa [h1, h2]
  have hmeas_tendsto : TendstoInMeasure α T_seq atTop T_0 :=
    TauCeti.tendstoInMeasure_of_tendsto_map_prodMk_self
      (fun k ↦ (hT_meas k).aemeasurable) hT0_meas.aemeasurable hγ_map
  have hT_ae_K₂ : ∀ k, ∀ᵐ x ∂α, T_seq k x ∈ K₂ := by
    intro k
    have hmap : α (T_seq k ⁻¹' K₂ᶜ) = 0 := by
      rw [← Measure.map_apply (hT_meas k) hK₂.measurableSet.compl, hT_law k, hβK₂]
    exact mem_ae_iff.mpr hmap
  have hT0_ae_K₂ : ∀ᵐ x ∂α, T_0 x ∈ K₂ := by
    have hmap : α (T_0 ⁻¹' K₂ᶜ) = 0 := by
      rw [← Measure.map_apply hT0_meas hK₂.measurableSet.compl, hT0_law, hβK₂]
    exact mem_ae_iff.mpr hmap
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := Real.sqrt (ε / 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
  have hmeas_δ : Tendsto (fun k ↦ α {x | δ ≤ dist (T_seq k x) (T_0 x)}) atTop (𝓝 0) :=
    (MeasureTheory.tendstoInMeasure_iff_dist.mp hmeas_tendsto) δ hδ_pos
  let M₂ : ℝ := (2 * R₂) ^ 2 + 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hreal_δ : Tendsto (fun k ↦ (α {x | δ ≤ dist (T_seq k x) (T_0 x)}).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_δ
  have hev_small : ∀ᶠ k in atTop,
      (α {x | δ ≤ dist (T_seq k x) (T_0 x)}).toReal < ε / (2 * M₂) :=
    (Metric.tendsto_nhds.mp hreal_δ (ε / (2 * M₂)) (by positivity)).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hk
      exact hk
  filter_upwards [hev_small] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  let S_bad : Set (EuclideanSpace ℝ (Fin dx)) := {x | δ ≤ dist (T_seq k x) (T_0 x)}
  have hS_meas : MeasurableSet S_bad :=
    measurableSet_le measurable_const ((hT_meas k).dist hT0_meas)
  have hint_sq : Integrable (fun x ↦ ‖T_seq k x - T_0 x‖ ^ 2) α := by
    refine (integrable_const M₂).mono'
      (((hT_meas k).sub hT0_meas).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hT_ae_K₂ k, hT0_ae_K₂] with x hx1 hx2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖T_seq k x - T_0 x‖ ≤ 2 * R₂ :=
      (norm_sub_le _ _).trans (by linarith [hR₂ _ hx1, hR₂ _ hx2])
    have hsq : ‖T_seq k x - T_0 x‖ ^ 2 ≤ (2 * R₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  have hbound_ind : Integrable (fun x ↦ ε / 2 + S_bad.indicator (fun _ ↦ M₂) x) α :=
    (integrable_const _).add ((integrable_const M₂).indicator hS_meas)
  have hmono : (∫ x, ‖T_seq k x - T_0 x‖ ^ 2 ∂α) ≤
      ∫ x, (ε / 2 + S_bad.indicator (fun _ ↦ M₂) x) ∂α := by
    refine integral_mono_ae hint_sq hbound_ind ?_
    filter_upwards [hT_ae_K₂ k, hT0_ae_K₂] with x hx1 hx2
    by_cases hxS : x ∈ S_bad
    · rw [Set.indicator_of_mem hxS]
      have hn : ‖T_seq k x - T_0 x‖ ≤ 2 * R₂ :=
        (norm_sub_le _ _).trans (by linarith [hR₂ _ hx1, hR₂ _ hx2])
      have hsq : ‖T_seq k x - T_0 x‖ ^ 2 ≤ (2 * R₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      linarith
    · rw [Set.indicator_of_notMem hxS, add_zero]
      have hd_lt : ‖T_seq k x - T_0 x‖ < δ := by simpa [S_bad, dist_eq_norm] using hxS
      have hsq : ‖T_seq k x - T_0 x‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd_lt.le 2
      rwa [Real.sq_sqrt (half_pos hε).le] at hsq
  have heval : ∫ x, (ε / 2 + S_bad.indicator (fun _ ↦ M₂) x) ∂α =
      ε / 2 + M₂ * α.real S_bad := by
    rw [integral_add (integrable_const _) ((integrable_const M₂).indicator hS_meas),
      integral_const, smul_eq_mul, integral_indicator hS_meas, integral_const, smul_eq_mul]
    simp [Measure.real_def]
    ring
  have hmul_lt : M₂ * α.real S_bad < ε / 2 := by
    change M₂ * (α S_bad).toReal < ε / 2
    calc
      M₂ * (α S_bad).toReal < M₂ * (ε / (2 * M₂)) := mul_lt_mul_of_pos_left hk hM₂_pos
      _ = ε / 2 := by field_simp [hM₂_pos.ne']
  linarith

/-- Extraction of a zero-temperature convergent minimizing subsequence `(π_{φ(k)}, M_{φ(k)}) →
(π₀, M₀)` solving the unregularized ($\varepsilon = 0$) linear cost-regularized optimal transport
problem under a continuous quadratic-coercive matrix regularizer `R`. -/
theorem exists_tendsto_subseq_linearCostRegularized_minimizer {dx dy : ℕ}
    (R : Matrix (Fin dy) (Fin dx) ℝ → ℝ) (hR_cont : Continuous R)
    (a b : ℝ) (ha : 0 < a)
    (hR_coerc : ∀ M : Matrix (Fin dy) (Fin dx) ℝ,
      a * PaperLib.Matrix.frobeniusNormSq M - b ≤ R M)
    {α : Measure (EuclideanSpace ℝ (Fin dx))} [IsProbabilityMeasure α]
    {K₁ : Set (EuclideanSpace ℝ (Fin dx))} (hK₁ : IsCompact K₁) (hαK₁ : α K₁ᶜ = 0)
    {β : Measure (EuclideanSpace ℝ (Fin dy))} [IsProbabilityMeasure β]
    {K₂ : Set (EuclideanSpace ℝ (Fin dy))} (hK₂ : IsCompact K₂) (hβK₂ : β K₂ᶜ = 0)
    (ε : ℕ → ℝ≥0) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (π_seq : ℕ → Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (M_seq : ℕ → Matrix (Fin dy) (Fin dx) ℝ)
    (hπ_coup : ∀ k, TauCeti.IsCoupling (π_seq k) α β)
    (hmin_k : ∀ k, ∀ σ, TauCeti.IsCoupling σ α β → ∀ M : Matrix (Fin dy) (Fin dx) ℝ,
      ((∫ z, -⟪(M_seq k).toEuclideanLin z.1, z.2⟫ ∂(π_seq k) + R (M_seq k) : ℝ) : EReal) +
        (((ε k : ℝ≥0∞) * InformationTheory.klDiv (π_seq k) (α.prod β) : ℝ≥0∞) : EReal) ≤
      ((∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ + R M : ℝ) : EReal) +
        (((ε k : ℝ≥0∞) * InformationTheory.klDiv σ (α.prod β) : ℝ≥0∞) : EReal)) :
    ∃ (π₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
      (M₀ : Matrix (Fin dy) (Fin dx) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      TauCeti.IsCoupling π₀.toMeasure α β ∧
      Tendsto (M_seq ∘ φ) atTop (𝓝 M₀) ∧
      Tendsto (fun k ↦ @Measure.toProbabilityMeasure _ _ (π_seq (φ k))
        (hπ_coup (φ k)).isProbabilityMeasure) atTop (𝓝 π₀) ∧
      (∀ σ, TauCeti.IsCoupling σ α β → ∀ M : Matrix (Fin dy) (Fin dx) ℝ,
        ∫ z, -⟪M₀.toEuclideanLin z.1, z.2⟫ ∂π₀.toMeasure + R M₀ ≤
          ∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ + R M) := by
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hK₁.isBounded.exists_pos_norm_le
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := hK₂.isBounded.exists_pos_norm_le
  have hsup_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
      TauCeti.IsCoupling γ α β → ∀ᵐ z ∂γ, z ∈ K₁ ×ˢ K₂ := by
    intro γ hγ
    have h1 : ∀ᵐ z ∂γ, z.1 ∈ K₁ := ae_of_ae_map measurable_fst.aemeasurable
      (by rw [← Measure.fst, hγ.fst_eq]; exact mem_ae_iff.mpr hαK₁)
    have h2 : ∀ᵐ z ∂γ, z.2 ∈ K₂ := ae_of_ae_map measurable_snd.aemeasurable
      (by rw [← Measure.snd, hγ.snd_eq]; exact mem_ae_iff.mpr hβK₂)
    exact h1.and h2
  have hc_abs_le : ∀ (M : Matrix (Fin dy) (Fin dx) ℝ)
      (γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
      TauCeti.IsCoupling γ α β →
      |∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂γ| ≤
        (∑ i : Fin dy, ∑ j : Fin dx, |M i j|) * (R₂ * R₁) := by
    intro M γ hγ
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hint := integrable_neg_inner_linear hK₁ hαK₁ hK₂ hβK₂ M hγ
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂γ‖
          ≤ ∫ z, ‖-⟪M.toEuclideanLin z.1, z.2⟫‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (∑ i : Fin dy, ∑ j : Fin dx, |M i j|) * (R₂ * R₁) ∂γ := by
        refine integral_mono_ae hint.norm (integrable_const _) ?_
        filter_upwards [hsup_eq γ hγ] with ⟨x, y⟩ ⟨hx, hy⟩
        rw [Real.norm_eq_abs]
        exact linear_inner_abs_le_sum hR₁_pos.le hR₂_pos.le M (hR₁ x hx) (hR₂ y hy)
      _ = (∑ i : Fin dy, ∑ j : Fin dx, |M i j|) * (R₂ * R₁) := by simp
  have hMk_unif : ∀ k, ∫ z, -⟪(M_seq k).toEuclideanLin z.1, z.2⟫ ∂(π_seq k) + R (M_seq k) ≤
      R 0 := by
    intro k
    have hcomp := hmin_k k (α.prod β) (TauCeti.isCoupling_prod α β) 0
    have hkl0 : InformationTheory.klDiv (α.prod β) (α.prod β) = 0 :=
      InformationTheory.klDiv_self _
    have hcost0 : ∫ z, -⟪(0 : Matrix (Fin dy) (Fin dx) ℝ).toEuclideanLin z.1, z.2⟫
        ∂(α.prod β) = 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin]
    rw [hkl0, hcost0, zero_add, mul_zero, EReal.coe_ennreal_zero, add_zero] at hcomp
    have hnn : (0 : EReal) ≤
        (((ε k : ℝ≥0∞) * InformationTheory.klDiv (π_seq k) (α.prod β) : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_nonneg _
    have hle1 : ((∫ z, -⟪(M_seq k).toEuclideanLin z.1, z.2⟫ ∂(π_seq k) + R (M_seq k) : ℝ) :
        EReal) ≤ (R 0 : EReal) :=
      (le_add_of_nonneg_right hnn).trans hcomp
    exact EReal.coe_le_coe_iff.mp hle1
  let B_entry : ℝ := Real.sqrt
    (max 0 ((2 / a) * (R 0 + b + (dy * dx : ℝ) * (R₂ * R₁) ^ 2 / (2 * a))))
  have hMk_bound : ∀ k i j, |M_seq k i j| ≤ B_entry := by
    intro k i j
    let c := R₂ * R₁
    have hquad_entry : ∀ t : ℝ, (a / 2) * t ^ 2 - c ^ 2 / (2 * a) ≤ a * t ^ 2 - c * |t| := by
      intro t
      have hsq : 0 ≤ (a / 2) * (|t| - c / a) ^ 2 := by positivity
      have heq : (a / 2) * (|t| - c / a) ^ 2 =
          (a / 2) * t ^ 2 - c * |t| + c ^ 2 / (2 * a) := by
        rw [sub_sq, sq_abs]
        field_simp [ha.ne']
      linarith
    have hsum_ineq :
        (a / 2) * (∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2) -
            (dy * dx : ℝ) * c ^ 2 / (2 * a) - b ≤
          ∫ z, -⟪(M_seq k).toEuclideanLin z.1, z.2⟫ ∂(π_seq k) + R (M_seq k) := by
      have h1 := hc_abs_le (M_seq k) (π_seq k) (hπ_coup k)
      have h2 := hR_coerc (M_seq k)
      simp only [PaperLib.Matrix.frobeniusNormSq_apply, Real.norm_eq_abs, sq_abs] at h2
      have hsum_q :
          (a / 2) * (∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2) -
              (dy * dx : ℝ) * c ^ 2 / (2 * a) ≤
            a * (∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2) -
              (∑ i' : Fin dy, ∑ j' : Fin dx, |M_seq k i' j'|) * c := by
        have hconst : (dy * dx : ℝ) * c ^ 2 / (2 * a) =
            ∑ _i' : Fin dy, ∑ _j' : Fin dx, c ^ 2 / (2 * a) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
        rw [hconst, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i' _ ↦ ?_
        have hrow := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin dx)))
          fun j' _ ↦ hquad_entry (M_seq k i' j')
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, mul_comm c _] at hrow
        exact hrow
      have hmin_ip : -((∑ i' : Fin dy, ∑ j' : Fin dx, |M_seq k i' j'|) * c) ≤
          ∫ z, -⟪(M_seq k).toEuclideanLin z.1, z.2⟫ ∂(π_seq k) := (abs_le.mp h1).1
      linarith
    have hterm_le : M_seq k i j ^ 2 ≤
        ∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2 := by
      refine Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin dx, M_seq k i' j' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i) |>.trans' ?_
      exact Finset.single_le_sum (f := fun j' ↦ M_seq k i j' ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hsq_le : M_seq k i j ^ 2 ≤
        max 0 ((2 / a) * (R 0 + b + (dy * dx : ℝ) * c ^ 2 / (2 * a))) := by
      refine le_max_of_le_right ?_
      have htot := hsum_ineq.trans (hMk_unif k)
      have ha2 : 0 < a / 2 := half_pos ha
      have hsum_le : ∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2 ≤
          (2 / a) * (R 0 + b + (dy * dx : ℝ) * c ^ 2 / (2 * a)) := by
        have hmul : (a / 2) * (∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2) ≤
            R 0 + b + (dy * dx : ℝ) * c ^ 2 / (2 * a) := by linarith
        calc
          ∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2
              = (2 / a) * ((a / 2) * (∑ i' : Fin dy, ∑ j' : Fin dx, M_seq k i' j' ^ 2)) := by
            field_simp [ha.ne']
          _ ≤ (2 / a) * (R 0 + b + (dy * dx : ℝ) * c ^ 2 / (2 * a)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      exact hterm_le.trans hsum_le
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  let K_mat : Set (Fin dy → Fin dx → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B_entry) B_entry
  have hK_mat_compact : IsCompact K_mat :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hM_mem : ∀ k, (M_seq k : Fin dy → Fin dx → ℝ) ∈ K_mat :=
    fun k i _ j _ ↦ abs_le.mp (hMk_bound k i j)
  obtain ⟨M₀, _, ψ, hψ_mono, hM_ψ⟩ := hK_mat_compact.tendsto_subseq hM_mem
  let α_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx)) := ⟨α, inferInstance⟩
  let β_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin dy)) := ⟨β, inferInstance⟩
  have hK_coup : IsCompact
      {π : ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) |
        TauCeti.IsCoupling π.toMeasure α β} :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace α_p β_p
  let π_sub : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    fun k ↦ @Measure.toProbabilityMeasure _ _ (π_seq (ψ k)) (hπ_coup (ψ k)).isProbabilityMeasure
  obtain ⟨π₀, hπ₀_coup, χ, hχ_mono, hπ_χ⟩ :=
    hK_coup.tendsto_subseq (x := π_sub) fun k ↦ hπ_coup (ψ k)
  let M₀_mat : Matrix (Fin dy) (Fin dx) ℝ := M₀
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_mono : StrictMono φ := hψ_mono.comp hχ_mono
  have hM_φ : Tendsto (M_seq ∘ φ) atTop (𝓝 M₀_mat) :=
    hM_ψ.comp hχ_mono.tendsto_atTop
  refine ⟨π₀, M₀_mat, φ, hφ_mono, hπ₀_coup, hM_φ, hπ_χ, fun σ hσ M ↦ ?_⟩
  let f_real : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun z ↦ -⟪M.toEuclideanLin z.1, z.2⟫
  have hf_cont : Continuous f_real :=
    (((LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).comp
      continuous_fst).inner continuous_snd).neg
  have hsub_le : ∀ η : ℝ, 0 < η →
      ∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂π₀.toMeasure + R M₀_mat ≤
        ∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ + R M + η := by
    intro η hη
    obtain ⟨σ_η, hσ_η_coup, hσ_η_kl, hσ_η_le⟩ :=
      exists_isCoupling_klDiv_ne_top_integral_le hK₁ hαK₁ hK₂ hβK₂ hσ hf_cont hη
    let K_kl : ℝ := (InformationTheory.klDiv σ_η (α.prod β)).toReal
    have hkl_coe : InformationTheory.klDiv σ_η (α.prod β) = ENNReal.ofReal K_kl :=
      (ENNReal.ofReal_toReal hσ_η_kl).symm
    have hev_k : ∀ k,
        ∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)) + R (M_seq (φ k)) ≤
          ∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ_η + R M +
            (ε (φ k) : ℝ) * K_kl := by
      intro k
      have hk := hmin_k (φ k) σ_η hσ_η_coup M
      have hnn : (0 : EReal) ≤
          (((ε (φ k) : ℝ≥0∞) * InformationTheory.klDiv (π_seq (φ k)) (α.prod β) : ℝ≥0∞) :
            EReal) := EReal.coe_ennreal_nonneg _
      have hrhs_eq :
          (((ε (φ k) : ℝ≥0∞) * InformationTheory.klDiv σ_η (α.prod β) : ℝ≥0∞) : EReal) =
            (((ε (φ k) : ℝ) * K_kl : ℝ) : EReal) := by
        have hmul : ENNReal.ofReal ((ε (φ k) : ℝ) * K_kl) =
            (ε (φ k) : ℝ≥0∞) * InformationTheory.klDiv σ_η (α.prod β) := by
          rw [hkl_coe, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_mul (NNReal.coe_nonneg _)
        rw [← hmul, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg)]
      have hle_ereal :
          ((∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)) +
              R (M_seq (φ k)) : ℝ) : EReal) ≤
            ((∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ_η + R M + (ε (φ k) : ℝ) * K_kl : ℝ) :
              EReal) := by
        calc
          ((∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)) +
              R (M_seq (φ k)) : ℝ) : EReal)
              ≤ _ + (((ε (φ k) : ℝ≥0∞) * InformationTheory.klDiv (π_seq (φ k)) (α.prod β) :
                  ℝ≥0∞) : EReal) := le_add_of_nonneg_right hnn
          _ ≤ _ + (((ε (φ k) : ℝ≥0∞) * InformationTheory.klDiv σ_η (α.prod β) : ℝ≥0∞) :
                EReal) := hk
          _ = ((∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ_η + R M + (ε (φ k) : ℝ) * K_kl : ℝ) :
                EReal) := by
            rw [hrhs_eq, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mp hle_ereal
    have hrhs_tendsto : Tendsto (fun k ↦
        ∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ_η + R M + (ε (φ k) : ℝ) * K_kl)
        atTop (𝓝 (∫ z, -⟪M.toEuclideanLin z.1, z.2⟫ ∂σ_η + R M)) := by
      have hε_real : Tendsto (fun k ↦ (ε (φ k) : ℝ)) atTop (𝓝 0) :=
        (NNReal.continuous_coe.continuousAt.tendsto.comp
          (hε_tendsto.comp hφ_mono.tendsto_atTop))
      simpa using tendsto_const_nhds.add (hε_real.mul_const K_kl)
    have hlhs_tendsto : Tendsto (fun k ↦
        ∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)) + R (M_seq (φ k)))
        atTop (𝓝 (∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂π₀.toMeasure + R M₀_mat)) := by
      have hR_lim : Tendsto (fun k ↦ R (M_seq (φ k))) atTop (𝓝 (R M₀_mat)) :=
        hR_cont.continuousAt.tendsto.comp hM_φ
      let B₀ : ℝ := (∑ i : Fin dy, ∑ j : Fin dx, |M₀_mat i j|) * (R₂ * R₁)
      have hB₀_nn : 0 ≤ B₀ := mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      have hL0_cont : Continuous
          (M₀_mat.toEuclideanLin : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)) :=
        LinearMap.continuous_of_finiteDimensional M₀_mat.toEuclideanLin
      let c₀_bc : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun z ↦ max (-B₀) (min (-⟪M₀_mat.toEuclideanLin z.1, z.2⟫) B₀),
            continuous_const.max
              ((Continuous.inner (𝕜 := ℝ) (hL0_cont.comp continuous_fst) continuous_snd).neg.min
                continuous_const)⟩
          (2 * B₀) fun z y ↦ by
            have hz : max (-B₀) (min (-⟪M₀_mat.toEuclideanLin z.1, z.2⟫) B₀) ∈ Set.Icc (-B₀) B₀ :=
              ⟨le_max_left _ _, max_le (by linarith [hB₀_nn]) (min_le_right _ _)⟩
            have hy : max (-B₀) (min (-⟪M₀_mat.toEuclideanLin y.1, y.2⟫) B₀) ∈ Set.Icc (-B₀) B₀ :=
              ⟨le_max_left _ _, max_le (by linarith [hB₀_nn]) (min_le_right _ _)⟩
            change dist (max (-B₀) (min (-⟪M₀_mat.toEuclideanLin z.1, z.2⟫) B₀))
              (max (-B₀) (min (-⟪M₀_mat.toEuclideanLin y.1, y.2⟫) B₀)) ≤ 2 * B₀
            rw [Real.dist_eq, abs_le]
            constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
      have hc₀_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
          TauCeti.IsCoupling γ α β →
          ∫ z, c₀_bc z ∂γ = ∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂γ := by
        intro γ hγ
        refine integral_congr_ae ?_
        filter_upwards [hsup_eq γ hγ] with ⟨x, y⟩ ⟨hx, hy⟩
        have hab : |-⟪M₀_mat.toEuclideanLin x, y⟫| ≤ B₀ :=
          linear_inner_abs_le_sum hR₁_pos.le hR₂_pos.le M₀_mat (hR₁ x hx) (hR₂ y hy)
        obtain ⟨h1, h2⟩ := abs_le.mp hab
        simp [c₀_bc, min_eq_left h2, max_eq_right h1]
      have hc₀_lim : Tendsto (fun k ↦ ∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)))
          atTop (𝓝 (∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂π₀.toMeasure)) := by
        have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ_χ) c₀_bc
        rw [hc₀_eq _ hπ₀_coup] at ht
        have heq_f : (fun k ↦ ∫ z, c₀_bc z ∂(π_sub (χ k) :
            Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))) =
            (fun k ↦ ∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k))) := by
          funext k
          simpa [π_sub, φ] using hc₀_eq _ (hπ_coup (φ k))
        exact heq_f ▸ ht
      have hdiff_lim : Tendsto (fun k ↦
          ∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)) -
            ∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k))) atTop (𝓝 0) := by
        have hM_sub : Tendsto (fun k ↦
            (∑ i : Fin dy, ∑ j : Fin dx, |M_seq (φ k) i j - M₀_mat i j|) * (R₂ * R₁))
            atTop (𝓝 0) := by
          have hsum0 : Tendsto (fun k ↦ ∑ i : Fin dy, ∑ j : Fin dx,
              |M_seq (φ k) i j - M₀_mat i j|) atTop (𝓝 0) := by
            refine tendsto_sum_zero_of_forall Finset.univ _ fun i _ ↦
              tendsto_sum_zero_of_forall Finset.univ _ fun j _ ↦ ?_
            have hij : Tendsto (fun k ↦ M_seq (φ k) i j) atTop (𝓝 (M₀_mat i j)) :=
              (continuous_apply_apply i j).continuousAt.tendsto.comp hM_φ
            simpa using (hij.sub (tendsto_const_nhds (x := M₀_mat i j))).abs
          simpa using hsum0.mul_const (R₂ * R₁)
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [Metric.tendsto_nhds.mp hM_sub δ hδ] with k hk
        rw [Real.dist_eq, sub_zero]
        have hcost_k := abs_integral_neg_inner_linear_sub_le hK₁ hαK₁ hK₂ hβK₂
          hR₁_pos hR₁ hR₂_pos hR₂ (M_seq (φ k)) M₀_mat (hπ_coup (φ k))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity))] at hk
        exact hcost_k.trans_lt hk
      have hcost_lim : Tendsto (fun k ↦
          ∫ z, -⟪(M_seq (φ k)).toEuclideanLin z.1, z.2⟫ ∂(π_seq (φ k)))
          atTop (𝓝 (∫ z, -⟪M₀_mat.toEuclideanLin z.1, z.2⟫ ∂π₀.toMeasure)) := by
        simpa [sub_add_cancel] using hdiff_lim.add hc₀_lim
      exact hcost_lim.add hR_lim
    have hlim_le := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hev_k)
    linarith
  exact le_of_forall_pos_le_add fun η hη ↦ hsub_le η hη

end LinearOptimalTransport

end MeasureTheory
