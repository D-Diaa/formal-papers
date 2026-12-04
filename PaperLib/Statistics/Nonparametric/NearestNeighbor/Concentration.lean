module

public import PaperLib.Statistics.Nonparametric.NearestNeighbor.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.SubGaussian

/-!
# Variance and Bias Concentration for $k$-Nearest Neighbor Regression

Non-asymptotic concentration inequalities and conditional expectation / Besicovitch differentiation
bridges for finite-sample $k$-nearest neighbor ($k$-NN) regression on `EuclideanSpace ℝ (Fin p)`
with bounded responses under arbitrary Borel covariate distributions $P_X$ (allowing atoms,
singular supports, and arbitrary Euclidean dimension), following Stone (1977) and Devroye (1981):

- Conditional expectation version characterization via `ProbabilityTheory.condDistrib`, including
  Borel measurability, preimage set-integral identity, and almost-everywhere boundedness.
- Besicovitch closed-ball Lebesgue differentiation on `EuclideanSpace ℝ (Fin p)` for arbitrary
  finite Borel measures $P_X$.
- Non-asymptotic conditional Hoeffding sub-Gaussian tail bounds for the $k$-NN variance term
  $V_n(x) = \sum_{i=0}^{n-1} W_{k_n, i}(X_{<n}; x)(Y_i - m(X_i))$ via kernel disintegration of
  product laws, yielding both $L^1(\mu)$ convergence when $k_n \to \infty$ and $\mu$-almost sure
  convergence when $k_n / \log n \to \infty$.
- Non-asymptotic exponential tail bounds for the $k$-NN bias sum at closed-ball Besicovitch
  Lebesgue points via auxiliary uniform $[0, 1]$ tie-breaking coupling and exact sphere-splitting
  quantile neighborhoods.

## Main declarations

- `ProbabilityTheory.measurable_integral_condDistrib_id`,
  `ProbabilityTheory.setIntegral_preimage_eq_setIntegral_condDistrib`,
  `ProbabilityTheory.ae_abs_integral_condDistrib_le`: conditional expectation bridges via
  `condDistrib`.
- `ProbabilityTheory.ae_tendsto_setAverage_closedBall_norm_sub`: closed-ball Besicovitch Lebesgue
  differentiation on `EuclideanSpace ℝ (Fin p)` for arbitrary finite Borel measures.
- `ProbabilityTheory.measureReal_knnVarianceTerm_ge_le`,
  `ProbabilityTheory.tendsto_l1_knnVarianceTerm`,
  `ProbabilityTheory.ae_tendsto_knnVarianceTerm`: conditional sub-Gaussian tail bound and $L^1$ /
  almost sure convergence of the $k$-NN variance term.
- `ProbabilityTheory.measureReal_knnBiasSum_ge_le`: uniform tie-breaking coupling and
  sphere-splitting exponential concentration bound for the $k$-NN bias sum.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Conditional Expectation Bridges and Closed-Ball Besicovitch Differentiation -/

section CondDistribAndBesicovitch

/-- Borel measurability of the conditional mean $x \mapsto \int y\,\mathrm{d}\kappa(x)(y)$
associated with `condDistrib Y₀ X₀ μ`. -/
theorem measurable_integral_condDistrib_id {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (Y₀ : Ω → ℝ) (X₀ : Ω → 𝒳) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Measurable (fun x : 𝒳 ↦ ∫ y, y ∂condDistrib Y₀ X₀ μ x) :=
  (StronglyMeasurable.integral_condDistrib (Y := Y₀) (X := X₀) (μ := μ)
    (f := fun p : 𝒳 × ℝ ↦ p.2) measurable_snd.stronglyMeasurable).measurable

/-- Preimage set-integral identity for `condDistrib Y₀ X₀ μ`: for every measurable set
$s \subseteq \mathcal{X}$, $\int_{X_0^{-1}(s)} Y_0\,\mathrm{d}\mu =
\int_s \bigl(\int y\,\mathrm{d}\mathrm{condDistrib}(Y_0, X_0, \mu)(x)\bigr)\,
\mathrm{d}(\mu \circ X_0^{-1})$. -/
theorem setIntegral_preimage_eq_setIntegral_condDistrib {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ] {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Integrable Y₀ μ) {s : Set 𝒳} (hs : MeasurableSet s) :
    ∫ ω in X₀ ⁻¹' s, Y₀ ω ∂μ =
      ∫ x in s, (∫ y, y ∂condDistrib Y₀ X₀ μ x) ∂(μ.map X₀) := by
  have hcomp : (μ.map X₀) ⊗ₘ condDistrib Y₀ X₀ μ = μ.map (fun ω ↦ (X₀ ω, Y₀ ω)) :=
    compProd_map_condDistrib hX₀.aemeasurable hY₀.1.aemeasurable
  have hf_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2) ((μ.map X₀) ⊗ₘ condDistrib Y₀ X₀ μ) := by
    rw [hcomp, integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX₀.aemeasurable.prodMk hY₀.1.aemeasurable)]
    exact hY₀
  have h1 := Measure.setIntegral_compProd hs MeasurableSet.univ hf_int.integrableOn
  simp only [Measure.restrict_univ] at h1
  rw [← h1, hcomp, setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
    (hX₀.aemeasurable.prodMk hY₀.1.aemeasurable)]
  have hpre : (fun ω ↦ (X₀ ω, Y₀ ω)) ⁻¹' (s ×ˢ univ) = X₀ ⁻¹' s := by
    ext ω; simp
  rw [hpre]

private lemma ae_ae_abs_le_condDistrib {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ} {γ : ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (hY_bdd : ∀ᵐ ω ∂μ, |Y₀ ω| ≤ γ) :
    ∀ᵐ x ∂(μ.map X₀), ∀ᵐ y ∂condDistrib Y₀ X₀ μ x, |y| ≤ γ := by
  let B : Set (𝒳 × ℝ) := {p | γ < |p.2|}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
  have hcomp : (μ.map X₀) ⊗ₘ condDistrib Y₀ X₀ μ = μ.map (fun ω ↦ (X₀ ω, Y₀ ω)) :=
    compProd_map_condDistrib hX₀.aemeasurable hY₀.aemeasurable
  have hzero : ((μ.map X₀) ⊗ₘ condDistrib Y₀ X₀ μ) B = 0 := by
    rw [hcomp, Measure.map_apply (hX₀.prodMk hY₀) hB_meas]
    have hsub : (fun ω ↦ (X₀ ω, Y₀ ω)) ⁻¹' B = {ω | ¬ |Y₀ ω| ≤ γ} := by
      ext ω; simp [B, not_le]
    rw [hsub]
    exact hY_bdd
  rw [Measure.compProd_apply hB_meas,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB_meas)] at hzero
  filter_upwards [hzero] with x hx
  rw [ae_iff]
  simpa [B, not_le] using hx

/-- If $|Y_0| \le \gamma$ holds $\mu$-almost everywhere ($\gamma \ge 0$), then the conditional mean
$x \mapsto \int y\,\mathrm{d}\mathrm{condDistrib}(Y_0, X_0, \mu)(x)$ is bounded in absolute value
by $\gamma$ for $(\mu \circ X_0^{-1})$-almost every $x$. -/
theorem ae_abs_integral_condDistrib_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ} {γ : ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (hY_bdd : ∀ᵐ ω ∂μ, |Y₀ ω| ≤ γ) :
    ∀ᵐ x ∂(μ.map X₀), |∫ y, y ∂condDistrib Y₀ X₀ μ x| ≤ γ := by
  filter_upwards [ae_ae_abs_le_condDistrib hX₀ hY₀ hY_bdd] with x hx
  calc |∫ y, y ∂condDistrib Y₀ X₀ μ x|
      ≤ ∫ y, |y| ∂condDistrib Y₀ X₀ μ x := abs_integral_le_integral_abs
    _ ≤ ∫ _y, γ ∂condDistrib Y₀ X₀ μ x := by
          refine integral_mono_ae ?_ (integrable_const γ) hx
          refine (integrable_const γ).mono' aemeasurable_id.norm.aestronglyMeasurable ?_
          filter_upwards [hx] with y hy
          simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg y)] using hy
    _ = γ := by simp

private lemma ae_integral_condDistrib_eq_of_setIntegral {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ] {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {m : 𝒳 → ℝ} (hX₀ : Measurable X₀) (hY₀ : Integrable Y₀ μ)
    (hm_int : Integrable m (μ.map X₀))
    (hm_cond : ∀ s, MeasurableSet s → ∫ ω in X₀ ⁻¹' s, Y₀ ω ∂μ = ∫ x in s, m x ∂(μ.map X₀)) :
    (fun x ↦ ∫ y, y ∂condDistrib Y₀ X₀ μ x) =ᵐ[μ.map X₀] m := by
  have hc_int : Integrable (fun x ↦ ∫ y, y ∂condDistrib Y₀ X₀ μ x) (μ.map X₀) := by
    refine Integrable.integral_condDistrib_map (f := fun p : 𝒳 × ℝ ↦ p.2)
      hX₀.aemeasurable hY₀.1.aemeasurable ?_
    rwa [integrable_map_measure measurable_snd.aestronglyMeasurable
      (hX₀.aemeasurable.prodMk hY₀.1.aemeasurable)]
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hc_int hm_int fun s hs _ ↦ ?_
  rw [← setIntegral_preimage_eq_setIntegral_condDistrib hX₀ hY₀ hs, hm_cond s hs]

/-- **Closed-ball Besicovitch Lebesgue differentiation** on `EuclideanSpace ℝ (Fin p)`: for every
finite Borel measure $P_X$ and locally integrable $m : \mathbb{R}^p \to E$, for $P_X$-almost every
$x$, the closed-ball average $\mathrm{avg}_{\overline{B}(x, r)} \|m(u) - m(x)\|$ tends to $0$
as $r \downarrow 0$. -/
theorem ae_tendsto_setAverage_closedBall_norm_sub {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsFiniteMeasure P_X]
    {E : Type*} [NormedAddCommGroup E] {m : EuclideanSpace ℝ (Fin p) → E}
    (hm : LocallyIntegrable m P_X) :
    ∀ᵐ x ∂P_X,
      Tendsto (fun r ↦ ⨍ u in closedBall x r, ‖m u - m x‖ ∂P_X) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily P_X).ae_tendsto_average_norm_sub hm] with x hx
  exact hx.comp (Besicovitch.tendsto_filterAt P_X x)

end CondDistribAndBesicovitch

/-! ### 2. Product-Kernel Disintegration and Sub-Gaussian Variance Concentration -/

section VarianceConcentration

private noncomputable def kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : (n : ℕ) → Kernel (Fin n → α) (Fin n → β)
  | 0 => Kernel.const (Fin 0 → α) (Measure.pi fun i : Fin 0 ↦ κ (Fin.elim0 i))
  | n + 1 =>
      let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      let eY := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm
      (((κ.comap Prod.fst measurable_fst) ×ₖ
        ((kernelPiFin κ n).comap Prod.snd measurable_snd)).comap eX eX.measurable).map eY

private lemma isMarkovKernel_kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ n : ℕ, IsMarkovKernel (kernelPiFin κ n)
  | 0 => by dsimp [kernelPiFin]; infer_instance
  | n + 1 => by
      have := isMarkovKernel_kernelPiFin κ n
      dsimp only [kernelPiFin]
      exact Kernel.IsMarkovKernel.map _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm.measurable

private lemma kernelPiFin_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ (n : ℕ) (x_vec : Fin n → α),
      kernelPiFin κ n x_vec = Measure.pi (fun i : Fin n ↦ κ (x_vec i))
  | 0, x_vec => by
      simp only [kernelPiFin, Kernel.const_apply]
      congr 1; ext i; exact i.elim0
  | n + 1, x_vec => by
      have := isMarkovKernel_kernelPiFin κ n
      let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      let eY := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm
      dsimp only [kernelPiFin]
      rw [Kernel.map_apply _ eY.measurable, Kernel.comap_apply, Kernel.prod_apply,
        Kernel.comap_apply, Kernel.comap_apply, kernelPiFin_apply κ n]
      have heX0 : (eX x_vec).1 = x_vec 0 := rfl
      have heX_tail : (eX x_vec).2 = fun j : Fin n ↦ x_vec (Fin.succAbove 0 j) := rfl
      rw [heX0, heX_tail]
      exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ (x_vec i)) 0).symm.map_eq

private lemma lintegral_pi_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ (n : ℕ) {H : (Fin n → α × β) → ℝ≥0∞}, Measurable H →
      ∫⁻ z, H z ∂(Measure.pi fun _ : Fin n ↦ P ⊗ₘ κ) =
        ∫⁻ x_vec, (∫⁻ y_vec, H (fun i ↦ (x_vec i, y_vec i))
          ∂(Measure.pi fun i : Fin n ↦ κ (x_vec i))) ∂(Measure.pi fun _ : Fin n ↦ P)
  | 0, H, _ => by
      have hconstZ : ∀ z : Fin 0 → α × β, H z = H Fin.elim0 := fun z ↦
        congrArg H (Subsingleton.elim z Fin.elim0)
      simp_rw [hconstZ]
      simp only [lintegral_const, measure_univ, mul_one]
  | n + 1, H, hH => by
      have := isMarkovKernel_kernelPiFin κ n
      have := isMarkovKernel_kernelPiFin κ (n + 1)
      let eZ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × β) 0).symm
      let eX := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
      let eY := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm
      have hmpZ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P ⊗ₘ κ) 0).symm
      have hmpX := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).symm
      rw [← hmpZ.lintegral_comp_emb eZ.measurableEmbedding H]
      rw [lintegral_prod (fun a ↦ H (eZ a)) (hH.comp eZ.measurable).aemeasurable]
      have hstep1 : ∀ xy₀ : α × β,
          ∫⁻ z_tail, H (eZ (xy₀, z_tail)) ∂(Measure.pi fun _ : Fin n ↦ P ⊗ₘ κ) =
            ∫⁻ x_tail, (∫⁻ y_tail, H (eZ (xy₀, fun i ↦ (x_tail i, y_tail i)))
              ∂kernelPiFin κ n x_tail) ∂(Measure.pi fun _ : Fin n ↦ P) := fun xy₀ ↦ by
        rw [lintegral_pi_compProd P κ n (H := fun z_tail ↦ H (eZ (xy₀, z_tail)))
          (hH.comp (eZ.measurable.comp (measurable_const.prodMk measurable_id)))]
        refine lintegral_congr fun x_tail ↦ ?_
        rw [kernelPiFin_apply]
      simp_rw [hstep1]
      let Φ : (α × β) → (Fin n → α) → ℝ≥0∞ := fun xy₀ x_tail ↦
        ∫⁻ y_tail, H (eZ (xy₀, fun i ↦ (x_tail i, y_tail i))) ∂kernelPiFin κ n x_tail
      have hΦ_meas : Measurable (Function.uncurry Φ) := by
        let η : Kernel ((α × β) × (Fin n → α)) (Fin n → β) :=
          (kernelPiFin κ n).comap Prod.snd measurable_snd
        change Measurable (fun p : (α × β) × (Fin n → α) ↦
          ∫⁻ y_tail, H (eZ (p.1, fun i ↦ (p.2 i, y_tail i))) ∂η p)
        refine Measurable.lintegral_kernel_prod_right ?_
        refine hH.comp (eZ.measurable.comp ?_)
        refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
        exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      have hmeas_xy₀ : Measurable (fun xy₀ : α × β ↦
          ∫⁻ x_tail, Φ xy₀ x_tail ∂(Measure.pi fun _ : Fin n ↦ P)) :=
        hΦ_meas.lintegral_prod_right'
      rw [Measure.lintegral_compProd hmeas_xy₀]
      let Ψ : (Fin (n + 1) → α) → ℝ≥0∞ := fun x_vec ↦
        ∫⁻ y_vec, H (fun i ↦ (x_vec i, y_vec i)) ∂kernelPiFin κ (n + 1) x_vec
      have hΨ_meas : Measurable Ψ := by
        refine Measurable.lintegral_kernel_prod_right ?_
        refine hH.comp (measurable_pi_iff.mpr fun j ↦ ?_)
        exact ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      have hrhs : ∫⁻ x_vec, (∫⁻ y_vec, H (fun i ↦ (x_vec i, y_vec i))
            ∂(Measure.pi fun i : Fin (n + 1) ↦ κ (x_vec i))) ∂(Measure.pi fun _ ↦ P) =
          ∫⁻ x₀, (∫⁻ x_tail, Ψ (eX (x₀, x_tail)) ∂(Measure.pi fun _ : Fin n ↦ P)) ∂P := by
        calc _ = ∫⁻ x_vec, Ψ x_vec ∂(Measure.pi fun _ ↦ P) := by
                refine lintegral_congr fun x_vec ↦ ?_
                dsimp [Ψ]; rw [kernelPiFin_apply]
          _ = ∫⁻ p, Ψ (eX p) ∂(P.prod (Measure.pi fun _ : Fin n ↦ P)) :=
                (hmpX.lintegral_comp_emb eX.measurableEmbedding Ψ).symm
          _ = _ := lintegral_prod (fun p ↦ Ψ (eX p)) (hΨ_meas.comp eX.measurable).aemeasurable
      rw [hrhs]
      refine lintegral_congr fun x₀ ↦ ?_
      have hswap : ∫⁻ y₀, (∫⁻ x_tail, Φ (x₀, y₀) x_tail ∂(Measure.pi fun _ : Fin n ↦ P)) ∂κ x₀ =
          ∫⁻ x_tail, (∫⁻ y₀, Φ (x₀, y₀) x_tail ∂κ x₀) ∂(Measure.pi fun _ : Fin n ↦ P) := by
        refine lintegral_lintegral_swap ?_
        exact (hΦ_meas.comp (((measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)).aemeasurable
      rw [hswap]
      refine lintegral_congr fun x_tail ↦ ?_
      have hmpY := (measurePreserving_piFinSuccAbove
        (fun j : Fin (n + 1) ↦ κ (eX (x₀, x_tail) j)) 0).symm
      have heX0 : κ (eX (x₀, x_tail) 0) = κ x₀ := by simp [eX]
      have heX_succ : (fun j : Fin n ↦ κ (eX (x₀, x_tail) (Fin.succAbove 0 j))) =
          fun j : Fin n ↦ κ (x_tail j) := by
        ext j; simp [eX]
      dsimp only [Φ, Ψ]
      simp_rw [kernelPiFin_apply]
      have hprod_meas : AEMeasurable
          (fun p_y : β × (Fin n → β) ↦ H (eZ ((x₀, p_y.1), fun i ↦ (x_tail i, p_y.2 i))))
          ((κ (eX (x₀, x_tail) 0)).prod
            (Measure.pi fun j : Fin n ↦ κ (eX (x₀, x_tail) (Fin.succAbove 0 j)))) := by
        refine (hH.comp (eZ.measurable.comp ?_)).aemeasurable
        refine (measurable_const.prodMk measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
        exact measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)
      rw [← heX0, ← heX_succ, ← lintegral_prod
        (fun p_y : β × (Fin n → β) ↦ H (eZ ((x₀, p_y.1), fun i ↦ (x_tail i, p_y.2 i))))
        hprod_meas]
      rw [← hmpY.lintegral_comp_emb eY.measurableEmbedding
        (fun y_vec ↦ H (fun j ↦ (eX (x₀, x_tail) j, y_vec j)))]
      refine lintegral_congr fun p_y ↦ congrArg H ?_
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [eZ, eX]

private lemma measure_pi_compProd_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ)
    {S : Set (Fin n → α × β)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ P ⊗ₘ κ) S =
      ∫⁻ x_vec, (Measure.pi fun i : Fin n ↦ κ (x_vec i))
        {y_vec | (fun i ↦ (x_vec i, y_vec i)) ∈ S} ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rw [← lintegral_indicator_one hS,
    lintegral_pi_compProd P κ n (measurable_one.indicator hS)]
  refine lintegral_congr fun x_vec ↦ ?_
  have hS_x : MeasurableSet {y_vec : Fin n → β | (fun i ↦ (x_vec i, y_vec i)) ∈ S} := by
    refine hS.preimage (measurable_pi_iff.mpr fun i ↦ ?_)
    exact measurable_const.prodMk (measurable_pi_apply i)
  rw [← lintegral_indicator_one hS_x]
  refine lintegral_congr fun y_vec ↦ ?_
  by_cases h : (fun i ↦ (x_vec i, y_vec i)) ∈ S <;> simp [h]

/-- Conditional Hoeffding sub-Gaussian tail bound for the $k$-NN variance sum
$\sum_{i < n} W_{k, i}(X_{<n}; x)(Y_i - m(X_i))$ under i.i.d. bounded responses $|Y_0| \le \gamma$.
-/
theorem measureReal_knnVarianceTerm_ge_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] [SecondCountableTopology 𝒳] {n k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n)
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ)
    {m : 𝒳 → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0)))
    (x : 𝒳) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j ω) x k i * (Y i ω - m (X i ω))|} ≤
      2 * Real.exp (- (k : ℝ) * ε ^ 2 / (8 * (γ + 1) ^ 2)) := by
  let P_X : Measure 𝒳 := μ.map (X 0)
  have _ : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  let κ : Kernel 𝒳 ℝ := condDistrib (Y 0) (X 0) μ
  let B : ℝ := γ + 1
  have hB_pos : 0 < B := by linarith
  have hY0_int : Integrable (Y 0) μ :=
    (integrable_const γ).mono' (hY_meas 0).aestronglyMeasurable
      (by filter_upwards [hY_bdd] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hm_int : Integrable m P_X :=
    (integrable_const γ).mono' hm_meas.aestronglyMeasurable
      (by filter_upwards [hm_bdd] with u hu; simpa [Real.norm_eq_abs] using hu)
  have hae_mean : ∀ᵐ u ∂P_X, ∫ y, y ∂κ u = m u :=
    ae_integral_condDistrib_eq_of_setIntegral (hX_meas 0) hY0_int hm_int hm_cond
  have hae_bdd : ∀ᵐ u ∂P_X, ∀ᵐ y ∂κ u, |y| ≤ γ :=
    ae_ae_abs_le_condDistrib (hX_meas 0) (hY_meas 0) hY_bdd
  have hae_vec : ∀ᵐ x_vec ∂(Measure.pi fun _ : Fin n ↦ P_X),
      ∀ i : Fin n, (∫ y, y ∂κ (x_vec i) = m (x_vec i)) ∧
        |m (x_vec i)| ≤ γ ∧ (∀ᵐ y ∂κ (x_vec i), |y| ≤ γ) := by
    rw [eventually_all]
    intro i
    have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ P_X) i
    exact hmp_i.quasiMeasurePreserving.ae (hae_mean.and (hm_bdd.and hae_bdd))
  let Z : Ω → Fin n → 𝒳 × ℝ := fun ω i ↦ (X i ω, Y i ω)
  have hZ_meas : Measurable Z :=
    measurable_pi_iff.mpr fun i ↦ (hX_meas i).prodMk (hY_meas i)
  have hZ_law : μ.map Z = Measure.pi (fun _ : Fin n ↦ P_X ⊗ₘ κ) := by
    have hindep_fin : iIndepFun (fun (i : Fin n) ω ↦ (X i ω, Y i ω)) μ :=
      hindep.precomp Fin.val_injective
    rw [hindep_fin.map_fun_eq_pi_map fun (i : Fin n) ↦
      ((hX_meas i).prodMk (hY_meas i)).aemeasurable]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    rw [(hident i).map_eq, ← compProd_map_condDistrib (hX_meas 0).aemeasurable
      (hY_meas 0).aemeasurable]
  let S : Set (Fin n → 𝒳 × ℝ) :=
    {z | ε ≤ |∑ i : Fin n, knnUniformWeight (fun j ↦ (z j).1) x k i * ((z i).2 - m (z i).1)|}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const (continuous_abs.measurable.comp ?_)
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hw : Measurable (fun z : Fin n → 𝒳 × ℝ ↦ knnUniformWeight (fun j ↦ (z j).1) x k i) :=
      measurable_knnUniformWeight_comp
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
        measurable_const k i
    have hy : Measurable (fun z : Fin n → 𝒳 × ℝ ↦ (z i).2 - m (z i).1) :=
      (measurable_snd.comp (measurable_pi_apply i)).sub
        (hm_meas.comp (measurable_fst.comp (measurable_pi_apply i)))
    exact hw.mul hy
  let M : ℝ := 2 * Real.exp (- (k : ℝ) * ε ^ 2 / (8 * B ^ 2))
  have hM_nn : 0 ≤ M := by positivity
  have hcond_bound : ∀ᵐ x_vec ∂(Measure.pi fun _ : Fin n ↦ P_X),
      (Measure.pi fun i : Fin n ↦ κ (x_vec i)) {y_vec | (fun i ↦ (x_vec i, y_vec i)) ∈ S} ≤
        ENNReal.ofReal M := by
    filter_upwards [hae_vec] with x_vec hx_vec
    let Q : Measure (Fin n → ℝ) := Measure.pi (fun i : Fin n ↦ κ (x_vec i))
    let w : Fin n → ℝ := fun i ↦ knnUniformWeight x_vec x k i
    let ξ : Fin n → (Fin n → ℝ) → ℝ := fun i y_vec ↦ w i * (y_vec i - m (x_vec i))
    have hξ_indep : iIndepFun ξ Q :=
      iIndepFun_pi fun i ↦ (measurable_const.mul (measurable_id.sub measurable_const)).aemeasurable
    let c₀ : ℝ≥0 := (4 * B ^ 2).toNNReal
    let c : Fin n → ℝ≥0 := fun i ↦ ⟨w i ^ 2, sq_nonneg _⟩ * c₀
    have hξ_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (ξ i) (c i) Q := by
      intro i _
      have hmp_eval := measurePreserving_eval (fun j : Fin n ↦ κ (x_vec j)) i
      have hbase : HasSubgaussianMGF (fun y : ℝ ↦ y - m (x_vec i)) c₀ (κ (x_vec i)) := by
        have h1 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := κ (x_vec i))
          (X := fun y : ℝ ↦ y - m (x_vec i)) (a := -2 * B) (b := 2 * B)
          (measurable_id.sub measurable_const).aemeasurable ?_ ?_
        · have hc_eq : ((‖(2 * B : ℝ) - (-2 * B)‖₊ / 2) ^ 2 : ℝ≥0) = c₀ := by
            have h4B : 0 ≤ (2 * B : ℝ) - (-2 * B) := by linarith
            ext
            push_cast
            rw [Real.norm_of_nonneg h4B, Real.coe_toNNReal _ (by positivity)]
            ring
          rwa [hc_eq] at h1
        · filter_upwards [(hx_vec i).2.2] with y hy
          rw [abs_le] at hy
          rw [mem_Icc]
          have hm_i := abs_le.mp (hx_vec i).2.1
          constructor <;> linarith
        · have hy_int : Integrable (fun y : ℝ ↦ y) (κ (x_vec i)) :=
            (integrable_const γ).mono' aemeasurable_id.aestronglyMeasurable
              (by filter_upwards [(hx_vec i).2.2] with y hy; simpa [Real.norm_eq_abs] using hy)
          rw [integral_sub hy_int (integrable_const _), integral_const, probReal_univ, one_smul]
          linarith [(hx_vec i).1]
      have heval : HasSubgaussianMGF (fun y_vec : Fin n → ℝ ↦ y_vec i - m (x_vec i)) c₀ Q := by
        rw [← hmp_eval.map_eq] at hbase
        exact HasSubgaussianMGF.of_map (μ := Q) (Y := Function.eval i)
          (measurable_pi_apply i).aemeasurable hbase
      exact heval.const_mul (w i)
    have hsum_subG : HasSubgaussianMGF (fun y_vec ↦ ∑ i : Fin n, ξ i y_vec)
        (∑ i : Fin n, c i) Q :=
      HasSubgaussianMGF.sum_of_iIndepFun hξ_indep hξ_subG
    have hc_sum : ((∑ i : Fin n, c i : ℝ≥0) : ℝ) = 4 * B ^ 2 * (k : ℝ)⁻¹ := by
      have hc_term : ∀ i : Fin n, ((c i : ℝ≥0) : ℝ) = w i ^ 2 * (4 * B ^ 2) := fun i ↦ by
        change w i ^ 2 * ((c₀ : ℝ≥0) : ℝ) = w i ^ 2 * (4 * B ^ 2)
        dsimp only [c₀]
        rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      simp_rw [hc_term, ← Finset.sum_mul]
      dsimp only [w]
      rw [sum_knnUniformWeight_sq_eq x_vec x hk₀ hkn]
      ring
    have htail_pos := hsum_subG.measure_ge_le hε
    have htail_neg := hsum_subG.neg.measure_ge_le hε
    have hunion : {y_vec : Fin n → ℝ | (fun i ↦ (x_vec i, y_vec i)) ∈ S} ⊆
        {y_vec | ε ≤ ∑ i : Fin n, ξ i y_vec} ∪ {y_vec | ε ≤ -∑ i : Fin n, ξ i y_vec} := by
      intro y_vec hy
      simp only [S, mem_ofPred_eq] at hy
      rcases le_abs.mp hy with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    have hQ_real : Q.real {y_vec | (fun i ↦ (x_vec i, y_vec i)) ∈ S} ≤ M := by
      calc Q.real {y_vec | (fun i ↦ (x_vec i, y_vec i)) ∈ S}
          ≤ Q.real ({y_vec | ε ≤ ∑ i : Fin n, ξ i y_vec} ∪
              {y_vec | ε ≤ -∑ i : Fin n, ξ i y_vec}) :=
            measureReal_mono hunion
        _ ≤ Q.real {y_vec | ε ≤ ∑ i : Fin n, ξ i y_vec} +
              Q.real {y_vec | ε ≤ -∑ i : Fin n, ξ i y_vec} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-ε ^ 2 / (2 * (∑ i : Fin n, c i : ℝ≥0))) +
              Real.exp (-ε ^ 2 / (2 * (∑ i : Fin n, c i : ℝ≥0))) :=
            add_le_add htail_pos htail_neg
        _ = M := by
            rw [hc_sum]
            dsimp [M]
            have hexp : -ε ^ 2 / (2 * (4 * B ^ 2 * (k : ℝ)⁻¹)) =
                -(k : ℝ) * ε ^ 2 / (8 * B ^ 2) := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
              field_simp [hk_ne, hB_pos.ne']
              ring
            rw [hexp]
            ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hQ_real
  have hμ_le : μ {ω | ε ≤ |∑ i : Fin n,
      knnUniformWeight (fun j : Fin n ↦ X j ω) x k i * (Y i ω - m (X i ω))|} ≤
      ENNReal.ofReal M := by
    have hpre : {ω | ε ≤ |∑ i : Fin n,
        knnUniformWeight (fun j : Fin n ↦ X j ω) x k i * (Y i ω - m (X i ω))|} = Z ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply hZ_meas hS_meas, hZ_law,
      measure_pi_compProd_apply P_X κ n hS_meas]
    calc _ ≤ ∫⁻ _x_vec, ENNReal.ofReal M ∂(Measure.pi fun _ : Fin n ↦ P_X) :=
            lintegral_mono_ae hcond_bound
      _ = ENNReal.ofReal M := by simp
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hM_nn hμ_le

private lemma eventually_pos_and_le {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ n := by
  filter_upwards [hk_top.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hkn_zero.eventually (gt_mem_nhds zero_lt_one)] with n hk₀ hn₀ hdiv
  refine ⟨hk₀, ?_⟩
  have hlt : (k n : ℝ) < (n : ℝ) := (div_lt_one (Nat.cast_pos.mpr hn₀)).mp hdiv
  exact (Nat.cast_lt.mp hlt).le

private lemma summable_exp_neg_mul_of_tendsto_div_log {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))) := by
  have hpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp [Real.summable_nat_pow_inv]
  refine hpow.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 2, hk_log.eventually_ge_atTop (2 / c)] with n hn2 hdiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h2log : 2 * Real.log (n : ℝ) ≤ c * (k n : ℝ) := by
    have h1 := (le_div_iff₀ hlog_pos).mp hdiv
    have h2 : c * (2 / c * Real.log (n : ℝ)) ≤ c * (k n : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (2 / c * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
      field_simp [hc.ne']
    linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-c * (k n : ℝ))
      ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log (((n : ℝ) ^ 2)⁻¹)) := by
          rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    _ = ((n : ℝ) ^ 2)⁻¹ := Real.exp_log (by positivity)

private lemma ae_tendsto_zero_of_tail_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hsumm : ∀ ε : ℝ, 0 < ε → Summable (fun n ↦ μ.real {ω | ε ≤ |f n ω|})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f n ω| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hlim := measure_limsup_eq_zero_of_summable_measureReal (hsumm ε hε)
    have hnot : ∀ᵐ ω ∂μ, ω ∉ limsup (fun n ↦ {ω' | ε ≤ |f n ω'|}) atTop := by
      rw [ae_iff]; simpa using hlim
    filter_upwards [hnot] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with n hn
    exact lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hinv_lt : ((m : ℝ) + 1)⁻¹ < δ := by
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    rw [inv_lt_comm₀ hm_pos hδ]
    linarith
  filter_upwards [hω m] with n hn
  simpa [Real.dist_eq] using hn.trans hinv_lt

private lemma tendsto_integral_abs_of_eventually_tail_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf_meas : ∀ n, Measurable (f n))
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |f n ω| ≤ M)
    (htail : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, |f n ω| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hMp1 : 0 < M + 1 := by linarith
  have ht := htail ε hε
  have hev_tail : ∀ᶠ n in atTop, μ.real {ω | ε ≤ |f n ω|} < (δ / 2) / (M + 1) :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hf_bdd, hev_tail] with n hbdd hn_tail
  have hS_meas : MeasurableSet {ω | ε ≤ |f n ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf_meas n))
  have hf_int : Integrable (fun ω ↦ |f n ω|) μ :=
    (integrable_const M).mono' (continuous_abs.measurable.comp (hf_meas n)).aestronglyMeasurable
      (by filter_upwards [hbdd] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hdom_int : Integrable
      (fun ω ↦ ε + M * ({ω' | ε ≤ |f n ω'|}).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hS_meas |>.const_mul M)
  have hpwise : ∀ᵐ ω ∂μ, |f n ω| ≤
      ε + M * ({ω' | ε ≤ |f n ω'|}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hbdd] with ω hω
    by_cases hge : ε ≤ |f n ω|
    · rw [Set.indicator_of_mem hge, mul_one]; linarith
    · rw [Set.indicator_of_notMem hge, mul_zero, add_zero]; linarith
  have hint_le : ∫ ω, |f n ω| ∂μ ≤ ε + M * μ.real {ω | ε ≤ |f n ω|} := by
    calc ∫ ω, |f n ω| ∂μ
        ≤ ∫ ω, (ε + M * ({ω' | ε ≤ |f n ω'|}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
          integral_mono_ae hf_int hdom_int hpwise
      _ = ε + M * μ.real {ω | ε ≤ |f n ω|} := by
          rw [integral_add (integrable_const ε)
            ((integrable_const (1 : ℝ)).indicator hS_meas |>.const_mul M),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
  have hnn : 0 ≤ ∫ ω, |f n ω| ∂μ := integral_nonneg fun ω ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hM_mul : M * μ.real {ω | ε ≤ |f n ω|} < δ / 2 := by
    calc M * μ.real {ω | ε ≤ |f n ω|}
        ≤ (M + 1) * μ.real {ω | ε ≤ |f n ω|} :=
          mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      _ < (M + 1) * ((δ / 2) / (M + 1)) := mul_lt_mul_of_pos_left hn_tail hMp1
      _ = δ / 2 := mul_div_cancel₀ _ hMp1.ne'
  dsimp [ε] at hint_le
  linarith

private lemma tendsto_atTop_of_tendsto_div_log {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto k atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev := eventually_ge_atTop 2 |>.and (hk_log.eventually_ge_atTop ((b : ℝ) / Real.log 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn2, hdiv⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlog_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlog_ge
  have hle1 := (le_div_iff₀ hlog_pos).mp hdiv
  have hle2 : (b : ℝ) ≤ (b : ℝ) / Real.log 2 * Real.log (n : ℝ) := by
    calc (b : ℝ) = (b : ℝ) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (b : ℝ) / Real.log 2 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  exact Nat.cast_le.mp (hle2.trans hle1)

private lemma nonneg_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {γ : ℝ} (hf : ∀ᵐ ω ∂μ, |f ω| ≤ γ) : 0 ≤ γ := by
  obtain ⟨ω, hω⟩ := (ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)).nonempty_of_mem hf
  exact (abs_nonneg _).trans hω

private lemma ae_abs_Y_and_m_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ) {m : 𝒳 → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ) (i : ℕ) :
    ∀ᵐ ω ∂μ, |Y i ω| ≤ γ ∧ |m (X i ω)| ≤ γ := by
  have hYi_map : μ.map (Y i) = μ.map (Y 0) := by
    simpa [Function.comp_def] using ((hident i).comp measurable_snd).map_eq
  have hXi_map : μ.map (X i) = μ.map (X 0) := by
    simpa [Function.comp_def] using ((hident i).comp measurable_fst).map_eq
  have hYi_bdd : ∀ᵐ ω ∂μ, |Y i ω| ≤ γ := by
    have hset : MeasurableSet {y : ℝ | ¬ |y| ≤ γ} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    rw [ae_iff]
    change μ ((Y i) ⁻¹' {y : ℝ | ¬ |y| ≤ γ}) = 0
    rw [← Measure.map_apply (hY_meas i) hset, hYi_map, Measure.map_apply (hY_meas 0) hset]
    exact hY_bdd
  have hmXi_bdd : ∀ᵐ ω ∂μ, |m (X i ω)| ≤ γ := by
    have hset : MeasurableSet {u : 𝒳 | ¬ |m u| ≤ γ} :=
      (measurableSet_le (continuous_abs.measurable.comp hm_meas) measurable_const).compl
    rw [ae_iff]
    change μ ((X i) ⁻¹' {u : 𝒳 | ¬ |m u| ≤ γ}) = 0
    rw [← Measure.map_apply (hX_meas i) hset, hXi_map]
    exact hm_bdd
  exact hYi_bdd.and hmXi_bdd

/-- $L^1(\mu)$ convergence to $0$ of the $k$-NN variance term whenever $k_n \to \infty$ and
$k_n / n \to 0$. -/
theorem tendsto_l1_knnVarianceTerm {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [SecondCountableTopology 𝒳] {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ) {m : 𝒳 → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) (x : 𝒳) :
    Tendsto (fun n ↦ ∫ ω, |∑ i : Fin n,
      knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m (X i ω))| ∂μ)
      atTop (𝓝 0) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le hY_bdd
  refine tendsto_integral_abs_of_eventually_tail_tendsto (M := 2 * γ) (fun n ↦ ?_)
    (by positivity) ?_ (fun ε hε ↦ ?_)
  · refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_knnUniformWeight_comp (measurable_pi_iff.mpr fun j ↦ hX_meas j)
      measurable_const (k n) i).mul ((hY_meas i).sub (hm_meas.comp (hX_meas i)))
  · filter_upwards [eventually_pos_and_le hk_top hkn_zero] with n ⟨hk₀, hkn⟩
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, |Y i ω| ≤ γ ∧ |m (X i ω)| ≤ γ :=
      eventually_all.mpr fun i ↦ ae_abs_Y_and_m_le hX_meas hY_meas hident hY_bdd hm_meas hm_bdd i
    filter_upwards [hall] with ω hω
    calc |∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m (X i ω))|
        ≤ ∑ i : Fin n, |knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m (X i ω))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (2 * γ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (knnUniformWeight_nonneg _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (knnUniformWeight_nonneg _ _ _ _)
          have h1 := (abs_sub (Y i ω) (m (X i ω))).trans (add_le_add (hω i).1 (hω i).2)
          linarith
      _ = 2 * γ := by
          rw [← Finset.sum_mul, sum_knnUniformWeight_eq_one _ _ hk₀ hkn, one_mul]
  · let c : ℝ := ε ^ 2 / (8 * (γ + 1) ^ 2)
    have hc : 0 < c := by positivity
    have hlim : Tendsto (fun n ↦ 2 * Real.exp (-c * (k n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ c * (k n : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop hc
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa using h2.const_mul 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
    filter_upwards [eventually_pos_and_le hk_top hkn_zero] with n ⟨hk₀, hkn⟩
    have hb := measureReal_knnVarianceTerm_ge_le hk₀ hkn hX_meas hY_meas hindep hident hγ hY_bdd
      hm_meas hm_bdd hm_cond x hε.le
    have heq : -(k n : ℝ) * ε ^ 2 / (8 * (γ + 1) ^ 2) = -c * (k n : ℝ) := by
      dsimp [c]; ring
    rwa [heq] at hb

/-- Almost sure convergence to $0$ of the $k$-NN variance term whenever
$k_n / \log n \to \infty$ and $k_n / n \to 0$. -/
theorem ae_tendsto_knnVarianceTerm {Ω 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [SecondCountableTopology 𝒳] {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {γ : ℝ} (hY_bdd : ∀ᵐ ω ∂μ, |Y 0 ω| ≤ γ) {m : 𝒳 → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∀ᵐ u ∂(μ.map (X 0)), |m u| ≤ γ)
    (hm_cond : ∀ s, MeasurableSet s →
      ∫ ω in X 0 ⁻¹' s, Y 0 ω ∂μ = ∫ u in s, m u ∂(μ.map (X 0))) (x : 𝒳) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ i : Fin n,
      knnUniformWeight (fun j : Fin n ↦ X j ω) x (k n) i * (Y i ω - m (X i ω))) atTop (𝓝 0) := by
  have hγ : 0 ≤ γ := nonneg_of_ae_abs_le hY_bdd
  have hk_top : Tendsto k atTop atTop := tendsto_atTop_of_tendsto_div_log hk_log
  refine ae_tendsto_zero_of_tail_summable fun ε hε ↦ ?_
  let c : ℝ := ε ^ 2 / (8 * (γ + 1) ^ 2)
  have hc : 0 < c := by positivity
  refine ((summable_exp_neg_mul_of_tendsto_div_log hc hk_log).mul_left 2
    |>.of_norm_bounded_eventually_nat ?_)
  filter_upwards [eventually_pos_and_le hk_top hkn_zero] with n ⟨hk₀, hkn⟩
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hb := measureReal_knnVarianceTerm_ge_le hk₀ hkn hX_meas hY_meas hindep hident hγ hY_bdd
    hm_meas hm_bdd hm_cond x hε.le
  have heq : -(k n : ℝ) * ε ^ 2 / (8 * (γ + 1) ^ 2) = -c * (k n : ℝ) := by
    dsimp [c]; ring
  rwa [heq] at hb

end VarianceConcentration

/-! ### 3. Auxiliary Uniform Tie-Breaking Coupling and Sphere-Splitting Bias Concentration -/

section BiasCoupling

private lemma exp_half_le_add_one {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    Real.exp (v / 2) ≤ 1 + v := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) by linarith)
      (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
    (sub_nonneg.mpr hv₁) hv₀ (sub_add_cancel 1 v)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hv_eq : v * (1 / 2 : ℝ) = v / 2 := by ring
  rw [hv_eq] at hconv
  nlinarith

private lemma exp_neg_half_le_one_sub {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    Real.exp (-(v / 2)) ≤ 1 - v / 3 := by
  have hexp_nhalf : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 := mul_le_mul_of_nonneg_right (show (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) by linarith)
      (Real.exp_pos (-(1 / 2 : ℝ))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(1 / 2 : ℝ)))
    (sub_nonneg.mpr hv₁) hv₀ (sub_add_cancel 1 v)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hv_eq : v * (-(1 / 2 : ℝ)) = -(v / 2) := by ring
  rw [hv_eq] at hconv
  nlinarith

private lemma integral_prod_pi_eq_pow {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) :
    ∀ n : ℕ, ∫ z, (∏ i : Fin n, f (z i)) ∂(Measure.pi fun _ : Fin n ↦ ν) = (∫ a, f a ∂ν) ^ n
  | 0 => by simp
  | n + 1 => by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
      rw [← hmp.integral_comp e.measurableEmbedding]
      have hprod : (fun p : α × (Fin n → α) ↦ ∏ i : Fin (n + 1), f (e p i)) =
          fun p ↦ f p.1 * ∏ j : Fin n, f (p.2 j) := by
        ext p; rw [Fin.prod_univ_succ]; simp [e]
      rw [hprod, integral_prod_mul f (fun z_tail : Fin n → α ↦ ∏ j : Fin n, f (z_tail j)),
        integral_prod_pi_eq_pow ν f n, pow_succ']

private lemma measureReal_pi_prod_ge_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ_meas : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ a, 0 ≤ φ a ∧ φ a ≤ M) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n ↦ ν).real {z | c ≤ ∏ i : Fin n, φ (z i)} ≤
      c⁻¹ * (∫ a, φ a ∂ν) ^ n := by
  classical
  let Q := Measure.pi fun _ : Fin n ↦ ν
  let F : (Fin n → α) → ℝ := fun z ↦ ∏ i : Fin n, φ (z i)
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i)
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ Finset.prod_nonneg fun i _ ↦ (hφ_bdd (z i)).1
  have hF_int : Integrable F Q := by
    refine (integrable_const (M ^ n)).mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hF_nn z)]
    have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, φ (z i) ≤ M ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have hs_nn : 0 ≤ ∏ i ∈ s, φ (z i) := Finset.prod_nonneg fun i _ ↦ (hφ_bdd (z i)).1
        have hM_nn : 0 ≤ M := ((hφ_bdd (z a)).1).trans ((hφ_bdd (z a)).2)
        exact mul_le_mul (hφ_bdd (z a)).2 ih hs_nn hM_nn
    simpa using hprod_le Finset.univ
  let S : Set (Fin n → α) := {z | c ≤ F z}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hF_meas
  have hind_le : ∀ z, S.indicator (fun _ ↦ c) z ≤ F z := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hz
    · rw [Set.indicator_of_notMem hz]; exact hF_nn z
  have h1 : c * Q.real S ≤ (∫ a, φ a ∂ν) ^ n := by
    calc c * Q.real S
        = ∫ z, S.indicator (fun _ ↦ c) z ∂Q := by
            rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ z, F z ∂Q := integral_mono ((integrable_const c).indicator hS_meas) hF_int hind_le
      _ = (∫ a, φ a ∂ν) ^ n := integral_prod_pi_eq_pow ν φ n
  exact (le_inv_mul_iff₀ hc).mpr h1

private lemma measureReal_pi_sum_ge_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 < B)
    (hg_bdd : ∀ a, 0 ≤ g a ∧ g a ≤ B) {ε : ℝ} {n k : ℕ}
    (hmean : (n : ℝ) * ∫ a, g a ∂ν ≤ 2 * ε * (k : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ ν).real {z | 6 * ε * (k : ℝ) ≤ ∑ i : Fin n, g (z i)} ≤
      Real.exp (-(ε / B) * (k : ℝ)) := by
  let φ : α → ℝ := fun a ↦ Real.exp (g a / (2 * B))
  have hφ_meas : Measurable φ := Real.continuous_exp.measurable.comp (hg_meas.div_const (2 * B))
  have hφ_le : ∀ a, φ a ≤ 1 + g a / B := fun a ↦ by
    have heq : g a / (2 * B) = (g a / B) / 2 := by ring
    dsimp [φ]; rw [heq]
    exact exp_half_le_add_one (div_nonneg (hg_bdd a).1 hB.le) ((div_le_one hB).mpr (hg_bdd a).2)
  have hφ_bdd : ∀ a, 0 ≤ φ a ∧ φ a ≤ 2 := fun a ↦
    ⟨(Real.exp_pos _).le, (hφ_le a).trans (by linarith [(div_le_one hB).mpr (hg_bdd a).2])⟩
  have hg_int : Integrable g ν :=
    (integrable_const B).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (hg_bdd a).1]; exact (hg_bdd a).2)
  have hφ_int : Integrable φ ν :=
    (integrable_const 2).mono' hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (hφ_bdd a).1]; exact (hφ_bdd a).2)
  have hint_φ : ∫ a, φ a ∂ν ≤ Real.exp ((∫ a, g a ∂ν) / B) := by
    calc ∫ a, φ a ∂ν
        ≤ ∫ a, (1 + g a / B) ∂ν :=
          integral_mono hφ_int ((integrable_const 1).add (hg_int.div_const B)) hφ_le
      _ = 1 + (∫ a, g a ∂ν) / B := by
          rw [integral_add (integrable_const 1) (hg_int.div_const B),
            integral_const, probReal_univ, one_smul, integral_div]
      _ ≤ Real.exp ((∫ a, g a ∂ν) / B) := by linarith [Real.add_one_le_exp ((∫ a, g a ∂ν) / B)]
  have hpow_φ : (∫ a, φ a ∂ν) ^ n ≤ Real.exp (2 * ε * (k : ℝ) / B) := by
    calc (∫ a, φ a ∂ν) ^ n
        ≤ (Real.exp ((∫ a, g a ∂ν) / B)) ^ n :=
          pow_le_pow_left₀ (integral_nonneg fun a ↦ (hφ_bdd a).1) hint_φ n
      _ = Real.exp ((n : ℝ) * ((∫ a, g a ∂ν) / B)) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp (2 * ε * (k : ℝ) / B) := by
          rw [← mul_div_assoc]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmean hB.le)
  have hsub : {z : Fin n → α | 6 * ε * (k : ℝ) ≤ ∑ i : Fin n, g (z i)} ⊆
      {z : Fin n → α | Real.exp (3 * ε * (k : ℝ) / B) ≤ ∏ i : Fin n, φ (z i)} := by
    intro z hz
    simp only [mem_ofPred_eq, φ, ← Real.exp_sum, ← Finset.sum_div] at hz ⊢
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 * B)
    have h3 : 6 * ε * (k : ℝ) / (2 * B) = 3 * ε * (k : ℝ) / B := by field_simp [hB.ne']; ring
    rwa [h3] at hdiv
  calc (Measure.pi fun _ : Fin n ↦ ν).real {z | 6 * ε * (k : ℝ) ≤ ∑ i : Fin n, g (z i)}
      ≤ (Measure.pi fun _ : Fin n ↦ ν).real
          {z | Real.exp (3 * ε * (k : ℝ) / B) ≤ ∏ i : Fin n, φ (z i)} := measureReal_mono hsub
    _ ≤ (Real.exp (3 * ε * (k : ℝ) / B))⁻¹ * (∫ a, φ a ∂ν) ^ n :=
        measureReal_pi_prod_ge_le ν hφ_meas hφ_bdd n (Real.exp_pos _)
    _ ≤ (Real.exp (3 * ε * (k : ℝ) / B))⁻¹ * Real.exp (2 * ε * (k : ℝ) / B) :=
        mul_le_mul_of_nonneg_left hpow_φ (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = Real.exp (-(ε / B) * (k : ℝ)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; field_simp [hB.ne']; ring

private lemma measureReal_pi_indicator_sum_lt_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) {n k : ℕ}
    (hmean : 2 * (k : ℝ) ≤ (n : ℝ) * ν.real A) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        {z | ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z i) < (k : ℝ)} ≤
      Real.exp (-(k : ℝ) / 6) := by
  let u : α → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let ψ : α → ℝ := fun a ↦ Real.exp (-(u a / 2))
  have hu_meas : Measurable u := measurable_const.indicator hA
  have hψ_meas : Measurable ψ := Real.continuous_exp.measurable.comp ((hu_meas.div_const 2).neg)
  have hu_bdd : ∀ a, 0 ≤ u a ∧ u a ≤ 1 := fun a ↦ by
    dsimp [u]; by_cases ha : a ∈ A <;> simp [ha, zero_le_one]
  have hψ_le : ∀ a, ψ a ≤ 1 - u a / 3 := fun a ↦
    exp_neg_half_le_one_sub (hu_bdd a).1 (hu_bdd a).2
  have hψ_bdd : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1 := fun a ↦
    ⟨(Real.exp_pos _).le, (hψ_le a).trans (by linarith [(hu_bdd a).1])⟩
  have hu_int : Integrable u ν := (integrable_const (1 : ℝ)).indicator hA
  have hψ_int : Integrable ψ ν :=
    (integrable_const 1).mono' hψ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (hψ_bdd a).1]; exact (hψ_bdd a).2)
  have hint_ψ : ∫ a, ψ a ∂ν ≤ Real.exp (-(ν.real A / 3)) := by
    calc ∫ a, ψ a ∂ν
        ≤ ∫ a, (1 - u a / 3) ∂ν :=
          integral_mono hψ_int ((integrable_const 1).sub (hu_int.div_const 3)) hψ_le
      _ = 1 - ν.real A / 3 := by
          rw [integral_sub (integrable_const 1) (hu_int.div_const 3),
            integral_const, probReal_univ, one_smul, integral_div,
            integral_indicator_const _ hA, smul_eq_mul, mul_one]
      _ ≤ Real.exp (-(ν.real A / 3)) := by linarith [Real.add_one_le_exp (-(ν.real A / 3))]
  have hpow_ψ : (∫ a, ψ a ∂ν) ^ n ≤ Real.exp (-2 * (k : ℝ) / 3) := by
    calc (∫ a, ψ a ∂ν) ^ n
        ≤ (Real.exp (-(ν.real A / 3))) ^ n :=
          pow_le_pow_left₀ (integral_nonneg fun a ↦ (hψ_bdd a).1) hint_ψ n
      _ = Real.exp ((n : ℝ) * (-(ν.real A / 3))) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp (-2 * (k : ℝ) / 3) := Real.exp_le_exp.mpr (by linarith)
  have hsub : {z : Fin n → α | ∑ i : Fin n, u (z i) < (k : ℝ)} ⊆
      {z : Fin n → α | Real.exp (-(k : ℝ) / 2) ≤ ∏ i : Fin n, ψ (z i)} := by
    intro z hz
    simp only [mem_ofPred_eq, ψ, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div] at hz ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  calc (Measure.pi fun _ : Fin n ↦ ν).real {z | ∑ i : Fin n, u (z i) < (k : ℝ)}
      ≤ (Measure.pi fun _ : Fin n ↦ ν).real
          {z | Real.exp (-(k : ℝ) / 2) ≤ ∏ i : Fin n, ψ (z i)} := measureReal_mono hsub
    _ ≤ (Real.exp (-(k : ℝ) / 2))⁻¹ * (∫ a, ψ a ∂ν) ^ n :=
        measureReal_pi_prod_ge_le ν hψ_meas hψ_bdd n (Real.exp_pos _)
    _ ≤ (Real.exp (-(k : ℝ) / 2))⁻¹ * Real.exp (-2 * (k : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hpow_ψ (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = Real.exp (-(k : ℝ) / 6) := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring

private noncomputable def unif01 : Measure ℝ :=
  volume.restrict (Icc 0 1)

private lemma isProbabilityMeasure_unif01 : IsProbabilityMeasure unif01 := by
  refine ⟨?_⟩
  dsimp [unif01]
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

private lemma unif01_real_Iic {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    unif01.real (Iic θ) = θ := by
  have hinter : Iic θ ∩ Icc (0 : ℝ) 1 = Icc 0 θ := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hθ₁⟩⟩
  dsimp [unif01]
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hθ₀]

private lemma ae_injective_pi_unif01 (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ unif01), Function.Injective w := by
  have _ : IsProbabilityMeasure unif01 := isProbabilityMeasure_unif01
  let μW := Measure.pi fun _ : Fin n ↦ unif01
  have hpair : ∀ (i j : Fin n), i ≠ j → ∀ᵐ w ∂μW, w i ≠ w j := fun i j hij ↦ by
    have hind : IndepFun (Function.eval i) (Function.eval j) μW :=
      (iIndepFun_pi fun _ : Fin n ↦ aemeasurable_id).indepFun hij
    have hmap : μW.map (fun w : Fin n → ℝ ↦ (w i, w j)) = unif01.prod unif01 := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).mp hind,
        (measurePreserving_eval (fun _ : Fin n ↦ unif01) i).map_eq,
        (measurePreserving_eval (fun _ : Fin n ↦ unif01) j).map_eq]
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hsub : {a : Fin n → ℝ | ¬ a i ≠ a j} = (fun w : Fin n → ℝ ↦ (w i, w j)) ⁻¹' D := by
      ext a; simp [D]
    rw [ae_iff, hsub,
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
      hmap, Measure.prod_apply hD]
    have hslice : ∀ a : ℝ, unif01 (Prod.mk a ⁻¹' D) = 0 := fun a ↦ by
      have heq : Prod.mk a ⁻¹' D = {a} := by ext b; simp [D, eq_comm]
      rw [heq]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    simp [hslice]
  have hall : ∀ᵐ w ∂μW, ∀ i : Fin n, ∀ j : Fin n, i ≠ j → w i ≠ w j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
    · filter_upwards [hpair i j hij] with w hw _ using hw
  filter_upwards [hall] with w hw i j hij
  by_contra hne
  exact hw i j hne hij

private lemma measurableSet_tupleSort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {w : Fin n → ℝ | Tuple.sort w = σ} := by
  have heq : {w : Fin n → ℝ | Tuple.sort w = σ} =
      (⋂ a : Fin n, ⋂ b : Fin n, {w : Fin n → ℝ | a ≤ b → w (σ a) ≤ w (σ b)}) ∩
      (⋂ a : Fin n, ⋂ b : Fin n,
        {w : Fin n → ℝ | a ≤ b → w (σ a) = w (σ b) → σ a ≤ σ b}) := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    rfl
  rw [heq]
  refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_)
  · by_cases hab : a ≤ b
    · simp only [hab, forall_true_left]
      exact measurableSet_le (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))
    · simp [hab]
  · by_cases hab : a ≤ b
    · by_cases hσ : σ a ≤ σ b
      · simp [hab, hσ]
      · simp only [hab, hσ, forall_true_left, imp_false]
        exact (measurableSet_eq_fun (measurable_pi_apply (σ a))
          (measurable_pi_apply (σ b))).compl
    · simp [hab]

private lemma map_comp_tupleSort_prod {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    Measurable (fun pq : (Fin n → 𝒳) × (Fin n → ℝ) ↦ pq.1 ∘ Tuple.sort pq.2) ∧
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ unif01)).map
        (fun pq : (Fin n → 𝒳) × (Fin n → ℝ) ↦ pq.1 ∘ Tuple.sort pq.2) =
        Measure.pi fun _ : Fin n ↦ P := by
  have _ : IsProbabilityMeasure unif01 := isProbabilityMeasure_unif01
  let μX := Measure.pi fun _ : Fin n ↦ P
  let μW := Measure.pi fun _ : Fin n ↦ unif01
  let Φ : (Fin n → 𝒳) × (Fin n → ℝ) → (Fin n → 𝒳) := fun pq ↦ pq.1 ∘ Tuple.sort pq.2
  let E : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {w | Tuple.sort w = σ}
  have hE_meas : ∀ σ, MeasurableSet (E σ) := measurableSet_tupleSort_eq
  have hE_disj : Pairwise (fun σ₁ σ₂ ↦ Disjoint (E σ₁) (E σ₂)) := fun σ₁ σ₂ hne ↦
    Set.disjoint_left.mpr fun w h1 h2 ↦ hne (h1.symm.trans h2)
  have hpre : ∀ S : Set (Fin n → 𝒳),
      Φ ⁻¹' S = ⋃ σ : Equiv.Perm (Fin n),
        ((fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ) ⁻¹' S) ×ˢ E σ := fun S ↦ by
    ext ⟨x_vec, w⟩
    simp only [Φ, mem_preimage, mem_iUnion, mem_prod, E, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Tuple.sort w, h, rfl⟩, fun ⟨σ, hS, hσ⟩ ↦ hσ.symm ▸ hS⟩
  have hcomp_eq : ∀ σ : Equiv.Perm (Fin n),
      (fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ 𝒳) σ.symm := fun σ ↦ by
    ext x_vec i
    simpa [σ.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ 𝒳)
        σ.symm x_vec (σ i)).symm
  have hΦ_meas : Measurable Φ := fun S hS ↦ by
    rw [hpre S]
    refine MeasurableSet.iUnion fun σ ↦ ?_
    rw [hcomp_eq σ]
    exact ((MeasurableEquiv.piCongrLeft _ σ.symm).measurable hS).prod (hE_meas σ)
  refine ⟨hΦ_meas, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hΦ_meas hS, hpre S]
  have hdisj_prod : Pairwise (fun σ₁ σ₂ : Equiv.Perm (Fin n) ↦
      Disjoint (((fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ₁) ⁻¹' S) ×ˢ E σ₁)
        (((fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ₂) ⁻¹' S) ×ˢ E σ₂)) := fun σ₁ σ₂ hne ↦
    Set.disjoint_left.mpr fun pq h1 h2 ↦ Set.disjoint_left.mp (hE_disj hne) h1.2 h2.2
  have hmeas_prod : ∀ σ : Equiv.Perm (Fin n),
      MeasurableSet (((fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ) ⁻¹' S) ×ˢ E σ) := fun σ ↦ by
    rw [hcomp_eq σ]
    exact ((MeasurableEquiv.piCongrLeft _ σ.symm).measurable hS).prod (hE_meas σ)
  rw [measure_iUnion hdisj_prod hmeas_prod]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ unif01))
        (((fun x_vec : Fin n → 𝒳 ↦ x_vec ∘ σ) ⁻¹' S) ×ˢ E σ) =
        μX S * μW (E σ) := fun σ ↦ by
    rw [Measure.prod_prod, hcomp_eq σ]
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ P) σ.symm
    rw [← Measure.map_apply (MeasurableEquiv.piCongrLeft _ σ.symm).measurable hS, hmp.map_eq]
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← measure_iUnion hE_disj hE_meas]
  have huniv : (⋃ σ : Equiv.Perm (Fin n), E σ) = univ :=
    iUnion_eq_univ_iff.mpr fun w ↦ ⟨Tuple.sort w, rfl⟩
  rw [huniv, measure_univ, mul_one]

private lemma exists_sphereSplitSet {𝒳 : Type*} [MetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P] (x : 𝒳) {r₀ t ε : ℝ}
    (hr₀ : 0 < r₀) (ht₀ : 0 < t) (ht_le : t ≤ P.real (closedBall x r₀)) (hε : 0 ≤ ε)
    {g : 𝒳 → ℝ} (hg_int : Integrable g P) (hgx : g x = 0)
    (havg : ∀ s ∈ Ioc 0 r₀, ∫ u in closedBall x s, g u ∂P ≤ ε * P.real (closedBall x s)) :
    ∃ A : Set (𝒳 × ℝ), MeasurableSet A ∧
      (P.prod unif01).real A = t ∧
      ∫ p in A, g p.1 ∂(P.prod unif01) ≤ ε * t ∧
      ∀ u v : 𝒳 × ℝ, u ∈ A → v ∉ A →
        dist u.1 x < dist v.1 x ∨ (dist u.1 x = dist v.1 x ∧ u.2 < v.2) := by
  have _ : IsProbabilityMeasure unif01 := isProbabilityMeasure_unif01
  let St : Set ℝ := {s | 0 ≤ s ∧ t ≤ P.real (closedBall x s)}
  have hr₀_mem : r₀ ∈ St := ⟨hr₀.le, ht_le⟩
  have hSt_ne : St.Nonempty := ⟨r₀, hr₀_mem⟩
  have hSt_bdd : BddBelow St := ⟨0, fun _ hs ↦ hs.1⟩
  let r : ℝ := sInf St
  have hr_nn : 0 ≤ r := le_csInf hSt_ne fun _ hs ↦ hs.1
  have hr_le : r ≤ r₀ := csInf_le hSt_bdd hr₀_mem
  have ht_closed : t ≤ P.real (closedBall x r) := by
    let sm : ℕ → ℝ := fun m ↦ r + ((m : ℝ) + 1)⁻¹
    have hsm_ge : ∀ m : ℕ, t ≤ P.real (closedBall x (sm m)) := fun m ↦ by
      have hlt : r < sm m := lt_add_of_pos_right r (by positivity)
      obtain ⟨s', hs'_mem, hs'_lt⟩ := exists_lt_of_csInf_lt hSt_ne hlt
      exact hs'_mem.2.trans (measureReal_mono (closedBall_subset_closedBall hs'_lt.le))
    have hanti : Antitone (fun m : ℕ ↦ closedBall x (sm m)) := fun m₁ m₂ hm ↦ by
      refine closedBall_subset_closedBall (add_le_add_right ?_ r)
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hinter : (⋂ m : ℕ, closedBall x (sm m)) = closedBall x r := by
      ext u
      simp only [mem_iInter, mem_closedBall]
      refine ⟨fun hall ↦ ?_, fun hle m ↦ hle.trans (le_add_of_nonneg_right (by positivity))⟩
      have hlim : Tendsto sm atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      exact ge_of_tendsto' hlim hall
    have hmeas_tend := tendsto_measure_iInter_atTop
      (fun m ↦ measurableSet_closedBall.nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
    rw [hinter] at hmeas_tend
    have hreal_tend : Tendsto (fun m ↦ P.real (closedBall x (sm m))) atTop
        (𝓝 (P.real (closedBall x r))) :=
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hmeas_tend
    exact ge_of_tendsto' hreal_tend hsm_ge
  have hball_bounds : P.real (ball x r) ≤ t ∧
      ∫ u in ball x r, g u ∂P ≤ ε * P.real (ball x r) ∧
      ∫ u in closedBall x r, g u ∂P ≤ ε * P.real (closedBall x r) := by
    rcases hr_nn.eq_or_lt with hr_zero | hr_pos
    · rw [← hr_zero]
      simp only [Metric.ball_zero, measureReal_empty, Measure.restrict_empty, integral_zero_measure,
        mul_zero, le_rfl, true_and, ht₀.le]
      rw [Metric.closedBall_zero]
      have hzero : ∫ u in ({x} : Set 𝒳), g u ∂P = 0 := by
        calc ∫ u in ({x} : Set 𝒳), g u ∂P
            = ∫ _u in ({x} : Set 𝒳), (0 : ℝ) ∂P :=
              setIntegral_congr_fun (measurableSet_singleton x) fun u hu ↦ by
                rw [mem_singleton_iff.mp hu, hgx]
          _ = 0 := by simp
      rw [hzero]
      positivity
    · let qm : ℕ → ℝ := fun m ↦ r * (1 - ((m : ℝ) + 2)⁻¹)
      have hqm_in : ∀ m : ℕ, 0 < qm m ∧ qm m < r := fun m ↦ by
        have hinv_pos : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
        have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        exact ⟨mul_pos hr_pos (by linarith), mul_lt_of_lt_one_right hr_pos (by linarith)⟩
      have hqm_mass : ∀ m : ℕ, P.real (closedBall x (qm m)) ≤ t := fun m ↦ by
        by_contra hgt
        have hmem : qm m ∈ St := ⟨(hqm_in m).1.le, (not_le.mp hgt).le⟩
        exact not_lt_of_ge (csInf_le hSt_bdd hmem) (hqm_in m).2
      have hqm_int : ∀ m : ℕ,
          ∫ u in closedBall x (qm m), g u ∂P ≤ ε * P.real (closedBall x (qm m)) := fun m ↦
        havg (qm m) ⟨(hqm_in m).1, (hqm_in m).2.le.trans hr_le⟩
      have hmono : Monotone (fun m : ℕ ↦ closedBall x (qm m)) := fun m₁ m₂ hm ↦ by
        refine closedBall_subset_closedBall (mul_le_mul_of_nonneg_left ?_ hr_pos.le)
        refine sub_le_sub_left ?_ 1
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
      have hunion : (⋃ m : ℕ, closedBall x (qm m)) = ball x r := by
        ext u
        simp only [mem_iUnion, mem_closedBall, mem_ball]
        refine ⟨fun ⟨m, hm⟩ ↦ hm.trans_lt (hqm_in m).2, fun hlt ↦ ?_⟩
        have hgap : 0 < 1 - dist u x / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hlt)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 - dist u x / r)⁻¹
        refine ⟨m, ?_⟩
        have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
        have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 - dist u x / r :=
          (inv_lt_comm₀ hm2_pos hgap).mpr (by linarith)
        have hdiv_le : dist u x / r ≤ 1 - ((m : ℝ) + 2)⁻¹ := by linarith
        dsimp [qm]
        rw [mul_comm]
        exact (div_le_iff₀ hr_pos).mp hdiv_le
      have hmeas_tend := tendsto_measure_iUnion_atTop
        (μ := P) (s := fun m : ℕ ↦ closedBall x (qm m)) hmono
      rw [hunion] at hmeas_tend
      have hreal_tend : Tendsto (fun m ↦ P.real (closedBall x (qm m))) atTop
          (𝓝 (P.real (ball x r))) :=
        (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hmeas_tend
      have hint_tend := tendsto_setIntegral_of_monotone (μ := P) (f := g)
        (fun _ ↦ measurableSet_closedBall) hmono (by rw [hunion]; exact hg_int.integrableOn)
      rw [hunion] at hint_tend
      refine ⟨le_of_tendsto' hreal_tend hqm_mass,
        le_of_tendsto_of_tendsto hint_tend (hreal_tend.const_mul ε)
          (Filter.Eventually.of_forall hqm_int),
        havg r ⟨hr_pos, hr_le⟩⟩
  rcases hball_bounds with ⟨ht_ball, hint_ball, hint_closed⟩
  have hdisj_bs : Disjoint (ball x r) (sphere x r) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ (mem_ball.mp hu).ne (mem_sphere.mp hv)
  have hmass_split : P.real (closedBall x r) = P.real (ball x r) + P.real (sphere x r) := by
    rw [← Metric.ball_union_sphere, measureReal_union hdisj_bs isClosed_sphere.measurableSet]
  have hint_split : ∫ u in closedBall x r, g u ∂P =
      (∫ u in ball x r, g u ∂P) + ∫ u in sphere x r, g u ∂P := by
    rw [← Metric.ball_union_sphere,
      setIntegral_union hdisj_bs isClosed_sphere.measurableSet
        hg_int.integrableOn hg_int.integrableOn]
  let θ : ℝ :=
    if P.real (sphere x r) = 0 then 0 else (t - P.real (ball x r)) / P.real (sphere x r)
  have hθ_prop : (0 ≤ θ ∧ θ ≤ 1) ∧ P.real (ball x r) + θ * P.real (sphere x r) = t := by
    dsimp [θ]
    split_ifs with hsp
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      linarith
    · have hsp_pos : 0 < P.real (sphere x r) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hsp)
      refine ⟨⟨div_nonneg (by linarith) hsp_pos.le,
        (div_le_one hsp_pos).mpr (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ hsp]
      ring
  rcases hθ_prop with ⟨⟨hθ₀, hθ₁⟩, hθ_mass⟩
  let A : Set (𝒳 × ℝ) := (ball x r ×ˢ univ) ∪ (sphere x r ×ˢ Iic θ)
  have hA_disj : Disjoint (ball x r ×ˢ (univ : Set ℝ)) (sphere x r ×ˢ Iic θ) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ Set.disjoint_left.mp hdisj_bs h1.1 h2.1
  have hA1_meas : MeasurableSet (ball x r ×ˢ (univ : Set ℝ)) :=
    measurableSet_ball.prod MeasurableSet.univ
  have hA2_meas : MeasurableSet (sphere x r ×ˢ Iic θ) :=
    isClosed_sphere.measurableSet.prod measurableSet_Iic
  refine ⟨A, hA1_meas.union hA2_meas, ?_, ?_, ?_⟩
  · dsimp [A]
    rw [measureReal_union hA_disj hA2_meas]
    have hm1 : (P.prod unif01).real (ball x r ×ˢ univ) = P.real (ball x r) := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hm2 : (P.prod unif01).real (sphere x r ×ˢ Iic θ) = P.real (sphere x r) * θ := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, unif01_real_Iic hθ₀ hθ₁]
    rw [hm1, hm2]
    linarith
  · have hg_prod_int : Integrable (fun p : 𝒳 × ℝ ↦ g p.1) (P.prod unif01) :=
      hg_int.comp_fst unif01
    dsimp [A]
    rw [setIntegral_union hA_disj hA2_meas hg_prod_int.integrableOn hg_prod_int.integrableOn]
    have hi1 : ∫ p in ball x r ×ˢ (univ : Set ℝ), g p.1 ∂(P.prod unif01) =
        ∫ u in ball x r, g u ∂P := by
      rw [← Measure.prod_restrict]
      simpa using integral_prod_mul (μ := P.restrict (ball x r))
        (ν := unif01.restrict univ) g (fun _ : ℝ ↦ (1 : ℝ))
    have hi2 : ∫ p in sphere x r ×ˢ Iic θ, g p.1 ∂(P.prod unif01) =
        θ * ∫ u in sphere x r, g u ∂P := by
      rw [← Measure.prod_restrict]
      have hp := integral_prod_mul (μ := P.restrict (sphere x r))
        (ν := unif01.restrict (Iic θ)) g (fun _ : ℝ ↦ (1 : ℝ))
      have huniv_θ : (unif01.restrict (Iic θ)).real univ = θ := by
        rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
          unif01_real_Iic hθ₀ hθ₁]
      simp only [mul_one, integral_const, smul_eq_mul, huniv_θ] at hp
      linarith
    rw [hi1, hi2]
    calc (∫ u in ball x r, g u ∂P) + θ * ∫ u in sphere x r, g u ∂P
        = (1 - θ) * (∫ u in ball x r, g u ∂P) +
            θ * ((∫ u in ball x r, g u ∂P) + ∫ u in sphere x r, g u ∂P) := by ring
      _ = (1 - θ) * (∫ u in ball x r, g u ∂P) +
            θ * (∫ u in closedBall x r, g u ∂P) := by rw [← hint_split]
      _ ≤ (1 - θ) * (ε * P.real (ball x r)) + θ * (ε * P.real (closedBall x r)) :=
          add_le_add (mul_le_mul_of_nonneg_left hint_ball (sub_nonneg.mpr hθ₁))
            (mul_le_mul_of_nonneg_left hint_closed hθ₀)
      _ = ε * (P.real (ball x r) + θ * P.real (sphere x r)) := by
          rw [hmass_split]; ring
      _ = ε * t := by rw [hθ_mass]
  · intro u v hu hv
    dsimp [A] at hu hv
    have hv_not_ball : r ≤ dist v.1 x := by
      by_contra hlt
      exact hv (Or.inl ⟨mem_ball.mpr (lt_of_not_ge hlt), trivial⟩)
    rcases hu with ⟨hu_ball, _⟩ | ⟨hu_sp, hu_w⟩
    · exact Or.inl ((mem_ball.mp hu_ball).trans_le hv_not_ball)
    · rw [mem_sphere] at hu_sp
      rcases hv_not_ball.eq_or_lt with hveq | hvlt
      · refine Or.inr ⟨hu_sp.trans hveq, ?_⟩
        have hv_sp : v.1 ∈ sphere x r := mem_sphere.mpr hveq.symm
        have hv_gt : θ < v.2 := by
          by_contra hle
          exact hv (Or.inr ⟨hv_sp, mem_Iic.mpr (le_of_not_gt hle)⟩)
        exact (mem_Iic.mp hu_w).trans_lt hv_gt
      · exact Or.inl (hu_sp.symm ▸ hvlt)

private lemma sum_knnIndices_comp_tupleSort_le {𝒳 : Type*} [PseudoMetricSpace 𝒳] {n k : ℕ}
    {z : Fin n → 𝒳 × ℝ} (hw : Function.Injective (fun i ↦ (z i).2)) (x : 𝒳)
    {g : 𝒳 → ℝ} (hg_nn : ∀ u, 0 ≤ g u) {A : Set (𝒳 × ℝ)}
    (hA_down : ∀ u v : 𝒳 × ℝ, u ∈ A → v ∉ A →
      dist u.1 x < dist v.1 x ∨ (dist u.1 x = dist v.1 x ∧ u.2 < v.2))
    (hk_cnt : (k : ℝ) ≤ ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z i)) :
    ∑ r ∈ knnIndices ((fun i ↦ (z i).1) ∘ Tuple.sort (fun i ↦ (z i).2)) x k,
        g ((z (Tuple.sort (fun i ↦ (z i).2) r)).1) ≤
      ∑ i : Fin n, A.indicator (fun p ↦ g p.1) (z i) := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ (z i).2)
  have hstrict : StrictMono (fun r : Fin n ↦ (z (σ r)).2) :=
    (Tuple.monotone_sort (fun i ↦ (z i).2)).strictMono_of_injective (hw.comp σ.injective)
  have hcard_ge : k ≤ (Finset.univ.filter fun s : Fin n ↦ z (σ s) ∈ A).card := by
    have hsum_eq : ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z i) =
        ((Finset.univ.filter fun s : Fin n ↦ z (σ s) ∈ A).card : ℝ) := by
      rw [← Equiv.sum_comp σ (fun j ↦ A.indicator (fun _ ↦ (1 : ℝ)) (z j))]
      have h1 : (∑ s : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z (σ s))) =
          ∑ s : Fin n, if z (σ s) ∈ A then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by
          by_cases hs : z (σ s) ∈ A
          · rw [Set.indicator_of_mem hs, ite_eq_left_iff.mpr fun hc ↦ absurd hs hc]
          · rw [Set.indicator_of_notMem hs, ite_eq_right_iff.mpr fun hc ↦ absurd hc hs]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mp (hk_cnt.trans_eq hsum_eq)
  have hsub : knnIndices ((fun i ↦ (z i).1) ∘ σ) x k ⊆
      Finset.univ.filter (fun r : Fin n ↦ z (σ r) ∈ A) := by
    intro r hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, ?_⟩
    by_contra hnot
    have hlt := mem_knnIndices_iff_natCard.mp hr
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlt
    have hA_sub : (Finset.univ.filter fun s : Fin n ↦ z (σ s) ∈ A) ⊆
        Finset.univ.filter (fun s : Fin n ↦
          dist (z (σ s)).1 x < dist (z (σ r)).1 x ∨
            (dist (z (σ s)).1 x = dist (z (σ r)).1 x ∧ s < r)) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ s, ?_⟩
      rcases hA_down (z (σ s)) (z (σ r)) hs.2 hnot with hd | ⟨heq, hw_lt⟩
      · exact Or.inl hd
      · exact Or.inr ⟨heq, hstrict.lt_iff_lt.mp hw_lt⟩
    exact not_lt_of_ge (hcard_ge.trans (Finset.card_le_card hA_sub)) hlt
  calc ∑ r ∈ knnIndices ((fun i ↦ (z i).1) ∘ σ) x k, g ((z (σ r)).1)
      ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ z (σ r) ∈ A), g ((z (σ r)).1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hg_nn _
    _ = ∑ r : Fin n, A.indicator (fun p ↦ g p.1) (z (σ r)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : z (σ r) ∈ A
        · rw [Set.indicator_of_mem hr, ite_eq_left_iff.mpr fun hc ↦ absurd hr hc]
        · rw [Set.indicator_of_notMem hr, ite_eq_right_iff.mpr fun hc ↦ absurd hc hr]
    _ = ∑ i : Fin n, A.indicator (fun p ↦ g p.1) (z i) :=
        Equiv.sum_comp σ (fun j ↦ A.indicator (fun p ↦ g p.1) (z j))

/-- Sphere-splitting exponential concentration bound for the $k$-NN bias sum
$\sum_{i \in N_k(X; x)} g(X_i)$ at any point $x$ whose closed-ball averages up to radius $r_0$ are
bounded by $\varepsilon$, whenever $2 k / n \le P(\overline{B}(x, r_0))$. -/
theorem measureReal_knnBiasSum_ge_le {𝒳 : Type*} [MetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] [SecondCountableTopology 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (x : 𝒳) {n k : ℕ} (hk₀ : 0 < k) (hn₀ : 0 < n) {r₀ ε B : ℝ} (hr₀ : 0 < r₀)
    (ht_le : 2 * (k : ℝ) / (n : ℝ) ≤ P.real (closedBall x r₀)) (hε : 0 < ε) (hB : 0 < B)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ u, 0 ≤ g u ∧ g u ≤ B) (hgx : g x = 0)
    (havg : ∀ s ∈ Ioc 0 r₀, ∫ u in closedBall x s, g u ∂P ≤ ε * P.real (closedBall x s)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x_vec | 6 * ε * (k : ℝ) ≤ ∑ i ∈ knnIndices x_vec x k, g (x_vec i)} ≤
      Real.exp (-(k : ℝ) / 6) + Real.exp (-(ε / B) * (k : ℝ)) := by
  have _ : IsProbabilityMeasure unif01 := isProbabilityMeasure_unif01
  let t : ℝ := 2 * (k : ℝ) / (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have hg_int : Integrable g P :=
    (integrable_const B).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (hg_bdd u).1]; exact (hg_bdd u).2)
  obtain ⟨A, hA_meas, hA_mass, hA_int, hA_down⟩ :=
    exists_sphereSplitSet P x hr₀ ht_pos ht_le hε.le hg_int hgx havg
  let ν : Measure (𝒳 × ℝ) := P.prod unif01
  let Q : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let e := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 ℝ (Fin n)
  have hmp_e := measurePreserving_arrowProdEquivProdArrow 𝒳 ℝ (Fin n)
    (fun _ ↦ P) (fun _ ↦ unif01)
  rcases map_comp_tupleSort_prod P n with ⟨hΦ_meas, hΦ_map⟩
  let Ψ : (Fin n → 𝒳 × ℝ) → (Fin n → 𝒳) :=
    (fun pq : (Fin n → 𝒳) × (Fin n → ℝ) ↦ pq.1 ∘ Tuple.sort pq.2) ∘ e
  have hΨ_meas : Measurable Ψ := hΦ_meas.comp e.measurable
  have hΨ_map : Q.map Ψ = Measure.pi fun _ : Fin n ↦ P := by
    rw [← Measure.map_map hΦ_meas e.measurable, hmp_e.map_eq, hΦ_map]
  let E_target : Set (Fin n → 𝒳) :=
    {x_vec | 6 * ε * (k : ℝ) ≤ ∑ i ∈ knnIndices x_vec x k, g (x_vec i)}
  have hE_meas : MeasurableSet E_target := by
    have hE_eq : E_target =
        {x_vec | 6 * ε * (k : ℝ) ≤
          (k : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x k i * g (x_vec i)} := by
      ext x_vec
      simp only [E_target, mem_ofPred_eq]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
      have h1 := knnRegression_eq_linearSmoother x_vec (fun i ↦ g (x_vec i)) k x
      rw [knnRegression_apply, linearSmoother_apply] at h1
      have h2 : ∑ i ∈ knnIndices x_vec x k, g (x_vec i) =
          (k : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x k i * g (x_vec i) := by
        calc ∑ i ∈ knnIndices x_vec x k, g (x_vec i)
            = (k : ℝ) * ((k : ℝ)⁻¹ * ∑ i ∈ knnIndices x_vec x k, g (x_vec i)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
          _ = (k : ℝ) * ∑ i : Fin n, knnUniformWeight x_vec x k i * g (x_vec i) := by rw [h1]
      rw [h2]
    rw [hE_eq]
    refine measurableSet_le measurable_const (measurable_const.mul ?_)
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_knnUniformWeight_comp measurable_id measurable_const k i).mul
      (hg_meas.comp (measurable_pi_apply i))
  have hae_inj : ∀ᵐ z ∂Q, Function.Injective (fun i ↦ (z i).2) := by
    have hmp_snd : MeasurePreserving (Prod.snd ∘ e) Q (Measure.pi fun _ : Fin n ↦ unif01) :=
      (MeasureTheory.measurePreserving_snd (μ := Measure.pi fun _ : Fin n ↦ P)
        (ν := Measure.pi fun _ : Fin n ↦ unif01)).comp hmp_e
    exact hmp_snd.quasiMeasurePreserving.ae (ae_injective_pi_unif01 n)
  let E_low : Set (Fin n → 𝒳 × ℝ) :=
    {z | ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z i) < (k : ℝ)}
  let E_up : Set (Fin n → 𝒳 × ℝ) :=
    {z | 6 * ε * (k : ℝ) ≤ ∑ i : Fin n, A.indicator (fun p ↦ g p.1) (z i)}
  have hae_sub : ∀ᵐ z ∂Q, z ∈ Ψ ⁻¹' E_target → z ∈ E_low ∪ E_up := by
    filter_upwards [hae_inj] with z hz_inj hz_mem
    by_cases hlt : ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (z i) < (k : ℝ)
    · exact Or.inl hlt
    · refine Or.inr ?_
      have hdom := sum_knnIndices_comp_tupleSort_le hz_inj x (fun u ↦ (hg_bdd u).1)
        hA_down (le_of_not_gt hlt)
      exact ( hz_mem : 6 * ε * (k : ℝ) ≤ _ ).trans hdom
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hmean_low : 2 * (k : ℝ) ≤ (n : ℝ) * ν.real A := by
    rw [hA_mass]
    dsimp [t]
    rw [mul_div_cancel₀ _ hn_ne]
  have hlow_bound : Q.real E_low ≤ Real.exp (-(k : ℝ) / 6) :=
    measureReal_pi_indicator_sum_lt_le ν hA_meas hmean_low
  let gA : 𝒳 × ℝ → ℝ := A.indicator (fun p ↦ g p.1)
  have hgA_meas : Measurable gA := (hg_meas.comp measurable_fst).indicator hA_meas
  have hgA_bdd : ∀ p, 0 ≤ gA p ∧ gA p ≤ B := fun p ↦ by
    dsimp [gA]
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]; exact hg_bdd p.1
    · rw [Set.indicator_of_notMem hp]; exact ⟨le_rfl, hB.le⟩
  have hmean_up : (n : ℝ) * ∫ p, gA p ∂ν ≤ 2 * ε * (k : ℝ) := by
    dsimp [gA]
    rw [integral_indicator hA_meas]
    calc (n : ℝ) * ∫ p in A, g p.1 ∂ν
        ≤ (n : ℝ) * (ε * t) := mul_le_mul_of_nonneg_left hA_int (Nat.cast_nonneg n)
      _ = 2 * ε * (k : ℝ) := by dsimp [t]; field_simp [hn_ne]
  have hup_bound : Q.real E_up ≤ Real.exp (-(ε / B) * (k : ℝ)) :=
    measureReal_pi_sum_ge_le ν hgA_meas hB hgA_bdd hmean_up
  have hQ_le : Q (Ψ ⁻¹' E_target) ≤ Q (E_low ∪ E_up) := measure_mono_ae hae_sub
  change (Measure.pi fun _ : Fin n ↦ P).real E_target ≤ _
  rw [← hΨ_map, measureReal_def, Measure.map_apply hΨ_meas hE_meas]
  calc (Q (Ψ ⁻¹' E_target)).toReal
      ≤ Q.real (E_low ∪ E_up) :=
        ENNReal.toReal_mono (measure_ne_top Q _) hQ_le
    _ ≤ Q.real E_low + Q.real E_up := measureReal_union_le _ _
    _ ≤ Real.exp (-(k : ℝ) / 6) + Real.exp (-(ε / B) * (k : ℝ)) :=
        add_le_add hlow_bound hup_bound

end BiasCoupling

end ProbabilityTheory
