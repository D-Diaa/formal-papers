module

public import PaperLib.Optimization.Convex.ConsensusBased.DiscreteMeanField
public import PaperLib.Optimization.Convex.ConsensusBased.SoftminStability

/-!
# Coupled Mean-Field Particles and Fourth-Moment Supermartingale Bounds

This module defines the coupled `N`-particle i.i.d. discrete-time mean-field ensemble on
`ConsensusBased.cboCanonicalSpace`, proves its exact product-measure law, establishes the
zero-mean i.i.d. Hilbert-space second-moment identity, and proves the discrete-time supermartingale
maximal inequality for the coupled empirical fourth-moment Lyapunov process.

## Main declarations

- `ConsensusBased.cboCanonicalEquivStep`, `ConsensusBased.measurePreserving_cboCanonicalEquivStep`:
  measurable equivalence splitting the `(K + 1)`-step canonical space into the `K`-step space and
  the final Gaussian noise slice.
- `ConsensusBased.meanFieldParticlesFin`, `ConsensusBased.hasLaw_meanFieldParticlesFin`: coupled
  i.i.d. discrete-time mean-field ensemble whose law is the `N`-fold product of
  `ConsensusBased.meanFieldLaw`.
- `ConsensusBased.integral_norm_sum_sq_indep_zero_mean`: exact second-moment identity for sums of
  `N` i.i.d. zero-mean Hilbert-space random vectors.
- `ConsensusBased.coupledMomentLyapunov`, `ConsensusBased.cboCouplingGoodEvent`,
  `ConsensusBased.supermartingale_maximal_ineq`: discrete supermartingale maximal inequality
  controlling the probability that the coupled empirical fourth moments exceed a threshold `R`.

## References

- M. Fornasier, T. Klock, and K. Riedl, *Consensus-based optimization methods converge globally*,
  SIAM J. Optim. **34** (2024), no. 3, 2973–3004, Section 3.3 (mean-field approximation).
  DOI: `10.1137/22M1527805`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace Topology

open ConsensusBased

namespace PaperLib.ConsensusBased
/-! ### Canonical step equivalence and coupled mean-field particles -/

/-- Measurable equivalence splitting the `(K + 1)`-step canonical probability space into the
`K`-step canonical space and the last noise slice `Fin N → EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def cboCanonicalEquivStep (d N K : ℕ) :
    cboCanonicalSpace d N (K + 1) ≃ᵐ
      cboCanonicalSpace d N K × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  ((MeasurableEquiv.refl (Fin N → EuclideanSpace ℝ (Fin d))).prodCongr
    ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (K + 1) ↦ Fin N → EuclideanSpace ℝ (Fin d)) (Fin.last K)).trans
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → G} (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]

lemma cboCanonicalEquivStep_apply (d N K : ℕ) (p : cboCanonicalSpace d N (K + 1)) :
    cboCanonicalEquivStep d N K p =
      ((p.1, fun k : Fin K ↦ p.2 k.castSucc), p.2 (Fin.last K)) := by
  refine Prod.ext (Prod.ext rfl (funext fun k ↦ ?_)) rfl
  change p.2 ((Fin.last K).succAbove k) = p.2 k.castSucc
  rw [Fin.succAbove_last]

/-- `cboCanonicalEquivStep` preserves the canonical product law. -/
theorem measurePreserving_cboCanonicalEquivStep (d N K : ℕ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ₀] :
    MeasurePreserving (cboCanonicalEquivStep d N K)
      (cboCanonicalLaw N (K + 1) ρ₀)
      ((cboCanonicalLaw N K ρ₀).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ γ
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Fin N → E) (Fin.last K))
      (Measure.pi fun _ : Fin (K + 1) ↦ μN) (μN.prod (Measure.pi fun _ : Fin K ↦ μN)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ μN) (Fin.last K)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Fin N → E) (Fin.last K)).trans
        MeasurableEquiv.prodComm)
      (Measure.pi fun _ : Fin (K + 1) ↦ μN) ((Measure.pi fun _ : Fin K ↦ μN).prod μN) :=
    Measure.measurePreserving_swap.comp h1
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin N ↦ ρ₀)).prod h2
  have h4 := (measurePreserving_prodAssoc (μa := Measure.pi fun _ : Fin N ↦ ρ₀)
    (μb := Measure.pi fun _ : Fin K ↦ μN) (μc := μN)).symm
  rw [cboCanonicalLaw_def, cboCanonicalLaw_def]
  exact h4.comp h3

/-- Coupled `N`-particle discrete-time mean-field ensemble driven by the same initial data and
Gaussian noise increments as `isotropicEulerMaruyamaFin`. -/
@[expose] noncomputable def meanFieldParticlesFin {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β Δt lam σ : ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (K : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin K → Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d))
  | 0, x₀, _ => x₀
  | K + 1, x₀, ηFin =>
    let xk := meanFieldParticlesFin f β Δt lam σ ρ₀ K x₀ (fun k ↦ ηFin k.castSucc)
    let m := meanFieldConsensus f β Δt lam σ ρ₀ K
    fun i ↦ meanFieldStepMap Δt lam σ m (xk i, ηFin (Fin.last K) i)

@[simp]
lemma meanFieldParticlesFin_zero {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin 0 → Fin N → EuclideanSpace ℝ (Fin d)) :
    meanFieldParticlesFin f β Δt lam σ ρ₀ 0 x₀ ηFin = x₀ := rfl

@[simp]
lemma meanFieldParticlesFin_succ {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (K : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin (K + 1) → Fin N → EuclideanSpace ℝ (Fin d)) :
    meanFieldParticlesFin f β Δt lam σ ρ₀ (K + 1) x₀ ηFin =
      fun i ↦ meanFieldStepMap Δt lam σ (meanFieldConsensus f β Δt lam σ ρ₀ K)
        (meanFieldParticlesFin f β Δt lam σ ρ₀ K x₀ (fun k ↦ ηFin k.castSucc) i,
          ηFin (Fin.last K) i) := rfl

lemma continuous_meanFieldParticlesFin {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    Continuous (fun p : cboCanonicalSpace d N K ↦
      meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2) := by
  induction K with
  | zero => exact continuous_fst
  | succ K ih =>
    refine continuous_pi fun i ↦ ?_
    have hprev : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦
        meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 (fun k ↦ p.2 k.castSucc) i) :=
      (continuous_apply i).comp
        (ih.comp (continuous_fst.prodMk
          (continuous_pi fun k ↦ (continuous_apply k.castSucc).comp continuous_snd)))
    have hnoise : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦ p.2 (Fin.last K) i) :=
      (continuous_apply i).comp ((continuous_apply (Fin.last K)).comp continuous_snd)
    exact (continuous_meanFieldStepMap Δt lam σ _).comp (hprev.prodMk hnoise)

/-- The `K`-step coupled mean-field particles are i.i.d. with law `meanFieldLaw ... K`. -/
theorem hasLaw_meanFieldParticlesFin {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ₀] (K : ℕ) :
    Measure.map (fun p : cboCanonicalSpace d N K ↦ meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2)
      (cboCanonicalLaw N K ρ₀) =
      Measure.pi (fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  induction K with
  | zero =>
    rw [cboCanonicalLaw_def, meanFieldLaw_zero]
    exact measurePreserving_fst.map_eq
  | succ K ih =>
    let ρk : Measure E := meanFieldLaw f β Δt lam σ ρ₀ K
    let m : E := meanFieldConsensus f β Δt lam σ ρ₀ K
    let Φ : (Fin N → E) × (Fin N → E) → (Fin N → E) :=
      fun q i ↦ meanFieldStepMap Δt lam σ m (q.1 i, q.2 i)
    let Ψ : cboCanonicalSpace d N K × (Fin N → E) → (Fin N → E) × (Fin N → E) :=
      Prod.map (fun q : cboCanonicalSpace d N K ↦ meanFieldParticlesFin f β Δt lam σ ρ₀ K q.1 q.2)
        id
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun i ↦ (continuous_meanFieldStepMap Δt lam σ m).measurable.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hXbar_meas : Measurable (fun q : cboCanonicalSpace d N K ↦
        meanFieldParticlesFin f β Δt lam σ ρ₀ K q.1 q.2) :=
      (continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ K).measurable
    have hΨ_meas : Measurable Ψ := hXbar_meas.prodMap measurable_id
    have hcomp :
        (fun p : cboCanonicalSpace d N (K + 1) ↦
          meanFieldParticlesFin f β Δt lam σ ρ₀ (K + 1) p.1 p.2) =
        Φ ∘ Ψ ∘ cboCanonicalEquivStep d N K := by
      funext p
      simp only [Function.comp_apply, cboCanonicalEquivStep_apply, Ψ, Prod.map_apply, id_eq, Φ,
        meanFieldParticlesFin_succ]
      rfl
    have hmp_step := measurePreserving_cboCanonicalEquivStep d N K ρ₀
    have hmp_arr := measurePreserving_arrowProdEquivProdArrow E E (Fin N)
      (fun _ : Fin N ↦ ρk) (fun _ : Fin N ↦ γ)
    have hstep_meas : Measurable (meanFieldStepMap Δt lam σ m) :=
      (continuous_meanFieldStepMap Δt lam σ m).measurable
    rw [hcomp, ← Measure.map_map hΦ_meas (hΨ_meas.comp (cboCanonicalEquivStep d N K).measurable),
      ← Measure.map_map hΨ_meas (cboCanonicalEquivStep d N K).measurable,
      hmp_step.map_eq]
    have hprod_map :
        ((cboCanonicalLaw N K ρ₀).prod (Measure.pi fun _ : Fin N ↦ γ)).map Ψ =
          (Measure.pi fun _ : Fin N ↦ ρk).prod (Measure.pi fun _ : Fin N ↦ γ) := by
      dsimp [Ψ]
      rw [← Measure.map_prod_map _ _ hXbar_meas measurable_id, ih, Measure.map_id]
    rw [hprod_map, ← hmp_arr.map_eq,
      Measure.map_map hΦ_meas (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)).measurable]
    have hΦ_arr :
        (Φ ∘ MeasurableEquiv.arrowProdEquivProdArrow E E (Fin N)) =
          fun z i ↦ meanFieldStepMap Δt lam σ m (z i) := by
      funext z i
      rfl
    rw [hΦ_arr, Measure.pi_map_pi (fun _ : Fin N ↦ hstep_meas.aemeasurable)]
    rfl

/-! ### Monte Carlo second-moment identity for i.i.d. zero-mean vectors -/

/-- For distinct indices `i ≠ j : Fin N`, the pair evaluation map `x ↦ (x i, x j)` preserves
the `N`-fold product probability measure `ρ^⊗N` to `ρ.prod ρ`. -/
private lemma measurePreserving_eval_pair {α : Type*} [MeasurableSpace α] {N : ℕ}
    (ρ : Measure α) [IsProbabilityMeasure ρ] {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin N → α ↦ (x i, x j))
      (Measure.pi fun _ : Fin N ↦ ρ) (ρ.prod ρ) := by
  classical
  have hmeas : Measurable (fun x : Fin N → α ↦ (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hmeas, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht)]
  let S : Fin N → Set α := fun k ↦ if k = i then s else if k = j then t else Set.univ
  have hpre : (fun x : Fin N → α ↦ (x i, x j)) ⁻¹' (s ×ˢ t) = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, S]
    constructor
    · rintro ⟨hi, hj⟩ k
      split_ifs with hki hkj
      · rwa [hki]
      · rwa [hkj]
      · trivial
    · intro h
      have h1 := h i
      have h2 := h j
      simp only [↓reduceIte] at h1
      simp only [hij.symm, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hSi : S i = s := by simp [S]
  have hSj : S j = t := by simp [S, hij.symm]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ρ (S k) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [S, hki, hkj]
  rw [hSi, hSj, hrest, mul_one]

/-- Exact second-moment identity for sums of `N` i.i.d. zero-mean random vectors in
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_norm_sum_sq_indep_zero_mean {d N : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW_meas : Measurable W) (hW_int : Integrable W ρ)
    (hW_sq : Integrable (fun z ↦ ‖W z‖ ^ 2) ρ) (hW_zero : ∫ z, W z ∂ρ = 0) :
    Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ‖∑ i : Fin N, W (x i)‖ ^ 2)
        (Measure.pi fun _ : Fin N ↦ ρ) ∧
      ∫ x : Fin N → EuclideanSpace ℝ (Fin d), ‖∑ i : Fin N, W (x i)‖ ^ 2
          ∂(Measure.pi fun _ : Fin N ↦ ρ) =
        (N : ℝ) * ∫ z, ‖W z‖ ^ 2 ∂ρ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ ρ
  have hexpand (x : Fin N → E) :
      ‖∑ i : Fin N, W (x i)‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ⟪W (x i), W (x j)⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hterm_int_and_val (i j : Fin N) :
      Integrable (fun x : Fin N → E ↦ ⟪W (x i), W (x j)⟫) μ ∧
        ∫ x : Fin N → E, ⟪W (x i), W (x j)⟫ ∂μ =
          if i = j then ∫ z, ‖W z‖ ^ 2 ∂ρ else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ρ) i
      exact ⟨hmp.integrable_comp_of_integrable hW_sq,
        integral_comp_measurePreserving hmp hW_sq.aestronglyMeasurable⟩
    · simp only [hij, ↓reduceIte]
      have hmp := measurePreserving_eval_pair ρ hij
      have hpair_int : Integrable (fun p : E × E ↦ ⟪W p.1, W p.2⟫) (ρ.prod ρ) := by
        have hdom : Integrable (fun p : E × E ↦ ‖W p.1‖ * ‖W p.2‖) (ρ.prod ρ) :=
          hW_int.norm.mul_prod hW_int.norm
        refine hdom.mono'
          (continuous_inner.measurable.comp
            ((hW_meas.comp measurable_fst).prodMk
              (hW_meas.comp measurable_snd))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm (W p.1) (W p.2)
      refine ⟨hmp.integrable_comp_of_integrable hpair_int, ?_⟩
      change ∫ x : Fin N → E, (fun p : E × E ↦ ⟪W p.1, W p.2⟫) (x i, x j) ∂μ = 0
      rw [integral_comp_measurePreserving hmp hpair_int.aestronglyMeasurable,
        integral_prod _ hpair_int]
      have hinner (a : E) : ∫ b : E, ⟪W a, W b⟫ ∂ρ = 0 := by
        have hcomm := (innerSL ℝ (W a)).integral_comp_comm hW_int
        simpa [hW_zero] using hcomm
      simp [hinner]
  have hint_all : Integrable (fun x : Fin N → E ↦ ‖∑ i : Fin N, W (x i)‖ ^ 2) μ := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hterm_int_and_val i j).1
  refine ⟨hint_all, ?_⟩
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hterm_int_and_val i j).1]
  have hrow (i : Fin N) :
      ∫ x : Fin N → E, (∑ j : Fin N, ⟪W (x i), W (x j)⟫) ∂μ = ∫ z, ‖W z‖ ^ 2 ∂ρ := by
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hterm_int_and_val i j).1]
    simp_rw [(hterm_int_and_val i _).2]
    simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The shifted Gibbs residual `x ↦ shiftGibbsWeight f xStar β x • (x - meanFieldSoftmin f β ρ)`
has zero mean under `ρ`. -/
theorem integral_shiftGibbsWeight_sub_meanFieldSoftmin_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] {β : ℝ}
    (hf_cont : Continuous f) (hmin : ∀ x, f xStar ≤ f x) (hβ : 0 < β)
    (hint : Integrable (fun x ↦ ‖x‖) ρ) :
    let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ shiftGibbsWeight f xStar β x • (x - meanFieldSoftmin f β ρ)
    Integrable W ρ ∧ ∫ x, W x ∂ρ = 0 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let m : E := meanFieldSoftmin f β ρ
  let w : E → ℝ := fun x ↦ Real.exp (-(β * f x))
  let ws : E → ℝ := fun x ↦ shiftGibbsWeight f xStar β x
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp ((continuous_const.mul hf_cont).neg)
  have hws_cont : Continuous ws :=
    Real.continuous_exp.comp ((continuous_const.mul (hf_cont.sub continuous_const)).neg)
  have hws_eq (x : E) : ws x = Real.exp (β * f xStar) * w x := by
    dsimp [ws, w]
    rw [shiftGibbsWeight_def, ← Real.exp_add]
    congr 1; ring
  have hw_le (x : E) : w x ≤ Real.exp (-(β * f xStar)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hmin x) hβ.le))
  have hw_int : Integrable w ρ := by
    refine (integrable_const (Real.exp (-(β * f xStar)))).mono' hw_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hw_le x
  have hw_vec_int : Integrable (fun x ↦ w x • x) ρ := by
    refine (hint.const_mul (Real.exp (-(β * f xStar)))).mono'
      (hw_cont.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg x)
  have hW_int : Integrable (fun x ↦ ws x • (x - m)) ρ := by
    refine (hint.add (integrable_const ‖m‖)).mono'
      (hws_cont.smul (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (shiftGibbsWeight_pos f xStar β x)]
    have h1 := shiftGibbsWeight_le_one hmin hβ.le x
    calc ws x * ‖x - m‖ ≤ 1 * ‖x - m‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖x - m‖ := one_mul _
      _ ≤ ‖x‖ + ‖m‖ := norm_sub_le x m
  have hZ_pos : 0 < ∫ x, w x ∂ρ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ Real.exp_nonneg _) hw_int]
    have hsupp : Function.support w = Set.univ := by
      ext x; simp [w, (Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  refine ⟨hW_int, ?_⟩
  have hrew : (fun x : E ↦ ws x • (x - m)) =
      fun x : E ↦ Real.exp (β * f xStar) • (w x • x - w x • m) := by
    funext x
    rw [hws_eq x, smul_sub, mul_smul, mul_smul, ← smul_sub]
  rw [hrew, integral_smul, integral_sub hw_vec_int (hw_int.smul_const m), integral_smul_const]
  have hm_eq : (∫ x, w x ∂ρ) • m = ∫ x, w x • x ∂ρ := by
    dsimp [m]
    rw [meanFieldSoftmin_def, smul_smul, mul_inv_cancel₀ hZ_pos.ne', one_smul]
  rw [hm_eq, sub_self, smul_zero]

/-! ### Empirical fourth-moment Lyapunov process and discrete supermartingale bound -/

/-- Empirical fourth moment `N⁻¹ ∑_i ‖x i - xStar‖^4` of an `N`-particle configuration. -/
@[expose] noncomputable def empiricalFourthMoment {d N : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4

lemma empiricalFourthMoment_def {d N : ℕ}
    (xStar : EuclideanSpace ℝ (Fin d)) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalFourthMoment xStar x = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4 :=
  rfl

lemma empiricalFourthMoment_nonneg {d N : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalFourthMoment xStar x := by
  dsimp [empiricalFourthMoment]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)

lemma continuous_empiricalFourthMoment {d N : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (empiricalFourthMoment (N := N) xStar) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_norm.pow 4).comp ((continuous_apply i).sub continuous_const))

/-- Discounted coupled fourth-moment Lyapunov process dominating both the `N`-particle system
and the coupled mean-field ensemble. -/
@[expose] noncomputable def coupledMomentLyapunov {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (β Δt lam σ C₄ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (p : cboCanonicalSpace d N k) : ℝ :=
  ((1 + C₄ * Δt) ^ k)⁻¹ *
    ((empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
      (empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1))

lemma coupledMomentLyapunov_def {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (β Δt lam σ C₄ : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (p : cboCanonicalSpace d N k) :
    coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p =
      ((1 + C₄ * Δt) ^ k)⁻¹ *
        ((empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
          (empiricalFourthMoment xStar
            (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1)) :=
  rfl

/-- Recursively defined adapted good event on `cboCanonicalSpace d N k` where the discounted
Lyapunov process remains bounded by `R` at all steps `0, 1, ..., k`. -/
@[expose] noncomputable def cboCouplingGoodEvent {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (β Δt lam σ C₄ R : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (k : ℕ) → Set (cboCanonicalSpace d N k)
  | 0 => {p | coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ≤ R}
  | k + 1 =>
    {p | (cboCanonicalEquivStep d N k p).1 ∈
        cboCouplingGoodEvent f xStar β Δt lam σ C₄ R ρ₀ k ∧
      coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ (k + 1) p ≤ R}

lemma coupledMomentLyapunov_nonneg {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    {β Δt lam σ C₄ : ℝ} (h1C : 0 ≤ 1 + C₄ * Δt)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) (p : cboCanonicalSpace d N k) :
    0 ≤ coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p := by
  dsimp [coupledMomentLyapunov]
  have h1 := empiricalFourthMoment_nonneg xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2)
  have h2 := empiricalFourthMoment_nonneg xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h1C k)) (by linarith)

private lemma continuous_coupledMomentLyapunov {d N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (xStar : EuclideanSpace ℝ (Fin d)) (β Δt lam σ C₄ : ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Continuous (coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ k) :=
  continuous_const.mul
    ((((continuous_empiricalFourthMoment xStar).comp
        (continuous_isotropicEulerMaruyamaFin hf_cont β Δt lam σ k)).add continuous_const).add
      (((continuous_empiricalFourthMoment xStar).comp
        (continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ k)).add continuous_const))

lemma measurableSet_cboCouplingGoodEvent {d N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (xStar : EuclideanSpace ℝ (Fin d)) (β Δt lam σ C₄ R : ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    MeasurableSet (cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k) := by
  induction k with
  | zero =>
    exact measurableSet_le
      (continuous_coupledMomentLyapunov hf_cont xStar β Δt lam σ C₄ ρ₀ 0).measurable
      measurable_const
  | succ k ih =>
    change MeasurableSet
      ((fun p : cboCanonicalSpace d N (k + 1) ↦ (cboCanonicalEquivStep d N k p).1) ⁻¹'
        cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k ∩
        {p | coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ (k + 1) p ≤ R})
    refine MeasurableSet.inter ?_ ?_
    · exact ih.preimage (measurable_fst.comp (cboCanonicalEquivStep d N k).measurable)
    · exact measurableSet_le
        (continuous_coupledMomentLyapunov hf_cont xStar β Δt lam σ C₄ ρ₀ (k + 1)).measurable
        measurable_const

/-- One-step fourth-moment integrability and expectation bound over the `N`-particle Gaussian
noise slice `γ^⊗N`. -/
private lemma integral_empiricalFourthMoment_step_le {d N : ℕ} [NeZero N]
    {lam σ A₁ A₂ Δt : ℝ}
    (hstep : ∀ (x xBar xStar : EuclideanSpace ℝ (Fin d)),
      ∫ η, ‖meanFieldStepMap Δt lam σ xBar (x, η) - xStar‖ ^ 4
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        (1 + A₁ * Δt) * ‖x - xStar‖ ^ 4 + A₂ * Δt * ‖xBar - xStar‖ ^ 4)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (xBar xStar : EuclideanSpace ℝ (Fin d)) :
    let γN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    Integrable (fun η : Fin N → EuclideanSpace ℝ (Fin d) ↦
        empiricalFourthMoment xStar (fun i ↦ meanFieldStepMap Δt lam σ xBar (x i, η i))) γN ∧
      ∫ η : Fin N → EuclideanSpace ℝ (Fin d),
          empiricalFourthMoment xStar (fun i ↦ meanFieldStepMap Δt lam σ xBar (x i, η i)) ∂γN ≤
        (1 + A₁ * Δt) * empiricalFourthMoment xStar x + A₂ * Δt * ‖xBar - xStar‖ ^ 4 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let γN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ γ
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hi_int (i : Fin N) :
      Integrable (fun η : Fin N → E ↦ ‖meanFieldStepMap Δt lam σ xBar (x i, η i) - xStar‖ ^ 4)
        γN := by
    have h1 : Integrable (fun z : E ↦ ‖meanFieldStepMap Δt lam σ xBar (x i, z) - xStar‖ ^ 4) γ := by
      set a : E := x i + (Δt * lam) • (xBar - x i) - xStar
      set c : ℝ := |Real.sqrt Δt * σ * ‖xBar - x i‖|
      refine ((integrable_const (8 * ‖a‖ ^ 4)).add
          ((integrable_norm_pow_stdGaussian d 4).const_mul (8 * c ^ 4))).mono'
        (((continuous_norm.pow 4).comp (((continuous_meanFieldStepMap Δt lam σ xBar).comp
          (continuous_const.prodMk continuous_id)).sub continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      have hdiff : meanFieldStepMap Δt lam σ xBar (x i, z) - xStar =
          a + (Real.sqrt Δt * σ * ‖xBar - x i‖) • z := by
        dsimp [a]; rw [meanFieldStepMap_def]; abel
      rw [hdiff]
      have htri : ‖a + (Real.sqrt Δt * σ * ‖xBar - x i‖) • z‖ ≤ ‖a‖ + c * ‖z‖ := by
        have h1' := norm_add_le a ((Real.sqrt Δt * σ * ‖xBar - x i‖) • z)
        rw [norm_smul, Real.norm_eq_abs] at h1'
        exact h1'
      have h4 : (‖a‖ + c * ‖z‖) ^ 4 ≤ 8 * ‖a‖ ^ 4 + 8 * (c * ‖z‖) ^ 4 := by
        have h2 : (‖a‖ + c * ‖z‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * (c * ‖z‖) ^ 2 := by
          nlinarith only [sq_nonneg (‖a‖ - c * ‖z‖)]
        have h2sq := pow_le_pow_left₀ (sq_nonneg _) h2 2
        have h4' : (2 * ‖a‖ ^ 2 + 2 * (c * ‖z‖) ^ 2) ^ 2 ≤
            8 * ‖a‖ ^ 4 + 8 * (c * ‖z‖) ^ 4 := by
          nlinarith only [sq_nonneg (‖a‖ ^ 2 - (c * ‖z‖) ^ 2)]
        linarith only [show (‖a‖ + c * ‖z‖) ^ 4 = ((‖a‖ + c * ‖z‖) ^ 2) ^ 2 by ring, h2sq, h4']
      have hmul_pow : (c * ‖z‖) ^ 4 = c ^ 4 * ‖z‖ ^ 4 := mul_pow c ‖z‖ 4
      calc ‖a + (Real.sqrt Δt * σ * ‖xBar - x i‖) • z‖ ^ 4
            ≤ (‖a‖ + c * ‖z‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
        _ ≤ 8 * ‖a‖ ^ 4 + 8 * c ^ 4 * ‖z‖ ^ 4 := by linarith only [h4, hmul_pow]
    exact (measurePreserving_eval (fun _ : Fin N ↦ γ) i).integrable_comp_of_integrable h1
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hi_int i).const_mul _, ?_⟩
  dsimp [empiricalFourthMoment]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
  have hsum_le :
      ∑ i : Fin N, ∫ η : Fin N → E, ‖meanFieldStepMap Δt lam σ xBar (x i, η i) - xStar‖ ^ 4 ∂γN ≤
        ∑ i : Fin N, ((1 + A₁ * Δt) * ‖x i - xStar‖ ^ 4 + A₂ * Δt * ‖xBar - xStar‖ ^ 4) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ γ) i
    have hmeas_z : AEStronglyMeasurable
        (fun z ↦ ‖meanFieldStepMap Δt lam σ xBar (x i, z) - xStar‖ ^ 4) γ :=
      ((continuous_norm.comp (((continuous_meanFieldStepMap Δt lam σ xBar).comp
        (continuous_const.prodMk continuous_id)).sub continuous_const)).pow
          4).aestronglyMeasurable
    rw [integral_comp_measurePreserving hmp hmeas_z]
    exact hstep (x i) xBar xStar
  calc
    (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ η : Fin N → E, ‖meanFieldStepMap Δt lam σ xBar (x i, η i) - xStar‖ ^ 4 ∂γN
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ((1 + A₁ * Δt) * ‖x i - xStar‖ ^ 4 + A₂ * Δt * ‖xBar - xStar‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
    _ = (1 + A₁ * Δt) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 4) +
          A₂ * Δt * ‖xBar - xStar‖ ^ 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_add]
        field_simp [hN.ne']

/-- Helper extracting the `(k, p)` slice identities from `(cboCanonicalEquivStep d N k).symm`. -/
lemma cboCanonicalEquivStep_symm_eq {d N k : ℕ}
    (p : cboCanonicalSpace d N k) (η : Fin N → EuclideanSpace ℝ (Fin d)) :
    ((cboCanonicalEquivStep d N k).symm (p, η)).1 = p.1 ∧
      (fun j : Fin k ↦ ((cboCanonicalEquivStep d N k).symm (p, η)).2 j.castSucc) = p.2 ∧
      ((cboCanonicalEquivStep d N k).symm (p, η)).2 (Fin.last k) = η := by
  have hsymm := (cboCanonicalEquivStep d N k).apply_symm_apply (p, η)
  rw [cboCanonicalEquivStep_apply] at hsymm
  have hfst : (((cboCanonicalEquivStep d N k).symm (p, η)).1,
      fun j : Fin k ↦ ((cboCanonicalEquivStep d N k).symm (p, η)).2 j.castSucc) = p :=
    congrArg Prod.fst hsymm
  exact ⟨congrArg Prod.fst hfst, congrArg Prod.snd hfst, congrArg Prod.snd hsymm⟩

/-- Simultaneous integrability and supermartingale one-step drift bound for `coupledMomentLyapunov`,
together with global integrability of both empirical fourth moments at every step `k ≤ K`. -/
lemma coupledMomentLyapunov_integrable_and_supermartingale
    {d N K : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {β Δt lam σ A₁ A₂ C_m B C₄ : ℝ}
    (hf_cont : Continuous f)
    (hint4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ₀)
    (hΔt : 0 < Δt) (hC₄_pos : 0 < C₄) (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂)
    (hstep : ∀ (x xBar xStar : EuclideanSpace ℝ (Fin d)),
      ∫ η, ‖meanFieldStepMap Δt lam σ xBar (x, η) - xStar‖ ^ 4
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        (1 + A₁ * Δt) * ‖x - xStar‖ ^ 4 + A₂ * Δt * ‖xBar - xStar‖ ^ 4)
    (hmom_sm : ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)),
      ‖softminPoint f β x - xStar‖ ^ 4 ≤ C_m * (1 + empiricalFourthMoment xStar x))
    (hmbar_bd : ∀ k ≤ K, ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B)
    (hB_nn : 0 ≤ B)
    (hC₄_ge1 : A₁ + A₂ * C_m ≤ C₄)
    (hC₄_ge2 : A₁ + A₂ * B ^ 4 ≤ C₄) :
    (∀ k ≤ K,
      Integrable (fun p : cboCanonicalSpace d N k ↦
        empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2))
        (cboCanonicalLaw N k ρ₀) ∧
      Integrable (fun p : cboCanonicalSpace d N k ↦
        empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2))
        (cboCanonicalLaw N k ρ₀)) ∧
    (∀ k < K, ∀ p : cboCanonicalSpace d N k,
      let γN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
        Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
      let Ynext : cboCanonicalSpace d N k × (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun q ↦ coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ (k + 1)
          ((cboCanonicalEquivStep d N k).symm q)
      Integrable (fun η ↦ Ynext (p, η)) γN ∧
        ∫ η, Ynext (p, η) ∂γN ≤ coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let γN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ γ
  have h1C_pos : 0 < 1 + C₄ * Δt := by positivity
  have hslice (k : ℕ) (hk : k < K) (p : cboCanonicalSpace d N k) :
      let Xnext : (Fin N → E) → (Fin N → E) := fun η ↦
        isotropicEulerMaruyamaFin f β Δt lam σ (k + 1)
          ((cboCanonicalEquivStep d N k).symm (p, η)).1
          ((cboCanonicalEquivStep d N k).symm (p, η)).2
      let Xbarnext : (Fin N → E) → (Fin N → E) := fun η ↦
        meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1)
          ((cboCanonicalEquivStep d N k).symm (p, η)).1
          ((cboCanonicalEquivStep d N k).symm (p, η)).2
      (Integrable (fun η ↦ empiricalFourthMoment xStar (Xnext η)) γN ∧
        ∫ η, empiricalFourthMoment xStar (Xnext η) ∂γN + 1 ≤
          (1 + C₄ * Δt) *
            (empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1)) ∧
      (Integrable (fun η ↦ empiricalFourthMoment xStar (Xbarnext η)) γN ∧
        ∫ η, empiricalFourthMoment xStar (Xbarnext η) ∂γN + 1 ≤
          (1 + C₄ * Δt) *
            (empiricalFourthMoment xStar
              (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1)) := by
    dsimp only
    set xk := isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2
    set xbark := meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2
    have hXeq (η : Fin N → E) :
        isotropicEulerMaruyamaFin f β Δt lam σ (k + 1)
            ((cboCanonicalEquivStep d N k).symm (p, η)).1
            ((cboCanonicalEquivStep d N k).symm (p, η)).2 =
          fun i ↦ meanFieldStepMap Δt lam σ (softminPoint f β xk) (xk i, η i) := by
      obtain ⟨h1, h2, h3⟩ := cboCanonicalEquivStep_symm_eq p η
      rw [isotropicEulerMaruyamaFin_succ, h1, h2, h3]; rfl
    have hXbareq (η : Fin N → E) :
        meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1)
            ((cboCanonicalEquivStep d N k).symm (p, η)).1
            ((cboCanonicalEquivStep d N k).symm (p, η)).2 =
          fun i ↦ meanFieldStepMap Δt lam σ
            (meanFieldConsensus f β Δt lam σ ρ₀ k) (xbark i, η i) := by
      obtain ⟨h1, h2, h3⟩ := cboCanonicalEquivStep_symm_eq p η
      rw [meanFieldParticlesFin_succ, h1, h2, h3]
    obtain ⟨hXi, hXb⟩ := integral_empiricalFourthMoment_step_le hstep xk (softminPoint f β xk) xStar
    obtain ⟨hBi, hBb⟩ := integral_empiricalFourthMoment_step_le hstep xbark
      (meanFieldConsensus f β Δt lam σ ρ₀ k) xStar
    have hU_nn : 0 ≤ empiricalFourthMoment xStar xk := empiricalFourthMoment_nonneg xStar xk
    have hUbar_nn : 0 ≤ empiricalFourthMoment xStar xbark :=
      empiricalFourthMoment_nonneg xStar xbark
    refine ⟨⟨by simpa only [hXeq] using hXi, ?_⟩, ⟨by simpa only [hXbareq] using hBi, ?_⟩⟩
    · simp_rw [hXeq]
      have hsm := hmom_sm xk
      have hmul_sm : A₂ * Δt * ‖softminPoint f β xk - xStar‖ ^ 4 ≤
          A₂ * Δt * (C_m * (1 + empiricalFourthMoment xStar xk)) :=
        mul_le_mul_of_nonneg_left hsm (mul_nonneg hA₂_nn hΔt.le)
      have h1 : (A₁ + A₂ * C_m) * Δt * empiricalFourthMoment xStar xk ≤
          C₄ * Δt * empiricalFourthMoment xStar xk :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₄_ge1 hΔt.le) hU_nn
      have h2 : A₂ * C_m * Δt ≤ C₄ * Δt :=
        mul_le_mul_of_nonneg_right (by linarith only [hC₄_ge1, hA₁_nn]) hΔt.le
      have he1 : (1 + A₁ * Δt) * empiricalFourthMoment xStar xk +
          A₂ * Δt * (C_m * (1 + empiricalFourthMoment xStar xk)) + 1 =
          empiricalFourthMoment xStar xk + 1 +
            (A₁ + A₂ * C_m) * Δt * empiricalFourthMoment xStar xk + A₂ * C_m * Δt := by ring
      have he2 : (1 + C₄ * Δt) * (empiricalFourthMoment xStar xk + 1) =
          empiricalFourthMoment xStar xk + 1 +
            C₄ * Δt * empiricalFourthMoment xStar xk + C₄ * Δt := by ring
      linarith only [hXb, hmul_sm, h1, h2, he1, he2]
    · simp_rw [hXbareq]
      have hm4 : ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ^ 4 ≤ B ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) (hmbar_bd k hk.le) 4
      have hmul_m : A₂ * Δt * ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ^ 4 ≤
          A₂ * Δt * B ^ 4 :=
        mul_le_mul_of_nonneg_left hm4 (mul_nonneg hA₂_nn hΔt.le)
      have h1 : A₁ * Δt * empiricalFourthMoment xStar xbark ≤
          C₄ * Δt * empiricalFourthMoment xStar xbark :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (by nlinarith only [hC₄_ge2, hA₂_nn, pow_nonneg hB_nn 4]) hΔt.le)
          hUbar_nn
      have h2 : A₂ * B ^ 4 * Δt ≤ C₄ * Δt :=
        mul_le_mul_of_nonneg_right (by linarith only [hC₄_ge2, hA₁_nn]) hΔt.le
      have he1 : (1 + A₁ * Δt) * empiricalFourthMoment xStar xbark + A₂ * Δt * B ^ 4 + 1 =
          empiricalFourthMoment xStar xbark + 1 +
            A₁ * Δt * empiricalFourthMoment xStar xbark + A₂ * B ^ 4 * Δt := by ring
      have he2 : (1 + C₄ * Δt) * (empiricalFourthMoment xStar xbark + 1) =
          empiricalFourthMoment xStar xbark + 1 +
            C₄ * Δt * empiricalFourthMoment xStar xbark + C₄ * Δt := by ring
      linarith only [hBb, hmul_m, h1, h2, he1, he2]
  -- Prove global integrability by induction on k ≤ K
  have hint_all : ∀ k ≤ K,
      Integrable (fun p : cboCanonicalSpace d N k ↦
        empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2))
        (cboCanonicalLaw N k ρ₀) ∧
      Integrable (fun p : cboCanonicalSpace d N k ↦
        empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2))
        (cboCanonicalLaw N k ρ₀) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : Integrable (fun p : cboCanonicalSpace d N 0 ↦
          empiricalFourthMoment xStar p.1) (cboCanonicalLaw N 0 ρ₀) := by
        dsimp [empiricalFourthMoment]
        refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
        have hmp : MeasurePreserving (fun p : cboCanonicalSpace d N 0 ↦ p.1 i)
            (cboCanonicalLaw N 0 ρ₀) ρ₀ := by
          rw [cboCanonicalLaw_def]
          exact (measurePreserving_eval (fun _ : Fin N ↦ ρ₀) i).comp measurePreserving_fst
        exact hmp.integrable_comp_of_integrable hint4
      exact ⟨h0, h0⟩
    | succ k ih =>
      obtain ⟨ihX, ihB⟩ := ih (Nat.le_of_succ_le hk)
      have hmp := measurePreserving_cboCanonicalEquivStep d N k ρ₀
      have hmp_symm := hmp.symm
      have hint_of_slice
          (G : cboCanonicalSpace d N (k + 1) → ℝ)
          (hG_cont : Continuous G) (hG_nn : ∀ p, 0 ≤ G p)
          (hG_slice : ∀ p : cboCanonicalSpace d N k,
            Integrable (fun η ↦ G ((cboCanonicalEquivStep d N k).symm (p, η))) γN ∧
            ∫ η, G ((cboCanonicalEquivStep d N k).symm (p, η)) ∂γN ≤
              (1 + C₄ * Δt) * (empiricalFourthMoment xStar
                (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
              (1 + C₄ * Δt) * (empiricalFourthMoment xStar
                (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1)) :
          Integrable G (cboCanonicalLaw N (k + 1) ρ₀) := by
        let G' : cboCanonicalSpace d N k × (Fin N → E) → ℝ :=
          fun q ↦ G ((cboCanonicalEquivStep d N k).symm q)
        have hG'_int : Integrable G' ((cboCanonicalLaw N k ρ₀).prod γN) := by
          have hG'_meas : AEStronglyMeasurable G' ((cboCanonicalLaw N k ρ₀).prod γN) :=
            (hG_cont.measurable.comp
              (cboCanonicalEquivStep d N k).symm.measurable).aestronglyMeasurable
          rw [integrable_prod_iff hG'_meas]
          refine ⟨ae_of_all _ fun p ↦ (hG_slice p).1, ?_⟩
          have hdom : Integrable (fun p : cboCanonicalSpace d N k ↦
              (1 + C₄ * Δt) * (empiricalFourthMoment xStar
                (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
              (1 + C₄ * Δt) * (empiricalFourthMoment xStar
                (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1))
              (cboCanonicalLaw N k ρ₀) :=
            (((ihX.add (integrable_const 1)).const_mul _).add
              ((ihB.add (integrable_const 1)).const_mul _))
          refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
          · exact hG'_meas.norm.integral_prod_right'
          · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have heq : (∫ η, ‖G' (p, η)‖ ∂γN) = ∫ η, G' (p, η) ∂γN := by
              refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
              dsimp only
              rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]
            rw [heq]
            exact (hG_slice p).2
        have hback := hmp.integrable_comp_of_integrable hG'_int
        simpa only [G', Function.comp_def, MeasurableEquiv.symm_apply_apply] using hback
      refine ⟨hint_of_slice _ ((continuous_empiricalFourthMoment xStar).comp
          (continuous_isotropicEulerMaruyamaFin hf_cont β Δt lam σ (k + 1)))
          (fun _ ↦ empiricalFourthMoment_nonneg _ _) (fun p ↦ ?_),
        hint_of_slice _ ((continuous_empiricalFourthMoment xStar).comp
          (continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1)))
          (fun _ ↦ empiricalFourthMoment_nonneg _ _) (fun p ↦ ?_)⟩
      · obtain ⟨⟨hXi, hXb⟩, _⟩ := hslice k (Nat.lt_of_succ_le hk) p
        have hUbar_nn := empiricalFourthMoment_nonneg xStar
          (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)
        have hnn2 : 0 ≤ (1 + C₄ * Δt) * (empiricalFourthMoment xStar
            (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1) :=
          mul_nonneg h1C_pos.le (by linarith only [hUbar_nn])
        exact ⟨hXi, by linarith only [hXb, hnn2]⟩
      · obtain ⟨_, ⟨hBi, hBb⟩⟩ := hslice k (Nat.lt_of_succ_le hk) p
        have hUX_nn := empiricalFourthMoment_nonneg xStar
          (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2)
        have hnn1 : 0 ≤ (1 + C₄ * Δt) * (empiricalFourthMoment xStar
            (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) :=
          mul_nonneg h1C_pos.le (by linarith only [hUX_nn])
        exact ⟨hBi, by linarith only [hBb, hnn1]⟩
  refine ⟨hint_all, fun k hk p ↦ ?_⟩
  dsimp only
  obtain ⟨⟨hXi, hXb⟩, ⟨hBi, hBb⟩⟩ := hslice k hk p
  have hY_int : Integrable (fun η ↦ coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ (k + 1)
      ((cboCanonicalEquivStep d N k).symm (p, η))) γN := by
    dsimp [coupledMomentLyapunov]
    exact (((hXi.add (integrable_const 1)).add (hBi.add (integrable_const 1))).const_mul _)
  refine ⟨hY_int, ?_⟩
  dsimp only [coupledMomentLyapunov]
  have hXi1 : Integrable (fun η ↦ empiricalFourthMoment xStar
      (isotropicEulerMaruyamaFin f β Δt lam σ (k + 1)
        ((cboCanonicalEquivStep d N k).symm (p, η)).1
        ((cboCanonicalEquivStep d N k).symm (p, η)).2) + 1) γN :=
    hXi.add (integrable_const 1)
  have hBi1 : Integrable (fun η ↦ empiricalFourthMoment xStar
      (meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1)
        ((cboCanonicalEquivStep d N k).symm (p, η)).1
        ((cboCanonicalEquivStep d N k).symm (p, η)).2) + 1) γN :=
    hBi.add (integrable_const 1)
  rw [integral_const_mul, integral_add hXi1 hBi1,
    integral_add hXi (integrable_const 1), integral_add hBi (integrable_const 1),
    integral_const, probReal_univ, one_smul]
  have hsum :
      ((∫ η, empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ (k + 1)
            ((cboCanonicalEquivStep d N k).symm (p, η)).1
            ((cboCanonicalEquivStep d N k).symm (p, η)).2) ∂γN) + 1) +
        ((∫ η, empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1)
            ((cboCanonicalEquivStep d N k).symm (p, η)).1
            ((cboCanonicalEquivStep d N k).symm (p, η)).2) ∂γN) + 1) ≤
        (1 + C₄ * Δt) *
          ((empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
            (empiricalFourthMoment xStar
              (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1)) := by
    linarith
  calc
    ((1 + C₄ * Δt) ^ (k + 1))⁻¹ * _
      ≤ ((1 + C₄ * Δt) ^ (k + 1))⁻¹ * ((1 + C₄ * Δt) *
          ((empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
            (empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (pow_nonneg h1C_pos.le _))
    _ = ((1 + C₄ * Δt) ^ k)⁻¹ *
          ((empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
            (empiricalFourthMoment xStar
              (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1)) := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ h1C_pos.ne']

/-- Discrete supermartingale maximal inequality for `coupledMomentLyapunov`: for every `k ≤ K`,
`R * P_k.real (goodEvent R k)ᶜ + ∫ p in goodEvent R k, Y_k p ∂P_k ≤ 2 * (M₄(ρ₀) + 1)`. -/
lemma supermartingale_maximal_ineq
    {d N K : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {β Δt lam σ C₄ R : ℝ}
    (hf_cont : Continuous f) (hΔt : 0 < Δt) (hC₄_pos : 0 < C₄) (hR : 0 < R)
    (hint4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ₀)
    (hint_Y : ∀ k ≤ K,
      Integrable (coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ k)
        (cboCanonicalLaw N k ρ₀))
    (hsuper : ∀ k < K, ∀ p : cboCanonicalSpace d N k,
      let γN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
        Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
      ∫ η, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ (k + 1)
          ((cboCanonicalEquivStep d N k).symm (p, η)) ∂γN ≤
        coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p) :
    ∀ k ≤ K,
      R * (cboCanonicalLaw N k ρ₀).real
          (cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k)ᶜ +
        ∫ p in cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
          coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p ∂(cboCanonicalLaw N k ρ₀) ≤
        2 * ((∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀) + 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ stdGaussian E
  have h1C_nn : 0 ≤ 1 + C₄ * Δt := by positivity
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  intro k hk
  induction k with
  | zero =>
    let P₀ := cboCanonicalLaw N 0 ρ₀
    let G₀ := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ 0
    have hG₀_meas : MeasurableSet G₀ :=
      measurableSet_cboCouplingGoodEvent hf_cont xStar β Δt lam σ C₄ R ρ₀ 0
    have hY₀_int : Integrable (coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ 0) P₀ :=
      hint_Y 0 (Nat.zero_le K)
    have hcompl_le :
        R * P₀.real G₀ᶜ ≤
          ∫ p in G₀ᶜ, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀ := by
      calc
        R * P₀.real G₀ᶜ = ∫ _ in G₀ᶜ, R ∂P₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ p in G₀ᶜ, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀ := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top P₀ _))
              hY₀_int.integrableOn hG₀_meas.compl fun p hp ↦ ?_
            exact le_of_not_ge hp
    have hsplit :
        (∫ p in G₀, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀) +
          (∫ p in G₀ᶜ, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀) =
          ∫ p, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀ :=
      integral_add_compl hG₀_meas hY₀_int
    have hY₀_eval :
        ∫ p, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ 0 p ∂P₀ =
          2 * ((∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀) + 1) := by
      have hrew : coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ 0 =
          fun p ↦ 2 * (empiricalFourthMoment xStar p.1 + 1) := by
        funext p
        simp only [coupledMomentLyapunov, pow_zero, inv_one, one_mul,
          isotropicEulerMaruyamaFin_zero, meanFieldParticlesFin_zero]
        ring
      rw [hrew, integral_const_mul]
      have hU₀_int : Integrable (fun p : cboCanonicalSpace d N 0 ↦ empiricalFourthMoment xStar p.1)
          P₀ := by
        dsimp [empiricalFourthMoment]
        refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
        have hmp : MeasurePreserving (fun p : cboCanonicalSpace d N 0 ↦ p.1 i) P₀ ρ₀ := by
          dsimp [P₀]; rw [cboCanonicalLaw_def]
          exact (measurePreserving_eval (fun _ : Fin N ↦ ρ₀) i).comp measurePreserving_fst
        exact hmp.integrable_comp_of_integrable hint4
      rw [integral_add hU₀_int (integrable_const 1), integral_const, probReal_univ, one_smul]
      have hU₀_val :
          ∫ p : cboCanonicalSpace d N 0, empiricalFourthMoment xStar p.1 ∂P₀ =
            ∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀ := by
        dsimp [empiricalFourthMoment]
        have hi (i : Fin N) :
            Integrable (fun p : cboCanonicalSpace d N 0 ↦ ‖p.1 i - xStar‖ ^ 4) P₀ := by
          have hmp : MeasurePreserving (fun p : cboCanonicalSpace d N 0 ↦ p.1 i) P₀ ρ₀ := by
            dsimp [P₀]; rw [cboCanonicalLaw_def]
            exact (measurePreserving_eval (fun _ : Fin N ↦ ρ₀) i).comp measurePreserving_fst
          exact hmp.integrable_comp_of_integrable hint4
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hi i]
        have heval (i : Fin N) :
            ∫ p : cboCanonicalSpace d N 0, ‖p.1 i - xStar‖ ^ 4 ∂P₀ = ∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀ := by
          have hmp : MeasurePreserving (fun p : cboCanonicalSpace d N 0 ↦ p.1 i) P₀ ρ₀ := by
            dsimp [P₀]; rw [cboCanonicalLaw_def]
            exact (measurePreserving_eval (fun _ : Fin N ↦ ρ₀) i).comp measurePreserving_fst
          exact integral_comp_measurePreserving hmp hint4.aestronglyMeasurable
        simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN.ne']
      rw [hU₀_val]
    linarith
  | succ k ih =>
    let Pk := cboCanonicalLaw N k ρ₀
    let P1 := cboCanonicalLaw N (k + 1) ρ₀
    let Gk := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k
    let G1 := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ (k + 1)
    let e := cboCanonicalEquivStep d N k
    let A : Set (cboCanonicalSpace d N (k + 1)) := e ⁻¹' (Gk ×ˢ Set.univ)
    let Y1 := coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ (k + 1)
    let B : Set (cboCanonicalSpace d N (k + 1)) := A ∩ {p | R < Y1 p}
    have hGk_meas : MeasurableSet Gk :=
      measurableSet_cboCouplingGoodEvent hf_cont xStar β Δt lam σ C₄ R ρ₀ k
    have hG1_meas : MeasurableSet G1 :=
      measurableSet_cboCouplingGoodEvent hf_cont xStar β Δt lam σ C₄ R ρ₀ (k + 1)
    have hA_meas : MeasurableSet A := (hGk_meas.prod MeasurableSet.univ).preimage e.measurable
    have hB_meas : MeasurableSet B :=
      hA_meas.inter (measurableSet_lt measurable_const
        (continuous_coupledMomentLyapunov hf_cont xStar β Δt lam σ C₄ ρ₀ (k + 1)).measurable)
    have hY1_int : Integrable Y1 P1 := hint_Y (k + 1) hk
    have hmp := measurePreserving_cboCanonicalEquivStep d N k ρ₀
    have hAc_eq : P1.real Aᶜ = Pk.real Gkᶜ := by
      have hpre : Aᶜ = e ⁻¹' (Gkᶜ ×ˢ Set.univ) := by ext p; simp [A]
      rw [hpre, Measure.real,
        hmp.measure_preimage (hGk_meas.compl.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one]
      rfl
    have hG1c_eq : G1ᶜ = Aᶜ ∪ B := by
      ext p
      simp only [G1, cboCouplingGoodEvent, A, B, Y1, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        not_and, not_le]
      dsimp only [e, Gk]
      by_cases hp : ((cboCanonicalEquivStep d N k) p).1 ∈
          cboCouplingGoodEvent f xStar β Δt lam σ C₄ R ρ₀ k
      · simp [hp]
      · simp [hp]
    have hG1c_prob : P1.real G1ᶜ ≤ P1.real Aᶜ + P1.real B := by
      rw [hG1c_eq]
      exact measureReal_union_le Aᶜ B
    have hRB_le : R * P1.real B ≤ ∫ p in B, Y1 p ∂P1 := by
      calc
        R * P1.real B = ∫ _ in B, R ∂P1 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ p in B, Y1 p ∂P1 :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top P1 _))
              hY1_int.integrableOn hB_meas fun p hp ↦ hp.2.le
    have hA_union : G1 ∪ B = A := by
      ext p
      simp only [G1, cboCouplingGoodEvent, A, B, Y1, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      dsimp only [e, Gk]
      by_cases hp : ((cboCanonicalEquivStep d N k) p).1 ∈
          cboCouplingGoodEvent f xStar β Δt lam σ C₄ R ρ₀ k
      · simp [hp, le_or_gt]
      · simp [hp]
    have hdisj : Disjoint G1 B := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact not_lt_of_ge hp1.2 hp2.2
    have hadd_int :
        (∫ p in G1, Y1 p ∂P1) + (∫ p in B, Y1 p ∂P1) = ∫ p in A, Y1 p ∂P1 := by
      rw [← setIntegral_union hdisj hB_meas hY1_int.integrableOn hY1_int.integrableOn, hA_union]
    have hA_int_eq :
        ∫ p in A, Y1 p ∂P1 =
          ∫ p in Gk, (∫ η, Y1 (e.symm (p, η)) ∂γN) ∂Pk := by
      have h1 : ∫ p in A, Y1 p ∂P1 =
          ∫ q in Gk ×ˢ (Set.univ : Set (Fin N → E)), Y1 (e.symm q) ∂(Pk.prod γN) := by
        have hrew : (fun p ↦ Y1 p) = (fun q ↦ Y1 (e.symm q)) ∘ e := by
          funext p; simp
        rw [hrew]
        exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ Y1 (e.symm q))
          (Gk ×ˢ Set.univ)
      rw [h1, ← Measure.prod_restrict]
      have hint_prod : Integrable (fun q ↦ Y1 (e.symm q))
          ((Pk.restrict Gk).prod (γN.restrict Set.univ)) := by
        rw [Measure.restrict_univ]
        have hfull : Integrable (fun q ↦ Y1 (e.symm q)) (Pk.prod γN) :=
          hmp.symm.integrable_comp_of_integrable hY1_int
        exact hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      rw [integral_prod _ hint_prod, Measure.restrict_univ]
    have hA_int_le :
        ∫ p in A, Y1 p ∂P1 ≤
          ∫ p in Gk, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p ∂Pk := by
      rw [hA_int_eq]
      have hleft_int : IntegrableOn (fun p ↦ ∫ η, Y1 (e.symm (p, η)) ∂γN) Gk Pk := by
        have hfull : Integrable (fun q ↦ Y1 (e.symm q)) (Pk.prod γN) :=
          hmp.symm.integrable_comp_of_integrable hY1_int
        exact hfull.integral_prod_left.integrableOn
      exact setIntegral_mono_on hleft_int (hint_Y k (Nat.le_of_succ_le hk)).integrableOn hGk_meas
        fun p _ ↦ hsuper k (Nat.lt_of_succ_le hk) p
    have hih := ih (Nat.le_of_succ_le hk)
    have hmul_R : R * P1.real G1ᶜ ≤ R * Pk.real Gkᶜ + R * P1.real B := by
      have := mul_le_mul_of_nonneg_left hG1c_prob hR.le
      rw [hAc_eq] at this
      linarith
    linarith


end PaperLib.ConsensusBased
