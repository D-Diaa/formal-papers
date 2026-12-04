module

public import PaperLib.NumberTheory.PadicFourier.Vladimirov

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Vladimirov--Taibleson Operator and Kochubei's Coincidence Lemma

This module extends the Vladimirov--Taibleson operator $D^{\alpha, n}$ ($\alpha > 0$) from
`PaperLib.NumberTheory.PadicFourier.Vladimirov` to Lizorkin distributions $\Phi'(\mathbb{Q}_p^n)$
and bounded locally constant functions on $\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$:

1. **Bilinear symmetry on test functions**: `integral_vladimirovTestFun_mul` proving
   $\int (D^{\alpha, n} u)\,v\,d\mu_p^n = \int u\,(D^{\alpha, n} v)\,d\mu_p^n$ for $u, v \in
   \mathcal{D}(\mathbb{Q}_p^n)$.
2. **Distributional operator and Fourier intertwining**: continuous linear operator
   `vladimirovDistrib : LizorkinDistribution p n →L[ℂ] LizorkinDistribution p n`, compatibility
   with regular distributions of test functions `vladimirovDistrib_regularLizorkinDistrib_testFun`,
   and Fourier intertwining `lizorkinToPuncturedDistribInvFourier_vladimirovDistrib` with the
   multiplier operator `puncturedMulVladimirovSymbol` on $\Psi(\mathbb{Q}_p^n)$.
3. **Kochubei's coincidence lemma**: absolute convergence of the pointwise hypersingular integral
   `vladimirovPointwise p n α f` for every bounded locally constant function
   $f \colon \mathbb{Q}_p^n \to \mathbb{C}$, continuity and local integrability
   `locallyIntegrable_vladimirovPointwise`, and distributional coincidence
   `vladimirovDistrib_regularLizorkinDistrib` in $\Phi'(\mathbb{Q}_p^n)$.

## Main declarations

* `PadicAnalysis.integral_vladimirovTestFun_mul`: symmetry of $D^{\alpha, n}$ on
  $\mathcal{D}(\mathbb{Q}_p^n)$.
* `PadicAnalysis.puncturedMulVladimirovSymbol`, `PadicAnalysis.vladimirovDistrib`,
  `PadicAnalysis.vladimirovDistrib_regularLizorkinDistrib_testFun`,
  `PadicAnalysis.lizorkinToPuncturedDistribInvFourier_vladimirovDistrib`: multiplication by
  $|\xi|_p^\alpha$ on $\Psi(\mathbb{Q}_p^n)$, distributional Vladimirov--Taibleson operator on
  $\Phi'(\mathbb{Q}_p^n)$, and Fourier intertwining.
* `PadicAnalysis.integrable_rieszKernel_mul_sub_of_isLocallyConstant`,
  `PadicAnalysis.continuous_vladimirovPointwise`,
  `PadicAnalysis.locallyIntegrable_vladimirovPointwise`,
  `PadicAnalysis.vladimirovDistrib_regularLizorkinDistrib`: Kochubei's coincidence lemma for
  bounded locally constant functions.
* `PadicAnalysis.vladimirovPointwise_const_zero_witness`,
  `PadicAnalysis.vladimirovDistrib_const_zero_witness`: concrete $2$-adic base-case witnesses.
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace PadicAnalysis

/-! ### Symmetry on Test Functions and Distributional Operator -/

section VladimirovSymmetryAndDistrib

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Bilinear symmetry of `vladimirovTestFun` on $\mathcal{D}(\mathbb{Q}_p^n)$ for $n \ge 1$ and
$\alpha > 0$:
$$\int_{\mathbb{Q}_p^n} (D^{\alpha, n} u)(x)\,v(x)\,d\mu_p^n(x) =
\int_{\mathbb{Q}_p^n} u(x)\,(D^{\alpha, n} v)(x)\,d\mu_p^n(x).$$ -/
theorem integral_vladimirovTestFun_mul (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (u v : BruhatTestFunction p n) :
    ∫ x, vladimirovTestFun p n α u x * v x ∂(padicAddHaar p n) =
      ∫ x, u x * vladimirovTestFun p n α v x ∂(padicAddHaar p n) := by
  obtain ⟨ℓ₁, N₁, -, hu⟩ := exists_mem_bruhatLevelSubmodule p n u
  obtain ⟨ℓ₂, N₂, -, hv⟩ := exists_mem_bruhatLevelSubmodule p n v
  let ℓ : ℤ := min ℓ₁ ℓ₂
  have huℓ : ∀ x h, h ∈ padicBall p n ℓ → u (x + h) = u x :=
    fun x h hh ↦ hu.2 x h (padicBall_monotone p n (min_le_left ℓ₁ ℓ₂) hh)
  have hvℓ : ∀ x h, h ∈ padicBall p n ℓ → v (x + h) = v x :=
    fun x h hh ↦ hv.2 x h (padicBall_monotone p n (min_le_right ℓ₁ ℓ₂) hh)
  let c : ℂ := (1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))
  let F : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun x y ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) - u x) * v x
  let G : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun x y ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * u x * (v (x - y) - v x)
  have hF_int : Integrable (Function.uncurry F)
      ((padicAddHaar p n).prod ((padicAddHaar p n).restrict (padicBall p n ℓ)ᶜ)) := by
    refine Integrable.mono'
      ((v.integrable.norm.const_mul (2 * bruhatSupNorm p n u)).mul_prod
        (integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ))
      ((((Complex.measurable_ofReal.comp
          (measurable_norm.pow_const (-α - n))).aestronglyMeasurable) |>.comp_snd).mul
        ((u.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (u.continuous.comp continuous_fst)).aestronglyMeasurable |>.mul
        v.continuous.aestronglyMeasurable.comp_fst)
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q.2) _)]
    have hudiff : ‖u (q.1 - q.2) - u q.1‖ ≤ 2 * bruhatSupNorm p n u := by
      calc ‖u (q.1 - q.2) - u q.1‖
          ≤ ‖u (q.1 - q.2)‖ + ‖u q.1‖ := norm_sub_le _ _
        _ ≤ bruhatSupNorm p n u + bruhatSupNorm p n u :=
          add_le_add (norm_apply_le_bruhatSupNorm p n u _) (norm_apply_le_bruhatSupNorm p n u _)
        _ = 2 * bruhatSupNorm p n u := by ring
    calc ‖q.2‖ ^ (-α - n) * ‖u (q.1 - q.2) - u q.1‖ * ‖v q.1‖
        ≤ ‖q.2‖ ^ (-α - n) * (2 * bruhatSupNorm p n u) * ‖v q.1‖ := by gcongr
      _ = 2 * bruhatSupNorm p n u * ‖v q.1‖ * ‖q.2‖ ^ (-α - n) := by ring
  have hG_int : Integrable (Function.uncurry G)
      ((padicAddHaar p n).prod ((padicAddHaar p n).restrict (padicBall p n ℓ)ᶜ)) := by
    refine Integrable.mono'
      ((u.integrable.norm.const_mul (2 * bruhatSupNorm p n v)).mul_prod
        (integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ))
      ((((Complex.measurable_ofReal.comp
          (measurable_norm.pow_const (-α - n))).aestronglyMeasurable) |>.comp_snd).mul
        u.continuous.aestronglyMeasurable.comp_fst |>.mul
        ((v.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (v.continuous.comp continuous_fst)).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q.2) _)]
    have hvdiff : ‖v (q.1 - q.2) - v q.1‖ ≤ 2 * bruhatSupNorm p n v := by
      calc ‖v (q.1 - q.2) - v q.1‖
          ≤ ‖v (q.1 - q.2)‖ + ‖v q.1‖ := norm_sub_le _ _
        _ ≤ bruhatSupNorm p n v + bruhatSupNorm p n v :=
          add_le_add (norm_apply_le_bruhatSupNorm p n v _) (norm_apply_le_bruhatSupNorm p n v _)
        _ = 2 * bruhatSupNorm p n v := by ring
    calc ‖q.2‖ ^ (-α - n) * ‖u q.1‖ * ‖v (q.1 - q.2) - v q.1‖
        ≤ ‖q.2‖ ^ (-α - n) * ‖u q.1‖ * (2 * bruhatSupNorm p n v) := by gcongr
      _ = 2 * bruhatSupNorm p n v * ‖u q.1‖ * ‖q.2‖ ^ (-α - n) := by ring
  have hL_x (x : Fin n → ℚ_[p]) :
      vladimirovTestFun p n α u x * v x =
        c * ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) := by
    rw [vladimirovTestFun_eq_vladimirovPointwise p n hn hα u x, vladimirovPointwise_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ)ᶜ)
        fun y hy ↦ by
          have hy' : -y ∈ padicBall p n ℓ := by
            rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; simpa using hy
          have hsub_eq : u (x - y) = u (x + -y) := by rw [sub_eq_add_neg]
          rw [hsub_eq, huℓ x (-y) hy', sub_self, mul_zero]]
    calc (c * ∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) - u x) ∂(padicAddHaar p n)) * v x
        = c * ((∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) - u x) ∂(padicAddHaar p n)) * v x) := by
            ring
      _ = c * ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) := by
          rw [← integral_mul_const]
  have hR_x (x : Fin n → ℚ_[p]) :
      u x * vladimirovTestFun p n α v x =
        c * ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) := by
    rw [vladimirovTestFun_eq_vladimirovPointwise p n hn hα v x, vladimirovPointwise_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ)ᶜ)
        fun y hy ↦ by
          have hy' : -y ∈ padicBall p n ℓ := by
            rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; simpa using hy
          have hsub_eq : v (x - y) = v (x + -y) := by rw [sub_eq_add_neg]
          rw [hsub_eq, hvℓ x (-y) hy', sub_self, mul_zero]]
    calc u x * (c * ∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (v (x - y) - v x) ∂(padicAddHaar p n))
        = c * (u x * ∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (v (x - y) - v x) ∂(padicAddHaar p n)) := by ring
      _ = c * ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) := by
          rw [← integral_const_mul]
          congr 2; ext y; dsimp [G]; ring
  simp_rw [hL_x, hR_x]
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hF_int,
    integral_integral_swap hG_int]
  congr 1
  have hsub (y : Fin n → ℚ_[p]) : ∫ x, F x y ∂(padicAddHaar p n) =
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
        (∫ x, u (x - y) * v x ∂(padicAddHaar p n) - ∫ x, u x * v x ∂(padicAddHaar p n)) := by
    have hsplit : (fun x ↦ F x y) = fun x ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u (x - y) * v x - u x * v x) := by
      ext x; dsimp [F]; ring
    have hi1 : Integrable (fun x : Fin n → ℚ_[p] ↦ u (x - y) * v x) (padicAddHaar p n) :=
      v.integrable.bdd_mul
        (u.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_apply_le_bruhatSupNorm p n u _)
    have hi2 : Integrable (fun x : Fin n → ℚ_[p] ↦ u x * v x) (padicAddHaar p n) :=
      v.integrable.bdd_mul u.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_apply_le_bruhatSupNorm p n u _)
    rw [hsplit, integral_const_mul, integral_sub hi1 hi2]
  have hsub' (y : Fin n → ℚ_[p]) : ∫ x, G x y ∂(padicAddHaar p n) =
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
        (∫ x, u x * v (x - y) ∂(padicAddHaar p n) - ∫ x, u x * v x ∂(padicAddHaar p n)) := by
    have hsplit : (fun x ↦ G x y) = fun x ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (u x * v (x - y) - u x * v x) := by
      ext x; dsimp [G]; ring
    have hi1 : Integrable (fun x : Fin n → ℚ_[p] ↦ u x * v (x - y)) (padicAddHaar p n) := by
      have hi1' : Integrable (fun x : Fin n → ℚ_[p] ↦ v (x - y) * u x) (padicAddHaar p n) :=
        u.integrable.bdd_mul
          (v.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ norm_apply_le_bruhatSupNorm p n v (x - y))
      simpa only [mul_comm] using hi1'
    have hi2 : Integrable (fun x : Fin n → ℚ_[p] ↦ u x * v x) (padicAddHaar p n) := by
      have hi2' := u.integrable.bdd_mul v.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_apply_le_bruhatSupNorm p n v _)
      simpa only [mul_comm] using hi2'
    rw [hsplit, integral_const_mul, integral_sub hi1 hi2]
  simp_rw [hsub, hsub']
  have htrans (y : Fin n → ℚ_[p]) : ∫ x, u (x - y) * v x ∂(padicAddHaar p n) =
      ∫ z, u z * v (z - (-y)) ∂(padicAddHaar p n) := by
    rw [← integral_sub_right_eq_self (fun z ↦ u z * v (z - -y)) y (μ := padicAddHaar p n)]
    simp_rw [sub_neg_eq_add, sub_add_cancel]
  have heq_neg :
      (∫ y in (padicBall p n ℓ)ᶜ,
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, u x * v (x - y) ∂(padicAddHaar p n) - ∫ x, u x * v x ∂(padicAddHaar p n))
        ∂(padicAddHaar p n)) =
      ∫ y in (padicBall p n ℓ)ᶜ,
        ((‖-y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, u x * v (x - (-y)) ∂(padicAddHaar p n) - ∫ x, u x * v x ∂(padicAddHaar p n))
        ∂(padicAddHaar p n) := by
    have h1 := integral_neg_eq_self (fun y : Fin n → ℚ_[p] ↦
      (padicBall p n ℓ)ᶜ.indicator (fun w ↦
        ((‖w‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, u x * v (x - w) ∂(padicAddHaar p n) - ∫ x, u x * v x ∂(padicAddHaar p n))) y)
      (padicAddHaar p n)
    rw [integral_indicator (measurableSet_padicBall p n ℓ).compl] at h1
    rw [← h1]
    have h2 : (fun y : Fin n → ℚ_[p] ↦
        (padicBall p n ℓ)ᶜ.indicator (fun w ↦
          ((‖w‖ ^ (-α - n) : ℝ) : ℂ) *
            (∫ x, u x * v (x - w) ∂(padicAddHaar p n) -
              ∫ x, u x * v x ∂(padicAddHaar p n))) (-y)) =
      (padicBall p n ℓ)ᶜ.indicator (fun y ↦
        ((‖-y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, u x * v (x - (-y)) ∂(padicAddHaar p n) -
            ∫ x, u x * v x ∂(padicAddHaar p n))) := by
      ext y
      by_cases hy : y ∈ padicBall p n ℓ
      · have hy' : -y ∈ padicBall p n ℓ := by
          rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; exact hy
        simp [hy, hy']
      · have hy' : -y ∉ padicBall p n ℓ := by
          rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; exact hy
        simp [hy, hy']
    rw [h2, integral_indicator (measurableSet_padicBall p n ℓ).compl]
  rw [heq_neg]
  refine setIntegral_congr_fun (measurableSet_padicBall p n ℓ).compl fun w _ ↦ ?_
  rw [norm_neg, htrans]

/-- Continuous linear multiplication operator $\psi(\xi) \mapsto |\xi|_p^\alpha\,\psi(\xi)$ on
`PuncturedTestFunction p n`. -/
noncomputable def puncturedMulVladimirovSymbol (α : ℝ) :
    PuncturedTestFunction p n →L[ℂ] PuncturedTestFunction p n :=
  PuncturedTestFunction.clm p n
    { toFun := fun ψ ↦
        ⟨BruhatTestFunction.ofLocalSchwartz
          (fun ξ ↦ (vladimirovSymbol p n α ξ : ℂ) * ψ.1 ξ)
          (by
            have hev : {ξ : Fin n → ℚ_[p] | ψ.1 ξ = ψ.1 0} ∈ 𝓝 (0 : Fin n → ℚ_[p]) :=
              ψ.1.isLocallyConstant.eventually_eq 0
            obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hev
            have hψ0 : ψ.1 0 = 0 := (mem_puncturedSubmodule_iff p n).mp ψ.2
            rw [mem_localSchwartz_iff]
            refine ⟨?_, ?_⟩
            · rw [IsLocallyConstant.iff_eventually_eq]
              intro ξ
              by_cases hξ : ξ ∈ padicBall p n (-m)
              · filter_upwards [(isOpen_padicBall p n (-m)).mem_nhds hξ] with ξ' hξ'
                have h1 : ψ.1 ξ' = 0 := by
                  rw [padicBall_eq_localLatticeBox, neg_neg] at hξ'; rw [hm hξ', hψ0]
                have h2 : ψ.1 ξ = 0 := by
                  rw [padicBall_eq_localLatticeBox, neg_neg] at hξ; rw [hm hξ, hψ0]
                simp [h1, h2]
              · have hopen_compl : IsOpen (padicBall p n (-m))ᶜ := by
                  simpa only [Set.compl_def, mem_padicBall_iff, not_le] using
                    isOpen_lt continuous_const continuous_norm
                have hnhds1 : (padicBall p n (-m))ᶜ ∈ 𝓝 ξ := hopen_compl.mem_nhds hξ
                have hnhds2 : ξ +ᵥ padicBall p n (-m) ∈ 𝓝 ξ :=
                  ((isOpen_padicBall p n (-m)).vadd ξ).mem_nhds
                    (mem_vadd_set.mpr ⟨0, zero_mem_padicBall p n (-m), add_zero ξ⟩)
                filter_upwards [hnhds1, hnhds2, ψ.1.isLocallyConstant.eventually_eq ξ]
                  with ξ' _ hξ'2 hψ_eq
                rcases mem_vadd_set.mp hξ'2 with ⟨η, hη, rfl⟩
                rw [vadd_eq_add] at hψ_eq ⊢
                rw [vladimirovSymbol_add_of_notMem_padicBall p n α hξ hη, hψ_eq]
            · refine HasCompactSupport.of_support_subset_isCompact
                ψ.1.hasCompactSupport.isCompact fun ξ hξ ↦ ?_
              rw [Function.mem_support] at hξ
              exact subset_tsupport ψ.1 fun h0 ↦ hξ (by simp [h0])),
          (mem_puncturedSubmodule_iff p n).mpr (by
            simp [(mem_puncturedSubmodule_iff p n).mp ψ.2])⟩
      map_add' := fun ψ₁ ψ₂ ↦ PuncturedTestFunction.ext p n fun ξ ↦ by
        change (vladimirovSymbol p n α ξ : ℂ) * (ψ₁.1 ξ + ψ₂.1 ξ) =
          (vladimirovSymbol p n α ξ : ℂ) * ψ₁.1 ξ + (vladimirovSymbol p n α ξ : ℂ) * ψ₂.1 ξ
        ring
      map_smul' := fun c ψ ↦ PuncturedTestFunction.ext p n fun ξ ↦ by
        change (vladimirovSymbol p n α ξ : ℂ) * (c * ψ.1 ξ) =
          c * ((vladimirovSymbol p n α ξ : ℂ) * ψ.1 ξ)
        ring }

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- Pointwise evaluation of `puncturedMulVladimirovSymbol`. -/
@[simp, grind =]
theorem puncturedMulVladimirovSymbol_apply (α : ℝ) (ψ : PuncturedTestFunction p n)
    (ξ : Fin n → ℚ_[p]) :
    (puncturedMulVladimirovSymbol p n α ψ).1 ξ =
      (vladimirovSymbol p n α ξ : ℂ) * ψ.1 ξ := rfl

/-- Distributional Vladimirov--Taibleson operator
$D^{\alpha, n} \colon \Phi'(\mathbb{Q}_p^n) \to \Phi'(\mathbb{Q}_p^n)$ defined by duality
$\langle D^{\alpha, n} T, \varphi \rangle = \langle T, D^{\alpha, n} \varphi \rangle$. -/
noncomputable def vladimirovDistrib (α : ℝ) :
    LizorkinDistribution p n →L[ℂ] LizorkinDistribution p n :=
  ContinuousLinearMap.precomp ℂ (vladimirovLizorkinCLE p n α).toContinuousLinearMap

/-- Evaluation of `vladimirovDistrib`. -/
@[simp, grind =]
theorem vladimirovDistrib_apply (α : ℝ) (T : LizorkinDistribution p n)
    (φ : LizorkinTestFunction p n) :
    vladimirovDistrib p n α T φ = T (vladimirovLizorkinCLE p n α φ) := rfl

/-- Compatibility of `vladimirovDistrib` with regular Lizorkin distributions of test functions:
for $n \ge 1$, $\alpha > 0$, and $u \in \mathcal{D}(\mathbb{Q}_p^n)$,
$D^{\alpha, n} \Lambda_u = \Lambda_{D^{\alpha, n} u}$ in $\Phi'(\mathbb{Q}_p^n)$. -/
theorem vladimirovDistrib_regularLizorkinDistrib_testFun (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (u : BruhatTestFunction p n) :
    vladimirovDistrib p n α (regularLizorkinDistrib p n u.integrable.locallyIntegrable) =
      regularLizorkinDistrib p n (integrable_vladimirovTestFun p n hn hα u).locallyIntegrable := by
  ext φ
  rw [vladimirovDistrib_apply, regularLizorkinDistrib_apply, regularLizorkinDistrib_apply]
  exact (integral_vladimirovTestFun_mul p n hn hα u φ.1).symm

/-- **Distributional Fourier intertwining**: for every $T \in \Phi'(\mathbb{Q}_p^n)$ and
$\psi \in \Psi(\mathbb{Q}_p^n)$,
$$\langle \mathcal{F}_p^{-1}(D^{\alpha, n} T), \psi \rangle =
\langle \mathcal{F}_p^{-1} T, |\cdot|_p^\alpha\,\psi \rangle.$$ -/
theorem lizorkinToPuncturedDistribInvFourier_vladimirovDistrib (α : ℝ)
    (T : LizorkinDistribution p n) (ψ : PuncturedTestFunction p n) :
    lizorkinToPuncturedDistribInvFourier p n (vladimirovDistrib p n α T) ψ =
      lizorkinToPuncturedDistribInvFourier p n T (puncturedMulVladimirovSymbol p n α ψ) := by
  rw [lizorkinToPuncturedDistribInvFourier_apply, lizorkinToPuncturedDistribInvFourier_apply,
    vladimirovDistrib_apply]
  congr 1
  refine LizorkinTestFunction.ext p n fun x ↦ ?_
  rw [vladimirovLizorkinCLE_apply, lizorkinFourierCLE_symm_apply, lizorkinFourierCLE_symm_apply,
    vladimirovTestFun_def]
  have hsymm : (((bruhatFourierCLE p n).symm ψ.1) : (Fin n → ℚ_[p]) → ℂ) =
      padicInvFourier p n ψ.1 := by
    ext y; exact bruhatFourierCLE_symm_apply p n ψ.1 y
  rw [hsymm, padicFourier_padicInvFourier p n ψ.1.mem_localSchwartz]
  rfl

end VladimirovSymmetryAndDistrib

/-! ### Kochubei's Coincidence Lemma for Bounded Locally Constant Functions -/

section KochubeiCoincidence

variable (p n : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma exists_uniform_ball_const_on_padicBall {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : IsLocallyConstant f) (N : ℤ) :
    ∃ ℓ₀ : ℤ, ℓ₀ ≤ N ∧ ∀ x ∈ padicBall p n N, ∀ y ∈ padicBall p n ℓ₀, f (x - y) = f x := by
  classical
  have hloc : ∀ z : Fin n → ℚ_[p], ∃ ℓ : ℤ, ∀ w, w - z ∈ padicBall p n ℓ → f w = f z := fun z ↦ by
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
      ((continuous_const_add z).continuousAt.preimage_mem_nhds
        (by rw [add_zero]; exact hf.eventually_eq z))
    exact ⟨-m, fun w hw ↦ by
      rw [padicBall_eq_localLatticeBox, neg_neg] at hw; simpa [add_sub_cancel] using hm hw⟩
  choose ℓ_fn hℓ_fn using hloc
  obtain ⟨I, -, hI_cov⟩ := (isCompact_padicBall p n N).elim_nhds_subcover
    (fun z ↦ z +ᵥ padicBall p n (ℓ_fn z)) fun z _ ↦
    ((isOpen_padicBall p n (ℓ_fn z)).vadd z).mem_nhds
      (mem_vadd_set.mpr ⟨0, zero_mem_padicBall p n (ℓ_fn z), add_zero z⟩)
  have hI_ne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have hmem := hI_cov (zero_mem_padicBall p n N)
      simp at hmem
    · exact hne
  refine ⟨min N (I.inf' hI_ne ℓ_fn), min_le_left _ _, fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hI_cov hx)
  rcases mem_vadd_set.mp hxz with ⟨u, hu, rfl⟩
  rw [vadd_eq_add]
  have hy_z : y ∈ padicBall p n (ℓ_fn z) :=
    padicBall_monotone p n ((min_le_right _ _).trans (Finset.inf'_le ℓ_fn hz)) hy
  have hu_sub_y : u - y ∈ padicBall p n (ℓ_fn z) := by
    rw [padicBall_eq_localLatticeBox] at hu hy_z ⊢
    exact (localLatticeBox ℚ_[p] n (-ℓ_fn z)).sub_mem hu hy_z
  have h1 := hℓ_fn z (z + u - y) (by simpa [add_sub_assoc] using hu_sub_y)
  have h2 := hℓ_fn z (z + u) (by simpa using hu)
  rw [h1, h2]

/-- At every point $x \in \mathbb{Q}_p^n$, the hypersingular integrand
$y \mapsto \|y\|^{-\alpha - n}(f(x - y) - f(x))$ is integrable for any bounded locally constant
function $f \colon \mathbb{Q}_p^n \to \mathbb{C}$, $n \ge 1$, and $\alpha > 0$. -/
theorem integrable_rieszKernel_mul_sub_of_isLocallyConstant (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {f : (Fin n → ℚ_[p]) → ℂ} (hf : IsLocallyConstant f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (x : Fin n → ℚ_[p]) :
    Integrable (fun y : Fin n → ℚ_[p] ↦
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x)) (padicAddHaar p n) := by
  obtain ⟨C, hC⟩ := hbdd
  have hnhds : {y : Fin n → ℚ_[p] | f (x - y) = f x} ∈ 𝓝 (0 : Fin n → ℚ_[p]) := by
    have h1 : {z : Fin n → ℚ_[p] | f z = f x} ∈ 𝓝 x := hf.eventually_eq x
    have hcont : ContinuousAt (fun y : Fin n → ℚ_[p] ↦ x - y) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have h1' : {z : Fin n → ℚ_[p] | f z = f x} ∈ 𝓝 (x - 0) := by rwa [sub_zero]
    have h2 : (fun y : Fin n → ℚ_[p] ↦ x - y) ⁻¹' {z : Fin n → ℚ_[p] | f z = f x} ∈
        𝓝 (0 : Fin n → ℚ_[p]) :=
      hcont.preimage_mem_nhds h1'
    simpa only [Set.preimage_ofPred_eq] using h2
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
  rw [← integrableOn_univ, ← union_compl_self (padicBall p n (-m))]
  refine IntegrableOn.union ?_ ?_
  · have hzero : EqOn (fun y : Fin n → ℚ_[p] ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x)) 0 (padicBall p n (-m)) := by
      intro y hy
      rw [padicBall_eq_localLatticeBox, neg_neg] at hy
      have hfx : f (x - y) = f x := hm hy
      simp [hfx]
    exact integrableOn_zero.congr_fun hzero.symm (measurableSet_padicBall p n (-m))
  · refine Integrable.mono'
      ((integrableOn_norm_rpow_compl_padicBall p n hn hα (-m)).const_mul (2 * C))
      (((Complex.measurable_ofReal.comp
          (measurable_norm.pow_const (-α - n))).aestronglyMeasurable).mul
        ((hf.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    have hdiff : ‖f (x - y) - f x‖ ≤ 2 * C := by
      calc ‖f (x - y) - f x‖
          ≤ ‖f (x - y)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    calc ‖y‖ ^ (-α - n) * ‖f (x - y) - f x‖
        ≤ ‖y‖ ^ (-α - n) * (2 * C) := by gcongr
      _ = 2 * C * ‖y‖ ^ (-α - n) := by ring

/-- Continuity of `vladimirovPointwise p n α f` for every bounded locally constant function
$f \colon \mathbb{Q}_p^n \to \mathbb{C}$, $n \ge 1$, and $\alpha > 0$. -/
theorem continuous_vladimirovPointwise (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {f : (Fin n → ℚ_[p]) → ℂ} (hf : IsLocallyConstant f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Continuous (vladimirovPointwise p n α f) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · omega
  · obtain ⟨N, hN⟩ : ∃ N : ℤ, x₀ ∈ padicBall p n N := by
      rcases eq_or_ne x₀ 0 with rfl | hx₀
      · exact ⟨0, zero_mem_padicBall p n 0⟩
      · obtain ⟨k, hk⟩ := norm_eq_zpow_of_ne_zero p n hn' hx₀
        exact ⟨k, (mem_padicBall_iff p n).mpr hk.le⟩
    obtain ⟨ℓ₀, -, hℓ₀⟩ := exists_uniform_ball_const_on_padicBall p n hf N
    have hcongr : ∀ᶠ x in 𝓝 x₀, vladimirovPointwise p n α f x =
        ((1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))) *
          ∫ y in (padicBall p n ℓ₀)ᶜ,
            ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) ∂(padicAddHaar p n) := by
      filter_upwards [(isOpen_padicBall p n N).mem_nhds hN] with x hx
      rw [vladimirovPointwise_def,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ₀)ᶜ)
          fun y hy ↦ by
            have hy' : y ∈ padicBall p n ℓ₀ := by simpa using hy
            simp [hℓ₀ x hx y hy']]
    refine ContinuousAt.congr ?_ (hcongr.mono fun _ h ↦ h.symm)
    refine continuousAt_const.mul ?_
    refine continuousAt_of_dominated
      (F := fun (x y : Fin n → ℚ_[p]) ↦ ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x))
      (bound := fun y ↦ 2 * C * ‖y‖ ^ (-α - n))
      (Eventually.of_forall fun x ↦
        (((Complex.measurable_ofReal.comp
            (measurable_norm.pow_const (-α - n))).aestronglyMeasurable).mul
          ((hf.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
        have hdiff : ‖f (x - y) - f x‖ ≤ 2 * C := by
          calc ‖f (x - y) - f x‖
              ≤ ‖f (x - y)‖ + ‖f x‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (hC _) (hC _)
            _ = 2 * C := by ring
        calc ‖y‖ ^ (-α - n) * ‖f (x - y) - f x‖
            ≤ ‖y‖ ^ (-α - n) * (2 * C) := by gcongr
          _ = 2 * C * ‖y‖ ^ (-α - n) := by ring)
      ((integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ₀).const_mul (2 * C))
      (Eventually.of_forall fun y ↦
        (continuous_const.mul ((hf.continuous.comp (continuous_id.sub continuous_const)).sub
          hf.continuous)).continuousAt)

/-- Local integrability of `vladimirovPointwise p n α f` for every bounded locally constant
function $f \colon \mathbb{Q}_p^n \to \mathbb{C}$, $n \ge 1$, and $\alpha > 0$. -/
theorem locallyIntegrable_vladimirovPointwise (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {f : (Fin n → ℚ_[p]) → ℂ} (hf : IsLocallyConstant f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    LocallyIntegrable (vladimirovPointwise p n α f) (padicAddHaar p n) :=
  (continuous_vladimirovPointwise p n hn hα hf hbdd).locallyIntegrable

/-- **Kochubei's coincidence lemma**: for every bounded locally constant function
$f \colon \mathbb{Q}_p^n \to \mathbb{C}$, $n \ge 1$, and $\alpha > 0$, the distributional
Vladimirov--Taibleson derivative $D^{\alpha, n}\Lambda_f \in \Phi'(\mathbb{Q}_p^n)$ coincides
with the regular distribution of the pointwise hypersingular integral
$D^{\alpha, n}_{\mathrm{pt}} f$:
$$\langle D^{\alpha, n} \Lambda_f, \varphi \rangle =
\int_{\mathbb{Q}_p^n} (D^{\alpha, n}_{\mathrm{pt}} f)(x)\,\varphi(x)\,d\mu_p^n(x)
\qquad \forall \varphi \in \Phi(\mathbb{Q}_p^n).$$ -/
theorem vladimirovDistrib_regularLizorkinDistrib (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {f : (Fin n → ℚ_[p]) → ℂ} (hf : IsLocallyConstant f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    vladimirovDistrib p n α (regularLizorkinDistrib p n hf.continuous.locallyIntegrable) =
      regularLizorkinDistrib p n (locallyIntegrable_vladimirovPointwise p n hn hα hf hbdd) := by
  obtain ⟨C, hC⟩ := hbdd
  ext φ
  rw [vladimirovDistrib_apply, regularLizorkinDistrib_apply, regularLizorkinDistrib_apply]
  obtain ⟨ℓ₁, N, -, hφ⟩ := exists_mem_bruhatLevelSubmodule p n φ.1
  obtain ⟨ℓ₀, -, hf₀⟩ := exists_uniform_ball_const_on_padicBall p n hf N
  let ℓ : ℤ := min ℓ₁ ℓ₀
  have hφℓ : ∀ x h, h ∈ padicBall p n ℓ → φ.1 (x + h) = φ.1 x :=
    fun x h hh ↦ hφ.2 x h (padicBall_monotone p n (min_le_left ℓ₁ ℓ₀) hh)
  have hfℓ : ∀ x ∈ padicBall p n N, ∀ y ∈ padicBall p n ℓ, f (x - y) = f x :=
    fun x hx y hy ↦ hf₀ x hx y (padicBall_monotone p n (min_le_right ℓ₁ ℓ₀) hy)
  let c : ℂ := (1 - (p : ℂ) ^ (α : ℂ)) / (1 - (p : ℂ) ^ (-(α : ℂ) - n))
  let F : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun x y ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) * φ.1 x
  let G : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun x y ↦
    ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * f x * (φ.1 (x - y) - φ.1 x)
  let μ_compl : Measure (Fin n → ℚ_[p]) := (padicAddHaar p n).restrict (padicBall p n ℓ)ᶜ
  have hF_int : Integrable (Function.uncurry F) ((padicAddHaar p n).prod μ_compl) := by
    refine Integrable.mono'
      ((φ.1.integrable.norm.const_mul (2 * C)).mul_prod
        (integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ))
      ((((Complex.measurable_ofReal.comp
          (measurable_norm.pow_const (-α - n))).aestronglyMeasurable) |>.comp_snd).mul
        ((hf.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (hf.continuous.comp continuous_fst)).aestronglyMeasurable |>.mul
        φ.1.continuous.aestronglyMeasurable.comp_fst)
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q.2) _)]
    have hfdiff : ‖f (q.1 - q.2) - f q.1‖ ≤ 2 * C := by
      calc ‖f (q.1 - q.2) - f q.1‖
          ≤ ‖f (q.1 - q.2)‖ + ‖f q.1‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    calc ‖q.2‖ ^ (-α - n) * ‖f (q.1 - q.2) - f q.1‖ * ‖φ.1 q.1‖
        ≤ ‖q.2‖ ^ (-α - n) * (2 * C) * ‖φ.1 q.1‖ := by gcongr
      _ = 2 * C * ‖φ.1 q.1‖ * ‖q.2‖ ^ (-α - n) := by ring
  let G_swap : (Fin n → ℚ_[p]) → (Fin n → ℚ_[p]) → ℂ := fun y x ↦ G x y
  have hG_swap_meas : AEStronglyMeasurable (Function.uncurry G_swap)
      (μ_compl.prod (padicAddHaar p n)) :=
    ((((Complex.measurable_ofReal.comp
        (measurable_norm.pow_const (-α - n))).aestronglyMeasurable) |>.comp_fst).mul
      (hf.continuous.comp continuous_snd).aestronglyMeasurable |>.mul
      ((φ.1.continuous.comp (continuous_snd.sub continuous_fst)).sub
        (φ.1.continuous.comp continuous_snd)).aestronglyMeasurable)
  have hGx_cont (y : Fin n → ℚ_[p]) : Continuous (fun x ↦ G x y) := by
    dsimp only [G]
    exact (hf.continuous.const_mul _).mul
      ((φ.1.continuous.comp (continuous_id.sub continuous_const)).sub φ.1.continuous)
  have hG_slice_int (y : Fin n → ℚ_[p]) : Integrable (fun x ↦ G x y) (padicAddHaar p n) := by
    have hslice : Integrable (fun x : Fin n → ℚ_[p] ↦
        C * ‖y‖ ^ (-α - n) * (‖φ.1 (x - y)‖ + ‖φ.1 x‖)) (padicAddHaar p n) :=
      ((φ.1.integrable.norm.comp_sub_right y).add φ.1.integrable.norm).const_mul
        (C * ‖y‖ ^ (-α - n))
    refine hslice.mono' (hGx_cont y).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    have hdiff : ‖φ.1 (x - y) - φ.1 x‖ ≤ ‖φ.1 (x - y)‖ + ‖φ.1 x‖ := norm_sub_le _ _
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0)
    calc ‖y‖ ^ (-α - n) * ‖f x‖ * ‖φ.1 (x - y) - φ.1 x‖
        ≤ ‖y‖ ^ (-α - n) * C * (‖φ.1 (x - y)‖ + ‖φ.1 x‖) := by gcongr; exact hC x
      _ = C * ‖y‖ ^ (-α - n) * (‖φ.1 (x - y)‖ + ‖φ.1 x‖) := by ring
  have hG_int : Integrable (Function.uncurry G) ((padicAddHaar p n).prod μ_compl) := by
    have hG_swap : Integrable (Function.uncurry G_swap) (μ_compl.prod (padicAddHaar p n)) := by
      rw [integrable_prod_iff hG_swap_meas]
      refine ⟨Eventually.of_forall hG_slice_int, ?_⟩
      have hbound_y : Integrable (fun y : Fin n → ℚ_[p] ↦
          (C * (2 * ∫ x, ‖φ.1 x‖ ∂(padicAddHaar p n))) * ‖y‖ ^ (-α - n)) μ_compl :=
        (integrableOn_norm_rpow_compl_padicBall p n hn hα ℓ).const_mul _
      refine hbound_y.mono' hG_swap_meas.norm.integral_prod_right'
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖G x y‖ ∂(padicAddHaar p n)
          ≤ ∫ x, C * ‖y‖ ^ (-α - n) * (‖φ.1 (x - y)‖ + ‖φ.1 x‖) ∂(padicAddHaar p n) := by
            refine integral_mono (hG_slice_int y).norm
              (((φ.1.integrable.norm.comp_sub_right y).add φ.1.integrable.norm).const_mul _)
              fun x ↦ ?_
            dsimp only [G]
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
            have hdiff : ‖φ.1 (x - y) - φ.1 x‖ ≤ ‖φ.1 (x - y)‖ + ‖φ.1 x‖ := norm_sub_le _ _
            have hC0 : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0)
            calc ‖y‖ ^ (-α - n) * ‖f x‖ * ‖φ.1 (x - y) - φ.1 x‖
                ≤ ‖y‖ ^ (-α - n) * C * (‖φ.1 (x - y)‖ + ‖φ.1 x‖) := by gcongr; exact hC x
              _ = C * ‖y‖ ^ (-α - n) * (‖φ.1 (x - y)‖ + ‖φ.1 x‖) := by ring
        _ = C * ‖y‖ ^ (-α - n) *
              ((∫ x, ‖φ.1 (x - y)‖ ∂(padicAddHaar p n)) +
                (∫ x, ‖φ.1 x‖ ∂(padicAddHaar p n))) := by
            rw [integral_const_mul,
              integral_add (φ.1.integrable.norm.comp_sub_right y) φ.1.integrable.norm]
        _ = (C * (2 * ∫ x, ‖φ.1 x‖ ∂(padicAddHaar p n))) * ‖y‖ ^ (-α - n) := by
            rw [integral_sub_right_eq_self (fun x ↦ ‖φ.1 x‖) y (μ := padicAddHaar p n)]; ring
    exact (Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mp hG_swap
  have hL_x (x : Fin n → ℚ_[p]) :
      f x * vladimirovTestFun p n α φ.1 x =
        c * ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) := by
    rw [vladimirovTestFun_eq_vladimirovPointwise p n hn hα φ.1 x, vladimirovPointwise_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ)ᶜ)
        fun y hy ↦ by
          have hy' : -y ∈ padicBall p n ℓ := by
            rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; simpa using hy
          have hsub_eq : φ.1 (x - y) = φ.1 (x + -y) := by rw [sub_eq_add_neg]
          rw [hsub_eq, hφℓ x (-y) hy', sub_self, mul_zero]]
    calc f x * (c * ∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (φ.1 (x - y) - φ.1 x) ∂(padicAddHaar p n))
        = c * (f x * ∫ y in (padicBall p n ℓ)ᶜ,
          ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (φ.1 (x - y) - φ.1 x) ∂(padicAddHaar p n)) := by ring
      _ = c * ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) := by
          rw [← integral_const_mul]
          congr 2; ext y; dsimp [G]; ring
  have hR_x (x : Fin n → ℚ_[p]) :
      vladimirovPointwise p n α f x * φ.1 x =
        c * ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) := by
    by_cases hxN : x ∈ padicBall p n N
    · rw [vladimirovPointwise_def,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (padicBall p n ℓ)ᶜ)
          fun y hy ↦ by
            have hy' : y ∈ padicBall p n ℓ := by simpa using hy
            simp [hfℓ x hxN y hy']]
      calc (c * ∫ y in (padicBall p n ℓ)ᶜ,
            ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) ∂(padicAddHaar p n)) * φ.1 x
          = c * ((∫ y in (padicBall p n ℓ)ᶜ,
            ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) - f x) ∂(padicAddHaar p n)) * φ.1 x) := by
              ring
        _ = c * ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) := by
            rw [← integral_mul_const]
    · have hφ0 : φ.1 x = 0 := hφ.1 x hxN
      rw [hφ0, mul_zero]
      have hF0 : ∀ y, F x y = 0 := fun y ↦ by simp [F, hφ0]
      simp only [hF0, integral_zero, mul_zero]
  have hL_int :
      (∫ x, f x * vladimirovTestFun p n α φ.1 x ∂(padicAddHaar p n)) =
        c * ∫ x, ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) ∂(padicAddHaar p n) := by
    have : (fun x ↦ f x * vladimirovTestFun p n α φ.1 x) =
        fun x ↦ c * ∫ y in (padicBall p n ℓ)ᶜ, G x y ∂(padicAddHaar p n) := funext hL_x
    rw [this, integral_const_mul]
  have hR_int :
      (∫ x, vladimirovPointwise p n α f x * φ.1 x ∂(padicAddHaar p n)) =
        c * ∫ x, ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) ∂(padicAddHaar p n) := by
    have : (fun x ↦ vladimirovPointwise p n α f x * φ.1 x) =
        fun x ↦ c * ∫ y in (padicBall p n ℓ)ᶜ, F x y ∂(padicAddHaar p n) := funext hR_x
    rw [this, integral_const_mul]
  simp_rw [vladimirovLizorkinCLE_apply]
  rw [hL_int, hR_int, integral_integral_swap hG_int, integral_integral_swap hF_int]
  congr 1
  have hsubG (y : Fin n → ℚ_[p]) : ∫ x, G x y ∂(padicAddHaar p n) =
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
        (∫ x, f x * φ.1 (x - y) ∂(padicAddHaar p n) - ∫ x, f x * φ.1 x ∂(padicAddHaar p n)) := by
    have hsplit : (fun x ↦ G x y) = fun x ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f x * φ.1 (x - y) - f x * φ.1 x) := by
      ext x; dsimp [G]; ring
    have hi1 : Integrable (fun x : Fin n → ℚ_[p] ↦ f x * φ.1 (x - y)) (padicAddHaar p n) :=
      (φ.1.integrable.comp_sub_right y).bdd_mul hf.continuous.aestronglyMeasurable
        (Eventually.of_forall hC)
    have hi2 : Integrable (fun x : Fin n → ℚ_[p] ↦ f x * φ.1 x) (padicAddHaar p n) :=
      φ.1.integrable.bdd_mul hf.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    rw [hsplit, integral_const_mul, integral_sub hi1 hi2]
  have hsubF (y : Fin n → ℚ_[p]) : ∫ x, F x y ∂(padicAddHaar p n) =
      ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
        (∫ x, f (x - y) * φ.1 x ∂(padicAddHaar p n) - ∫ x, f x * φ.1 x ∂(padicAddHaar p n)) := by
    have hsplit : (fun x ↦ F x y) = fun x ↦
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) * (f (x - y) * φ.1 x - f x * φ.1 x) := by
      ext x; dsimp [F]; ring
    have hi1 : Integrable (fun x : Fin n → ℚ_[p] ↦ f (x - y) * φ.1 x) (padicAddHaar p n) :=
      φ.1.integrable.bdd_mul
        (hf.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hC (x - y))
    have hi2 : Integrable (fun x : Fin n → ℚ_[p] ↦ f x * φ.1 x) (padicAddHaar p n) :=
      φ.1.integrable.bdd_mul hf.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    rw [hsplit, integral_const_mul, integral_sub hi1 hi2]
  simp_rw [hsubG, hsubF]
  have htrans (y : Fin n → ℚ_[p]) : ∫ x, f (x - y) * φ.1 x ∂(padicAddHaar p n) =
      ∫ z, f z * φ.1 (z - (-y)) ∂(padicAddHaar p n) := by
    rw [← integral_sub_right_eq_self (fun z ↦ f z * φ.1 (z - -y)) y (μ := padicAddHaar p n)]
    simp_rw [sub_neg_eq_add, sub_add_cancel]
  have heq_neg :
      (∫ y in (padicBall p n ℓ)ᶜ,
        ((‖y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, f x * φ.1 (x - y) ∂(padicAddHaar p n) -
            ∫ x, f x * φ.1 x ∂(padicAddHaar p n)) ∂(padicAddHaar p n)) =
      ∫ y in (padicBall p n ℓ)ᶜ,
        ((‖-y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, f x * φ.1 (x - (-y)) ∂(padicAddHaar p n) -
            ∫ x, f x * φ.1 x ∂(padicAddHaar p n)) ∂(padicAddHaar p n) := by
    have h1 := integral_neg_eq_self (fun y : Fin n → ℚ_[p] ↦
      (padicBall p n ℓ)ᶜ.indicator (fun w ↦
        ((‖w‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, f x * φ.1 (x - w) ∂(padicAddHaar p n) -
            ∫ x, f x * φ.1 x ∂(padicAddHaar p n))) y)
      (padicAddHaar p n)
    rw [integral_indicator (measurableSet_padicBall p n ℓ).compl] at h1
    rw [← h1]
    have h2 : (fun y : Fin n → ℚ_[p] ↦
        (padicBall p n ℓ)ᶜ.indicator (fun w ↦
          ((‖w‖ ^ (-α - n) : ℝ) : ℂ) *
            (∫ x, f x * φ.1 (x - w) ∂(padicAddHaar p n) -
              ∫ x, f x * φ.1 x ∂(padicAddHaar p n))) (-y)) =
      (padicBall p n ℓ)ᶜ.indicator (fun y ↦
        ((‖-y‖ ^ (-α - n) : ℝ) : ℂ) *
          (∫ x, f x * φ.1 (x - (-y)) ∂(padicAddHaar p n) -
            ∫ x, f x * φ.1 x ∂(padicAddHaar p n))) := by
      ext y
      by_cases hy : y ∈ padicBall p n ℓ
      · have hy' : -y ∈ padicBall p n ℓ := by
          rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; exact hy
        simp [hy, hy']
      · have hy' : -y ∉ padicBall p n ℓ := by
          rw [mem_padicBall_iff, norm_neg, ← mem_padicBall_iff]; exact hy
        simp [hy, hy']
    rw [h2, integral_indicator (measurableSet_padicBall p n ℓ).compl]
  rw [heq_neg]
  refine setIntegral_congr_fun (measurableSet_padicBall p n ℓ).compl fun w _ ↦ ?_
  rw [norm_neg, htrans]

end KochubeiCoincidence

/-! ### Concrete $2$-adic Base-Case Witnesses -/

section VladimirovWitnesses

/-- **Concrete $2$-adic witness (pointwise operator vanishes on constants):** on
$\mathbb{Q}_2^1$, `vladimirovPointwise 2 1 1 (fun _ ↦ c) x = 0` for every $c \in \mathbb{C}$
and $x \in \mathbb{Q}_2^1$. -/
theorem vladimirovPointwise_const_zero_witness (c : ℂ) (x : Fin 1 → ℚ_[2]) :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    vladimirovPointwise 2 1 1 (fun _ ↦ c) x = 0 := by
  dsimp only
  rw [vladimirovPointwise_def]
  simp

/-- **Concrete $2$-adic witness (distributional operator vanishes on constant distributions):** on
$\mathbb{Q}_2^1$, `vladimirovDistrib 2 1 1` annihilates the regular Lizorkin distribution of any
constant function. -/
theorem vladimirovDistrib_const_zero_witness (c : ℂ) :
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    vladimirovDistrib 2 1 1
      (regularLizorkinDistrib 2 1 (continuous_const (y := c)).locallyIntegrable) = 0 := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  ext φ
  rw [vladimirovDistrib_regularLizorkinDistrib 2 1 le_rfl zero_lt_one
    (f := fun _ ↦ c) (IsLocallyConstant.const c) ⟨‖c‖, fun _ ↦ le_rfl⟩,
    regularLizorkinDistrib_apply, zero_apply]
  simp [vladimirovPointwise_def]

end VladimirovWitnesses

end PadicAnalysis
