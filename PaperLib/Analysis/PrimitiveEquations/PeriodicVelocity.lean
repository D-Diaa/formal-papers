module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicSobolev

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Periodic Modal Velocity Analysis, Diagnostic Vertical Derivative, and Measurability

Strong measurability and Bochner integrability criteria in `PerH` / `PerOddH` / `PerEvenH` and
`Wkp`, the $H^1$ Parseval measurability criterion for weak time derivatives, top-lid vanishing and
weak vertical differentiation $\partial_2 u_3 = -\nabla_h \cdot \mathbf{u}_h$, exact modal
divergence-free identity, uniform $H^2$ bound on $u_3$, and time-dependent modal velocity data for
periodic primitive-equation strong velocity solutions.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PrimitiveEquations

open TauCeti TauCeti.PDE PaperLib.Analysis.PDE.PrimitiveEquations
open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Strong measurability and Bochner integrability in `PerH` and `Wkp` -/

section ModalMeasurability

private def singleL2Freq (k : Fin 3 → ℤ) : ℂ →L[ℝ] L2Freq :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ L2Freq.ofSummable (fun j ↦ if j = k then z else 0)
        (summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
          simp [Finset.mem_singleton.not.mp hj])
      map_add' := fun z w ↦ by
        ext j; simp only [L2Freq.ofSummable_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext j; simp only [L2Freq.ofSummable_apply, lp.coeFn_smul, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun z ↦ by
      rw [one_mul]
      have hsq : ‖L2Freq.ofSummable (fun j ↦ if j = k then z else 0)
          (summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
            simp [Finset.mem_singleton.not.mp hj])‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [norm_sq_L2Freq, tsum_eq_single k fun j hj ↦ by simp [hj]]
        simp
      exact le_of_eq <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma singleL2Freq_apply (k : Fin 3 → ℤ) (z : ℂ) (j : Fin 3 → ℤ) :
    singleL2Freq k z j = if j = k then z else 0 := rfl

private lemma exists_subset_symBox (S : Finset (Fin 3 → ℤ)) : ∃ N₀ : ℕ, S ⊆ symBox N₀ := by
  refine ⟨S.sup (fun k ↦ max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)), fun k hk ↦ ?_⟩
  have hle := Finset.le_sup (f := fun k : Fin 3 → ℤ ↦
    max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)) hk
  rw [mem_symBox_iff]; intro j
  have hj : (k j).natAbs ≤ S.sup (fun k ↦ max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)) := by
    fin_cases j
    · exact (le_max_left _ _).trans hle
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hle
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hle
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hj)

private lemma symBox_mono {N₀ N : ℕ} (hN : N₀ ≤ N) : symBox N₀ ⊆ symBox N := fun k hk ↦ by
  rw [mem_symBox_iff] at hk ⊢
  exact fun j ↦ ⟨(Int.neg_le_neg (Int.ofNat_le.mpr hN)).trans (hk j).1,
    (hk j).2.trans (Int.ofNat_le.mpr hN)⟩

private lemma tendsto_sum_singleL2Freq (u : L2Freq) :
    Tendsto (fun N ↦ ∑ k ∈ symBox N, singleL2Freq k (u k)) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hsum : HasSum (fun k ↦ ‖u k‖ ^ 2) (‖u‖ ^ 2) := hasSum_norm_sq_L2Freq u
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_subset_symBox S
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hdiff_apply (j : Fin 3 → ℤ) :
      ((∑ k ∈ symBox N, singleL2Freq k (u k)) - u) j = if j ∈ symBox N then 0 else -u j := by
    rw [lp.coeFn_sub, Pi.sub_apply]
    let ev : L2Freq →ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ v j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [show (∑ k ∈ symBox N, singleL2Freq k (u k)) j = ∑ k ∈ symBox N, singleL2Freq k (u k) j from
      map_sum ev (fun k ↦ singleL2Freq k (u k)) (symBox N)]
    simp_rw [singleL2Freq_apply]
    by_cases hj : j ∈ symBox N
    · rw [Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim)
        (fun h ↦ (h hj).elim)]; simp [hj]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ (hj (by rwa [h])).elim]
      simp [hj]
  have hsq : ‖(∑ k ∈ symBox N, singleL2Freq k (u k)) - u‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ k ∈ symBox N, ‖u k‖ ^ 2 := by
    rw [norm_sq_L2Freq, norm_sq_L2Freq]
    have h1 : Summable (fun k ↦ if k ∈ symBox N then ‖u k‖ ^ 2 else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk]
    have h2 : Summable (fun k ↦ if k ∈ symBox N then (0 : ℝ) else ‖u k‖ ^ 2) :=
      hsum.summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hts : ∑' k, (if k ∈ symBox N then ‖u k‖ ^ 2 else (0 : ℝ)) = ∑ k ∈ symBox N, ‖u k‖ ^ 2 := by
      rw [tsum_eq_sum (s := symBox N) fun k hk ↦ by simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hsplit : ∑' k, ‖u k‖ ^ 2 =
        (∑ k ∈ symBox N, ‖u k‖ ^ 2) + ∑' k, (if k ∈ symBox N then (0 : ℝ) else ‖u k‖ ^ 2) := by
      rw [← hts, ← h1.tsum_add h2]; exact tsum_congr fun k ↦ by split_ifs <;> simp
    have hcongr : ∑' j, ‖((∑ k ∈ symBox N, singleL2Freq k (u k)) - u) j‖ ^ 2 =
        ∑' j, (if j ∈ symBox N then (0 : ℝ) else ‖u j‖ ^ 2) :=
      tsum_congr fun j ↦ by rw [hdiff_apply j]; split_ifs <;> simp
    rw [hcongr]; linarith
  have hdist := hS (symBox N) (hN₀.trans (symBox_mono hN))
  rw [Real.dist_eq, abs_lt] at hdist; rw [dist_eq_norm]
  nlinarith [norm_nonneg ((∑ k ∈ symBox N, singleL2Freq k (u k)) - u)]

/-- Coordinatewise `AEStronglyMeasurable` implies `AEStronglyMeasurable` in `L2Freq`. -/
theorem aestronglyMeasurable_L2Freq_of_coords {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → L2Freq} (hf : ∀ k : Fin 3 → ℤ, AEStronglyMeasurable (fun t ↦ f t k) μ) :
    AEStronglyMeasurable f μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N t ↦ ∑ k ∈ symBox N, singleL2Freq k (f t k)) (fun N ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ tendsto_sum_singleL2Freq (f t))
  exact Finset.aestronglyMeasurable_fun_sum (symBox N) fun k _ ↦
    (singleL2Freq k).continuous.comp_aestronglyMeasurable (hf k)

/-- Coordinatewise `AEStronglyMeasurable` implies `AEStronglyMeasurable` in `PerH`. -/
theorem aestronglyMeasurable_perH_of_coords {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PerH} (hf : ∀ k : Fin 3 → ℤ, AEStronglyMeasurable (fun t ↦ (f t).1 k) μ) :
    AEStronglyMeasurable f μ := by
  have hL2 : AEStronglyMeasurable (fun t ↦ (f t).1) μ :=
    aestronglyMeasurable_L2Freq_of_coords hf
  have hproj := perHSubmodule.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hL2
  exact hproj.congr (Filter.Eventually.of_forall fun t ↦
    perHSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self (f t))

/-- Coordinatewise `AEStronglyMeasurable` implies `AEStronglyMeasurable` in `PerOddH`. -/
theorem aestronglyMeasurable_perOddH_of_coords {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PerOddH} (hf : ∀ k : Fin 3 → ℤ, AEStronglyMeasurable (fun t ↦ (f t).1 k) μ) :
    AEStronglyMeasurable f μ := by
  have hL2 : AEStronglyMeasurable (fun t ↦ (f t).1) μ :=
    aestronglyMeasurable_L2Freq_of_coords hf
  have hproj := perOddHSubmodule.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hL2
  exact hproj.congr (Filter.Eventually.of_forall fun t ↦
    perOddHSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self (f t))

/-- Coordinatewise `AEStronglyMeasurable` implies `AEStronglyMeasurable` in `PerEvenH`. -/
theorem aestronglyMeasurable_perEvenH_of_coords {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PerEvenH} (hf : ∀ k : Fin 3 → ℤ, AEStronglyMeasurable (fun t ↦ (f t).1 k) μ) :
    AEStronglyMeasurable f μ := by
  have hL2 : AEStronglyMeasurable (fun t ↦ (f t).1) μ :=
    aestronglyMeasurable_L2Freq_of_coords hf
  have hproj := perEvenHSubmodule.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hL2
  exact hproj.congr (Filter.Eventually.of_forall fun t ↦
    perEvenHSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self (f t))

/-- Identification of `domainHkNormSq` of `toPhys` with the squared `toWkpBox` norm. -/
theorem domainHkNormSq_toPhys_eq_norm_sq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    domainHkNormSq (periodicBox L₁ L₂ h) m (toPhys L₁ L₂ h hL₁ hL₂ hh m u) =
      ‖toWkpBox L₁ L₂ h hL₁ hL₂ hh m u‖ ^ 2 :=
  domainHkNormSq_eq_norm_sq (hΩ := isOpen_periodicBox L₁ L₂ h)
    (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) (toWkpBox_value_ae_eq_toPhys hL₁ hL₂ hh m u)

theorem aestronglyMeasurable_domainHkNormSq_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (m : ℕ) {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → PerH}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable
      (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) m (toPhys L₁ L₂ h hL₁ hL₂ hh m (u t)))
      μ := by
  simp_rw [domainHkNormSq_toPhys_eq_norm_sq hL₁ hL₂ hh m]
  exact (((toWkpBox L₁ L₂ h hL₁ hL₂ hh m).continuous.norm.pow 2).comp_aestronglyMeasurable hu)

theorem integrableOn_domainHkNormSq_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (m : ℕ) {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {u : α → PerH} (hu_meas : AEStronglyMeasurable u (μ.restrict s))
    (hu_sq : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) s μ) :
    IntegrableOn
      (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) m (toPhys L₁ L₂ h hL₁ hL₂ hh m (u t)))
      s μ := by
  refine (hu_sq.const_mul (((m + 1 : ℕ) : ℝ) ^ 2 * boxVol L₁ L₂ h)).mono'
    (aestronglyMeasurable_domainHkNormSq_toPhys hL₁ hL₂ hh m hu_meas)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (domainHkNormSq_nonneg _ _ _)]
  exact domainHkNormSq_toPhys_le hL₁ hL₂ hh m (u t)

theorem integrableOn_domainHkNormSq_fourierEval {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {u : α → PerH} (hu_meas : AEStronglyMeasurable u (μ.restrict s))
    (hu_sq : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) s μ) :
    IntegrableOn
      (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) m (perFourierEval L₁ L₂ h m (u t)))
      s μ := by
  refine (integrableOn_domainHkNormSq_toPhys hL₁ hL₂ hh m hu_meas hu_sq).congr_fun_ae
    (Filter.Eventually.of_forall fun t ↦ ?_)
  exact domainHkNormSq_congr_ae (toPhys_ae_eq_fourierEval_box hL₁ hL₂ hh hm (u t))

theorem integrableOn_diffusiveGradHkNormSq_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (m : ℕ) {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {u : α → PerH} (hu_meas : AEStronglyMeasurable u (μ.restrict s))
    (hd1_sq : IntegrableOn (fun t ↦ ‖derivMode L₁ L₂ h 1 (u t)‖ ^ 2) s μ)
    (hd2_sq : IntegrableOn (fun t ↦ ‖derivMode L₁ L₂ h 2 (u t)‖ ^ 2) s μ) :
    IntegrableOn
      (fun t ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) m
        (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) (u t))) s μ := by
  have h1 := integrableOn_domainHkNormSq_toPhys hL₁ hL₂ hh m
    ((derivMode L₁ L₂ h 1).continuous.comp_aestronglyMeasurable hu_meas) hd1_sq
  have h2 := integrableOn_domainHkNormSq_toPhys hL₁ hL₂ hh m
    ((derivMode L₁ L₂ h 2).continuous.comp_aestronglyMeasurable hu_meas) hd2_sq
  refine (h1.add h2).congr_fun_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, diffusiveGradHkNormSq_apply]
  rw [domainHkNormSq_congr_ae (weakPartialDeriv_toPhys_box_ae_eq hL₁ hL₂ hh m 1 (u t)),
    domainHkNormSq_congr_ae (weakPartialDeriv_toPhys_box_ae_eq hL₁ hL₂ hh m 2 (u t))]

end ModalMeasurability

/-! ### 2. $H^1$ norm decomposition and measurability of `horizHkNormSq Ω 1 (dtUh t)` -/

section H1Measurability

private lemma memLp_periodicBox_of_continuous {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  obtain ⟨C, hC⟩ := (isBounded_periodicBox L₁ L₂ h).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem (isOpen_periodicBox L₁ L₂ h).measurableSet).mono fun x hx ↦
      hC x (subset_closure hx))

private lemma isBoxPeriodic_horiz_comp {L₁ L₂ h : ℝ}
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hper : IsBoxPeriodic L₁ L₂ h uh) (i : Fin 2) :
    IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) :=
  ⟨fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hper.1 x),
   fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hper.2.1 x),
   fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hper.2.2 x)⟩

/-- Exact decomposition of `domainHkNormSq Ω 1 u` into $L^2(\Omega)$ norms of $u$ and its three
weak coordinate partial derivatives. -/
theorem domainHkNormSq_one_eq_sum_L2 {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω 1 u) :
    domainHkNormSq Ω 1 u =
      (∫ x in Ω, u x ^ 2) + ∑ j : Fin 3, ∫ x in Ω, weakPartialDeriv Ω j u x ^ 2 := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hΩ).mp hu
  let U1 : W1p volume ⟨Ω, hΩ⟩ 2 := U
  have hU1 : (W1p.value U1 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := by
    change (W1p.value U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u
    rw [← Wkp.value_one U]; exact hU
  rw [domainHkNormSq_eq_norm_sq U hU,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 U]
  have h0 : ‖Wkp.lowerOrder 0 U‖ ^ 2 = ∫ x in Ω, u x ^ 2 := by
    rw [Wkp.lowerOrder_zero, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hU1.mono fun _ hx ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx])
  have hgrad : ‖Wkp.iteratedGradient 0 U‖ ^ 2 =
      ∑ j : Fin 3, ∫ x in Ω, weakPartialDeriv Ω j u x ^ 2 := by
    have hgn : ‖Wkp.iteratedGradient 0 U‖ ^ 2 = ‖W1p.gradient U1‖ ^ 2 := by
      rw [Wkp.iteratedGradient_zero U]
    rw [hgn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint_j (j : Fin 3) :
        IntegrableOn (fun x ↦ (W1p.gradient U1 x j) ^ 2) Ω volume := by
      have hmem : MemLp ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp (W1p.gradient U1)) 2
          (volume.restrict Ω) := Lp.memLp _
      exact (hmem.ae_eq ((EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp _)).integrable_sq
    have hsum_int : ∫ x in Ω, ⟪W1p.gradient U1 x, W1p.gradient U1 x⟫ =
        ∫ x in Ω, ∑ j : Fin 3, (W1p.gradient U1 x j) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change ⟪W1p.gradient U1 x, W1p.gradient U1 x⟫ = ∑ j : Fin 3, (W1p.gradient U1 x j) ^ 2
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
    change (∫ x in Ω, ⟪W1p.gradient U1 x, W1p.gradient U1 x⟫) = _
    rw [hsum_int]
    simp_rw [Fin.sum_univ_three]
    have h01 : IntegrableOn (fun x ↦ (W1p.gradient U1 x 0) ^ 2 + (W1p.gradient U1 x 1) ^ 2)
        Ω volume := (hint_j 0).add (hint_j 1)
    rw [integral_add h01 (hint_j 2), integral_add (hint_j 0) (hint_j 1)]
    have hdj (j : Fin 3) : ∫ x in Ω, (W1p.gradient U1 x j) ^ 2 =
        ∫ x in Ω, weakPartialDeriv Ω j u x ^ 2 :=
      integral_congr_ae ((weakPartialDeriv_ae_eq_gradient j U1 hU1).mono fun _ hx ↦ by
        dsimp only; rw [hx])
    rw [hdj 0, hdj 1, hdj 2]
  rw [h0, hgrad]

private lemma aestronglyMeasurable_setIntegral_sq_of_boxFourierCoeff {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_mem : ∀ᵐ t ∂μ, MemLp (g t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg_coeff : ∀ k : Fin 3 → ℤ,
      AEStronglyMeasurable (fun t ↦ boxFourierCoeff L₁ L₂ h (g t) k) μ) :
    AEStronglyMeasurable (fun t ↦ ∫ x in periodicBox L₁ L₂ h, g t x ^ 2) μ := by
  have hmeas_N (N : ℕ) : AEStronglyMeasurable
      (fun t ↦ boxVol L₁ L₂ h * ∑ k ∈ symBox N, ‖boxFourierCoeff L₁ L₂ h (g t) k‖ ^ 2) μ :=
    (Finset.aestronglyMeasurable_fun_sum (symBox N) fun k _ ↦
      (hg_coeff k).norm.pow 2).const_mul (boxVol L₁ L₂ h)
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_N ?_
  filter_upwards [hg_mem] with t ht
  have hsum := hasSum_sq_boxFourierCoeff hL₁ hL₂ hh ht
  have htot : ∫ x in periodicBox L₁ L₂ h, g t x ^ 2 =
      boxVol L₁ L₂ h * ∑' k, ‖boxFourierCoeff L₁ L₂ h (g t) k‖ ^ 2 := by
    rw [hsum.tsum_eq, ← mul_assoc, mul_inv_cancel₀ (boxVol_pos hL₁ hL₂ hh).ne', one_mul]
  rw [htot]
  refine (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_).const_mul (boxVol L₁ L₂ h)
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsum.summable.hasSum ε hε
  obtain ⟨N₀, hN₀⟩ := exists_subset_symBox S
  exact ⟨N₀, fun N hN ↦ hS (symBox N) (hN₀.trans (symBox_mono hN))⟩

private lemma exists_exhausting_cutoffs_periodicBox {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    ∃ χ : ℕ → 𝓓(periodicBoxOpens L₁ L₂ h, ℝ),
      (∀ n x, χ n x ∈ Icc 0 1) ∧
      ∀ x ∈ periodicBox L₁ L₂ h, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 / 3 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  let b : ℕ → ContDiffBump (1 / 2 : ℝ) := fun n ↦
    ⟨1 / 2 - δ n, 1 / 2 - δ n / 2, by linarith [hδ_le n], by linarith [hδ_pos n]⟩
  let φ0 : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
    b n (x 0 / L₁) * (b n (x 1 / L₂) * b n ((x 2 + h) / (2 * h)))
  have hφ0_cd (n : ℕ) : ContDiff ℝ ∞ (φ0 n) :=
    ((b n).contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).div_const L₁)).mul
      (((b n).contDiff.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).div_const L₂)).mul
        ((b n).contDiff.comp
          ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).add contDiff_const).div_const
            (2 * h))))
  have hφ0_tsupp (n : ℕ) : tsupport (φ0 n) ⊆ periodicBox L₁ L₂ h := by
    let C : Set (EuclideanSpace ℝ (Fin 3)) :=
      ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 / L₁) ⁻¹' Icc (δ n / 2) (1 - δ n / 2)) ∩
      (((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / L₂) ⁻¹' Icc (δ n / 2) (1 - δ n / 2)) ∩
       ((fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 + h) / (2 * h)) ⁻¹'
         Icc (δ n / 2) (1 - δ n / 2)))
    have hC_closed : IsClosed C :=
      (isClosed_Icc.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.div_const L₁))
        |>.inter ((isClosed_Icc.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.div_const L₂)).inter
          (isClosed_Icc.preimage ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).add
            continuous_const).div_const (2 * h))))
    have hb_zero {s : ℝ} (hs : s ∉ Icc (δ n / 2) (1 - δ n / 2)) : b n s = 0 := by
      have hnot : s ∉ ball (1 / 2 : ℝ) (b n).rOut := by
        simp only [mem_ball, Real.dist_eq, b, abs_lt, not_and_or, not_lt]
        simp only [mem_Icc, not_and_or, not_le] at hs
        exact hs.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
      exact Function.notMem_support.mp fun hmem ↦ hnot ((b n).support_eq ▸ hmem)
    have hsupp_sub : Function.support (φ0 n) ⊆ C := fun x hx ↦ by
      by_contra hxC; apply hx
      simp only [C, mem_inter_iff, mem_preimage, not_and_or] at hxC
      dsimp only [φ0]
      rcases hxC with h0 | h1 | h2
      · rw [hb_zero h0, zero_mul]
      · rw [hb_zero h1, zero_mul, mul_zero]
      · rw [hb_zero h2, mul_zero, mul_zero]
    have hC_sub : C ⊆ periodicBox L₁ L₂ h := fun x ⟨h0, h1, h2⟩ ↦ by
      have hδ0 := hδ_pos n; have h2h : 0 < 2 * h := by linarith
      simp only [mem_preimage, mem_Icc, le_div_iff₀ hL₁, div_le_iff₀ hL₁,
        le_div_iff₀ hL₂, div_le_iff₀ hL₂, le_div_iff₀ h2h, div_le_iff₀ h2h] at h0 h1 h2
      rw [mem_periodicBox]
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
        ⟨by nlinarith, by nlinarith⟩⟩
    exact (closure_minimal hsupp_sub hC_closed).trans hC_sub
  have hφ0_cs (n : ℕ) : HasCompactSupport (φ0 n) :=
    ((isBounded_periodicBox L₁ L₂ h).subset (hφ0_tsupp n)).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) subset_closure
  let χ : ℕ → 𝓓(periodicBoxOpens L₁ L₂ h, ℝ) := fun n ↦
    ⟨φ0 n, hφ0_cd n, hφ0_cs n, by simpa only [coe_periodicBoxOpens] using hφ0_tsupp n⟩
  have hχ01 (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : χ n x ∈ Icc 0 1 := by
    change φ0 n x ∈ Icc 0 1; dsimp only [φ0]
    have h12 : b n (x 1 / L₂) * b n ((x 2 + h) / (2 * h)) ≤ 1 := by
      nlinarith [(b n).nonneg (x := x 1 / L₂), (b n).nonneg (x := (x 2 + h) / (2 * h)),
        (b n).le_one (x := x 1 / L₂), (b n).le_one (x := (x 2 + h) / (2 * h))]
    have hnn12 : 0 ≤ b n (x 1 / L₂) * b n ((x 2 + h) / (2 * h)) :=
      mul_nonneg (b n).nonneg (b n).nonneg
    exact ⟨mul_nonneg (b n).nonneg hnn12,
      by nlinarith [(b n).nonneg (x := x 0 / L₁), (b n).le_one (x := x 0 / L₁)]⟩
  refine ⟨χ, hχ01, fun x hx ↦ ?_⟩
  rw [mem_periodicBox] at hx
  let m : ℝ := min (min (x 0 / L₁) ((L₁ - x 0) / L₁))
    (min (min (x 1 / L₂) ((L₂ - x 1) / L₂)) (min ((x 2 + h) / (2 * h)) ((h - x 2) / (2 * h))))
  have hmin : 0 < m :=
    lt_min (lt_min (div_pos hx.1.1.1 hL₁) (div_pos (sub_pos.mpr hx.1.1.2) hL₁))
      (lt_min (lt_min (div_pos hx.1.2.1 hL₂) (div_pos (sub_pos.mpr hx.1.2.2) hL₂))
        (lt_min (div_pos (by linarith [hx.2.1]) (by linarith))
          (div_pos (by linarith [hx.2.2]) (by linarith))))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt m⁻¹
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
  have hδ_lt : δ n < m := by
    have hgt : m⁻¹ < (n : ℝ) + 3 := by linarith [Nat.cast_le (α := ℝ).mpr hn]
    simpa only [δ, one_div] using (inv_lt_comm₀ hmin (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mp hgt
  have hb_one {s : ℝ} (hs1 : δ n < s) (hs2 : δ n < 1 - s) : b n s = 1 :=
    (b n).one_of_mem_closedBall (by
      simp only [mem_closedBall, Real.dist_eq, b, abs_le]; exact ⟨by linarith, by linarith⟩)
  have h0 : b n (x 0 / L₁) = 1 := hb_one
    (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (by have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        rw [sub_div, div_self hL₁.ne'] at this; exact this)
  have h1 : b n (x 1 / L₂) = 1 := hb_one
    (hδ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (by have := hδ_lt.trans_le
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        rw [sub_div, div_self hL₂.ne'] at this; exact this)
  have h2 : b n ((x 2 + h) / (2 * h)) = 1 := hb_one
    (hδ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (by have := hδ_lt.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2h : (2 * h : ℝ) ≠ 0 := by linarith
        have heq : 1 - (x 2 + h) / (2 * h) = (h - x 2) / (2 * h) := by field_simp [h2h]; ring
        linarith)
  change b n (x 0 / L₁) * (b n (x 1 / L₂) * b n ((x 2 + h) / (2 * h))) = 1
  rw [h0, h1, h2, mul_one, mul_one]

private lemma boxFourierCoeff_eq_re_im {L₁ L₂ h : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u 2 (volume.restrict (periodicBox L₁ L₂ h))) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h u k =
      ((boxVol L₁ L₂ h)⁻¹ : ℝ) •
        (Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
            u x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re) +
          Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
            u x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im) * Complex.I) := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hu1 : IntegrableOn u (periodicBox L₁ L₂ h) volume := hu.integrable one_le_two
  have hint : IntegrableOn (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (u x : ℂ))
      (periodicBox L₁ L₂ h) volume := by
    refine hu1.norm.mono'
      ((Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous).aestronglyMeasurable
        |>.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, norm_boxChar, one_mul, Complex.norm_real]
  rw [boxFourierCoeff_def, boxFourierCoeffC_def, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  have hre : (∫ x in periodicBox L₁ L₂ h,
        starRingEnd ℂ (boxChar L₁ L₂ h k x) * (u x : ℂ)).re =
      ∫ x in periodicBox L₁ L₂ h, u x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  have him : (∫ x in periodicBox L₁ L₂ h,
        starRingEnd ℂ (boxChar L₁ L₂ h k x) * (u x : ℂ)).im =
      ∫ x in periodicBox L₁ L₂ h, u x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  apply Complex.ext
  · rw [hre]; simp
  · rw [him]; simp

/-- Strong measurability of `t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (f t)` with respect to
`μ` whenever `f t ∈ H^1(periodicBox)` $\mu$-a.e. and `t ↦ ∫_Ω f t * φ` is `AEStronglyMeasurable`
for all `φ ∈ L^2(Ω)`. -/
theorem aestronglyMeasurable_domainHkNormSq_one_of_pairings {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_mem : ∀ᵐ t ∂μ, MemDomainHk (periodicBox L₁ L₂ h) 1 (f t))
    (hf_pair : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemLp φ 2 (volume.restrict (periodicBox L₁ L₂ h)) →
      AEStronglyMeasurable (fun t ↦ ∫ x in periodicBox L₁ L₂ h, f t x * φ x) μ) :
    AEStronglyMeasurable (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (f t)) μ := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hmem_L2 : ∀ᵐ t ∂μ, MemLp (f t) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    hf_mem.mono fun _ ht ↦ (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (ht.mono (Nat.zero_le 1))
  have hmem_dL2 (j : Fin 3) : ∀ᵐ t ∂μ,
      MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j (f t)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
    hf_mem.mono fun _ ht ↦
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (ht.weakPartialDeriv_mem j)
  have hcoeff_of_pair (g : α → EuclideanSpace ℝ (Fin 3) → ℝ)
      (hg_mem : ∀ᵐ t ∂μ, MemLp (g t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
      (hpair : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ ψ →
        AEStronglyMeasurable (fun t ↦ ∫ x in periodicBox L₁ L₂ h, g t x * ψ x) μ)
      (k : Fin 3 → ℤ) :
      AEStronglyMeasurable (fun t ↦ boxFourierCoeff L₁ L₂ h (g t) k) μ := by
    have hcd_re : ContDiff ℝ ∞ (fun x ↦ (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re) :=
      show ContDiff ℝ ∞ (fun x ↦ Complex.reCLM (Complex.conjCLE (boxChar L₁ L₂ h k x))) from
        (Complex.reCLM.contDiff.comp Complex.conjCLE.contDiff).comp (contDiff_boxChar L₁ L₂ h k)
    have hcd_im : ContDiff ℝ ∞ (fun x ↦ (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im) :=
      show ContDiff ℝ ∞ (fun x ↦ Complex.imCLM (Complex.conjCLE (boxChar L₁ L₂ h k x))) from
        (Complex.imCLM.contDiff.comp Complex.conjCLE.contDiff).comp (contDiff_boxChar L₁ L₂ h k)
    have h1 := Complex.continuous_ofReal.comp_aestronglyMeasurable (hpair _ hcd_re)
    have h2 := (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hpair _ hcd_im)).mul_const Complex.I
    have hmeas : AEStronglyMeasurable
        (fun t ↦ ((boxVol L₁ L₂ h)⁻¹ : ℝ) •
          (Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
              g t x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re) +
            Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
              g t x * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im) * Complex.I)) μ :=
      (h1.add h2).const_smul ((boxVol L₁ L₂ h)⁻¹ : ℝ)
    exact hmeas.congr (hg_mem.mono fun t ht ↦ (boxFourierCoeff_eq_re_im ht k).symm)
  have hpair_f (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      AEStronglyMeasurable (fun t ↦ ∫ x in periodicBox L₁ L₂ h, f t x * ψ x) μ :=
    hf_pair ψ (memLp_periodicBox_of_continuous hψ.continuous)
  obtain ⟨χ, hχ01, hχ_lim⟩ := exists_exhausting_cutoffs_periodicBox hL₁ hL₂ hh
  have hpair_df (j : Fin 3) (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      AEStronglyMeasurable
        (fun t ↦ ∫ x in periodicBox L₁ L₂ h, weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * ψ x)
        μ := by
    let φn : ℕ → 𝓓(periodicBoxOpens L₁ L₂ h, ℝ) := fun n ↦
      ⟨fun x ↦ χ n x * ψ x, (χ n).contDiff.mul hψ, (χ n).hasCompactSupport.mul_right,
        Subset.trans (tsupport_mul_subset_left
          (f := (χ n : EuclideanSpace ℝ (Fin 3) → ℝ)) (g := ψ)) (χ n).tsupport_subset⟩
    have hmeas_n (n : ℕ) : AEStronglyMeasurable
        (fun t ↦ - ∫ x in periodicBox L₁ L₂ h,
          f t x * lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1))
        μ := by
      have hld_cont : Continuous (fun x ↦
          lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1)) := by
        have hcd := (φn n).contDiff
        have heq : (fun x ↦
            lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1)) =
            fun x ↦ fderiv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) :=
          funext fun x ↦ ((hcd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hcd.continuous_fderiv (by simp))
      exact (hf_pair _ (memLp_periodicBox_of_continuous hld_cont)).neg
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n ?_
    filter_upwards [hf_mem, hmem_dL2 j] with t ht hdt_mem
    have hibp (n : ℕ) :
        - ∫ x in periodicBox L₁ L₂ h,
            f t x * lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x
              (EuclideanSpace.single j 1) =
          ∫ x in periodicBox L₁ L₂ h,
            weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * (φn n x) := by
      have hw := (perHasWeakLineDerivOn_weakPartialDeriv (isOpen_periodicBox L₁ L₂ h) ht j)
        |>.integral_lineDeriv_smul_eq_neg_integral_smul (φn n)
      simp only [smul_eq_mul] at hw
      have hzero_ld : ∀ x ∉ periodicBox L₁ L₂ h,
          lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) = 0 := by
        intro x hx
        have hev := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx ((φn n).tsupport_subset hm)
        have h0f : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = Function.const _ 0 := rfl
        rw [(((φn n).contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
          hev.fderiv_eq, h0f, fderiv_const]; simp
      have hzero_phi : ∀ x ∉ periodicBox L₁ L₂ h, (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
        fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((φn n).tsupport_subset hm)
      have hl_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (s := periodicBox L₁ L₂ h)
        (f := fun x ↦ lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x
          (EuclideanSpace.single j 1) * f t x) (fun x hx ↦ by rw [hzero_ld x hx, zero_mul])
      have hr_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (s := periodicBox L₁ L₂ h)
        (f := fun x ↦ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x)
        (fun x hx ↦ by rw [hzero_phi x hx, zero_mul])
      have h1 : (∫ x in periodicBox L₁ L₂ h,
            f t x * lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x
              (EuclideanSpace.single j 1)) =
          ∫ x, lineDeriv ℝ (φn n : EuclideanSpace ℝ (Fin 3) → ℝ) x
              (EuclideanSpace.single j 1) * f t x :=
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hl_eq
      have h2 : (∫ x in periodicBox L₁ L₂ h,
            weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * (φn n x)) =
          ∫ x, (φn n x) * weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x :=
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hr_eq
      rw [h1, h2]
      exact (congrArg Neg.neg hw).trans (neg_neg _)
    simp_rw [hibp]
    obtain ⟨M, hM⟩ := (isBounded_periodicBox L₁ L₂ h).isCompact_closure.exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    have hbound_int : IntegrableOn
        (fun x ↦ max M 0 * ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x‖)
        (periodicBox L₁ L₂ h) volume :=
      (hdt_mem.integrable one_le_two).norm.const_mul (max M 0)
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ max M 0 * ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x‖)
      (fun n ↦ hdt_mem.aestronglyMeasurable.mul
        ((φn n).contDiff.continuous.aestronglyMeasurable))
      hbound_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem (isOpen_periodicBox L₁ L₂ h).measurableSet] with x hx
      have hχb := hχ01 n x
      have hψb : ‖ψ x‖ ≤ max M 0 := (hM x (subset_closure hx)).trans (le_max_left M 0)
      change ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * (χ n x * ψ x)‖ ≤ _
      rw [norm_mul, norm_mul]
      have hχn : ‖χ n x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hχb.1]; exact hχb.2
      calc ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x‖ * (‖χ n x‖ * ‖ψ x‖)
        _ ≤ ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x‖ * (1 * max M 0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hχn hψb (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = max M 0 * ‖weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x‖ := by ring
    · filter_upwards [ae_restrict_mem (isOpen_periodicBox L₁ L₂ h).measurableSet] with x hx
      change Tendsto (fun n ↦ weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * (χ n x * ψ x))
        atTop (𝓝 (weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x * ψ x))
      simpa only [one_mul] using ((hχ_lim x hx).mul_const (ψ x)).const_mul
        (weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x)
  have hmeas_0 : AEStronglyMeasurable (fun t ↦ ∫ x in periodicBox L₁ L₂ h, f t x ^ 2) μ :=
    aestronglyMeasurable_setIntegral_sq_of_boxFourierCoeff hL₁ hL₂ hh hmem_L2
      (hcoeff_of_pair f hmem_L2 hpair_f)
  have hmeas_d (j : Fin 3) : AEStronglyMeasurable
      (fun t ↦ ∫ x in periodicBox L₁ L₂ h, weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x ^ 2)
      μ :=
    aestronglyMeasurable_setIntegral_sq_of_boxFourierCoeff hL₁ hL₂ hh (hmem_dL2 j)
      (hcoeff_of_pair _ (hmem_dL2 j) (hpair_df j))
  have hsum : AEStronglyMeasurable
      (fun t ↦ (∫ x in periodicBox L₁ L₂ h, f t x ^ 2) +
        ∑ j : Fin 3, ∫ x in periodicBox L₁ L₂ h,
          weakPartialDeriv (periodicBox L₁ L₂ h) j (f t) x ^ 2) μ :=
    hmeas_0.add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hmeas_d j)
  exact hsum.congr (hf_mem.mono fun t ht ↦
    (domainHkNormSq_one_eq_sum_L2 (isOpen_periodicBox L₁ L₂ h) ht).symm)

end H1Measurability

/-! ### 3. Top-lid vanishing, weak vertical derivative of $u_3$, and modal divergence-free -/

section DiagnosticVelocity

/-- Every box-periodic odd-in-$z$ function vanishes on the top lid $z = h$. -/
theorem isOddInZ_isBoxPeriodic_top_eq_zero {L₁ L₂ h : ℝ} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hper : IsBoxPeriodic L₁ L₂ h g) (hodd : IsOddInZ g) (y : EuclideanSpace ℝ (Fin 2)) :
    g (slabJoin y h) = 0 := by
  have h1 : g (vertReflect (slabJoin y h)) = -g (slabJoin y h) := hodd (slabJoin y h)
  have href : vertReflect (slabJoin y h) = slabJoin y (-h) := by
    ext j; fin_cases j <;>
      simp [vertReflect_def, slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two]
  have hshift : slabJoin y (-h) + EuclideanSpace.single 2 (2 * h) = slabJoin y h := by
    ext j; fin_cases j <;>
      simp [slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two, EuclideanSpace.single]
    ring
  have h2 : g (slabJoin y h) = g (slabJoin y (-h)) := by
    rw [← hshift]; exact hper.2.2 (slabJoin y (-h))
  rw [href] at h1
  linarith

/-- For a periodic odd $H^2$ vertical velocity satisfying the diagnostic baroclinic integral
formula, the top-lid vertical velocity vanishes for a.e. $y \in (0, L_1) \times (0, L_2)$. -/
theorem weakBaroclinicVertVel_top_ae_eq_zero_of_odd_periodic {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 1 uh) (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3)
    (hu3_per : IsBoxPeriodic L₁ L₂ h u3) (hu3_odd : IsOddInZ u3)
    (hbaro : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh (slabJoin y h) = 0 := by
  let u3Hat : PerOddH := ofPeriodicOddHk hL₁ hL₂ hh 2 u3 hu3
    (isAeBoxPeriodicOnExt_of_isBoxPeriodic hu3_per) hu3_odd
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := perFourierEval L₁ L₂ h 2 (perOddToPerH u3Hat)
  have hg_cont : Continuous g := continuous_perFourierEval hL₁ hL₂ hh le_rfl (perOddToPerH u3Hat)
  have hg_per : IsBoxPeriodic L₁ L₂ h g :=
    isBoxPeriodic_perFourierEval hL₁ hL₂ hh 2 (perOddToPerH u3Hat)
  have hg_odd : IsOddInZ g := isOddInZ_perFourierEval 2 u3Hat
  have hg_ae : g =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh :=
    (fourierEval_ofPeriodicHk_ae_eq_box hL₁ hL₂ hh le_rfl u3 hu3
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hu3_per)).trans hbaro
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hd_mem : MemLp (weakHorizDiv (periodicBox L₁ L₂ h) uh) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    have h0 := (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((huh.1 0).weakPartialDeriv_mem 0)
    have h1 := (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((huh.1 1).weakPartialDeriv_mem 1)
    exact h0.add h1
  have hd_int : IntegrableOn (weakHorizDiv (periodicBox L₁ L₂ h) uh)
      (periodicBox L₁ L₂ h) volume := hd_mem.integrable one_le_two
  have hd_prod := integrable_prod_restrict_of_integrableOn_cylSlab hd_int
  have hdiff_zero : (fun x ↦ g x - weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] fun _ ↦ (0 : ℝ) :=
    hg_ae.mono fun x hx ↦ sub_eq_zero.mpr hx
  have hmp : MeasurePreserving slabMeasurableEquiv
      ((volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h)))
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    rw [periodicBox_def, Measure.prod_restrict, ← preimage_slabMeasurableEquiv_cylSlab]
    exact measurePreserving_slabMeasurableEquiv.restrict_preimage_emb
      slabMeasurableEquiv.measurableEmbedding _
  have hpull : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        g (slabJoin p.1 p.2) -
          weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh (slabJoin p.1 p.2))
      =ᵐ[(volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h))]
      fun _ ↦ (0 : ℝ) := by
    simpa only [Function.comp_def, slabMeasurableEquiv_apply] using
      hmp.quasiMeasurePreserving.ae_eq_comp hdiff_zero
  have hfib_eq : ∀ᵐ y ∂volume.restrict (periodicRect L₁ L₂),
      ∀ᵐ z ∂volume.restrict (Ioo (-h) h),
        g (slabJoin y z) =
          weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh (slabJoin y z) :=
    (Measure.ae_ae_of_ae_prod hpull).mono fun y hy ↦ hy.mono fun z hz ↦ sub_eq_zero.mp hz
  filter_upwards [hd_prod.prod_right_ae, hfib_eq] with y hy_int hy_eq
  have hy_on : IntegrableOn (fun ξ ↦ weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin y ξ))
      (Ioo (-h) h) volume := hy_int
  have hy_icc : IntegrableOn (fun ξ ↦ weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin y ξ))
      (Icc (-h) h) volume :=
    hy_on.congr_set_ae Ioo_ae_eq_Icc.symm
  have hjoin_cont : Continuous (fun z : ℝ ↦ slabJoin y z) := by
    have heq : (fun z : ℝ ↦ slabJoin y z) =
        fun z ↦ slabJoin y 0 + z • EuclideanSpace.single 2 (1 : ℝ) := by
      ext z j; fin_cases j <;>
        simp [slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two, EuclideanSpace.single]
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hcont_g : ContinuousOn (fun z ↦ g (slabJoin y z)) (Icc (-h) h) :=
    (hg_cont.comp hjoin_cont).continuousOn
  have huicc : uIcc (-h) h = Icc (-h) h := uIcc_of_le (by linarith)
  have hcont_w : ContinuousOn
      (fun z ↦ - ∫ ξ in (-h)..z, weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin y ξ))
      (Icc (-h) h) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := -h) (b := h) (μ := volume)
      (f := fun ξ ↦ weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin y ξ)) (huicc.symm ▸ hy_icc)
    rw [huicc] at hprim
    exact hprim.neg
  have hae_icc : (fun z ↦ g (slabJoin y z))
      =ᵐ[volume.restrict (Icc (-h) h)]
      fun z ↦ - ∫ ξ in (-h)..z, weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin y ξ) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hy_eq.mono fun z hz ↦ by
      simpa only [weakBaroclinicVertVel_apply, slabHoriz_slabJoin, slabVert_slabJoin] using hz
  have hsub_cl : Icc (-h) h ⊆ closure (interior (Icc (-h) h)) := by
    rw [interior_Icc, closure_Ioo (by linarith : (-h : ℝ) ≠ h)]
  have heq_on := Measure.eqOn_of_ae_eq hae_icc hcont_g hcont_w hsub_cl
  have heq_top := heq_on (right_mem_Icc.mpr (by linarith))
  dsimp only at heq_top
  rw [weakBaroclinicVertVel_apply, slabHoriz_slabJoin, slabVert_slabJoin, ← heq_top]
  exact isOddInZ_isBoxPeriodic_top_eq_zero hg_per hg_odd y

private lemma ibp_1D_baroclinic {h : ℝ} {d φ : ℝ → ℝ}
    (hd : IntegrableOn d (Ioo (-h) h) volume) (hφ : ContDiff ℝ ∞ φ) (hφ_top : φ h = 0) :
    ∫ z in Ioo (-h) h, deriv φ z * (- ∫ ξ in (-h)..z, d ξ) =
      - ∫ ξ in Ioo (-h) h, φ ξ * (- d ξ) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-h) h)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun z ξ ↦ if ξ < z then deriv φ z * d ξ else 0
  have hF_eq : Function.uncurry F =
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ deriv φ p.1 * d p.2) := by
    ext ⟨z, ξ⟩; simp only [Function.uncurry, F, Set.indicator, mem_ofPred_eq]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    rw [hF_eq]
    have hcont_dφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    refine ((hcont_dφ.comp continuous_fst).aestronglyMeasurable.mul
      (hd.aestronglyMeasurable.comp_snd (μ := μ))).indicator ?_
    exact (isOpen_lt continuous_snd continuous_fst).measurableSet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max M 0 * ‖d p.2‖) (μ.prod μ) :=
      (integrable_const (max M 0)).mul_prod hd.norm
    refine hdom.mono' hF_meas ?_
    have h1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioo (-h) h :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    rw [hF_eq]
    by_cases hlt : p.2 < p.1
    · rw [Set.indicator_of_mem hlt, norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM p.1 (Ioo_subset_Icc_self hp)).trans (le_max_left M 0)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hlt, norm_zero]
      exact mul_nonneg (le_max_right M 0) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : ∫ z in Ioo (-h) h, ∫ ξ in Ioo (-h) h, F z ξ =
      ∫ z in Ioo (-h) h, deriv φ z * (∫ ξ in (-h)..z, d ξ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hset : Ioo (-h) h ∩ Iio z = Ioo (-h) z := by
      ext ξ; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hz.2⟩, h.2⟩⟩
    have hind : (fun ξ ↦ F z ξ) = (Iio z).indicator (fun ξ ↦ deriv φ z * d ξ) := by
      ext ξ; simp only [F, Set.indicator, mem_Iio]
    rw [hind, setIntegral_indicator measurableSet_Iio, hset, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
  have hrhs : ∫ ξ in Ioo (-h) h, ∫ z in Ioo (-h) h, F z ξ =
      - ∫ ξ in Ioo (-h) h, φ ξ * d ξ := by
    have hinner : ∫ ξ in Ioo (-h) h, ∫ z in Ioo (-h) h, F z ξ =
        ∫ ξ in Ioo (-h) h, -(φ ξ * d ξ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
      have hset : Ioo (-h) h ∩ Ioi ξ = Ioo ξ h := by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hξ.1.trans h.1, h.2⟩, h.1⟩⟩
      have hind : (fun z ↦ F z ξ) = (Ioi ξ).indicator (fun z ↦ deriv φ z * d ξ) := by
        ext z; simp only [F, Set.indicator, mem_Ioi]
      rw [hind, setIntegral_indicator measurableSet_Ioi, hset, integral_mul_const,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ ↦ (hφ.differentiable (by simp) z).hasDerivAt)
          ((hφ.continuous_deriv (by simp)).intervalIntegrable ξ h),
        hφ_top]
      ring
    rw [hinner, integral_neg]
  have hmain : ∫ z in Ioo (-h) h, deriv φ z * (∫ ξ in (-h)..z, d ξ) =
      - ∫ ξ in Ioo (-h) h, φ ξ * d ξ := by
    rw [← hlhs, hswap, hrhs]
  simp_rw [mul_neg, integral_neg]
  rw [hmain]

/-- Weak vertical derivative $\partial_2 u_3 = -\nabla_h \cdot \mathbf{u}_h$ a.e. on
`periodicBox L₁ L₂ h` from the diagnostic baroclinic integral formula. -/
theorem weakPartialDeriv_two_u3_ae_eq_neg_weakHorizDiv {L₁ L₂ h : ℝ}
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 1 uh) (hu3 : MemPeriodicDomainHk L₁ L₂ h 1 u3)
    (hbaro : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    weakPartialDeriv (periodicBox L₁ L₂ h) 2 u3
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    -weakHorizDiv (periodicBox L₁ L₂ h) uh := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hu3_mem : MemLp u3 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hu3.1.mono (Nat.zero_le 1))
  have hd_mem : MemLp (weakHorizDiv (periodicBox L₁ L₂ h) uh) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    have h0 := (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((huh.1 0).weakPartialDeriv_mem 0)
    have h1 := (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((huh.1 1).weakPartialDeriv_mem 1)
    exact h0.add h1
  have hu3_int : IntegrableOn u3 (periodicBox L₁ L₂ h) volume := hu3_mem.integrable one_le_two
  have hd_int : IntegrableOn (weakHorizDiv (periodicBox L₁ L₂ h) uh)
      (periodicBox L₁ L₂ h) volume := hd_mem.integrable one_le_two
  have hwl : HasWeakLineDerivOn volume (periodicBoxOpens L₁ L₂ h) u3
      (-weakHorizDiv (periodicBox L₁ L₂ h) uh) (EuclideanSpace.single 2 1) := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hu3_int.locallyIntegrableOn, hd_int.neg.locallyIntegrableOn, fun φ ↦ ?_⟩
    have hsupp_l : Function.support (fun x ↦
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) • u3 x)
        ⊆ periodicBox L₁ L₂ h := by
      intro x hx
      by_contra hx_not
      have hnot_ts : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
        fun hm ↦ hx_not (φ.tsupport_subset hm)
      have hzero : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x
          (EuclideanSpace.single 2 1) = 0 := by
        have hev := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
        have h0f : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = Function.const _ 0 := rfl
        rw [((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
          hev.fderiv_eq, h0f, fderiv_const]
        simp
      exact hx (by simp [hzero])
    have hsupp_r : Function.support (fun x ↦
          (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • (-weakHorizDiv (periodicBox L₁ L₂ h) uh) x)
        ⊆ periodicBox L₁ L₂ h := by
      intro x hx
      by_contra hx_not
      have hzero : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (φ.tsupport_subset hm)
      exact hx (by simp [hzero])
    have hl_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := periodicBox L₁ L₂ h)
      (f := fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x
        (EuclideanSpace.single 2 1) • u3 x)
      (fun x hx ↦ by by_contra hne; exact hx (hsupp_l hne))
    have hr_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := periodicBox L₁ L₂ h)
      (f := fun x ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
        (-weakHorizDiv (periodicBox L₁ L₂ h) uh) x)
      (fun x hx ↦ by by_contra hne; exact hx (hsupp_r hne))
    rw [← hl_eq, ← hr_eq]
    simp only [smul_eq_mul, Pi.neg_apply]
    have hld_cont : Continuous (fun x ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1)) := by
      have heq : (fun x ↦
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1)) =
          fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) :=
        funext fun x ↦ ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).continuous
        |>.comp (φ.contDiff.continuous_fderiv (by simp))
    have hld_mem : MemLp (fun x ↦
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1))
        2 (volume.restrict (periodicBox L₁ L₂ h)) := memLp_periodicBox_of_continuous hld_cont
    have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      memLp_periodicBox_of_continuous φ.contDiff.continuous
    have hint_l : IntegrableOn (fun x ↦
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) *
            weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x)
        (periodicBox L₁ L₂ h) volume := by
      have hi : IntegrableOn (fun x ↦
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) * u3 x)
          (periodicBox L₁ L₂ h) volume := hld_mem.integrable_mul hu3_mem
      exact hi.congr_fun_ae (hbaro.mono fun x hx ↦ by dsimp only; rw [hx])
    have hint_r : IntegrableOn (fun x ↦
          (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (-weakHorizDiv (periodicBox L₁ L₂ h) uh x))
        (periodicBox L₁ L₂ h) volume :=
      hφ_mem.integrable_mul hd_mem.neg
    have hl_congr : (∫ x in periodicBox L₁ L₂ h,
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) * u3 x) =
        ∫ x in periodicBox L₁ L₂ h,
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) *
            weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x :=
      integral_congr_ae (hbaro.mono fun x hx ↦ congrArg _ hx)
    rw [hl_congr, setIntegral_periodicBox hint_l, setIntegral_periodicBox hint_r, ← integral_neg]
    have hd_prod := integrable_prod_restrict_of_integrableOn_cylSlab hd_int
    refine integral_congr_ae (hd_prod.prod_right_ae.mono fun y hy_int ↦ ?_)
    have hjoin_eq : slabJoin y =
        fun z ↦ slabJoin y 0 + z • EuclideanSpace.single 2 (1 : ℝ) := by
      ext z j; fin_cases j <;>
        simp [slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two, EuclideanSpace.single]
    have hφ_y_cd : ContDiff ℝ ∞ (fun z ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y z)) :=
      φ.contDiff.comp (by rw [hjoin_eq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
    have hld_eq (z : ℝ) :
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y z)
          (EuclideanSpace.single 2 1) =
        deriv (fun τ ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y τ)) z := by
      have hjoin_hd : HasDerivAt (slabJoin y) (EuclideanSpace.single 2 1) z := by
        rw [hjoin_eq]
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z := by
          simpa only [one_smul] using
            (hasDerivAt_id' z).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        exact h1.const_add (slabJoin y 0)
      have hcomp := (φ.contDiff.differentiable (by simp) (slabJoin y z)).hasFDerivAt.comp_hasDerivAt
        z hjoin_hd
      rw [((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
        ← hcomp.deriv]; rfl
    have hφ_top : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y h) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hmem := φ.tsupport_subset hm
      rw [coe_periodicBoxOpens, mem_periodicBox] at hmem
      exact lt_irrefl h hmem.2.2
    simp_rw [weakBaroclinicVertVel_apply, slabHoriz_slabJoin, slabVert_slabJoin, hld_eq]
    exact ibp_1D_baroclinic hy_int hφ_y_cd hφ_top
  exact weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn 2 hu3.1 hwl

/-- Exact modal divergence-free identity for a periodic baroclinic velocity pair. -/
theorem modal_div_free_of_baroclinic {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 3 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (huh_even : IsEvenInZ uh) (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3)
    (hu3_per : IsBoxPeriodic L₁ L₂ h u3) (hu3_odd : IsOddInZ u3)
    (hbaro : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) (k : Fin 3 → ℤ) :
    (Complex.I * (freqVec L₁ L₂ h k 0 : ℂ)) *
        modeCoeff L₁ L₂ h 3
          (perEvenToPerH (ofPeriodicEvenHk hL₁ hL₂ hh 3 (fun x ↦ uh x 0)
            ⟨huh.1 0, huh.2 0⟩
            (isAeBoxPeriodicOnExt_of_isBoxPeriodic
              ⟨fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (huh_per.1 x),
               fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (huh_per.2.1 x),
               fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (huh_per.2.2 x)⟩)
            (fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (huh_even x)))) k +
      (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ)) *
        modeCoeff L₁ L₂ h 3
          (perEvenToPerH (ofPeriodicEvenHk hL₁ hL₂ hh 3 (fun x ↦ uh x 1)
            ⟨huh.1 1, huh.2 1⟩
            (isAeBoxPeriodicOnExt_of_isBoxPeriodic
              ⟨fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (huh_per.1 x),
               fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (huh_per.2.1 x),
               fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (huh_per.2.2 x)⟩)
            (fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (huh_even x)))) k +
      (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ)) *
        modeCoeff L₁ L₂ h 2
          (perOddToPerH (ofPeriodicOddHk hL₁ hL₂ hh 2 u3 hu3
            (isAeBoxPeriodicOnExt_of_isBoxPeriodic hu3_per) hu3_odd)) k = 0 := by
  have huh1 : MemPeriodicHorizHk L₁ L₂ h 1 uh :=
    ⟨fun i ↦ (huh.1 i).mono (by omega), fun i ↦ (huh.2 i).mono (by omega)⟩
  have hu3_1 : MemPeriodicDomainHk L₁ L₂ h 1 u3 :=
    ⟨hu3.1.mono (by omega), hu3.2.mono (by omega)⟩
  have hdw := weakPartialDeriv_two_u3_ae_eq_neg_weakHorizDiv huh1 hu3_1 hbaro
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hd0 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun x ↦ uh x 0)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh1.1 0).weakPartialDeriv_mem 0)
  have hd1 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun x ↦ uh x 1)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh1.1 1).weakPartialDeriv_mem 1)
  have hd2 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 2 u3) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hu3_1.1.weakPartialDeriv_mem 2)
  have hsum_zero : (fun x ↦ weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun y ↦ uh y 0) x +
        weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun y ↦ uh y 1) x +
        weakPartialDeriv (periodicBox L₁ L₂ h) 2 u3 x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 :=
    hdw.mono fun x hx ↦ by
      simp only [Pi.neg_apply, weakHorizDiv_apply] at hx
      change _ = (0 : ℝ); linarith
  have hc0 : boxFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun y ↦ uh y 0)) k +
      boxFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun y ↦ uh y 1)) k +
      boxFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) 2 u3) k = 0 := by
    have h1 := boxFourierCoeff_add (L₁ := L₁) (L₂ := L₂) (h := h)
      (hd0.integrable one_le_two) (hd1.integrable one_le_two) k
    have h2 := boxFourierCoeff_add (L₁ := L₁) (L₂ := L₂) (h := h)
      ((hd0.add hd1).integrable one_le_two) (hd2.integrable one_le_two) k
    rw [← h1, ← h2]
    exact (boxFourierCoeff_congr_ae hsum_zero k).trans (boxFourierCoeff_zero L₁ L₂ h k)
  rw [boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh ⟨huh1.1 0, huh1.2 0⟩
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp huh_per 0)) 0 k,
      boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh ⟨huh1.1 1, huh1.2 1⟩
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp huh_per 1)) 1 k,
      boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hu3_1
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hu3_per) 2 k] at hc0
  rw [← modeCoeff_ofPeriodicHk hL₁ hL₂ hh 3 (fun x ↦ uh x 0) ⟨huh.1 0, huh.2 0⟩
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp huh_per 0)) k,
      ← modeCoeff_ofPeriodicHk hL₁ hL₂ hh 3 (fun x ↦ uh x 1) ⟨huh.1 1, huh.2 1⟩
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp huh_per 1)) k,
      ← modeCoeff_ofPeriodicHk hL₁ hL₂ hh 2 u3 hu3
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hu3_per) k] at hc0
  exact hc0

/-- Explicit expression for every vertical velocity mode `u3Hat.1 k` in terms of horizontal
velocity modes `uhHat 0, uhHat 1` under the exact modal divergence-free relation. -/
theorem u3Hat_mode_eq_of_div_free {L₁ L₂ h : ℝ} (hh : 0 < h)
    {uh0 uh1 : PerEvenH} {u3Hat : PerOddH}
    (hdiv : ∀ k : Fin 3 → ℤ,
      (Complex.I * (freqVec L₁ L₂ h k 0 : ℂ)) * modeCoeff L₁ L₂ h 3 (perEvenToPerH uh0) k +
      (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ)) * modeCoeff L₁ L₂ h 3 (perEvenToPerH uh1) k +
      (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ)) * modeCoeff L₁ L₂ h 2 (perOddToPerH u3Hat) k = 0)
    (k : Fin 3 → ℤ) :
    u3Hat.1 k = if k 2 = 0 then 0 else
      -((Real.sqrt (sobolevWeight L₁ L₂ h 2 k) / Real.sqrt (sobolevWeight L₁ L₂ h 3 k) : ℝ) : ℂ) *
        ((((freqVec L₁ L₂ h k 0 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ) * uh0.1 k) +
         (((freqVec L₁ L₂ h k 1 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ) * uh1.1 k)) := by
  by_cases hk2 : k 2 = 0
  · simp only [hk2, ↓reduceIte]
    have hflip : flipZ k = k := by
      ext j; fin_cases j <;> simp [flipZ_zero_apply, flipZ_one_apply, flipZ_two_apply, hk2]
    have hodd := u3Hat.2.2 k
    rw [hflip] at hodd
    have h2 : (2 : ℂ) * u3Hat.1 k = 0 := by linear_combination hodd
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · simp only [hk2, ↓reduceIte]
    have hω2_eq : freqVec L₁ L₂ h k 2 = (2 * Real.pi / (2 * h)) * (k 2 : ℝ) := by
      rw [freqVec_def]; simp [perBoxPeriod_two]; ring
    have hω2_ne : freqVec L₁ L₂ h k 2 ≠ 0 := by
      rw [hω2_eq]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (mul_ne_zero two_ne_zero hh.ne')) (Int.cast_ne_zero.mpr hk2)
    have hIω_ne : Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω2_ne)
    have hd := hdiv k
    have hmc : modeCoeff L₁ L₂ h 2 (perOddToPerH u3Hat) k =
        -((freqVec L₁ L₂ h k 0 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ) *
            modeCoeff L₁ L₂ h 3 (perEvenToPerH uh0) k -
        ((freqVec L₁ L₂ h k 1 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ) *
            modeCoeff L₁ L₂ h 3 (perEvenToPerH uh1) k := by
      apply mul_left_cancel₀ hIω_ne
      have h1 : Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) *
            modeCoeff L₁ L₂ h 2 (perOddToPerH u3Hat) k =
          -(Complex.I * (freqVec L₁ L₂ h k 0 : ℂ) * modeCoeff L₁ L₂ h 3 (perEvenToPerH uh0) k +
            Complex.I * (freqVec L₁ L₂ h k 1 : ℂ) *
              modeCoeff L₁ L₂ h 3 (perEvenToPerH uh1) k) := by
        linear_combination hd
      rw [h1]
      push_cast
      have hω2c : (freqVec L₁ L₂ h k 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω2_ne
      field_simp [hω2c]
      ring
    have hw2_pos : 0 < Real.sqrt (sobolevWeight L₁ L₂ h 2 k) :=
      Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 2 k)
    have hw3_pos : 0 < Real.sqrt (sobolevWeight L₁ L₂ h 3 k) :=
      Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 3 k)
    have hu3_eq : u3Hat.1 k = ((Real.sqrt (sobolevWeight L₁ L₂ h 2 k) : ℝ) : ℂ) *
        modeCoeff L₁ L₂ h 2 (perOddToPerH u3Hat) k := by
      rw [modeCoeff_def, perOddToPerH_val, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw2_pos.ne'), one_mul]
    rw [hu3_eq, hmc, modeCoeff_def, modeCoeff_def, perEvenToPerH_val, perEvenToPerH_val]
    push_cast
    have hw3c : ((Real.sqrt (sobolevWeight L₁ L₂ h 3 k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hw3_pos.ne'
    field_simp [hw3c]
    ring

/-- Uniform $H^2$ norm bound on `u3Hat` controlled by the $H^3$ norms of `uh0` and `uh1`. -/
theorem norm_sq_u3Hat_le_of_div_free {L₁ L₂ h : ℝ} (hh : 0 < h)
    {uh0 uh1 : PerEvenH} {u3Hat : PerOddH}
    (hdiv : ∀ k : Fin 3 → ℤ,
      (Complex.I * (freqVec L₁ L₂ h k 0 : ℂ)) * modeCoeff L₁ L₂ h 3 (perEvenToPerH uh0) k +
      (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ)) * modeCoeff L₁ L₂ h 3 (perEvenToPerH uh1) k +
      (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ)) * modeCoeff L₁ L₂ h 2 (perOddToPerH u3Hat) k = 0) :
    ‖u3Hat‖ ^ 2 ≤ (2 * h ^ 2 / Real.pi ^ 2) * (‖uh0‖ ^ 2 + ‖uh1‖ ^ 2) := by
  have hpt (k : Fin 3 → ℤ) :
      ‖u3Hat.1 k‖ ^ 2 ≤ (2 * h ^ 2 / Real.pi ^ 2) * (‖uh0.1 k‖ ^ 2 + ‖uh1.1 k‖ ^ 2) := by
    rw [u3Hat_mode_eq_of_div_free hh hdiv k]
    by_cases hk2 : k 2 = 0
    · simp only [hk2, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      positivity
    · simp only [hk2, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw2 := sobolevWeight_pos L₁ L₂ h 2 k
      have hw3 := sobolevWeight_pos L₁ L₂ h 3 k
      have hfrac_nn : 0 ≤ Real.sqrt (sobolevWeight L₁ L₂ h 2 k) /
          Real.sqrt (sobolevWeight L₁ L₂ h 3 k) := by positivity
      rw [abs_of_nonneg hfrac_nn, mul_pow, div_pow, Real.sq_sqrt hw2.le, Real.sq_sqrt hw3.le]
      let r0 : ℝ := freqVec L₁ L₂ h k 0 / freqVec L₁ L₂ h k 2
      let r1 : ℝ := freqVec L₁ L₂ h k 1 / freqVec L₁ L₂ h k 2
      have htri : ‖((r0 : ℂ) * uh0.1 k) + ((r1 : ℂ) * uh1.1 k)‖ ^ 2 ≤
          2 * (r0 ^ 2 * ‖uh0.1 k‖ ^ 2 + r1 ^ 2 * ‖uh1.1 k‖ ^ 2) := by
        have ha := norm_add_le ((r0 : ℂ) * uh0.1 k) ((r1 : ℂ) * uh1.1 k)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ha
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith [sq_nonneg (|r0| * ‖uh0.1 k‖ - |r1| * ‖uh1.1 k‖),
          sq_abs r0, sq_abs r1]
      have hω2_eq : freqVec L₁ L₂ h k 2 = (Real.pi / h) * (k 2 : ℝ) := by
        rw [freqVec_def]; simp only [perBoxPeriod_two]; field_simp [hh.ne']
      have hω2_lb : Real.pi ^ 2 / h ^ 2 ≤ (freqVec L₁ L₂ h k 2) ^ 2 := by
        rw [hω2_eq, mul_pow, div_pow]
        have hk2_ge1 : (1 : ℝ) ≤ ((k 2 : ℝ)) ^ 2 := by
          have hr : (1 : ℝ) ≤ |(k 2 : ℝ)| := by exact_mod_cast Int.one_le_abs hk2
          nlinarith [sq_abs (k 2 : ℝ)]
        nlinarith [div_nonneg (sq_nonneg Real.pi) (sq_nonneg h)]
      have hω2_pos : 0 < (freqVec L₁ L₂ h k 2) ^ 2 :=
        lt_of_lt_of_le (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hh)) hω2_lb
      have hinv : ((freqVec L₁ L₂ h k 2) ^ 2)⁻¹ ≤ h ^ 2 / Real.pi ^ 2 := by
        rw [← one_div, div_le_div_iff₀ hω2_pos (sq_pos_of_pos Real.pi_pos)]
        have := (div_le_iff₀ (sq_pos_of_pos hh)).mp hω2_lb; linarith
      have hratio (j : Fin 3) :
          sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k *
            (freqVec L₁ L₂ h k j) ^ 2 ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hw3]
        have := freqVec_sq_mul_sobolevWeight_le L₁ L₂ h 2 k j; linarith
      have hcomp (j : Fin 3) :
          sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k *
            (freqVec L₁ L₂ h k j / freqVec L₁ L₂ h k 2) ^ 2 ≤ h ^ 2 / Real.pi ^ 2 := by
        rw [div_pow, mul_div_assoc', ← mul_one_div]
        simpa only [one_mul, one_div] using
          mul_le_mul (hratio j) hinv (by positivity) zero_le_one
      calc sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k *
            ‖((r0 : ℂ) * uh0.1 k) + ((r1 : ℂ) * uh1.1 k)‖ ^ 2
        _ ≤ sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k *
            (2 * (r0 ^ 2 * ‖uh0.1 k‖ ^ 2 + r1 ^ 2 * ‖uh1.1 k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg hw2.le hw3.le)
        _ = 2 * ((sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k * r0 ^ 2) * ‖uh0.1 k‖ ^ 2 +
            (sobolevWeight L₁ L₂ h 2 k / sobolevWeight L₁ L₂ h 3 k * r1 ^ 2) * ‖uh1.1 k‖ ^ 2) := by
            ring
        _ ≤ 2 * ((h ^ 2 / Real.pi ^ 2) * ‖uh0.1 k‖ ^ 2 +
            (h ^ 2 / Real.pi ^ 2) * ‖uh1.1 k‖ ^ 2) := by
            gcongr; exacts [hcomp 0, hcomp 1]
        _ = (2 * h ^ 2 / Real.pi ^ 2) * (‖uh0.1 k‖ ^ 2 + ‖uh1.1 k‖ ^ 2) := by ring
  have hsu3 : Summable (fun k ↦ ‖u3Hat.1 k‖ ^ 2) := (hasSum_norm_sq_L2Freq u3Hat.1).summable
  have hsu0 : Summable (fun k ↦ ‖uh0.1 k‖ ^ 2) := (hasSum_norm_sq_L2Freq uh0.1).summable
  have hsu1 : Summable (fun k ↦ ‖uh1.1 k‖ ^ 2) := (hasSum_norm_sq_L2Freq uh1.1).summable
  have hsum_le := hsu3.tsum_le_tsum hpt ((hsu0.add hsu1).mul_left (2 * h ^ 2 / Real.pi ^ 2))
  rw [tsum_mul_left, hsu0.tsum_add hsu1, ← norm_sq_L2Freq u3Hat.1,
    ← norm_sq_L2Freq uh0.1, ← norm_sq_L2Freq uh1.1] at hsum_le
  exact hsum_le

end DiagnosticVelocity

/-! ### 4. Time-dependent modal velocity package for PE strong velocity solutions -/

section ModalVelocityData

variable {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Horizontal velocity modes `velUhHat` at order $H^3$ (zero for $t < 0$). -/
def velUhHat (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (t : ℝ) (i : Fin 2) : PerEvenH :=
  if ht : 0 ≤ t then
    ofPeriodicEvenHk hinit.1 hinit.2.1 hinit.2.2.1 3 (fun x ↦ uh t x i)
      ⟨(hV.2.2.2.2.1 t ht).1 i, (hV.2.2.2.2.1 t ht).2 i⟩
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp (hV.2.1 t ht).1 i))
      (fun x ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ((hV.2.1 t ht).2 x))
  else 0

/-- Vertical velocity modes `velU3Hat` at order $H^2$ (zero for $t < 0$). -/
def velU3Hat (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (t : ℝ) : PerOddH :=
  if ht : 0 ≤ t then
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 (u3 t)
      (hV.2.2.2.2.2.2.2.2.2.2.2.1 t ht)
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic (hV.2.2.1 t ht).1)
      (hV.2.2.1 t ht).2
  else 0

/-- Three-component $H^2$ modal velocity vector `(uh_0, uh_1, u_3)` at time $t$. -/
@[expose] def vel3Hat (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (t : ℝ) (j : Fin 3) : PerH :=
  match j with
  | ⟨0, _⟩ => embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 0))
  | ⟨1, _⟩ => embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 1))
  | ⟨2, _⟩ => perOddToPerH (velU3Hat hinit hV t)

@[simp] theorem vel3Hat_zero (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps) (t : ℝ) :
    vel3Hat hinit hV t 0 =
      embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 0)) := by
  simp [vel3Hat]

@[simp] theorem vel3Hat_one (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps) (t : ℝ) :
    vel3Hat hinit hV t 1 =
      embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 1)) := by
  simp [vel3Hat]

@[simp] theorem vel3Hat_two (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps) (t : ℝ) :
    vel3Hat hinit hV t 2 = perOddToPerH (velU3Hat hinit hV t) := by
  simp [vel3Hat]

theorem toPhys_velUhHat_ae_eq_box (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 3 (perEvenToPerH (velUhHat hinit hV t i))
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] fun x ↦ uh t x i := by
  simp only [velUhHat, ht, ↓reduceDIte]
  exact toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 3 (fun x ↦ uh t x i)
    ⟨(hV.2.2.2.2.1 t ht).1 i, (hV.2.2.2.2.1 t ht).2 i⟩
    (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp (hV.2.1 t ht).1 i))

theorem fourierEval_velUhHat_ae_eq_box (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    perFourierEval L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t i))
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] fun x ↦ uh t x i :=
  (toPhys_ae_eq_fourierEval_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega) _).symm.trans
    (toPhys_velUhHat_ae_eq_box hinit hV ht i)

theorem fourierEval_vel3Hat_ae_eq_box (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    perFourierEval L₁ L₂ h 2 (vel3Hat hinit hV t j)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    match j with
    | ⟨0, _⟩ => fun x ↦ uh t x 0
    | ⟨1, _⟩ => fun x ↦ uh t x 1
    | ⟨2, _⟩ => u3 t := by
  fin_cases j
  · simp only [Fin.zero_eta, vel3Hat_zero]
    refine (toPhys_ae_eq_fourierEval_box hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm.trans ?_
    exact (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega) _).trans
      (toPhys_velUhHat_ae_eq_box hinit hV ht 0)
  · simp only [Fin.mk_one, vel3Hat_one]
    refine (toPhys_ae_eq_fourierEval_box hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm.trans ?_
    exact (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega) _).trans
      (toPhys_velUhHat_ae_eq_box hinit hV ht 1)
  · simp only [Fin.reduceFinMk, vel3Hat_two, velU3Hat, ht, ↓reduceDIte,
      perOddToPerH_ofPeriodicOddHk]
    exact fourierEval_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _ _ _

theorem toPhys_velU3Hat_ae_eq_box (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) :
    toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (velU3Hat hinit hV t))
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3 t := by
  simp only [velU3Hat, ht, ↓reduceDIte, perOddToPerH_ofPeriodicOddHk]
  exact toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 _ _ _

/-- Exact modal divergence-free relation for `vel3Hat hinit hV t` for all $t \ge 0$. -/
theorem vel3Hat_div_free (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin 3 → ℤ) :
    ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
      modeCoeff L₁ L₂ h 2 (vel3Hat hinit hV t j) k = 0 := by
  rw [Fin.sum_univ_three]
  simp only [vel3Hat_zero, vel3Hat_one, vel3Hat_two, modeCoeff_embedPerH, velUhHat, velU3Hat,
    ht, ↓reduceDIte]
  exact modal_div_free_of_baroclinic hinit.1 hinit.2.1 hinit.2.2.1
    (hV.2.2.2.2.1 t ht) (hV.2.1 t ht).1 (hV.2.1 t ht).2
    (hV.2.2.2.2.2.2.2.2.2.2.2.1 t ht) (hV.2.2.1 t ht).1 (hV.2.2.1 t ht).2
    (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht) k

/-- Uniform-in-time modal velocity bounds on `velUhHat` ($H^3$) and `velU3Hat` ($H^2$). -/
theorem exists_uniform_velHat_bounds (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps) :
    ∃ Mh M3 : ℝ, 0 ≤ Mh ∧ 0 ≤ M3 ∧
      (∀ t : ℝ, ∀ i : Fin 2, ‖velUhHat hinit hV t i‖ ≤ Mh) ∧
      (∀ t : ℝ, ‖velU3Hat hinit hV t‖ ≤ M3) := by
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := hV.2.2.2.2.2.1
  let Mh : ℝ := Real.sqrt ((64 / boxVol L₁ L₂ h) * M₃)
  let M3 : ℝ := Real.sqrt ((4 * h ^ 2 / Real.pi ^ 2) * ((64 / boxVol L₁ L₂ h) * M₃))
  have hvol := boxVol_pos hinit.1 hinit.2.1 hinit.2.2.1
  have huh_sq {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
      ‖velUhHat hinit hV t i‖ ^ 2 ≤ (64 / boxVol L₁ L₂ h) * M₃ := by
    have h1 : ‖velUhHat hinit hV t i‖ ^ 2 = ‖perEvenToPerH (velUhHat hinit hV t i)‖ ^ 2 := rfl
    rw [h1]; simp only [velUhHat, ht, ↓reduceDIte]
    have hle := norm_sq_ofPeriodicHk_le hinit.1 hinit.2.1 hinit.2.2.1 3 (fun x ↦ uh t x i)
      ⟨(hV.2.2.2.2.1 t ht).1 i, (hV.2.2.2.2.1 t ht).2 i⟩
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp (hV.2.1 t ht).1 i))
    have hcomp : domainHkNormSq (periodicBox L₁ L₂ h) 3 (fun x ↦ uh t x i) ≤ M₃ := by
      have htot := hM₃ t ht
      rw [horizHkNormSq_apply] at htot
      have hd0 := domainHkNormSq_nonneg (periodicBox L₁ L₂ h) 3 (fun x ↦ uh t x 0)
      have hd1 := domainHkNormSq_nonneg (periodicBox L₁ L₂ h) 3 (fun x ↦ uh t x 1)
      fin_cases i
      · exact (le_add_of_nonneg_right hd1).trans htot
      · exact (le_add_of_nonneg_left hd0).trans htot
    calc ‖ofPeriodicHk hinit.1 hinit.2.1 hinit.2.2.1 3 _ _ _‖ ^ 2
      _ ≤ (4 ^ 3 / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) 3 (fun x ↦ uh t x i) :=
          hle
      _ ≤ (64 / boxVol L₁ L₂ h) * M₃ := by
          norm_num
          exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  refine ⟨Mh, M3, Real.sqrt_nonneg _, Real.sqrt_nonneg _, fun t i ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : 0 ≤ t
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (huh_sq ht i)
    · simp only [velUhHat, ht, ↓reduceDIte, norm_zero]
      exact Real.sqrt_nonneg _
  · by_cases ht : 0 ≤ t
    · have hdiv : ∀ k : Fin 3 → ℤ,
          (Complex.I * (freqVec L₁ L₂ h k 0 : ℂ)) *
              modeCoeff L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t 0)) k +
          (Complex.I * (freqVec L₁ L₂ h k 1 : ℂ)) *
              modeCoeff L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t 1)) k +
          (Complex.I * (freqVec L₁ L₂ h k 2 : ℂ)) *
              modeCoeff L₁ L₂ h 2 (perOddToPerH (velU3Hat hinit hV t)) k = 0 := fun k ↦ by
        have h3 := vel3Hat_div_free hinit hV ht k
        rw [Fin.sum_univ_three] at h3
        simpa only [vel3Hat_zero, vel3Hat_one, vel3Hat_two, modeCoeff_embedPerH] using h3
      have hu3_sq := norm_sq_u3Hat_le_of_div_free hinit.2.2.1 hdiv
      have hsq : ‖velU3Hat hinit hV t‖ ^ 2 ≤
          (4 * h ^ 2 / Real.pi ^ 2) * ((64 / boxVol L₁ L₂ h) * M₃) := by
        calc ‖velU3Hat hinit hV t‖ ^ 2
          _ ≤ (2 * h ^ 2 / Real.pi ^ 2) *
              (‖velUhHat hinit hV t 0‖ ^ 2 + ‖velUhHat hinit hV t 1‖ ^ 2) := hu3_sq
          _ ≤ (2 * h ^ 2 / Real.pi ^ 2) *
              ((64 / boxVol L₁ L₂ h) * M₃ + (64 / boxVol L₁ L₂ h) * M₃) :=
              mul_le_mul_of_nonneg_left (add_le_add (huh_sq ht 0) (huh_sq ht 1)) (by positivity)
          _ = (4 * h ^ 2 / Real.pi ^ 2) * ((64 / boxVol L₁ L₂ h) * M₃) := by ring
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
    · simp only [velU3Hat, ht, ↓reduceDIte, norm_zero]
      exact Real.sqrt_nonneg _

/-- Continuity of every horizontal velocity mode on $[0, T]$. -/
theorem continuousOn_velUhHat_coord (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T) (i : Fin 2) (k : Fin 3 → ℤ) :
    ContinuousOn (fun t ↦ (velUhHat hinit hV t i).1 k) (Icc 0 T) := by
  have hwt := hV.2.2.2.2.2.2.2.2.2.2.1.component i
  have hpair_cont (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hψ : MemLp ψ 2 (volume.restrict (periodicBox L₁ L₂ h))) :
      ContinuousOn (fun t ↦ ∫ x in periodicBox L₁ L₂ h, uh t x i * ψ x) (Icc 0 T) := by
    have hintT := (hwt T hT ψ hψ).1
    have hprim := intervalIntegral.continuousOn_primitive_Icc hintT
    have hcont : ContinuousOn (fun t ↦ (∫ x in periodicBox L₁ L₂ h, uh 0 x i * ψ x) +
        ∫ s in Icc 0 t, ∫ x in periodicBox L₁ L₂ h, dtUh s x i * ψ x) (Icc 0 T) :=
      continuousOn_const.add hprim
    refine hcont.congr fun t ht ↦ ?_
    have heq := (hwt t ht.1 ψ hψ).2
    have hu_t : MemLp (fun x ↦ uh t x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        (((hV.2.2.2.2.1 t ht.1).1 i).mono (Nat.zero_le 3))
    have hu_0 : MemLp (fun x ↦ uh 0 x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        (((hV.2.2.2.2.1 0 le_rfl).1 i).mono (Nat.zero_le 3))
    have hsub : (∫ x in periodicBox L₁ L₂ h, (uh t x i - uh 0 x i) * ψ x) =
        (∫ x in periodicBox L₁ L₂ h, uh t x i * ψ x) -
        (∫ x in periodicBox L₁ L₂ h, uh 0 x i * ψ x) := by
      simp_rw [sub_mul]
      exact integral_sub (hu_t.integrable_mul hψ) (hu_0.integrable_mul hψ)
    linarith
  have hmem_re : MemLp (fun x ↦ (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_periodicBox_of_continuous (Complex.continuous_re.comp
      (Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous))
  have hmem_im : MemLp (fun x ↦ (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_periodicBox_of_continuous (Complex.continuous_im.comp
      (Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous))
  have hcont_re : ContinuousOn (fun t ↦ Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
      uh t x i * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn (hpair_cont _ hmem_re)
  have hcont_im : ContinuousOn (fun t ↦ Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
      uh t x i * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn (hpair_cont _ hmem_im)
  have hcont_c : ContinuousOn (fun t ↦
      ((Real.sqrt (sobolevWeight L₁ L₂ h 3 k) : ℝ) : ℂ) *
        (((boxVol L₁ L₂ h)⁻¹ : ℝ) •
          (Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
              uh t x i * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).re) +
            Complex.ofReal (∫ x in periodicBox L₁ L₂ h,
              uh t x i * (starRingEnd ℂ (boxChar L₁ L₂ h k x)).im) * Complex.I)))
      (Icc 0 T) :=
    ContinuousOn.mul continuousOn_const
      ((hcont_re.add (hcont_im.mul (continuousOn_const (c := Complex.I)))).const_smul
        ((boxVol L₁ L₂ h)⁻¹ : ℝ))
  refine hcont_c.congr fun t ht ↦ ?_
  have hu_t : MemLp (fun x ↦ uh t x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (((hV.2.2.2.2.1 t ht.1).1 i).mono (Nat.zero_le 3))
  have hw3_pos : 0 < Real.sqrt (sobolevWeight L₁ L₂ h 3 k) :=
    Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 3 k)
  have hcoord : (velUhHat hinit hV t i).1 k =
      ((Real.sqrt (sobolevWeight L₁ L₂ h 3 k) : ℝ) : ℂ) *
        boxFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k := by
    have hmc : modeCoeff L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t i)) k =
        boxFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k := by
      simp only [velUhHat, ht.1, ↓reduceDIte]
      exact modeCoeff_ofPeriodicHk hinit.1 hinit.2.1 hinit.2.2.1 3 (fun x ↦ uh t x i)
        ⟨(hV.2.2.2.2.1 t ht.1).1 i, (hV.2.2.2.2.1 t ht.1).2 i⟩
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_horiz_comp (hV.2.1 t ht.1).1 i)) k
    rw [← hmc, modeCoeff_def, perEvenToPerH_val, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw3_pos.ne'), one_mul]
  rw [hcoord, boxFourierCoeff_eq_re_im hu_t k]

/-- Strong measurability of `velUhHat · i`, `velU3Hat`, and `vel3Hat · j` on any `[0, T]`. -/
theorem aestronglyMeasurable_velHat_Icc (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ i : Fin 2, AEStronglyMeasurable (fun t ↦ velUhHat hinit hV t i)
        (volume.restrict (Icc 0 T))) ∧
    AEStronglyMeasurable (velU3Hat hinit hV) (volume.restrict (Icc 0 T)) ∧
    (∀ j : Fin 3, AEStronglyMeasurable (fun t ↦ vel3Hat hinit hV t j)
        (volume.restrict (Icc 0 T))) := by
  have huh_m (i : Fin 2) : AEStronglyMeasurable (fun t ↦ velUhHat hinit hV t i)
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_perEvenH_of_coords fun k ↦
      (continuousOn_velUhHat_coord hinit hV hT i k).aestronglyMeasurable measurableSet_Icc
  have hu3_m : AEStronglyMeasurable (velU3Hat hinit hV) (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_perOddH_of_coords fun k ↦ ?_
    have hdiv (t : ℝ) (ht : 0 ≤ t) : ∀ m : Fin 3 → ℤ,
        (Complex.I * (freqVec L₁ L₂ h m 0 : ℂ)) *
            modeCoeff L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t 0)) m +
        (Complex.I * (freqVec L₁ L₂ h m 1 : ℂ)) *
            modeCoeff L₁ L₂ h 3 (perEvenToPerH (velUhHat hinit hV t 1)) m +
        (Complex.I * (freqVec L₁ L₂ h m 2 : ℂ)) *
            modeCoeff L₁ L₂ h 2 (perOddToPerH (velU3Hat hinit hV t)) m = 0 := fun m ↦ by
      have h3 := vel3Hat_div_free hinit hV ht m
      rw [Fin.sum_univ_three] at h3
      simpa only [vel3Hat_zero, vel3Hat_one, vel3Hat_two, modeCoeff_embedPerH] using h3
    have hcont : ContinuousOn (fun t ↦ (velU3Hat hinit hV t).1 k) (Icc 0 T) := by
      have h0 := continuousOn_velUhHat_coord hinit hV hT 0 k
      have h1 := continuousOn_velUhHat_coord hinit hV hT 1 k
      by_cases hk2 : k 2 = 0
      · refine (continuousOn_const (c := (0 : ℂ))).congr fun t ht ↦ ?_
        rw [u3Hat_mode_eq_of_div_free hinit.2.2.1 (hdiv t ht.1) k]
        simp only [hk2, ↓reduceIte]
      · let cW : ℂ := -((Real.sqrt (sobolevWeight L₁ L₂ h 2 k) /
            Real.sqrt (sobolevWeight L₁ L₂ h 3 k) : ℝ) : ℂ)
        let c0 : ℂ := ((freqVec L₁ L₂ h k 0 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ)
        let c1 : ℂ := ((freqVec L₁ L₂ h k 1 / freqVec L₁ L₂ h k 2 : ℝ) : ℂ)
        have hlin : ContinuousOn (fun t ↦ cW * (c0 * (velUhHat hinit hV t 0).1 k +
            c1 * (velUhHat hinit hV t 1).1 k)) (Icc 0 T) :=
          continuousOn_const.mul ((continuousOn_const.mul h0).add (continuousOn_const.mul h1))
        refine hlin.congr fun t ht ↦ ?_
        rw [u3Hat_mode_eq_of_div_free hinit.2.2.1 (hdiv t ht.1) k]
        simp only [hk2, ↓reduceIte, cW, c0, c1]
    exact hcont.aestronglyMeasurable measurableSet_Icc
  refine ⟨huh_m, hu3_m, fun j ↦ ?_⟩
  fin_cases j
  · exact ((embedPerH L₁ L₂ h (by omega : 2 ≤ 3)).continuous.comp
      perEvenToPerH.continuous).comp_aestronglyMeasurable (huh_m 0)
  · exact ((embedPerH L₁ L₂ h (by omega : 2 ≤ 3)).continuous.comp
      perEvenToPerH.continuous).comp_aestronglyMeasurable (huh_m 1)
  · exact perOddToPerH.continuous.comp_aestronglyMeasurable hu3_m

/-- Integrability of `horizHkNormSq Ω 3 (uh t)` and `horizHkNormSq Ω 1 (dtUh t)` on `[0, T]`
for any global periodic PE strong velocity solution. -/
theorem integrableOn_horizHkNormSq_velocity
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t)) (Icc 0 T) volume ∧
    IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 1 (dtUh t)) (Icc 0 T) volume := by
  obtain ⟨Mh, _, _, _, hMh, _⟩ := exists_uniform_velHat_bounds hinit hV
  have hmeas := (aestronglyMeasurable_velHat_Icc hinit hV hT).1
  have huh3 : IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 3 (uh t))
      (Icc 0 T) volume := by
    have hcomp (i : Fin 2) :
        IntegrableOn (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (fun x ↦ uh t x i))
          (Icc 0 T) volume := by
      have hsq : IntegrableOn (fun t ↦ ‖perEvenToPerH (velUhHat hinit hV t i)‖ ^ 2)
          (Icc 0 T) volume := by
        refine (integrableOn_const (hs := by simp [Real.volume_Icc]) (C := Mh ^ 2)).mono'
          ((perEvenToPerH.continuous.comp_aestronglyMeasurable (hmeas i)).norm.pow 2)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), LinearIsometry.norm_map]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMh t i) 2
      refine (integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 3
        (perEvenToPerH.continuous.comp_aestronglyMeasurable (hmeas i)) hsq).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact domainHkNormSq_congr_ae (toPhys_velUhHat_ae_eq_box hinit hV ht.1 i)
    simp_rw [horizHkNormSq_apply]
    exact (hcomp 0).add (hcomp 1)
  have hdt1 : IntegrableOn (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 1 (dtUh t))
      (Icc 0 T) volume := by
    have hdt2 := hV.2.2.2.2.2.2.2.2.2.1 T hT
    have hdt_mem_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        MemPeriodicHorizHk L₁ L₂ h 2 (dtUh t) :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hV.2.2.2.2.2.2.2.2.1
    have hmeas_dt (i : Fin 2) : AEStronglyMeasurable
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (fun x ↦ dtUh t x i))
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_domainHkNormSq_one_of_pairings hinit.1 hinit.2.1 hinit.2.2.1
        (hdt_mem_Icc.mono fun _ ht ↦ (ht.1 i).mono (by omega)) (fun φ hφ ↦ ?_)
      exact (hV.2.2.2.2.2.2.2.2.2.2.1.component i T hT φ hφ).1.aestronglyMeasurable
    have hmeas_tot : AEStronglyMeasurable
        (fun t ↦ horizHkNormSq (periodicBox L₁ L₂ h) 1 (dtUh t))
        (volume.restrict (Icc 0 T)) := by
      simp_rw [horizHkNormSq_apply]
      exact (hmeas_dt 0).add (hmeas_dt 1)
    refine hdt2.mono' hmeas_tot (hdt_mem_Icc.mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (horizHkNormSq_nonneg _ _ _),
      horizHkNormSq_apply, horizHkNormSq_apply]
    exact add_le_add
      (domainHkNormSq_mono (by omega : 1 ≤ 2) (ht.1 0))
      (domainHkNormSq_mono (by omega : 1 ≤ 2) (ht.1 1))
  exact ⟨huh3, hdt1⟩

end ModalVelocityData

end PaperLib.Analysis.PrimitiveEquations
