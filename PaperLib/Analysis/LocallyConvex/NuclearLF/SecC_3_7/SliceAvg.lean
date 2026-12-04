module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_7.Partition
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Diagonal Square Averages and Hilbert–Schmidt Slice Convergence

Given a generating refining partition `P : GeneratingPartition μ` on a σ-finite measure space
`(X, μ)` and a square-integrable kernel `K ∈ Lp 𝕜 2 (μ.prod μ)` over `[RCLike 𝕜]`, this module
defines Brislawn's diagonal square averages `P.diagAvg K n`, their pointwise limit
`P.diagSmoothening K`, and the row/column slice averages `P.sliceAvg₁ K n` and `P.sliceAvg₂ K n`.

Using step-kernel density (`GeneratingPartition.exists_stepKernel_approx`) and scalar martingale
differentiation (`GeneratingPartition.ae_tendsto_cellAvg_real`), we prove that both slice averages
converge to the corresponding rows/columns of `K` in `L²(μ)` for `μ`-almost every `x` and globally
in `L²(μ ⊗ μ)`.

## Main declarations

- `MeasureTheory.GeneratingPartition.diagAvg`, `MeasureTheory.GeneratingPartition.diagSmoothening`,
  `MeasureTheory.GeneratingPartition.sliceAvg₁`, `MeasureTheory.GeneratingPartition.sliceAvg₂`.
- `MeasureTheory.GeneratingPartition.ae_tendsto_integral_norm_sq_sliceAvg₁_sub`,
  `MeasureTheory.GeneratingPartition.ae_tendsto_integral_norm_sq_sliceAvg₂_sub`.
- `MeasureTheory.GeneratingPartition.tendsto_integral_norm_sq_sliceAvg₁_sub`,
  `MeasureTheory.GeneratingPartition.tendsto_integral_norm_sq_sliceAvg₂_sub`.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace MeasureTheory

namespace GeneratingPartition

/-! ### Diagonal square averages, slice averages, and diagonal smoothening -/

section Definitions

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} (P : GeneratingPartition μ)

/-- The level-`n` diagonal-square average of a kernel `K : Lp 𝕜 2 (μ.prod μ)` at `x`:
`(μ.real (P.cellAt n x))⁻¹ ^ 2 • ∫ p in P.cellAt n x ×ˢ P.cellAt n x, K p ∂(μ.prod μ)`. -/
def diagAvg (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) : 𝕜 :=
  ((μ.real (P.cellAt n x))⁻¹ ^ 2) •
    ∫ p in P.cellAt n x ×ˢ P.cellAt n x, K p ∂(μ.prod μ)

theorem diagAvg_def (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    P.diagAvg K n x =
      ((μ.real (P.cellAt n x))⁻¹ ^ 2) •
        ∫ p in P.cellAt n x ×ˢ P.cellAt n x, K p ∂(μ.prod μ) := by rfl

/-- Brislawn's diagonal smoothening `k̃(x, x)` of `K : Lp 𝕜 2 (μ.prod μ)` along `P`, defined as
the pointwise limit `limUnder atTop (fun n ↦ P.diagAvg K n x)`. -/
def diagSmoothening (K : Lp 𝕜 2 (μ.prod μ)) (x : X) : 𝕜 :=
  limUnder atTop fun n ↦ P.diagAvg K n x

/-- Row-wise level-`n` cell average of `K : Lp 𝕜 2 (μ.prod μ)` in its first variable. -/
def sliceAvg₁ (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x z : X) : 𝕜 :=
  P.cellAvg (fun s ↦ K (s, z)) n x

theorem sliceAvg₁_def (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x z : X) :
    P.sliceAvg₁ K n x z = P.cellAvg (fun s ↦ K (s, z)) n x := by rfl

/-- Column-wise level-`n` cell average of `K : Lp 𝕜 2 (μ.prod μ)` in its second variable. -/
def sliceAvg₂ (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (z x : X) : 𝕜 :=
  P.cellAvg (fun t ↦ K (z, t)) n x

theorem sliceAvg₂_def (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (z x : X) :
    P.sliceAvg₂ K n z x = P.cellAvg (fun t ↦ K (z, t)) n x := by rfl

theorem diagAvg_eq_on_cell (K : Lp 𝕜 2 (μ.prod μ)) {n j : ℕ} {x : X} (hx : x ∈ P.cell n j) :
    P.diagAvg K n x =
      ((μ.real (P.cell n j))⁻¹ ^ 2) • ∫ p in P.cell n j ×ˢ P.cell n j, K p ∂(μ.prod μ) := by
  simp only [diagAvg, P.cellAt_eq_of_mem hx]

theorem diagAvg_congr_ae {K : Lp 𝕜 2 (μ.prod μ)} {k : X × X → 𝕜} (h : K =ᵐ[μ.prod μ] k)
    (n : ℕ) (x : X) :
    P.diagAvg K n x =
      ((μ.real (P.cellAt n x))⁻¹ ^ 2) •
        ∫ p in P.cellAt n x ×ˢ P.cellAt n x, k p ∂(μ.prod μ) := by
  simp only [diagAvg]
  congr 1
  exact setIntegral_congr_ae ((P.measurableSet_cellAt n x).prod (P.measurableSet_cellAt n x))
    (h.mono fun _ hp _ ↦ hp)

theorem stronglyMeasurable_diagAvg (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    StronglyMeasurable[P.filtration n] (P.diagAvg K n) := by
  let c : ℕ → 𝕜 := fun j ↦
    ((μ.real (P.cell n j))⁻¹ ^ 2) • ∫ p in P.cell n j ×ˢ P.cell n j, K p ∂(μ.prod μ)
  have hpiece : ∀ x, P.diagAvg K n x = c (P.cellIdx n x) := fun x ↦ by
    simp only [diagAvg, P.cellAt_eq, c]
  let step : ℕ → X → 𝕜 := fun N x ↦
    ∑ j ∈ Finset.range N, (P.cell n j).indicator (fun _ ↦ c j) x
  have hcell_meas : ∀ j, MeasurableSet[P.filtration n] (P.cell n j) := fun j ↦ by
    rw [P.filtration_apply]
    exact MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
  have hstep_meas : ∀ N, StronglyMeasurable[P.filtration n] (step N) := fun N ↦
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_const.indicator (hcell_meas j)
  refine stronglyMeasurable_of_tendsto atTop hstep_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := P.cellIdx n x + 1) fun N hN ↦ ?_
  rw [hpiece x]
  dsimp only [step]
  have hmem : P.cellIdx n x ∈ Finset.range N := Finset.mem_range.2 hN
  rw [Finset.sum_eq_single (P.cellIdx n x)]
  · exact Set.indicator_of_mem (P.cellAt_eq n x ▸ P.mem_cellAt n x) _
  · intro j _ hj
    have hnot : x ∉ P.cell n j := mt P.cellIdx_eq_iff.2 (Ne.symm hj)
    simp [hnot]
  · intro hnot; exact (hnot hmem).elim

theorem diagSmoothening_eq_of_tendsto {K : Lp 𝕜 2 (μ.prod μ)} {x : X} {v : 𝕜}
    (h : Tendsto (fun n ↦ P.diagAvg K n x) atTop (𝓝 v)) :
    P.diagSmoothening K x = v :=
  h.limUnder_eq

@[simp]
theorem diagAvg_zero (n : ℕ) (x : X) :
    P.diagAvg (0 : Lp 𝕜 2 (μ.prod μ)) n x = 0 := by
  rw [P.diagAvg_congr_ae (Lp.coeFn_zero 𝕜 2 (μ.prod μ))]
  simp

@[simp]
theorem diagSmoothening_zero (x : X) :
    P.diagSmoothening (0 : Lp 𝕜 2 (μ.prod μ)) x = 0 := by
  refine P.diagSmoothening_eq_of_tendsto ?_
  simp

end Definitions

/-! ### Hilbert–Schmidt slice convergence -/

section SliceConvergence

variable {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  (P : GeneratingPartition μ)

/-- Row-wise $L^2$-norm squares of `K ∈ Lp 𝕜 2 (μ.prod μ)` are integrable with integral
`‖K‖ ^ 2`. -/
theorem integrable_norm_sq_row (K : Lp 𝕜 2 (μ.prod μ)) :
    Integrable (fun x ↦ ∫ z, ‖K (x, z)‖ ^ 2 ∂μ) μ ∧
      ∫ x, (∫ z, ‖K (x, z)‖ ^ 2 ∂μ) ∂μ = ‖K‖ ^ 2 := by
  have hsq : Integrable (fun p : X × X ↦ ‖K p‖ ^ 2) (μ.prod μ) := (Lp.memLp K).norm.integrable_sq
  refine ⟨hsq.integral_prod_left, ?_⟩
  rw [← integral_prod _ hsq]
  have hinner := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def K K)
  have hint : Integrable (fun p : X × X ↦ ⟪K p, K p⟫_𝕜) (μ.prod μ) := L2.integrable_inner K K
  rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply (K := 𝕜),
    ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm hint] at hinner
  rw [hinner]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [RCLike.reCLM_apply, inner_self_eq_norm_sq]

/-- Column-wise $L^2$-norm squares of `K ∈ Lp 𝕜 2 (μ.prod μ)` are integrable with integral
`‖K‖ ^ 2`. -/
theorem integrable_norm_sq_col (K : Lp 𝕜 2 (μ.prod μ)) :
    Integrable (fun x ↦ ∫ z, ‖K (z, x)‖ ^ 2 ∂μ) μ ∧
      ∫ x, (∫ z, ‖K (z, x)‖ ^ 2 ∂μ) ∂μ = ‖K‖ ^ 2 := by
  have hsq : Integrable (fun p : X × X ↦ ‖K p‖ ^ 2) (μ.prod μ) := (Lp.memLp K).norm.integrable_sq
  have hswap : Integrable (fun p : X × X ↦ ‖K p.swap‖ ^ 2) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hsq
  refine ⟨hswap.integral_prod_left, ?_⟩
  have hprod : ∫ x, (∫ z, ‖K (z, x)‖ ^ 2 ∂μ) ∂μ = ∫ p : X × X, ‖K p.swap‖ ^ 2 ∂(μ.prod μ) :=
    (integral_prod (fun p : X × X ↦ ‖K p.swap‖ ^ 2) hswap).symm
  rw [hprod, ← integral_prod_swap]
  have hinner := congrArg (RCLike.re (K := 𝕜)) (L2.inner_def K K)
  have hint : Integrable (fun p : X × X ↦ ⟪K p, K p⟫_𝕜) (μ.prod μ) := L2.integrable_inner K K
  rw [inner_self_eq_norm_sq, ← RCLike.reCLM_apply (K := 𝕜),
    ← (RCLike.reCLM (K := 𝕜)).integral_comp_comm hint] at hinner
  rw [hinner]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [Prod.swap_swap, RCLike.reCLM_apply, inner_self_eq_norm_sq]

/-- Adjoint duality between `sliceAvg₁` and `sliceAvg₂`. -/
theorem sliceAvg₁_adjointKernelL2_ae (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ᵐ z ∂μ, ∀ n x,
      P.sliceAvg₁ (adjointKernelL2 K) n x z = starRingEnd 𝕜 (P.sliceAvg₂ K n z x) := by
  have hcol : ∀ᵐ z ∂μ,
      (fun s ↦ adjointKernelL2 K (s, z)) =ᵐ[μ] fun s ↦ starRingEnd 𝕜 (K (z, s)) :=
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_adjointKernelL2 K)
  filter_upwards [hcol] with z hcolz n x
  rw [sliceAvg₁, P.cellAvg_congr_ae hcolz, sliceAvg₂, P.cellAvg_def, P.cellAvg_def,
    integral_conj, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    map_mul, RCLike.conj_ofReal]

/-- Each row slice average `z ↦ P.sliceAvg₁ K n x z` lies in `L²(μ)` with squared `L²`-norm
dominated by the cell average of the row `L²`-norm squares. -/
theorem ae_memLp_sliceAvg₁ (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    MemLp (fun z ↦ P.sliceAvg₁ K n x z) 2 μ ∧
      ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ ≤
        P.cellAvg (fun s ↦ ∫ z, ‖K (s, z)‖ ^ 2 ∂μ) n x := by
  set A := P.cellAt n x
  have hA_fin : IsFiniteMeasure (μ.restrict A) :=
    ⟨by simpa [Measure.restrict_apply_univ] using P.measure_cellAt_lt_top n x⟩
  have hK_res : MemLp K 2 ((μ.restrict A).prod μ) :=
    (Lp.memLp K).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hK_meas : AEStronglyMeasurable (fun p : X × X ↦ K p) ((μ.restrict A).prod μ) :=
    hK_res.aestronglyMeasurable
  have hK_int_snd : ∀ᵐ z ∂μ, MemLp (fun s ↦ K (s, z)) 2 (μ.restrict A) :=
    (hK_res.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ.restrict A))).ae_memLp_prod_right
  have hmeas_slice : AEStronglyMeasurable (fun z ↦ P.sliceAvg₁ K n x z) μ := by
    have hfun : (fun z ↦ P.sliceAvg₁ K n x z) =
        (μ.real A)⁻¹ • fun z ↦ ∫ s in A, K (z, s).swap ∂μ := by
      ext z; simp only [sliceAvg₁, P.cellAvg_def, Pi.smul_apply, Prod.swap_prod_mk, A]
    rw [hfun]
    exact (hK_meas.prod_swap.integral_prod_right').const_smul ((μ.real A)⁻¹)
  have hsq_prod : Integrable (fun p : X × X ↦ ‖K p‖ ^ 2) ((μ.restrict A).prod μ) :=
    hK_res.norm.integrable_sq
  have hpt : ∀ᵐ z ∂μ, ‖P.sliceAvg₁ K n x z‖ ^ 2 ≤
      P.cellAvg (fun s ↦ ‖K (s, z)‖ ^ 2) n x :=
    hK_int_snd.mono fun z hz ↦ P.norm_cellAvg_sq_le hz
  have hrhs_int : Integrable (fun z ↦ P.cellAvg (fun s ↦ ‖K (s, z)‖ ^ 2) n x) μ := by
    have h1 : Integrable (fun z ↦ ∫ s in A, ‖K (s, z)‖ ^ 2 ∂μ) μ := hsq_prod.integral_prod_right
    have hfun : (fun z ↦ P.cellAvg (fun s ↦ ‖K (s, z)‖ ^ 2) n x) =
        fun z ↦ (μ.real A)⁻¹ * ∫ s in A, ‖K (s, z)‖ ^ 2 ∂μ := by
      ext z; simp only [P.cellAvg_def, smul_eq_mul, A]
    rw [hfun]
    exact h1.const_mul (μ.real A)⁻¹
  have hnorm_sq_int : Integrable (fun z ↦ ‖P.sliceAvg₁ K n x z‖ ^ 2) μ :=
    hrhs_int.mono' (hmeas_slice.norm.pow 2)
      (hpt.mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hz)
  have hbound : ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ ≤
      P.cellAvg (fun s ↦ ∫ z, ‖K (s, z)‖ ^ 2 ∂μ) n x := by
    calc ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ
        ≤ ∫ z, P.cellAvg (fun s ↦ ‖K (s, z)‖ ^ 2) n x ∂μ :=
            integral_mono_ae hnorm_sq_int hrhs_int hpt
      _ = (μ.real A)⁻¹ * ∫ z, (∫ s in A, ‖K (s, z)‖ ^ 2 ∂μ) ∂μ := by
            simp_rw [P.cellAvg_def, smul_eq_mul, A]; rw [integral_const_mul]
      _ = (μ.real A)⁻¹ * ∫ s in A, (∫ z, ‖K (s, z)‖ ^ 2 ∂μ) ∂μ := by
            congr 1; exact (integral_integral_swap hsq_prod).symm
      _ = P.cellAvg (fun s ↦ ∫ z, ‖K (s, z)‖ ^ 2 ∂μ) n x := by
            rw [P.cellAvg_def, smul_eq_mul]
  exact ⟨(memLp_two_iff_integrable_sq_norm hmeas_slice).2 hnorm_sq_int, hbound⟩

/-- Each column slice average `z ↦ P.sliceAvg₂ K n z x` lies in `L²(μ)` with squared `L²`-norm
dominated by the cell average of the column `L²`-norm squares. -/
theorem ae_memLp_sliceAvg₂ (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    MemLp (fun z ↦ P.sliceAvg₂ K n z x) 2 μ ∧
      ∫ z, ‖P.sliceAvg₂ K n z x‖ ^ 2 ∂μ ≤
        P.cellAvg (fun t ↦ ∫ z, ‖K (z, t)‖ ^ 2 ∂μ) n x := by
  let K' : Lp 𝕜 2 (μ.prod μ) := adjointKernelL2 K
  have hrow : ∀ᵐ t ∂μ, ∀ᵐ z ∂μ, K' (t, z) = starRingEnd 𝕜 (K (z, t)) :=
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 K)
  have h1 := P.ae_memLp_sliceAvg₁ K' n x
  have hslice_eq : (fun z ↦ P.sliceAvg₂ K n z x) =ᵐ[μ]
      fun z ↦ starRingEnd 𝕜 (P.sliceAvg₁ K' n x z) :=
    (P.sliceAvg₁_adjointKernelL2_ae K).mono fun z hz ↦ by
      dsimp only [K']
      rw [hz n x, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hmem : MemLp (fun z ↦ P.sliceAvg₂ K n z x) 2 μ :=
    (h1.1.star).ae_eq hslice_eq.symm
  have hnorm_eq : ∫ z, ‖P.sliceAvg₂ K n z x‖ ^ 2 ∂μ = ∫ z, ‖P.sliceAvg₁ K' n x z‖ ^ 2 ∂μ := by
    refine integral_congr_ae (hslice_eq.mono fun z hz ↦ ?_)
    dsimp only at hz ⊢
    rw [hz, RCLike.norm_conj]
  have hrhs_eq : P.cellAvg (fun s ↦ ∫ z, ‖K' (s, z)‖ ^ 2 ∂μ) n x =
      P.cellAvg (fun t ↦ ∫ z, ‖K (z, t)‖ ^ 2 ∂μ) n x :=
    P.cellAvg_congr_ae (hrow.mono fun t ht ↦
      integral_congr_ae (ht.mono fun z hz ↦ by rw [hz, RCLike.norm_conj])) n x
  exact ⟨hmem, by rw [hnorm_eq, ← hrhs_eq]; exact h1.2⟩

private theorem sliceAvg₁_sub_ae (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) (x : X) :
    ∀ᵐ z ∂μ, P.sliceAvg₁ (K₁ - K₂) n x z = P.sliceAvg₁ K₁ n x z - P.sliceAvg₁ K₂ n x z := by
  set A := P.cellAt n x
  have : IsFiniteMeasure (μ.restrict A) :=
    ⟨by simpa [Measure.restrict_apply_univ] using P.measure_cellAt_lt_top n x⟩
  have hle : (μ.restrict A).prod μ ≤ μ.prod μ := Measure.prod_mono Measure.restrict_le_self le_rfl
  have h1 : ∀ᵐ z ∂μ, IntegrableOn (fun s ↦ K₁ (s, z)) A μ :=
    (((Lp.memLp K₁).mono_measure hle).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ.restrict A))).ae_memLp_prod_right.mono
      fun _ hz ↦ hz.integrable one_le_two
  have h2 : ∀ᵐ z ∂μ, IntegrableOn (fun s ↦ K₂ (s, z)) A μ :=
    (((Lp.memLp K₂).mono_measure hle).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ.restrict A))).ae_memLp_prod_right.mono
      fun _ hz ↦ hz.integrable one_le_two
  have hsub : ∀ᵐ z ∂μ, (fun s ↦ (K₁ - K₂) (s, z)) =ᵐ[μ] fun s ↦ K₁ (s, z) - K₂ (s, z) :=
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_sub K₁ K₂)
  filter_upwards [h1, h2, hsub] with z hz1 hz2 hzs
  rw [sliceAvg₁, P.cellAvg_congr_ae hzs, P.cellAvg_sub hz1 hz2, sliceAvg₁, sliceAvg₁]

private theorem coeFn_finset_sum_lp {ι : Type*} {ν : Measure (X × X)} (s : Finset ι)
    (f : ι → Lp 𝕜 2 ν) :
    ((∑ t ∈ s, f t : Lp 𝕜 2 ν) : X × X → 𝕜) =ᵐ[ν] fun p ↦ ∑ t ∈ s, f t p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero 𝕜 2 ν).mono fun p hp ↦ by simpa using hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ t ∈ s, f t), ih] with p hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private theorem sliceAvg₁_stepKernel_ae {s : Finset ℕ} {M j : ℕ → ℕ} {ψ : ℕ → Lp 𝕜 2 μ} :
    ∀ᵐ x ∂μ, ∀ n ≥ s.sup M,
      ∀ᵐ z ∂μ,
        P.sliceAvg₁ (∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)) n x z =
          (∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)) (x, z) := by
  set V : Lp 𝕜 2 (μ.prod μ) := ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)
  have hV_coe : V =ᵐ[μ.prod μ] fun p : X × X ↦
      ∑ t ∈ s, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t p.2) p.1 := by
    have hsum : V =ᵐ[μ.prod μ] fun p : X × X ↦
        ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t) p :=
      coeFn_finset_sum_lp s (fun t ↦ Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t))
    have hterm : ∀ t ∈ s,
        Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t) =ᵐ[μ.prod μ]
          fun p : X × X ↦ (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t p.2) p.1 := fun t _ ↦ by
      filter_upwards [Lp.coeFn_prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t),
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (P.indicatorCellLp_coeFn_ae 𝕜 (M t) (j t))] with p hp hind
      dsimp only [Function.comp_apply] at hind
      rw [hp, hind]
      by_cases hmem : p.1 ∈ P.cell (M t) (j t) <;> simp [hmem]
    have hall : ∀ᵐ p ∂(μ.prod μ), ∀ t ∈ s,
        Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t) p =
          (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t p.2) p.1 :=
      (ae_ball_iff s.countable_toSet).2 hterm
    filter_upwards [hsum, hall] with p hps hpt
    rw [hps]
    exact Finset.sum_congr rfl fun t ht ↦ hpt t ht
  have hcol : ∀ᵐ z ∂μ, (fun y ↦ V (y, z)) =ᵐ[μ] fun y ↦
      ∑ t ∈ s, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y :=
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hV_coe
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ,
      V (x, z) = ∑ t ∈ s, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) x :=
    Measure.ae_ae_of_ae_prod hV_coe
  filter_upwards [P.ae_notMem_nullUnion, hrow] with x hx hrowx
  intro n hn
  filter_upwards [hcol, hrowx] with z hcolz hrowxz
  rw [sliceAvg₁, P.cellAvg_congr_ae hcolz, hrowxz]
  have hcell_sum : ∀ (F : Finset ℕ),
      (∀ t ∈ F, M t ≤ n) →
      P.cellAvg (fun y ↦ ∑ t ∈ F, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y) n x =
        ∑ t ∈ F, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) x := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => intro _; simp [P.cellAvg_def]
    | insert a F ha ih =>
      intro hM
      have haM : M a ≤ n := hM a (Finset.mem_insert_self a F)
      have hFM : ∀ t ∈ F, M t ≤ n := fun t ht ↦ hM t (Finset.mem_insert_of_mem ht)
      have hint_a : IntegrableOn (fun y ↦ (P.cell (M a) (j a)).indicator (fun _ ↦ ψ a z) y)
          (P.cellAt n x) μ :=
        (integrableOn_const (P.measure_cellAt_lt_top n x).ne).indicator
          (P.measurableSet_cell (M a) (j a))
      have hint_F : IntegrableOn
          (fun y ↦ ∑ t ∈ F, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y)
          (P.cellAt n x) μ := by
        have hall : ∀ G : Finset ℕ, IntegrableOn
            (fun y ↦ ∑ t ∈ G, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y)
            (P.cellAt n x) μ := fun G ↦ by
          induction G using Finset.induction_on with
          | empty => simp
          | insert b G hb ihG =>
            have hfnG :
                (fun y ↦ ∑ t ∈ insert b G, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y) =
                fun y ↦ (P.cell (M b) (j b)).indicator (fun _ ↦ ψ b z) y +
                  ∑ t ∈ G, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y := by
              ext y; exact Finset.sum_insert hb
            rw [hfnG]
            exact ((integrableOn_const (P.measure_cellAt_lt_top n x).ne).indicator
              (P.measurableSet_cell (M b) (j b))).add ihG
        exact hall F
      have hfn : (fun y ↦ ∑ t ∈ insert a F, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y) =
          fun y ↦ (P.cell (M a) (j a)).indicator (fun _ ↦ ψ a z) y +
            ∑ t ∈ F, (P.cell (M t) (j t)).indicator (fun _ ↦ ψ t z) y := by
        ext y; exact Finset.sum_insert ha
      rw [hfn, P.cellAvg_add hint_a hint_F, P.cellAvg_indicator_cell_eq haM (ψ a z) hx,
        ih hFM, Finset.sum_insert ha]
  exact hcell_sum s fun t ht ↦ (Finset.le_sup (f := M) ht).trans hn

/-- **Pointwise $L^2$-slice convergence of row cell averages**: for every `K ∈ Lp 𝕜 2 (μ.prod μ)`,
for `μ`-almost every `x`, `∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ → 0` as `n → ∞`. -/
theorem ae_tendsto_integral_norm_sq_sliceAvg₁_sub (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have happrox : ∀ k : ℕ, ∃ (s : Finset ℕ) (M j : ℕ → ℕ) (ψ : ℕ → Lp 𝕜 2 μ),
      ‖K - ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)‖ <
        (1 / 2 : ℝ) ^ (k + 1) := fun k ↦
    P.exists_stepKernel_approx K (by positivity)
  choose s M j ψ hψ using happrox
  let V : ℕ → Lp 𝕜 2 (μ.prod μ) := fun k ↦
    ∑ t ∈ s k, Lp.prodMul (P.indicatorCellLp 𝕜 (M k t) (j k t)) (ψ k t)
  let W : ℕ → Lp 𝕜 2 (μ.prod μ) := fun k ↦ K - V k
  let G : ℕ → X → ℝ := fun k x ↦ ∫ z, ‖W k (x, z)‖ ^ 2 ∂μ
  have hG_int : ∀ k, Integrable (G k) μ := fun k ↦ (integrable_norm_sq_row (W k)).1
  have hG_sum : Summable fun k : ℕ ↦ ∫ x, G k x ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (summable_geometric_two.comp_injective (add_left_injective 1))
    rw [(integrable_norm_sq_row (W k)).2]
    have hlt : ‖W k‖ < (1 / 2 : ℝ) ^ (k + 1) := hψ k
    have hsq : ‖W k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    have hle : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have h01 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    exact hsq.trans hle
  have hG_ae_zero : ∀ᵐ x ∂μ, Tendsto (fun k ↦ G k x) atTop (𝓝 0) := by
    have hlint : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (G k x) ∂μ < ⊤ := by
      have hmeas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (G k x)) μ := fun k ↦
        (hG_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      rw [lintegral_tsum hmeas]
      have hterm : ∀ k, ∫⁻ x, ENNReal.ofReal (G k x) ∂μ = ENNReal.ofReal (∫ x, G k x ∂μ) :=
        fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hG_int k)
          (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
      rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hG_sum]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂μ, (∑' k : ℕ, ENNReal.ofReal (G k x)) ≠ ⊤ :=
      (ae_lt_top' (AEMeasurable.tsum fun k ↦
        (hG_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlint.ne).mono
        fun _ hx ↦ hx.ne
    filter_upwards [hae_fin] with x hx
    have hsumx : Summable fun k : ℕ ↦ G k x := by
      refine (ENNReal.summable_toReal hx).congr fun k ↦ ?_
      exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hsumx.tendsto_atTop_zero
  have hdiff : ∀ k : ℕ, ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.cellAvg (G k) n x) atTop (𝓝 (G k x)) :=
    fun k ↦ P.ae_tendsto_cellAvg_real fun _ ↦ (hG_int k).integrableOn
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ n ≥ (s k).sup (M k),
      ∀ᵐ z ∂μ, P.sliceAvg₁ (V k) n x z = V k (x, z) :=
    fun k ↦ P.sliceAvg₁_stepKernel_ae
  have hKV : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, W k (x, z) = K (x, z) - V k (x, z) := fun k ↦
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub K (V k))
  have hK_row : ∀ᵐ x ∂μ, MemLp (fun z ↦ K (x, z)) 2 μ := (Lp.memLp K).ae_memLp_prod_right
  have hW_row : ∀ k : ℕ, ∀ᵐ x ∂μ, MemLp (fun z ↦ W k (x, z)) 2 μ := fun k ↦
    (Lp.memLp (W k)).ae_memLp_prod_right
  filter_upwards [hG_ae_zero, ae_all_iff.2 hdiff, ae_all_iff.2 hstep, ae_all_iff.2 hKV,
    hK_row, ae_all_iff.2 hW_row] with x hxG hxdiff hxstep hxKV hxK hxW
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hxG (ε / 8) (by positivity)
  have hGk_lt : G k x < ε / 8 := by
    have h0 : 0 ≤ G k x := integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg h0] using hk k le_rfl
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hxdiff k) (ε / 8) (by positivity)
  refine ⟨max N₁ ((s k).sup (M k)), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : (s k).sup (M k) ≤ n := le_trans (le_max_right _ _) hn
  have hcell_lt : P.cellAvg (G k) n x < G k x + ε / 8 := by
    have hd := hN₁ n hn₁
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hslice_eq : ∀ᵐ z ∂μ,
      P.sliceAvg₁ K n x z - K (x, z) = P.sliceAvg₁ (W k) n x z - W k (x, z) := by
    filter_upwards [P.sliceAvg₁_sub_ae K (V k) n x, hxstep k n hn₂, hxKV k] with z hsub hst hkv
    change P.sliceAvg₁ K n x z - K (x, z) = P.sliceAvg₁ (K - V k) n x z - W k (x, z)
    rw [hsub, hst, hkv]
    ring
  have hquad : ∀ᵐ z ∂μ, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ≤
      2 * ‖P.sliceAvg₁ (W k) n x z‖ ^ 2 + 2 * ‖W k (x, z)‖ ^ 2 := by
    filter_upwards [hslice_eq] with z hz
    rw [hz]
    have htri : ‖P.sliceAvg₁ (W k) n x z - W k (x, z)‖ ≤
        ‖P.sliceAvg₁ (W k) n x z‖ + ‖W k (x, z)‖ := norm_sub_le _ _
    have hsq1 : ‖P.sliceAvg₁ (W k) n x z - W k (x, z)‖ ^ 2 ≤
        (‖P.sliceAvg₁ (W k) n x z‖ + ‖W k (x, z)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖P.sliceAvg₁ (W k) n x z‖ - ‖W k (x, z)‖)]
  have hint_lhs : Integrable (fun z ↦ ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2) μ :=
    ((P.ae_memLp_sliceAvg₁ K n x).1.sub hxK).norm.integrable_sq
  have hint_rhs₁ : Integrable (fun z ↦ ‖P.sliceAvg₁ (W k) n x z‖ ^ 2) μ :=
    (P.ae_memLp_sliceAvg₁ (W k) n x).1.norm.integrable_sq
  have hint_rhs₂ : Integrable (fun z ↦ ‖W k (x, z)‖ ^ 2) μ :=
    (hxW k).norm.integrable_sq
  have hint_le : ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ ≤
      2 * P.cellAvg (G k) n x + 2 * G k x := by
    calc ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ
        ≤ ∫ z, (2 * ‖P.sliceAvg₁ (W k) n x z‖ ^ 2 + 2 * ‖W k (x, z)‖ ^ 2) ∂μ :=
            integral_mono_ae hint_lhs ((hint_rhs₁.const_mul 2).add (hint_rhs₂.const_mul 2)) hquad
      _ = 2 * (∫ z, ‖P.sliceAvg₁ (W k) n x z‖ ^ 2 ∂μ) + 2 * G k x := by
            rw [integral_add (hint_rhs₁.const_mul 2) (hint_rhs₂.const_mul 2),
              integral_const_mul, integral_const_mul]
      _ ≤ 2 * P.cellAvg (G k) n x + 2 * G k x := by
            gcongr; exact (P.ae_memLp_sliceAvg₁ (W k) n x).2
  have hnn : 0 ≤ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

omit [SigmaFinite μ] in
private theorem integral_cellAvg_eq {g : X → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (n : ℕ) :
    Integrable (P.cellAvg g n) μ ∧ ∫ x, P.cellAvg g n x ∂μ = ∫ x, g x ∂μ := by
  have hcell_int : ∀ j, IntegrableOn (P.cellAvg g n) (P.cell n j) μ ∧
      ∫ x in P.cell n j, P.cellAvg g n x ∂μ = ∫ x in P.cell n j, g x ∂μ := fun j ↦ by
    have hcongr : Set.EqOn (P.cellAvg g n)
        (fun _ ↦ (μ.real (P.cell n j))⁻¹ * ∫ y in P.cell n j, g y ∂μ) (P.cell n j) :=
      fun x hx ↦ by simpa [smul_eq_mul] using P.cellAvg_eq_on_cell g hx
    refine ⟨(integrableOn_const (P.measure_cell_lt_top n j).ne).congr_fun
        hcongr.symm (P.measurableSet_cell n j), ?_⟩
    rw [setIntegral_congr_fun (P.measurableSet_cell n j) hcongr, setIntegral_const, smul_eq_mul]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := P.cell n j)) with h0 | hpos
    · have hμ0 : μ (P.cell n j) = 0 :=
        (measureReal_eq_zero_iff (P.measure_cell_lt_top n j).ne).1 h0.symm
      simp [← h0, Measure.restrict_eq_zero.2 hμ0]
    · field_simp [hpos.ne']
  have hnn_avg : ∀ x, 0 ≤ P.cellAvg g n x := fun x ↦ by
    rw [P.cellAvg_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg hg0)
  have hmeas : AEStronglyMeasurable (P.cellAvg g n) μ :=
    ((P.stronglyMeasurable_cellAvg g n).mono (P.filtration.le n)).aestronglyMeasurable
  have hlint : ∫⁻ x, ‖P.cellAvg g n x‖ₑ ∂μ = ∫⁻ x, ‖g x‖ₑ ∂μ := by
    have h1 : ∀ j, ∫⁻ x in P.cell n j, ‖P.cellAvg g n x‖ₑ ∂μ =
        ∫⁻ x in P.cell n j, ‖g x‖ₑ ∂μ := fun j ↦ by
      have hL : ∫⁻ x in P.cell n j, ‖P.cellAvg g n x‖ₑ ∂μ =
          ENNReal.ofReal (∫ x in P.cell n j, P.cellAvg g n x ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hcell_int j).1 (.of_forall hnn_avg)]
        refine setLIntegral_congr_fun (P.measurableSet_cell n j) fun x _ ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hnn_avg x)]
      have hR : ∫⁻ x in P.cell n j, ‖g x‖ₑ ∂μ = ENNReal.ofReal (∫ x in P.cell n j, g x ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hg.integrableOn (.of_forall hg0)]
        refine setLIntegral_congr_fun (P.measurableSet_cell n j) fun x _ ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      rw [hL, hR, (hcell_int j).2]
    calc ∫⁻ x, ‖P.cellAvg g n x‖ₑ ∂μ
        = ∫⁻ x in ⋃ j, P.cell n j, ‖P.cellAvg g n x‖ₑ ∂μ := by
            rw [P.iUnion_cell n, Measure.restrict_univ]
      _ = ∑' j, ∫⁻ x in P.cell n j, ‖P.cellAvg g n x‖ₑ ∂μ :=
            lintegral_iUnion (P.measurableSet_cell n) (P.pairwise_disjoint n) _
      _ = ∑' j, ∫⁻ x in P.cell n j, ‖g x‖ₑ ∂μ := tsum_congr h1
      _ = ∫⁻ x in ⋃ j, P.cell n j, ‖g x‖ₑ ∂μ :=
            (lintegral_iUnion (P.measurableSet_cell n) (P.pairwise_disjoint n) _).symm
      _ = ∫⁻ x, ‖g x‖ₑ ∂μ := by rw [P.iUnion_cell n, Measure.restrict_univ]
  have hint : Integrable (P.cellAvg g n) μ :=
    ⟨hmeas, by rw [hasFiniteIntegral_iff_eNorm, hlint]; exact hg.2⟩
  refine ⟨hint, ?_⟩
  calc ∫ x, P.cellAvg g n x ∂μ
      = ∫ x in ⋃ j, P.cell n j, P.cellAvg g n x ∂μ := by rw [P.iUnion_cell n, Measure.restrict_univ]
    _ = ∑' j, ∫ x in P.cell n j, P.cellAvg g n x ∂μ :=
          integral_iUnion (P.measurableSet_cell n) (P.pairwise_disjoint n) hint.integrableOn
    _ = ∑' j, ∫ x in P.cell n j, g x ∂μ := tsum_congr fun j ↦ (hcell_int j).2
    _ = ∫ x in ⋃ j, P.cell n j, g x ∂μ :=
          (integral_iUnion (P.measurableSet_cell n) (P.pairwise_disjoint n) hg.integrableOn).symm
    _ = ∫ x, g x ∂μ := by rw [P.iUnion_cell n, Measure.restrict_univ]

/-- Joint a.e. strong measurability of `(x, z) ↦ P.sliceAvg₁ K n x z` on `X × X`. -/
theorem aestronglyMeasurable_sliceAvg₁_prod (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    AEStronglyMeasurable (fun p : X × X ↦ P.sliceAvg₁ K n p.1 p.2) (μ.prod μ) := by
  let c : ℕ → X → 𝕜 := fun r z ↦ (μ.real (P.cell n r))⁻¹ • ∫ s in P.cell n r, K (s, z) ∂μ
  have hc_meas : ∀ r, AEStronglyMeasurable (c r) μ := fun r ↦ by
    have hle : (μ.restrict (P.cell n r)).prod μ ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact (((Lp.aestronglyMeasurable K).mono_measure hle).prod_swap.integral_prod_right').const_smul
      _
  let part : ℕ → X × X → 𝕜 := fun N p ↦
    ∑ r ∈ Finset.range N, (P.cell n r).indicator (fun _ ↦ c r p.2) p.1
  have hpart_meas : ∀ N, AEStronglyMeasurable (part N) (μ.prod μ) := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦ by
      have h1 : AEStronglyMeasurable (fun p : X × X ↦ c r p.2) (μ.prod μ) := (hc_meas r).comp_snd
      have hind : (fun p : X × X ↦ (P.cell n r).indicator (fun _ ↦ c r p.2) p.1) =
          (P.cell n r ×ˢ Set.univ).indicator (fun p : X × X ↦ c r p.2) := by
        ext ⟨x, z⟩; by_cases hx : x ∈ P.cell n r <;> simp [hx]
      rw [hind]
      exact h1.indicator ((P.measurableSet_cell n r).prod MeasurableSet.univ)
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas (.of_forall fun p ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := P.cellIdx n p.1 + 1) fun N hN ↦ ?_
  dsimp only [part]
  rw [P.sliceAvg₁_def, P.cellAvg_def, P.cellAt_eq]
  rw [Finset.sum_eq_single (P.cellIdx n p.1)]
  · exact Set.indicator_of_mem (P.cellAt_eq n p.1 ▸ P.mem_cellAt n p.1) _
  · intro r _ hr
    have hnot : p.1 ∉ P.cell n r := mt P.cellIdx_eq_iff.2 (Ne.symm hr)
    simp [hnot]
  · intro hnot; exact (hnot (Finset.mem_range.2 hN)).elim

/-- Contraction of row slice averages in `L²(μ ⊗ μ)`. -/
theorem integral_norm_sq_sliceAvg₁_le (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    Integrable (fun x ↦ ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) μ ∧
      ∫ x, (∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) ∂μ ≤ ‖K‖ ^ 2 := by
  let G : X → ℝ := fun x ↦ ∫ z, ‖K (x, z)‖ ^ 2 ∂μ
  have hG := integrable_norm_sq_row K
  have hcell := P.integral_cellAvg_eq hG.1 (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) n
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) μ :=
    ((P.aestronglyMeasurable_sliceAvg₁_prod K n).norm.pow 2).integral_prod_right'
  have hdom : ∀ x, ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ ≤ P.cellAvg G n x := fun x ↦
    (P.ae_memLp_sliceAvg₁ K n x).2
  have hint : Integrable (fun x ↦ ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) μ :=
    hcell.1.mono' hmeas (.of_forall fun x ↦ by
      have hnn : 0 ≤ ∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hdom x)
  refine ⟨hint, ?_⟩
  exact (integral_mono hint hcell.1 hdom).trans_eq (hcell.2.trans hG.2)

/-- Contraction of column slice averages in `L²(μ ⊗ μ)`. -/
theorem integral_norm_sq_sliceAvg₂_le (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    Integrable (fun x ↦ ∫ z, ‖P.sliceAvg₂ K n z x‖ ^ 2 ∂μ) μ ∧
      ∫ x, (∫ z, ‖P.sliceAvg₂ K n z x‖ ^ 2 ∂μ) ∂μ ≤ ‖K‖ ^ 2 := by
  let K' : Lp 𝕜 2 (μ.prod μ) := adjointKernelL2 K
  have heq : (fun x ↦ ∫ z, ‖P.sliceAvg₂ K n z x‖ ^ 2 ∂μ) =
      fun x ↦ ∫ z, ‖P.sliceAvg₁ K' n x z‖ ^ 2 ∂μ := by
    ext x
    refine integral_congr_ae ((P.sliceAvg₁_adjointKernelL2_ae K).mono fun z hz ↦ ?_)
    dsimp only [K']
    rw [hz n x, RCLike.norm_conj]
  rw [heq]
  have h := P.integral_norm_sq_sliceAvg₁_le K' n
  have hnorm : ‖K'‖ = ‖K‖ := LinearIsometryEquiv.norm_map _ K
  rwa [hnorm] at h

/-- Integrability of the row `L²`-slice error `x ↦ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ`. -/
theorem integrable_integral_norm_sq_sliceAvg₁_sub (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    Integrable (fun x ↦ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) μ := by
  have h1 := (P.integral_norm_sq_sliceAvg₁_le K n).1
  have h2 := (integrable_norm_sq_row K).1
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) μ :=
    (((P.aestronglyMeasurable_sliceAvg₁_prod K n).sub (Lp.aestronglyMeasurable K)).norm.pow
      2).integral_prod_right'
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hmeas ?_
  filter_upwards [(Lp.memLp K).ae_memLp_prod_right] with x hx
  have hle : ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ ≤
      2 * (∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖K (x, z)‖ ^ 2 ∂μ) := by
    have hpt : ∀ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ≤
        2 * ‖P.sliceAvg₁ K n x z‖ ^ 2 + 2 * ‖K (x, z)‖ ^ 2 := fun z ↦ by
      have htri : ‖P.sliceAvg₁ K n x z - K (x, z)‖ ≤ ‖P.sliceAvg₁ K n x z‖ + ‖K (x, z)‖ :=
        norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖P.sliceAvg₁ K n x z‖ - ‖K (x, z)‖)]
    have hi1 := (P.ae_memLp_sliceAvg₁ K n x).1.norm.integrable_sq
    have hi2 := hx.norm.integrable_sq
    have hi_lhs := ((P.ae_memLp_sliceAvg₁ K n x).1.sub hx).norm.integrable_sq
    calc ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ
        ≤ ∫ z, (2 * ‖P.sliceAvg₁ K n x z‖ ^ 2 + 2 * ‖K (x, z)‖ ^ 2) ∂μ :=
            integral_mono hi_lhs ((hi1.const_mul 2).add (hi2.const_mul 2)) hpt
      _ = 2 * (∫ z, ‖P.sliceAvg₁ K n x z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖K (x, z)‖ ^ 2 ∂μ) := by
            rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
              integral_const_mul, integral_const_mul]
  have hnn : 0 ≤ ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle

/-- Integrability of the column `L²`-slice error
`x ↦ ∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ`. -/
theorem integrable_integral_norm_sq_sliceAvg₂_sub (K : Lp 𝕜 2 (μ.prod μ)) (n : ℕ) :
    Integrable (fun x ↦ ∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ) μ := by
  let K' : Lp 𝕜 2 (μ.prod μ) := adjointKernelL2 K
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, K' (x, z) = starRingEnd 𝕜 (K (z, x)) :=
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 K)
  refine (P.integrable_integral_norm_sq_sliceAvg₁_sub K' n).congr
    (hrow.mono fun x hrowx ↦ integral_congr_ae ?_)
  filter_upwards [P.sliceAvg₁_adjointKernelL2_ae K, hrowx] with z hz hrowxz
  dsimp only [K'] at hrowxz ⊢
  rw [hz n x, hrowxz, ← map_sub, RCLike.norm_conj]

/-- **Global $L^2(\mu \otimes \mu)$ convergence of row cell averages**:
`∫ x, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_norm_sq_sliceAvg₁_sub (K : Lp 𝕜 2 (μ.prod μ)) :
    Tendsto (fun n ↦ ∫ x, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, M, j, ψ, hψ⟩ := P.exists_stepKernel_approx K (ε := Real.sqrt (ε / 8)) (by positivity)
  set V : Lp 𝕜 2 (μ.prod μ) := ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)
  set W : Lp 𝕜 2 (μ.prod μ) := K - V
  let G : X → ℝ := fun x ↦ ∫ z, ‖W (x, z)‖ ^ 2 ∂μ
  have hG_int : Integrable G μ := (integrable_norm_sq_row W).1
  have hG_val : ∫ x, G x ∂μ = ‖W‖ ^ 2 := (integrable_norm_sq_row W).2
  have hW_sq : ‖W‖ ^ 2 < ε / 8 := by
    have h1 : ‖W‖ ^ 2 < (Real.sqrt (ε / 8)) ^ 2 :=
      pow_lt_pow_left₀ hψ (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  refine ⟨s.sup M, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ∫ x, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ∂μ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hdom : ∀ᵐ x ∂μ, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ≤
      2 * P.cellAvg G n x + 2 * G x := by
    filter_upwards [P.sliceAvg₁_stepKernel_ae (s := s) (M := M) (j := j) (ψ := ψ),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_sub K V),
      (Lp.memLp K).ae_memLp_prod_right, (Lp.memLp W).ae_memLp_prod_right] with x hst hkv hxK hxW
    have hslice_eq : ∀ᵐ z ∂μ,
        P.sliceAvg₁ K n x z - K (x, z) = P.sliceAvg₁ W n x z - W (x, z) := by
      filter_upwards [P.sliceAvg₁_sub_ae K V n x, hst n hn, hkv] with z hsub hstz hkvz
      change P.sliceAvg₁ K n x z - K (x, z) = P.sliceAvg₁ (K - V) n x z - (K - V) (x, z)
      rw [hsub, hstz, hkvz, Pi.sub_apply]; ring
    have hquad : ∀ᵐ z ∂μ, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ≤
        2 * ‖P.sliceAvg₁ W n x z‖ ^ 2 + 2 * ‖W (x, z)‖ ^ 2 := by
      filter_upwards [hslice_eq] with z hz
      rw [hz]
      have htri : ‖P.sliceAvg₁ W n x z - W (x, z)‖ ≤ ‖P.sliceAvg₁ W n x z‖ + ‖W (x, z)‖ :=
        norm_sub_le _ _
      have hsq1 : ‖P.sliceAvg₁ W n x z - W (x, z)‖ ^ 2 ≤
          (‖P.sliceAvg₁ W n x z‖ + ‖W (x, z)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖P.sliceAvg₁ W n x z‖ - ‖W (x, z)‖)]
    have hint_lhs : Integrable (fun z ↦ ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2) μ :=
      ((P.ae_memLp_sliceAvg₁ K n x).1.sub hxK).norm.integrable_sq
    have hint_rhs₁ : Integrable (fun z ↦ ‖P.sliceAvg₁ W n x z‖ ^ 2) μ :=
      (P.ae_memLp_sliceAvg₁ W n x).1.norm.integrable_sq
    have hint_rhs₂ : Integrable (fun z ↦ ‖W (x, z)‖ ^ 2) μ := hxW.norm.integrable_sq
    calc ∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ
        ≤ ∫ z, (2 * ‖P.sliceAvg₁ W n x z‖ ^ 2 + 2 * ‖W (x, z)‖ ^ 2) ∂μ :=
            integral_mono_ae hint_lhs ((hint_rhs₁.const_mul 2).add (hint_rhs₂.const_mul 2)) hquad
      _ = 2 * (∫ z, ‖P.sliceAvg₁ W n x z‖ ^ 2 ∂μ) + 2 * G x := by
            rw [integral_add (hint_rhs₁.const_mul 2) (hint_rhs₂.const_mul 2),
              integral_const_mul, integral_const_mul]
      _ ≤ 2 * P.cellAvg G n x + 2 * G x := by gcongr; exact (P.ae_memLp_sliceAvg₁ W n x).2
  have hcell_int := P.integral_cellAvg_eq hG_int (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) n
  have hint_all := P.integrable_integral_norm_sq_sliceAvg₁_sub K n
  have hle : ∫ x, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ∂μ ≤ 4 * ‖W‖ ^ 2 := by
    calc ∫ x, (∫ z, ‖P.sliceAvg₁ K n x z - K (x, z)‖ ^ 2 ∂μ) ∂μ
        ≤ ∫ x, (2 * P.cellAvg G n x + 2 * G x) ∂μ :=
            integral_mono_ae hint_all ((hcell_int.1.const_mul 2).add (hG_int.const_mul 2)) hdom
      _ = 2 * (∫ x, P.cellAvg G n x ∂μ) + 2 * (∫ x, G x ∂μ) := by
            rw [integral_add (hcell_int.1.const_mul 2) (hG_int.const_mul 2),
              integral_const_mul, integral_const_mul]
      _ = 4 * ‖W‖ ^ 2 := by rw [hcell_int.2, hG_val]; ring
  linarith

/-- **Pointwise $L^2$-slice convergence of column cell averages**: for every
`K ∈ Lp 𝕜 2 (μ.prod μ)`, for `μ`-almost every `x`,
`∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ → 0` as `n → ∞`. -/
theorem ae_tendsto_integral_norm_sq_sliceAvg₂_sub (K : Lp 𝕜 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let K' : Lp 𝕜 2 (μ.prod μ) := adjointKernelL2 K
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, K' (x, z) = starRingEnd 𝕜 (K (z, x)) :=
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 K)
  filter_upwards [P.ae_tendsto_integral_norm_sq_sliceAvg₁_sub K', hrow] with x hxt hrowx
  refine hxt.congr fun n ↦ integral_congr_ae ?_
  filter_upwards [P.sliceAvg₁_adjointKernelL2_ae K, hrowx] with z hz hrowxz
  dsimp only [K'] at hrowxz ⊢
  rw [hz n x, hrowxz, ← map_sub, RCLike.norm_conj]

/-- **Global $L^2(\mu \otimes \mu)$ convergence of column cell averages**:
`∫ x, (∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ) ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_norm_sq_sliceAvg₂_sub (K : Lp 𝕜 2 (μ.prod μ)) :
    Tendsto (fun n ↦ ∫ x, (∫ z, ‖P.sliceAvg₂ K n z x - K (z, x)‖ ^ 2 ∂μ) ∂μ) atTop (𝓝 0) := by
  let K' : Lp 𝕜 2 (μ.prod μ) := adjointKernelL2 K
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, K' (x, z) = starRingEnd 𝕜 (K (z, x)) :=
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 K)
  refine (P.tendsto_integral_norm_sq_sliceAvg₁_sub K').congr fun n ↦ integral_congr_ae ?_
  filter_upwards [hrow] with x hrowx
  refine integral_congr_ae ?_
  filter_upwards [P.sliceAvg₁_adjointKernelL2_ae K, hrowx] with z hz hrowxz
  dsimp only [K'] at hrowxz ⊢
  rw [hz n x, hrowxz, ← map_sub, RCLike.norm_conj]

end SliceConvergence

end GeneratingPartition

end MeasureTheory
