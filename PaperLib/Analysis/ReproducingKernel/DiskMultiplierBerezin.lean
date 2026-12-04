module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.ReproducingKernel.Berezin

/-!
# Canonical RKHS Realizations, Hardy Space Faithfulness, and Analytic Disk Multipliers

This module constructs canonical scoped scalar `RKHS` realizations on sequence spaces
`lp (fun _ : ι ↦ 𝕜) 2` and extends the canonical realizations on `EuclideanSpace 𝕜 (Fin n)` and
`TauCeti.HardySpace` from `PaperLib.Analysis.ReproducingKernel.Berezin` (`open scoped RKHS` and
`open scoped TauCeti.HardySpace`). We exhibit the `2 × 2` nilpotent Jordan shift sharpness witness
separating `berezinNumber`, `numericalRadius`, and `berezinNorm`, compute explicit kernel norm
formulas and Berezin symbol injectivity on `TauCeti.HardySpace`, and compute the exact Berezin
number, numerical radius, Berezin norm, and operator norm of contractive coordinate multipliers on
nontrivial analytic unit-disk reproducing kernel Hilbert spaces, specializing to
`TauCeti.hardyShift`.

## Main declarations

- Scoped sequence `RKHS` realization, Euclidean extensions, and sharpness witness (`RKHS`):
  `instRKHSLp`, `scalarKer_lp`, `scalarKer_lp_ne_zero`, `norm_scalarKer_lp`, `normKerFun_lp`,
  `berezinSymbol_lp`, `scalarKer_euclideanSpace_ne_zero`, `norm_scalarKer_euclideanSpace`,
  `berezinSymbol_euclideanSpace`, `jordanShiftFinTwo_berezin_witness`.
- Hardy space `RKHS` kernel norms and Berezin symbol injectivity (`RKHS`):
  `scalarKer_hardySpace_ne_zero`, `norm_scalarKer_hardySpace_sq`, `norm_scalarKer_hardySpace`,
  `normKerFun_hardySpace`, `berezinSymbol_hardySpace_eq_zero_iff`,
  `berezinSymbol_hardySpace_injective`, `berezinNumber_hardySpace_eq_zero_iff`.
- Analytic unit-disk coordinate multipliers and unilateral Hardy shift (`RKHS`):
  `adjoint_apply_scalarKer_of_coord_mul`, `berezinSymbol_of_coord_mul`,
  `exists_norm_gt_and_scalarKer_ne_zero_of_isAnalyticOn`, `berezinNumber_eq_one_of_coord_mul`,
  `numericalRadius_eq_one_of_coord_mul`, `berezinNorm_eq_one_of_coord_mul`,
  `opNorm_eq_one_of_coord_mul`, `berezinSymbol_hardyShift`, `berezinSet_hardyShift`,
  `berezinNumber_hardyShift`, `numericalRadius_hardyShift`, `berezinNorm_hardyShift`,
  `norm_hardyShift`.
-/

public noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TauCeti.HardySpace lp

namespace RKHS

/-! ### 1. Canonical Scoped RKHS Instances on Sequence and Euclidean Spaces -/

section CanonicalLp

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- Canonical scoped scalar `RKHS` structure on the sequence space `lp (fun _ : ι ↦ 𝕜) 2` via
coordinate evaluation. -/
scoped instance instRKHSLp : RKHS 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) ι 𝕜 where
  coeCLM := ContinuousLinearMap.pi fun i ↦ lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) 2 i
  coeCLM_injective _ _ h := lp.ext h

/-- The reproducing kernel at `i : ι` on `lp (fun _ : ι ↦ 𝕜) 2` is `lp.single 2 i 1`. -/
@[scoped simp]
theorem scalarKer_lp [DecidableEq ι] (i : ι) :
    scalarKer (lp (fun _ : ι ↦ 𝕜) 2) i = lp.single 2 i 1 :=
  ext_inner_right 𝕜 fun f ↦ by
    rw [inner_scalarKer_left, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
    rfl

/-- Every point `i : ι` of `lp (fun _ : ι ↦ 𝕜) 2` has nonzero reproducing kernel. -/
theorem scalarKer_lp_ne_zero (i : ι) : scalarKer (lp (fun _ : ι ↦ 𝕜) 2) i ≠ 0 := by
  classical
  rw [scalarKer_lp]
  intro h
  have h1 : ((lp.single 2 i (1 : 𝕜) : lp (fun _ : ι ↦ 𝕜) 2) : ι → 𝕜) i =
      ((0 : lp (fun _ : ι ↦ 𝕜) 2) : ι → 𝕜) i :=
    congrArg (fun f : lp (fun _ : ι ↦ 𝕜) 2 ↦ (f : ι → 𝕜) i) h
  rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Every reproducing kernel on `lp (fun _ : ι ↦ 𝕜) 2` has unit norm. -/
@[scoped simp]
theorem norm_scalarKer_lp (i : ι) : ‖scalarKer (lp (fun _ : ι ↦ 𝕜) 2) i‖ = 1 := by
  classical
  rw [scalarKer_lp, lp.norm_single two_pos, norm_one]

/-- The normalized reproducing kernel at `i : ι` on `lp (fun _ : ι ↦ 𝕜) 2` is `lp.single 2 i 1`. -/
@[scoped simp]
theorem normKerFun_lp [DecidableEq ι] (i : ι) :
    normKerFun (lp (fun _ : ι ↦ 𝕜) 2) i = lp.single 2 i 1 := by
  rw [normKerFun_eq_smul, norm_scalarKer_lp, scalarKer_lp, RCLike.ofReal_one, inv_one, one_smul]

/-- On `lp (fun _ : ι ↦ 𝕜) 2`, the Berezin symbol is the diagonal matrix entry
`⟪lp.single 2 i 1, A (lp.single 2 i 1)⟫_𝕜`. -/
theorem berezinSymbol_lp [DecidableEq ι]
    (A : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    berezinSymbol A i = ⟪lp.single 2 i 1, A (lp.single 2 i 1)⟫_𝕜 := by
  rw [berezinSymbol_def, normKerFun_lp]

end CanonicalLp

section CanonicalEuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Every coordinate `i : Fin n` of `EuclideanSpace 𝕜 (Fin n)` has nonzero reproducing kernel. -/
theorem scalarKer_euclideanSpace_ne_zero (i : Fin n) :
    scalarKer (EuclideanSpace 𝕜 (Fin n)) i ≠ 0 :=
  scalarKer_ne_zero (EuclideanSpace 𝕜 (Fin n)) i

/-- Every reproducing kernel on `EuclideanSpace 𝕜 (Fin n)` has unit norm. -/
theorem norm_scalarKer_euclideanSpace (i : Fin n) :
    ‖scalarKer (EuclideanSpace 𝕜 (Fin n)) i‖ = 1 := by
  rw [scalarKer_euclideanSpace]
  exact (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin n)).1 i

/-- On `EuclideanSpace 𝕜 (Fin n)`, the Berezin symbol is the diagonal matrix entry
`⟪EuclideanSpace.single i 1, A (EuclideanSpace.single i 1)⟫_𝕜`. -/
theorem berezinSymbol_euclideanSpace
    (A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    berezinSymbol A i = ⟪EuclideanSpace.single i 1, A (EuclideanSpace.single i 1)⟫_𝕜 := by
  rw [berezinSymbol_def, normKerFun_euclideanSpace]

end CanonicalEuclideanSpace

section JordanShiftWitness

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)` has
identically zero Berezin symbol. -/
@[grind =]
theorem berezinSymbol_jordanShiftFinTwo (i : Fin 2) :
    berezinSymbol ContinuousLinearMap.jordanShiftFinTwo i = 0 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  rw [berezinSymbol_euclideanSpace, ContinuousLinearMap.jordanShiftFinTwo_def,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  fin_cases i
  · dsimp
    rw [horth.2 (by decide : (1 : Fin 2) ≠ 0), zero_mul]
  · dsimp
    rw [horth.2 (by decide : (1 : Fin 2) ≠ 0), mul_zero]

/-- The Berezin set of `jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)` is `{0}`. -/
@[simp]
theorem berezinSet_jordanShiftFinTwo :
    berezinSet ContinuousLinearMap.jordanShiftFinTwo = {0} := by
  rw [berezinSet_def]
  ext z
  simp only [Set.mem_range, berezinSymbol_jordanShiftFinTwo, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, hz.symm⟩⟩

/-- The Berezin number of `jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)` is `0`. -/
@[simp, grind =]
theorem berezinNumber_jordanShiftFinTwo :
    berezinNumber ContinuousLinearMap.jordanShiftFinTwo = 0 := by
  rw [berezinNumber_def, berezinSet_jordanShiftFinTwo, Set.image_singleton, norm_zero,
    csSup_singleton]

/-- The Berezin norm of `jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)` is `1`. -/
@[simp, grind =]
theorem berezinNorm_jordanShiftFinTwo :
    berezinNorm ContinuousLinearMap.jordanShiftFinTwo = 1 := by
  refine le_antisymm
    ((berezinNorm_le_opNorm _).trans ContinuousLinearMap.norm_jordanShiftFinTwo.le) ?_
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1, RCLike.ofReal_one, one_pow]
  have happ : ContinuousLinearMap.jordanShiftFinTwo (normKerFun (EuclideanSpace ℂ (Fin 2)) 1) =
      EuclideanSpace.single 0 1 := by
    rw [normKerFun_euclideanSpace, ContinuousLinearMap.jordanShiftFinTwo_def,
      InnerProductSpace.rankOne_apply, h11, one_smul]
  simpa only [happ, horth.1 0] using
    norm_apply_normKerFun_le_berezinNorm ContinuousLinearMap.jordanShiftFinTwo 1

/-- **Sharpness witness on `EuclideanSpace ℂ (Fin 2)`**: the nonzero `2 × 2` Jordan shift
`jordanShiftFinTwo` strictly separates `berezinNumber` (`0`), `numericalRadius` (`1 / 2`), and
`berezinNorm` (`1`), demonstrating that `berezinSymbol` is not injective on general RKHSs while
`berezinNorm` remains faithful. -/
theorem jordanShiftFinTwo_berezin_witness :
    ContinuousLinearMap.jordanShiftFinTwo ≠ 0 ∧
      berezinNumber ContinuousLinearMap.jordanShiftFinTwo = 0 ∧
      ContinuousLinearMap.jordanShiftFinTwo.numericalRadius = 1 / 2 ∧
      berezinNorm ContinuousLinearMap.jordanShiftFinTwo = 1 ∧
      ‖ContinuousLinearMap.jordanShiftFinTwo‖ = 1 :=
  ⟨ContinuousLinearMap.jordanShiftFinTwo_ne_zero, berezinNumber_jordanShiftFinTwo,
    ContinuousLinearMap.numericalRadius_jordanShiftFinTwo, berezinNorm_jordanShiftFinTwo,
    ContinuousLinearMap.norm_jordanShiftFinTwo⟩

end JordanShiftWitness

/-! ### 2. Hardy Space Kernel Norms and Injectivity of the Berezin Symbol -/

section HardySpaceRKHS

/-- Every point `z : Metric.ball (0 : ℂ) 1` has nonzero Szegő reproducing kernel. -/
theorem scalarKer_hardySpace_ne_zero (z : Metric.ball (0 : ℂ) 1) :
    scalarKer TauCeti.HardySpace z ≠ 0 :=
  scalarKer_ne_zero TauCeti.HardySpace z

/-- Squared norm of the reproducing kernel on `TauCeti.HardySpace`:
`‖scalarKer TauCeti.HardySpace z‖ ^ 2 = (1 - ‖(z : ℂ)‖ ^ 2)⁻¹`. -/
theorem norm_scalarKer_hardySpace_sq (z : Metric.ball (0 : ℂ) 1) :
    ‖scalarKer TauCeti.HardySpace z‖ ^ 2 = (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ := by
  rw [TauCeti.HardySpace.scalarKer_eq_reproducingKernel,
    TauCeti.HardySpace.norm_reproducingKernel_sq]

/-- Norm of the reproducing kernel on `TauCeti.HardySpace`. -/
theorem norm_scalarKer_hardySpace (z : Metric.ball (0 : ℂ) 1) :
    ‖scalarKer TauCeti.HardySpace z‖ = (√(1 - ‖(z : ℂ)‖ ^ 2))⁻¹ := by
  rw [TauCeti.HardySpace.scalarKer_eq_reproducingKernel,
    TauCeti.HardySpace.norm_reproducingKernel]

/-- Normalized reproducing kernel on `TauCeti.HardySpace`. -/
theorem normKerFun_hardySpace (z : Metric.ball (0 : ℂ) 1) :
    normKerFun TauCeti.HardySpace z =
      (√(1 - ‖(z : ℂ)‖ ^ 2) : ℂ) • TauCeti.HardySpace.reproducingKernel z := by
  rw [normKerFun_eq_smul, norm_scalarKer_hardySpace,
    TauCeti.HardySpace.scalarKer_eq_reproducingKernel, RCLike.ofReal_inv, inv_inv]
  rfl

/-- **Injectivity of the Berezin symbol on `TauCeti.HardySpace`**: for any bounded linear operator
`A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace`, `berezinSymbol A = 0` if and only if
`A = 0`. -/
theorem berezinSymbol_hardySpace_eq_zero_iff
    (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    berezinSymbol A = 0 ↔ A = 0 :=
  berezinSymbol_eq_zero_iff_ball A

/-- `berezinSymbol` on `TauCeti.HardySpace` is injective as a linear map into functions on the
open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem berezinSymbol_hardySpace_injective :
    Function.Injective
      (berezinSymbol :
        (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) → Metric.ball (0 : ℂ) 1 → ℂ) := by
  intro A B hAB
  rw [← sub_eq_zero, ← berezinSymbol_hardySpace_eq_zero_iff]
  ext z
  rw [Pi.zero_apply, berezinSymbol_sub, congrFun hAB z, sub_self]

/-- **Faithfulness of the Berezin number on `TauCeti.HardySpace`**: `berezinNumber A = 0` if and
only if `A = 0`. -/
theorem berezinNumber_hardySpace_eq_zero_iff
    (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    berezinNumber A = 0 ↔ A = 0 :=
  berezinNumber_eq_zero_iff_ball A

end HardySpaceRKHS

/-! ### 3. Coordinate Multipliers on Analytic Disk RKHSs and `TauCeti.hardyShift` -/

section AnalyticDiskMultiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H (Metric.ball (0 : ℂ) 1) ℂ]

/-- For any bounded operator `M_z : H →L[ℂ] H` acting on a unit-disk RKHS by coordinate
multiplication `(M_z f) w = (w : ℂ) * f w`, the reproducing kernels are eigenvectors of
`M_z.adjoint` with eigenvalue `conj (w : ℂ)`. -/
theorem adjoint_apply_scalarKer_of_coord_mul {M_z : H →L[ℂ] H}
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w)
    (w : Metric.ball (0 : ℂ) 1) :
    M_z.adjoint (scalarKer H w) = conj (w : ℂ) • scalarKer H w :=
  ext_inner_right ℂ fun f ↦ by
    rw [adjoint_inner_left, inner_scalarKer_left, hM f w, inner_smul_left, Complex.conj_conj,
      inner_scalarKer_left]

/-- For any bounded coordinate multiplier `M_z : H →L[ℂ] H` on a unit-disk RKHS,
`berezinSymbol M_z w = (w : ℂ)` at every point `w` with `scalarKer H w ≠ 0`. -/
theorem berezinSymbol_of_coord_mul {M_z : H →L[ℂ] H}
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w)
    {w : Metric.ball (0 : ℂ) 1} (hw : scalarKer H w ≠ 0) :
    berezinSymbol M_z w = (w : ℂ) := by
  have hadj : M_z.adjoint (normKerFun H w) = conj (w : ℂ) • normKerFun H w := by
    rw [normKerFun_eq_smul, map_smul, adjoint_apply_scalarKer_of_coord_mul hM w, smul_comm]
  rw [berezinSymbol_def, ← adjoint_inner_left, hadj, inner_smul_left, Complex.conj_conj,
    inner_self_eq_norm_sq_to_K, norm_normKerFun hw, RCLike.ofReal_one, one_pow, mul_one]

/-- In any nontrivial analytic complex RKHS over `Metric.ball (0 : ℂ) 1`, for every `r < 1`
there exists `w : Metric.ball (0 : ℂ) 1` with `r < ‖(w : ℂ)‖` and `scalarKer H w ≠ 0`. -/
theorem exists_norm_gt_and_scalarKer_ne_zero_of_isAnalyticOn [Nontrivial H] [IsAnalyticOn H]
    {r : ℝ} (hr : r < 1) :
    ∃ w : Metric.ball (0 : ℂ) 1, r < ‖(w : ℂ)‖ ∧ scalarKer H w ≠ 0 := by
  by_contra! hzero
  set r₀ : ℝ := max r 0
  have hr₀_nonneg : 0 ≤ r₀ := le_max_right r 0
  have hr₀_lt : r₀ < 1 := max_lt hr zero_lt_one
  let z₀ : ℂ := ((r₀ + 1) / 2 : ℝ)
  have hz₀_norm : ‖z₀‖ = (r₀ + 1) / 2 := by
    dsimp [z₀]
    rw [Complex.norm_of_nonneg (by linarith)]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz₀_norm]; linarith
  have hU_open : IsOpen (Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) r₀) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) r₀ := by
    refine ⟨hz₀_ball, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hz₀_norm]
    linarith
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : H)
  refine hf_ne (RKHS.ext fun w ↦ ?_)
  rw [coe_zero, Pi.zero_apply]
  obtain ⟨g, hg_diff, hgf⟩ :=
    IsAnalyticOn.exists_differentiableOn (H := H) (U := Metric.ball (0 : ℂ) 1) f
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hg_diff
  have hg_ev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU_open.mem_nhds hz₀_mem] with z hz
    have hzr : r < ‖z‖ := by
      have hgt : r₀ < ‖z‖ := not_le.mp (by simpa [Metric.mem_closedBall] using hz.2)
      exact (le_max_left r 0).trans_lt hgt
    have hsk : scalarKer H ⟨z, hz.1⟩ = 0 := hzero ⟨z, hz.1⟩ hzr
    have hfz : f ⟨z, hz.1⟩ = 0 := by rw [← inner_scalarKer_left, hsk, inner_zero_left]
    rw [hgf ⟨z, hz.1⟩, hfz, Pi.zero_apply]
  have hg0 := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball hg_ev w.2
  rw [← hgf w, hg0, Pi.zero_apply]

/-- **Coordinate multiplier Berezin-number theorem**: on any nontrivial analytic unit-disk RKHS
`H`, if `M_z : H →L[ℂ] H` is a contractive coordinate multiplier (`‖M_z‖ ≤ 1` and
`(M_z f) w = w * f w`), then `berezinNumber M_z = 1`. -/
theorem berezinNumber_eq_one_of_coord_mul [Nontrivial H] [IsAnalyticOn H]
    {M_z : H →L[ℂ] H} (hnorm : ‖M_z‖ ≤ 1)
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w) :
    berezinNumber M_z = 1 := by
  refine le_antisymm ((berezinNumber_le_opNorm M_z).trans hnorm) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hwr, hw_ne⟩ := exists_norm_gt_and_scalarKer_ne_zero_of_isAnalyticOn (H := H) hlt
  have hle := norm_berezinSymbol_le_berezinNumber M_z w
  rw [berezinSymbol_of_coord_mul hM hw_ne] at hle
  exact not_lt_of_ge hle hwr

/-- Under the hypotheses of `berezinNumber_eq_one_of_coord_mul`, `M_z.numericalRadius = 1`. -/
theorem numericalRadius_eq_one_of_coord_mul [Nontrivial H] [IsAnalyticOn H]
    {M_z : H →L[ℂ] H} (hnorm : ‖M_z‖ ≤ 1)
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w) :
    M_z.numericalRadius = 1 :=
  le_antisymm (M_z.numericalRadius_le_opNorm.trans hnorm)
    ((berezinNumber_eq_one_of_coord_mul hnorm hM).symm.trans_le
      (berezinNumber_le_numericalRadius M_z))

/-- Under the hypotheses of `berezinNumber_eq_one_of_coord_mul`, `berezinNorm M_z = 1`. -/
theorem berezinNorm_eq_one_of_coord_mul [Nontrivial H] [IsAnalyticOn H]
    {M_z : H →L[ℂ] H} (hnorm : ‖M_z‖ ≤ 1)
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w) :
    berezinNorm M_z = 1 :=
  le_antisymm ((berezinNorm_le_opNorm M_z).trans hnorm)
    ((berezinNumber_eq_one_of_coord_mul hnorm hM).symm.trans_le
      (berezinNumber_le_berezinNorm M_z))

/-- Under the hypotheses of `berezinNumber_eq_one_of_coord_mul`, `‖M_z‖ = 1`. -/
theorem opNorm_eq_one_of_coord_mul [Nontrivial H] [IsAnalyticOn H]
    {M_z : H →L[ℂ] H} (hnorm : ‖M_z‖ ≤ 1)
    (hM : ∀ (f : H) (w : Metric.ball (0 : ℂ) 1), (M_z f) w = (w : ℂ) * f w) :
    ‖M_z‖ = 1 :=
  le_antisymm hnorm
    ((berezinNumber_eq_one_of_coord_mul hnorm hM).symm.trans_le
      (berezinNumber_le_opNorm M_z))

private lemma hardySpace_nontrivial : Nontrivial TauCeti.HardySpace :=
  ⟨⟨TauCeti.hardyBasis 0, 0, fun h ↦ by
    have hn := TauCeti.hardyBasis.orthonormal.1 0
    simp [h] at hn⟩⟩

private lemma hardyShift_norm_le_one : ‖TauCeti.hardyShift‖ ≤ 1 :=
  TauCeti.hardyShift.opNorm_le_bound zero_le_one fun f ↦ by
    rw [one_mul, TauCeti.norm_hardyShift_apply]

/-- The Berezin symbol of the unilateral Hardy shift `TauCeti.hardyShift` at `w` equals `w`. -/
@[grind =]
theorem berezinSymbol_hardyShift (w : Metric.ball (0 : ℂ) 1) :
    berezinSymbol TauCeti.hardyShift w = (w : ℂ) :=
  berezinSymbol_of_coord_mul
    (fun f u ↦ by
      rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.coe_rkhs_apply,
        TauCeti.diskFunction_hardyShift f (mem_ball_zero_iff.mp u.2)])
    (scalarKer_hardySpace_ne_zero w)

/-- The Berezin set of `TauCeti.hardyShift` is the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem berezinSet_hardyShift :
    berezinSet TauCeti.hardyShift = Metric.ball 0 1 := by
  rw [berezinSet_def]
  ext z
  simp only [Set.mem_range, berezinSymbol_hardyShift]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- The Berezin number of `TauCeti.hardyShift` equals `1`. -/
theorem berezinNumber_hardyShift : berezinNumber TauCeti.hardyShift = 1 := by
  have : Nontrivial TauCeti.HardySpace := hardySpace_nontrivial
  exact berezinNumber_eq_one_of_coord_mul hardyShift_norm_le_one
    fun f w ↦ by
      rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.coe_rkhs_apply,
        TauCeti.diskFunction_hardyShift f (mem_ball_zero_iff.mp w.2)]

/-- The numerical radius of `TauCeti.hardyShift` equals `1`. -/
theorem numericalRadius_hardyShift : TauCeti.hardyShift.numericalRadius = 1 := by
  have : Nontrivial TauCeti.HardySpace := hardySpace_nontrivial
  exact numericalRadius_eq_one_of_coord_mul hardyShift_norm_le_one
    fun f w ↦ by
      rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.coe_rkhs_apply,
        TauCeti.diskFunction_hardyShift f (mem_ball_zero_iff.mp w.2)]

/-- The Berezin norm of `TauCeti.hardyShift` equals `1`. -/
theorem berezinNorm_hardyShift : berezinNorm TauCeti.hardyShift = 1 := by
  have : Nontrivial TauCeti.HardySpace := hardySpace_nontrivial
  exact berezinNorm_eq_one_of_coord_mul hardyShift_norm_le_one
    fun f w ↦ by
      rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.coe_rkhs_apply,
        TauCeti.diskFunction_hardyShift f (mem_ball_zero_iff.mp w.2)]

/-- The operator norm of `TauCeti.hardyShift` equals `1`. -/
theorem norm_hardyShift : ‖TauCeti.hardyShift‖ = 1 := by
  have : Nontrivial TauCeti.HardySpace := hardySpace_nontrivial
  exact opNorm_eq_one_of_coord_mul hardyShift_norm_le_one
    fun f w ↦ by
      rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.coe_rkhs_apply,
        TauCeti.diskFunction_hardyShift f (mem_ball_zero_iff.mp w.2)]

end AnalyticDiskMultiplier

end RKHS
