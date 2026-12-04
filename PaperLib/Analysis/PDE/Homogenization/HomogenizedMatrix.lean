module

public import PaperLib.Analysis.PDE.Homogenization.CellProblem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Periodic Elliptic Homogenization: Homogenized Matrix, Variational Formula, and Voigt–Reuss Bounds

Constructs the homogenized conductivity matrix $A_{\mathrm{hom}} : \mathbb{R}^d \toL[\mathbb{R}]
\mathbb{R}^d$ from `cellCorrectorGrad` and `cellFlux`, and proves its symmetry, variational
characterizations, Voigt–Reuss bounds, constant-weight evaluation, and explicit 1D strictness
witness:

1. **Homogenized matrix and symmetry**:
   `homogenizedMatrix w`, flux-average and mutual-energy representations, self-adjointness,
   and the Pythagorean energy decomposition around the cell corrector gradient.
2. **Variational characterizations**:
   equivalence of $\langle A_{\mathrm{hom}} \xi, \xi \rangle$ with the smooth
   $\mathbb{Z}^d$-periodic infimum (`sInf` and $\delta$-minimizers) and with the attained
   periodic $H^1_{\mathrm{loc}}$ minimum (`IsLeast`) on both $Q = [0, 1]^d$ and $(0, 1)^d$.
3. **Voigt–Reuss bounds, constant weights, and strictness witness**:
   the Reuss harmonic-mean lower bound and Voigt arithmetic-mean upper bound, evaluation
   `homogenizedMatrix_const`, and the explicit 1D oscillatory profile
   $w(y) = 2 + \cos(2\pi y_0)$ satisfying $\langle A_{\mathrm{hom}} e_0, e_0 \rangle < \int_Q w$.

## Main declarations

- `PaperLib.PeriodicHomogenization.homogenizedMatrix`,
  `PaperLib.PeriodicHomogenization.homogenizedMatrix_of_not_isCoercivePeriodicWeight`,
  `PaperLib.PeriodicHomogenization.homogenizedMatrix_apply_of_isCoercivePeriodicWeight`.
- `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_eq_integral_cellFlux`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_eq_integral_energy`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_symm`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_self_eq_integral`,
  `PaperLib.PeriodicHomogenization.integral_unitCube_energy_eq_add_sq`.
- `PaperLib.PeriodicHomogenization.exists_contDiff_isZPeriodic_energy_le_add_unitCube`,
  `PaperLib.PeriodicHomogenization.exists_contDiff_isZPeriodic_energy_le_add_Ioo`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_self_eq_sInf_unitCube`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_self_eq_sInf_Ioo`,
  `PaperLib.PeriodicHomogenization.isLeast_isPeriodicH1_energy_unitCube`,
  `PaperLib.PeriodicHomogenization.isLeast_isPeriodicH1_energy_Ioo`.
- `PaperLib.PeriodicHomogenization.integral_unitCube_inv_pos_of_coercive`,
  `PaperLib.PeriodicHomogenization.mul_norm_sq_le_inv_integral_inv`,
  `PaperLib.PeriodicHomogenization.reuss_le_inner_homogenizedMatrix_self`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_self_le_voigt`,
  `PaperLib.PeriodicHomogenization.voigt_le_mul_norm_sq`.
- `PaperLib.PeriodicHomogenization.cellCorrectorGrad_const`,
  `PaperLib.PeriodicHomogenization.homogenizedMatrix_const`,
  `PaperLib.PeriodicHomogenization.isCoercivePeriodicWeight_two_add_cos`,
  `PaperLib.PeriodicHomogenization.inner_homogenizedMatrix_two_add_cos_lt_integral`.

## References

- D. Cioranescu and P. Donato, *An Introduction to Homogenization*, Oxford University Press,
  1999, `doi:10.1093/oso/9780198565543.001.0001`.
- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer, 1994, `doi:10.1007/978-3-642-84659-5`.
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  American Mathematical Society, Providence, RI, 2011, `doi:10.1090/chel/374`.
- G. Allaire, *Homogenization and Two-Scale Convergence*, SIAM J. Math. Anal. **23** (1992),
  no. 6, 1482–1518, `doi:10.1137/0523084`.
- G. Nguetseng, *A General Convergence Result for a Functional Related to the Theory of
  Homogenization*, SIAM J. Math. Anal. **20** (1989), no. 3, 608–623,
  `doi:10.1137/0520043`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.PeriodicHomogenization

section HomogenizedMatrix
variable {d : ℕ}

private lemma openUnitCube_ae_eq_unitCube' (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} =ᵐ[volume] unitCubeIcc d := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
  have hsub : U ⊆ unitCubeIcc d := fun _ hx ↦
    mem_unitCubeIcc_iff.mpr fun i ↦ Ioo_subset_Icc_self (hx i)
  have hmU : MeasurableSet U := by
    have hpre : U = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have hvolU : volume U = 1 := by
    have hpre : U = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]; simp
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, ?_⟩
  rw [measure_sdiff hsub hmU.nullMeasurableSet (by rw [hvolU]; exact ENNReal.one_ne_top),
    volume_unitCubeIcc, hvolU, tsub_self]

private lemma integrable_unitCube_weight_mul_inner' {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (volume.restrict (unitCubeIcc d)))
    (hg : MemLp g 2 (volume.restrict (unitCubeIcc d))) :
    Integrable (fun y ↦ w y * ⟪f y, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) := by
  obtain ⟨_, hmeas, α, β, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hinner : Integrable (fun y ↦ ⟪f y, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) := by
    refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hyf hyg
    change ⟪(hf.toLp f) y, (hg.toLp g) y⟫_ℝ = ⟪f y, g y⟫_ℝ; rw [hyf, hyg]
  refine (hinner.bdd_mul hmeas (c := β) (ae_of_all _ fun y ↦ ?_)).congr
    (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]; exact (hbd y).2
  · rfl

private lemma integral_norm_sq_eq_lp_norm_sq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Lp E 2 (volume.restrict (unitCubeIcc d))) :
    ∫ y in unitCubeIcc d, ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq _ _ _ f, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (real_inner_self_eq_norm_sq (f y)).symm)

private noncomputable def homogenizedMatrixLinear {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun ξ := ∫ y in unitCubeIcc d, cellFlux w ξ y
  map_add' ξ η := by
    rw [← integral_add ((memLp_cellFlux_unitCube hw ξ).integrable one_le_two)
      ((memLp_cellFlux_unitCube hw η).integrable one_le_two)]
    refine integral_congr_ae ?_
    filter_upwards [cellFlux_ae_eq_unitCube w (ξ + η), cellFlux_ae_eq_unitCube w ξ,
      cellFlux_ae_eq_unitCube w η,
      Lp.coeFn_add (cellCorrectorGrad w ξ) (cellCorrectorGrad w η)] with y h1 h2 h3 h4
    have h1' : cellFlux w (ξ + η) y = w y • (ξ + η + cellCorrectorGrad w (ξ + η) y) := h1
    have h2' : cellFlux w ξ y = w y • (ξ + cellCorrectorGrad w ξ y) := h2
    have h3' : cellFlux w η y = w y • (η + cellCorrectorGrad w η y) := h3
    have h4' : (cellCorrectorGrad w ξ + cellCorrectorGrad w η) y =
        cellCorrectorGrad w ξ y + cellCorrectorGrad w η y := h4
    rw [h1', h2', h3', cellCorrectorGrad_add, h4', ← smul_add]; congr 1; abel
  map_smul' c ξ := by
    simp only [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [cellFlux_ae_eq_unitCube w (c • ξ), cellFlux_ae_eq_unitCube w ξ,
      Lp.coeFn_smul c (cellCorrectorGrad w ξ)] with y h1 h2 h3
    have h1' : cellFlux w (c • ξ) y = w y • (c • ξ + cellCorrectorGrad w (c • ξ) y) := h1
    have h2' : cellFlux w ξ y = w y • (ξ + cellCorrectorGrad w ξ y) := h2
    have h3' : (c • cellCorrectorGrad w ξ) y = c • cellCorrectorGrad w ξ y := h3
    rw [h1', h2', cellCorrectorGrad_smul, h3', ← smul_add, smul_comm]

/-- The homogenized conductivity matrix (continuous $\mathbb{R}$-linear operator)
$A_{\mathrm{hom}} : \mathbb{R}^d \toL[\mathbb{R}] \mathbb{R}^d$ associated with a coercive
$\mathbb{Z}^d$-periodic scalar weight $w$ (defaulting to $0$ if
`¬ IsCoercivePeriodicWeight w`). -/
noncomputable def homogenizedMatrix (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hw : IsCoercivePeriodicWeight w then
    (homogenizedMatrixLinear hw).toContinuousLinearMap
  else 0

/-- When `w` is not a coercive periodic weight, `homogenizedMatrix w = 0`. -/
theorem homogenizedMatrix_of_not_isCoercivePeriodicWeight {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ¬ IsCoercivePeriodicWeight w) : homogenizedMatrix w = 0 := by
  classical
  rw [homogenizedMatrix, dite_eq_right_of_eq_false (eq_false hw)]

/-- For coercive $w$, $A_{\mathrm{hom}} \xi = \int_Q p_\xi(y)\,\mathrm{d}y$. -/
theorem homogenizedMatrix_apply_of_isCoercivePeriodicWeight {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    homogenizedMatrix w ξ = ∫ y in unitCubeIcc d, cellFlux w ξ y := by
  classical
  rw [homogenizedMatrix, dite_eq_left_of_eq_true (eq_true hw)]
  rfl

/-- Flux-average representation:
$\langle A_{\mathrm{hom}} \xi, \eta \rangle =
\int_Q \langle p_\xi(y), \eta \rangle\,\mathrm{d}y$. -/
theorem inner_homogenizedMatrix_eq_integral_cellFlux {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, η⟫_ℝ = ∫ y in unitCubeIcc d, ⟪cellFlux w ξ y, η⟫_ℝ := by
  rw [homogenizedMatrix_apply_of_isCoercivePeriodicWeight hw ξ, real_inner_comm,
    ← integral_inner ((memLp_cellFlux_unitCube hw ξ).integrable one_le_two)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm (cellFlux w ξ y) η)

/-- Mutual-energy representation:
$\langle A_{\mathrm{hom}} \xi, \eta \rangle =
\int_Q w(y)\,\langle \xi + g_\xi(y), \eta + g_\eta(y) \rangle\,\mathrm{d}y$. -/
theorem inner_homogenizedMatrix_eq_integral_energy {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, η⟫_ℝ =
      ∫ y in unitCubeIcc d,
        w y * ⟪ξ + cellCorrectorGrad w ξ y, η + cellCorrectorGrad w η y⟫_ℝ := by
  rw [inner_homogenizedMatrix_eq_integral_cellFlux hw ξ η]
  have h1 : ∫ y in unitCubeIcc d, ⟪cellFlux w ξ y, η⟫_ℝ =
      ∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, η⟫_ℝ :=
    integral_congr_ae ((cellFlux_ae_eq_unitCube w ξ).mono fun y hy ↦ by
      have hy' : cellFlux w ξ y = w y • (ξ + cellCorrectorGrad w ξ y) := hy
      change ⟪cellFlux w ξ y, η⟫_ℝ = w y * ⟪ξ + cellCorrectorGrad w ξ y, η⟫_ℝ
      rw [hy', inner_smul_left, RCLike.conj_to_real])
  have h2 := integral_unitCube_cellCorrectorGrad_orthog hw ξ
    (cellCorrectorGrad_mem_periodicGradSubmodule w η)
  have hi1 : Integrable (fun y ↦ w y * ⟪ξ + cellCorrectorGrad w ξ y, η⟫_ℝ)
      (volume.restrict (unitCubeIcc d)) :=
    (integrable_unitCube_weight_mul_inner' hw
      ((memLp_const ξ).add (Lp.memLp (cellCorrectorGrad w ξ))) (memLp_const η)).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hi2 : Integrable (fun y ↦ w y * ⟪ξ + cellCorrectorGrad w ξ y, cellCorrectorGrad w η y⟫_ℝ)
      (volume.restrict (unitCubeIcc d)) :=
    (integrable_unitCube_weight_mul_inner' hw
      ((memLp_const ξ).add (Lp.memLp (cellCorrectorGrad w ξ)))
      (Lp.memLp (cellCorrectorGrad w η))).congr (ae_of_all _ fun _ ↦ rfl)
  have hadd : (∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, η⟫_ℝ) +
      ∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, cellCorrectorGrad w η y⟫_ℝ =
      ∫ y in unitCubeIcc d,
        w y * ⟪ξ + cellCorrectorGrad w ξ y, η + cellCorrectorGrad w η y⟫_ℝ := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [← mul_add, ← inner_add_right])
  rw [h1, ← add_zero (∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, η⟫_ℝ), ← h2]
  exact hadd

/-- **Symmetry of `homogenizedMatrix`**:
$\langle A_{\mathrm{hom}} \xi, \eta \rangle = \langle \xi, A_{\mathrm{hom}} \eta \rangle$. -/
theorem inner_homogenizedMatrix_symm (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, η⟫_ℝ = ⟪ξ, homogenizedMatrix w η⟫_ℝ := by
  classical
  by_cases hw : IsCoercivePeriodicWeight w
  · rw [inner_homogenizedMatrix_eq_integral_energy hw ξ η]
    conv_rhs => rw [real_inner_comm, inner_homogenizedMatrix_eq_integral_energy hw η ξ]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [real_inner_comm])
  · simp [homogenizedMatrix_of_not_isCoercivePeriodicWeight hw]

/-- Quadratic-form cell energy identity:
$\langle A_{\mathrm{hom}} \xi, \xi \rangle = \int_Q w(y)\,\|\xi + g_\xi(y)\|^2\,\mathrm{d}y$. -/
theorem inner_homogenizedMatrix_self_eq_integral {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ =
      ∫ y in unitCubeIcc d, w y * ‖ξ + cellCorrectorGrad w ξ y‖ ^ 2 := by
  rw [inner_homogenizedMatrix_eq_integral_energy hw ξ ξ]
  exact integral_congr_ae (ae_of_all _ fun y ↦
    congrArg (w y * ·) (real_inner_self_eq_norm_sq (ξ + cellCorrectorGrad w ξ y)))

/-- **Pythagorean cell-energy decomposition** around the corrector gradient $g_\xi$. -/
theorem integral_unitCube_energy_eq_add_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d))
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hH : H ∈ periodicGradSubmodule d) :
    ∫ y in unitCubeIcc d, w y * ‖ξ + H y‖ ^ 2 =
      ⟪homogenizedMatrix w ξ, ξ⟫_ℝ +
        ∫ y in unitCubeIcc d, w y * ‖H y - cellCorrectorGrad w ξ y‖ ^ 2 := by
  let Gξ := cellCorrectorGrad w ξ
  let D := H - Gξ
  have hD : D ∈ periodicGradSubmodule d :=
    (periodicGradSubmodule d).sub_mem hH (cellCorrectorGrad_mem_periodicGradSubmodule w ξ)
  have horth := integral_unitCube_cellCorrectorGrad_orthog hw ξ hD
  have hi1 : Integrable (fun y ↦ w y * ‖ξ + Gξ y‖ ^ 2) (volume.restrict (unitCubeIcc d)) :=
    (integrable_unitCube_weight_mul_inner' hw ((memLp_const ξ).add (Lp.memLp Gξ))
      ((memLp_const ξ).add (Lp.memLp Gξ))).congr (ae_of_all _ fun y ↦ by
        change w y * ⟪ξ + Gξ y, ξ + Gξ y⟫_ℝ = w y * ‖ξ + Gξ y‖ ^ 2
        rw [real_inner_self_eq_norm_sq])
  have hi2 : Integrable (fun y ↦ 2 * (w y * ⟪ξ + Gξ y, D y⟫_ℝ))
      (volume.restrict (unitCubeIcc d)) :=
    ((integrable_unitCube_weight_mul_inner' hw ((memLp_const ξ).add (Lp.memLp Gξ))
      (Lp.memLp D)).const_mul 2).congr (ae_of_all _ fun _ ↦ rfl)
  have hi3 : Integrable (fun y ↦ w y * ‖D y‖ ^ 2) (volume.restrict (unitCubeIcc d)) :=
    (integrable_unitCube_weight_mul_inner' hw (Lp.memLp D) (Lp.memLp D)).congr
      (ae_of_all _ fun y ↦ by
        change w y * ⟪D y, D y⟫_ℝ = w y * ‖D y‖ ^ 2
        rw [real_inner_self_eq_norm_sq])
  have hae : (fun y ↦ w y * ‖ξ + H y‖ ^ 2) =ᵐ[volume.restrict (unitCubeIcc d)]
      fun y ↦ (w y * ‖ξ + Gξ y‖ ^ 2 + 2 * (w y * ⟪ξ + Gξ y, D y⟫_ℝ)) + w y * ‖D y‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub H Gξ] with y hy
    have hsplit : ξ + H y = (ξ + Gξ y) + D y := by rw [hy, Pi.sub_apply]; abel
    rw [hsplit, norm_add_sq_real]; ring
  have hint := integral_add (hi1.add hi2) hi3
  have hint12 := integral_add hi1 hi2
  change ∫ y in unitCubeIcc d, w y * ‖ξ + H y‖ ^ 2 =
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ + ∫ y in unitCubeIcc d, w y * ‖H y - Gξ y‖ ^ 2
  rw [integral_congr_ae hae, show (∫ a in unitCubeIcc d,
      (w a * ‖ξ + Gξ a‖ ^ 2 + 2 * (w a * ⟪ξ + Gξ a, D a⟫_ℝ)) + w a * ‖D a‖ ^ 2) =
      (∫ a in unitCubeIcc d, w a * ‖ξ + Gξ a‖ ^ 2 + 2 * (w a * ⟪ξ + Gξ a, D a⟫_ℝ)) +
        ∫ a in unitCubeIcc d, w a * ‖D a‖ ^ 2 from hint,
    show (∫ a in unitCubeIcc d, w a * ‖ξ + Gξ a‖ ^ 2 + 2 * (w a * ⟪ξ + Gξ a, D a⟫_ℝ)) =
      (∫ a in unitCubeIcc d, w a * ‖ξ + Gξ a‖ ^ 2) +
        ∫ a in unitCubeIcc d, 2 * (w a * ⟪ξ + Gξ a, D a⟫_ℝ) from hint12,
    integral_const_mul, horth, mul_zero, add_zero, ← inner_homogenizedMatrix_self_eq_integral hw ξ]
  congr 1
  exact integral_congr_ae ((Lp.coeFn_sub H Gξ).mono fun y hy ↦ by
    have hy' : D y = H y - Gξ y := hy; change w y * ‖D y‖ ^ 2 = w y * ‖H y - Gξ y‖ ^ 2; rw [hy'])

private lemma inner_homogenizedMatrix_self_le_of_mem_periodicGradSubmodule
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    (ξ : EuclideanSpace ℝ (Fin d))
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hH : H ∈ periodicGradSubmodule d) :
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ ≤ ∫ y in unitCubeIcc d, w y * ‖ξ + H y‖ ^ 2 := by
  have hw_copy := hw
  obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  rw [integral_unitCube_energy_eq_add_sq hw_copy ξ hH]
  have hnn : 0 ≤ ∫ y in unitCubeIcc d, w y * ‖H y - cellCorrectorGrad w ξ y‖ ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (hα.le.trans (hbd y).1) (sq_nonneg _)
  linarith

/-- Existence of a smooth $\mathbb{Z}^d$-periodic $\delta$-minimizer on $Q = [0, 1]^d$. -/
theorem exists_contDiff_isZPeriodic_energy_le_add_unitCube {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧
      ∫ y in unitCubeIcc d, w y * ‖ξ + ∇ φ y‖ ^ 2 ≤ ⟪homogenizedMatrix w ξ, ξ⟫_ℝ + δ := by
  have hw_copy := hw
  obtain ⟨_, _, α, β, hα, hαβ, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hβ_pos : 0 < β := hα.trans_le hαβ
  have hG := cellCorrectorGrad_mem_periodicGradSubmodule w ξ
  rw [periodicGradSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hG
  obtain ⟨H, ⟨φ, hφ_cd, hφ_per, hae⟩, hdist⟩ := hG (Real.sqrt (δ / β)) (by positivity)
  have hH_mem : H ∈ periodicGradSubmodule d :=
    le_periodicGradSubmodule d ⟨φ, hφ_cd, hφ_per, hae⟩
  refine ⟨φ, hφ_cd, hφ_per, ?_⟩
  have heq : ∫ y in unitCubeIcc d, w y * ‖ξ + ∇ φ y‖ ^ 2 =
      ∫ y in unitCubeIcc d, w y * ‖ξ + H y‖ ^ 2 :=
    integral_congr_ae (hae.symm.mono fun y hy ↦ by
      have hy' : ∇ φ y = H y := hy
      change w y * ‖ξ + ∇ φ y‖ ^ 2 = w y * ‖ξ + H y‖ ^ 2; rw [hy'])
  rw [heq, integral_unitCube_energy_eq_add_sq hw_copy ξ hH_mem]
  let D := H - cellCorrectorGrad w ξ
  have hD_eq : ∫ y in unitCubeIcc d, w y * ‖H y - cellCorrectorGrad w ξ y‖ ^ 2 =
      ∫ y in unitCubeIcc d, w y * ‖D y‖ ^ 2 :=
    integral_congr_ae ((Lp.coeFn_sub H (cellCorrectorGrad w ξ)).symm.mono fun y hy ↦ by
      have hy' : H y - cellCorrectorGrad w ξ y = D y := hy
      change w y * ‖H y - cellCorrectorGrad w ξ y‖ ^ 2 = w y * ‖D y‖ ^ 2; rw [hy'])
  have hle1 : ∫ y in unitCubeIcc d, w y * ‖D y‖ ^ 2 ≤ β * ∫ y in unitCubeIcc d, ‖D y‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono
      ((integrable_unitCube_weight_mul_inner' hw_copy (Lp.memLp D) (Lp.memLp D)).congr
        (ae_of_all _ fun y ↦ by change w y * ⟪D y, D y⟫_ℝ = _; rw [real_inner_self_eq_norm_sq]))
      (((L2.integrable_inner D D).congr (ae_of_all _ fun y ↦
        real_inner_self_eq_norm_sq (D y))).const_mul β)
      fun y ↦ mul_le_mul_of_nonneg_right (hbd y).2 (sq_nonneg _)
  have hle2 : β * ‖D‖ ^ 2 ≤ δ := by
    have hd2 : ‖D‖ ^ 2 ≤ δ / β := by
      have hlt : ‖D‖ ≤ Real.sqrt (δ / β) := by simpa only [D, dist_eq_norm'] using hdist.le
      exact (pow_le_pow_left₀ (norm_nonneg D) hlt 2).trans (Real.sq_sqrt (by positivity)).le
    calc β * ‖D‖ ^ 2 ≤ β * (δ / β) := mul_le_mul_of_nonneg_left hd2 hβ_pos.le
      _ = δ := mul_div_cancel₀ δ hβ_pos.ne'
  rw [integral_norm_sq_eq_lp_norm_sq' D] at hle1; linarith

/-- Existence of a smooth $\mathbb{Z}^d$-periodic $\delta$-minimizer on $(0, 1)^d$. -/
theorem exists_contDiff_isZPeriodic_energy_le_add_Ioo {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧
      ∫ y in {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}, w y * ‖ξ + ∇ φ y‖ ^ 2 ≤
        ⟪homogenizedMatrix w ξ, ξ⟫_ℝ + δ := by
  obtain ⟨φ, hφ_cd, hφ_per, hle⟩ :=
    exists_contDiff_isZPeriodic_energy_le_add_unitCube hw ξ hδ
  refine ⟨φ, hφ_cd, hφ_per, ?_⟩; rwa [setIntegral_congr_set (openUnitCube_ae_eq_unitCube' d)]

/-- **Smooth $\mathbb{Z}^d$-periodic variational formula on $Q = [0, 1]^d$**. -/
theorem inner_homogenizedMatrix_self_eq_sInf_unitCube {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ =
      sInf {E : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧
        E = ∫ y in unitCubeIcc d, w y * ‖ξ + ∇ φ y‖ ^ 2} := by
  let S := {E : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧ E = ∫ y in unitCubeIcc d, w y * ‖ξ + ∇ φ y‖ ^ 2}
  have hne : S.Nonempty := ⟨_, 0, contDiff_const, isZPeriodic_const 0, rfl⟩
  have hlb : ∀ E ∈ S, ⟪homogenizedMatrix w ξ, ξ⟫_ℝ ≤ E := by
    rintro E ⟨φ, hφ_cd, hφ_per, rfl⟩
    let hLp := memLp_gradient_unitCube (hφ_cd.of_le (by simp))
    have hmem := toLp_gradient_mem_periodicGradSubmodule hφ_cd hφ_per hLp
    have heq : ∫ y in unitCubeIcc d, w y * ‖ξ + ∇ φ y‖ ^ 2 =
        ∫ y in unitCubeIcc d, w y * ‖ξ + (hLp.toLp (∇ φ)) y‖ ^ 2 :=
      integral_congr_ae (hLp.coeFn_toLp.symm.mono fun y hy ↦ by
        have hy' : ∇ φ y = (hLp.toLp (∇ φ)) y := hy
        change w y * ‖ξ + ∇ φ y‖ ^ 2 = w y * ‖ξ + (hLp.toLp (∇ φ)) y‖ ^ 2; rw [hy'])
    rw [heq]; exact inner_homogenizedMatrix_self_le_of_mem_periodicGradSubmodule hw ξ hmem
  refine le_antisymm (le_csInf hne hlb) (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  obtain ⟨φ, hφ_cd, hφ_per, hle⟩ := exists_contDiff_isZPeriodic_energy_le_add_unitCube hw ξ hδ
  exact (csInf_le ⟨⟪homogenizedMatrix w ξ, ξ⟫_ℝ, hlb⟩ ⟨φ, hφ_cd, hφ_per, rfl⟩).trans hle

/-- **Smooth $\mathbb{Z}^d$-periodic variational formula on $(0, 1)^d$**. -/
theorem inner_homogenizedMatrix_self_eq_sInf_Ioo {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ =
      sInf {E : ℝ | ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧
        E = ∫ y in {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}, w y * ‖ξ + ∇ φ y‖ ^ 2} := by
  rw [inner_homogenizedMatrix_self_eq_sInf_unitCube hw ξ]
  congr 1; ext E; simp_rw [setIntegral_congr_set (openUnitCube_ae_eq_unitCube' d)]

/-- **Attained periodic $H^1_{\mathrm{loc}}$ variational minimum on $Q = [0, 1]^d$**. -/
theorem isLeast_isPeriodicH1_energy_unitCube {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsLeast {E : ℝ | ∃ φ g, IsPeriodicH1 φ g ∧
      E = ∫ y in unitCubeIcc d, w y * ‖ξ + g y‖ ^ 2} ⟪homogenizedMatrix w ξ, ξ⟫_ℝ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, g, hg, hH1, _, htoLp⟩ :=
      exists_isPeriodicH1_of_mem_periodicGradSubmodule
        (cellCorrectorGrad_mem_periodicGradSubmodule w ξ)
    refine ⟨φ, g, hH1, ?_⟩
    rw [inner_homogenizedMatrix_self_eq_integral hw ξ, ← htoLp]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun y hy ↦ by
      have hy' : (hg.toLp g) y = g y := hy
      change w y * ‖ξ + (hg.toLp g) y‖ ^ 2 = w y * ‖ξ + g y‖ ^ 2; rw [hy'])
  · rintro E ⟨φ, g, hH1, rfl⟩
    have hg := (isPeriodicH1_iff φ g).mp hH1 |>.2.2.2.1
    have hmem := hH1.toLp_mem_periodicGradSubmodule hg
    have heq : ∫ y in unitCubeIcc d, w y * ‖ξ + g y‖ ^ 2 =
        ∫ y in unitCubeIcc d, w y * ‖ξ + (hg.toLp g) y‖ ^ 2 :=
      integral_congr_ae (hg.coeFn_toLp.symm.mono fun y hy ↦ by
        have hy' : g y = (hg.toLp g) y := hy
        change w y * ‖ξ + g y‖ ^ 2 = w y * ‖ξ + (hg.toLp g) y‖ ^ 2; rw [hy'])
    rw [heq]; exact inner_homogenizedMatrix_self_le_of_mem_periodicGradSubmodule hw ξ hmem

/-- **Attained periodic $H^1_{\mathrm{loc}}$ variational minimum on $(0, 1)^d$**. -/
theorem isLeast_isPeriodicH1_energy_Ioo {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsLeast {E : ℝ | ∃ φ g, IsPeriodicH1 φ g ∧
      E = ∫ y in {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}, w y * ‖ξ + g y‖ ^ 2}
      ⟪homogenizedMatrix w ξ, ξ⟫_ℝ := by
  have h := isLeast_isPeriodicH1_energy_unitCube hw ξ
  convert h using 1; ext E; simp_rw [setIntegral_congr_set (openUnitCube_ae_eq_unitCube' d)]

private lemma integrable_unitCube_inv_of_coercive {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) :
    IntegrableOn (fun y ↦ (w y)⁻¹) (unitCubeIcc d) volume := by
  obtain ⟨_, hmeas, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  refine Integrable.of_bound hmeas.inv₀ α⁻¹ (ae_of_all _ fun y ↦ ?_)
  have hwy : 0 < w y := hα.trans_le (hbd y).1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwy)]; exact inv_anti₀ hα (hbd y).1

/-- Positivity of the inverse-weight cell integral $\int_Q w(y)^{-1}\,\mathrm{d}y > 0$ for any
coercive $\mathbb{Z}^d$-periodic weight $w$. -/
theorem integral_unitCube_inv_pos_of_coercive {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) :
    0 < ∫ y in unitCubeIcc d, (w y)⁻¹ := by
  have hw_copy := hw
  obtain ⟨_, _, α, β, hα, hαβ, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hβ_pos : 0 < β := hα.trans_le hαβ
  have hle : (∫ _ in unitCubeIcc d, β⁻¹) ≤ ∫ y in unitCubeIcc d, (w y)⁻¹ :=
    integral_mono (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top))
      (integrable_unitCube_inv_of_coercive hw_copy)
      fun y ↦ inv_anti₀ (hα.trans_le (hbd y).1) (hbd y).2
  rw [setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul] at hle
  exact (inv_pos.mpr hβ_pos).trans_le hle

/-- Lower coercivity comparison:
$\alpha\,\|\xi\|^2 \le (\int_Q w(y)^{-1}\,\mathrm{d}y)^{-1}\,\|\xi\|^2$. -/
theorem mul_norm_sq_le_inv_integral_inv {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) {α β : ℝ} (hα : 0 < α)
    (hbd : ∀ y, α ≤ w y ∧ w y ≤ β) (ξ : EuclideanSpace ℝ (Fin d)) :
    α * ‖ξ‖ ^ 2 ≤ (∫ y in unitCubeIcc d, (w y)⁻¹)⁻¹ * ‖ξ‖ ^ 2 := by
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hI_pos := integral_unitCube_inv_pos_of_coercive hw
  have hI_le : (∫ y in unitCubeIcc d, (w y)⁻¹) ≤ α⁻¹ := by
    calc (∫ y in unitCubeIcc d, (w y)⁻¹)
        ≤ ∫ _ in unitCubeIcc d, α⁻¹ :=
          integral_mono (integrable_unitCube_inv_of_coercive hw)
            (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top))
            fun y ↦ inv_anti₀ hα (hbd y).1
      _ = α⁻¹ := by
          rw [setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul]
  simpa only [inv_inv] using inv_anti₀ hI_pos hI_le

/-- **Reuss harmonic-mean lower bound**:
$(\int_Q w(y)^{-1}\,\mathrm{d}y)^{-1}\,\|\xi\|^2 \le \langle A_{\mathrm{hom}} \xi, \xi \rangle$. -/
theorem reuss_le_inner_homogenizedMatrix_self {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ y in unitCubeIcc d, (w y)⁻¹)⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪homogenizedMatrix w ξ, ξ⟫_ℝ := by
  have hw_copy := hw
  obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  let I : ℝ := ∫ y in unitCubeIcc d, (w y)⁻¹
  have hI_pos : 0 < I := integral_unitCube_inv_pos_of_coercive hw_copy
  let Gξ := cellCorrectorGrad w ξ
  have hξ_eq : ξ = ∫ y in unitCubeIcc d, (ξ + Gξ y) := by
    have hadd : ∫ y in unitCubeIcc d, (ξ + Gξ y) =
        (∫ _ in unitCubeIcc d, ξ) + ∫ y in unitCubeIcc d, Gξ y :=
      integral_add (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top))
        ((Lp.memLp Gξ).integrable one_le_two)
    rw [hadd, setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul,
      integral_unitCube_cellCorrectorGrad_eq_zero, add_zero]
  have hnorm_le : ‖ξ‖ ≤ ∫ y in unitCubeIcc d, ‖ξ + Gξ y‖ := by
    conv_lhs => rw [hξ_eq]
    exact norm_integral_le_integral_norm _
  let t : ℝ := ‖ξ‖ / I
  have _ht_nn : 0 ≤ t := div_nonneg (norm_nonneg ξ) hI_pos.le
  have hpt : ∀ y, 2 * t * ‖ξ + Gξ y‖ ≤
      w y * ‖ξ + Gξ y‖ ^ 2 + t ^ 2 * (w y)⁻¹ := fun y ↦ by
    have hwy : 0 < w y := hα.trans_le (hbd y).1
    have hsq : 0 ≤ (w y)⁻¹ * (w y * ‖ξ + Gξ y‖ - t) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hwy.le) (sq_nonneg _)
    have hexp : (w y)⁻¹ * (w y * ‖ξ + Gξ y‖ - t) ^ 2 =
        w y * ‖ξ + Gξ y‖ ^ 2 - 2 * t * ‖ξ + Gξ y‖ + t ^ 2 * (w y)⁻¹ := by
      have hne : w y ≠ 0 := hwy.ne'; field_simp; ring
    linarith
  have hi_norm : Integrable (fun y ↦ ‖ξ + Gξ y‖) (volume.restrict (unitCubeIcc d)) :=
    (((memLp_const ξ).add (Lp.memLp Gξ)).integrable one_le_two).norm.congr
      (ae_of_all _ fun _ ↦ rfl)
  have hi_en : Integrable (fun y ↦ w y * ‖ξ + Gξ y‖ ^ 2)
      (volume.restrict (unitCubeIcc d)) :=
    (integrable_unitCube_weight_mul_inner' hw_copy ((memLp_const ξ).add (Lp.memLp Gξ))
      ((memLp_const ξ).add (Lp.memLp Gξ))).congr (ae_of_all _ fun y ↦ by
        change w y * ⟪ξ + Gξ y, ξ + Gξ y⟫_ℝ = _; rw [real_inner_self_eq_norm_sq])
  have hint_le : 2 * t * ∫ y in unitCubeIcc d, ‖ξ + Gξ y‖ ≤
      ⟪homogenizedMatrix w ξ, ξ⟫_ℝ + t ^ 2 * I := by
    rw [← integral_const_mul, inner_homogenizedMatrix_self_eq_integral hw_copy ξ]
    have h1 := integral_mono (hi_norm.const_mul (2 * t))
      (hi_en.add ((integrable_unitCube_inv_of_coercive hw_copy).const_mul (t ^ 2))) hpt
    have h2 : (∫ y in unitCubeIcc d, ((fun y ↦ w y * ‖ξ + Gξ y‖ ^ 2) +
          fun y ↦ t ^ 2 * (w y)⁻¹) y) =
        (∫ y in unitCubeIcc d, w y * ‖ξ + Gξ y‖ ^ 2) + t ^ 2 * I := by
      simpa [I] using (integral_add hi_en
        ((integrable_unitCube_inv_of_coercive hw_copy).const_mul (t ^ 2))).trans
        (congrArg ((∫ y in unitCubeIcc d, w y * ‖ξ + Gξ y‖ ^ 2) + ·)
          (integral_const_mul (t ^ 2) (fun y ↦ (w y)⁻¹)))
    exact h1.trans_eq h2
  have hcomb : 2 * t * ‖ξ‖ ≤ ⟪homogenizedMatrix w ξ, ξ⟫_ℝ + t ^ 2 * I :=
    (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans hint_le
  have ht1 : 2 * t * ‖ξ‖ = 2 * (I⁻¹ * ‖ξ‖ ^ 2) := by dsimp [t]; field_simp
  have ht2 : t ^ 2 * I = I⁻¹ * ‖ξ‖ ^ 2 := by
    have hne : I ≠ 0 := hI_pos.ne'; dsimp [t]; field_simp
  linarith

/-- **Voigt arithmetic-mean upper bound**:
$\langle A_{\mathrm{hom}} \xi, \xi \rangle \le (\int_Q w(y)\,\mathrm{d}y)\,\|\xi\|^2$. -/
theorem inner_homogenizedMatrix_self_le_voigt {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizedMatrix w ξ, ξ⟫_ℝ ≤ (∫ y in unitCubeIcc d, w y) * ‖ξ‖ ^ 2 := by
  have h0 := inner_homogenizedMatrix_self_le_of_mem_periodicGradSubmodule hw ξ
    (periodicGradSubmodule d).zero_mem
  have heq : ∫ y in unitCubeIcc d, w y * ‖ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (unitCubeIcc d))) y‖ ^ 2 = (∫ y in unitCubeIcc d, w y) * ‖ξ‖ ^ 2 := by
    rw [← integral_mul_const]
    refine integral_congr_ae ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (unitCubeIcc d))).mono fun y hy ↦ ?_)
    have hy' : (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y = 0 := hy
    change w y * ‖ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (unitCubeIcc d))) y‖ ^ 2 = w y * ‖ξ‖ ^ 2
    rw [hy', add_zero]
  rwa [heq] at h0

/-- Upper boundedness comparison: $(\int_Q w(y)\,\mathrm{d}y)\,\|\xi\|^2 \le \beta\,\|\xi\|^2$. -/
theorem voigt_le_mul_norm_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) {α β : ℝ}
    (hbd : ∀ y, α ≤ w y ∧ w y ≤ β) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ y in unitCubeIcc d, w y) * ‖ξ‖ ^ 2 ≤ β * ‖ξ‖ ^ 2 := by
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨_, hmeas, α₀, β₀, hα₀, _, hbd₀⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hw_int : IntegrableOn w (unitCubeIcc d) volume :=
    Integrable.of_bound hmeas β₀ (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hα₀.trans_le (hbd₀ y).1)]; exact (hbd₀ y).2)
  calc (∫ y in unitCubeIcc d, w y)
      ≤ ∫ _ in unitCubeIcc d, β :=
        integral_mono hw_int
          (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top))
          fun y ↦ (hbd y).2
    _ = β := by
      rw [setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul]

/-- For any constant $c \in \mathbb{R}$, the corrector gradient of `fun _ ↦ c` vanishes. -/
@[simp]
theorem cellCorrectorGrad_const (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad (fun _ ↦ c) ξ = 0 := by
  rcases le_or_gt c 0 with hc | hc
  · refine cellCorrectorGrad_of_not_isCoercivePeriodicWeight ?_ ξ
    intro hw
    obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff (fun _ ↦ c)).mp hw
    linarith [(hbd 0).1]
  · refine (eq_cellCorrectorGrad_of_orthog (isCoercivePeriodicWeight_const hc) ξ
      (periodicGradSubmodule d).zero_mem fun H hH ↦ ?_).symm
    have heq : ∫ y in unitCubeIcc d, c * ⟪ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (unitCubeIcc d))) y, H y⟫_ℝ =
        c * ∫ y in unitCubeIcc d, ⟪ξ, H y⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (unitCubeIcc d))).mono fun y hy ↦ ?_)
      have hy' : (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y = 0 := hy
      change c * ⟪ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (unitCubeIcc d))) y, H y⟫_ℝ = c * ⟪ξ, H y⟫_ℝ
      rw [hy', add_zero]
    rw [heq, integral_unitCube_inner_const_eq_zero_of_mem_periodicGradSubmodule hH ξ, mul_zero]

/-- **Constant-weight evaluation**: for any $c > 0$,
`homogenizedMatrix (fun _ ↦ c) = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))`. -/
theorem homogenizedMatrix_const {c : ℝ} (hc : 0 < c) :
    homogenizedMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hw := isCoercivePeriodicWeight_const (d := d) hc
  ext1 ξ; refine ext_inner_right ℝ fun η ↦ ?_
  rw [inner_homogenizedMatrix_eq_integral_energy hw ξ η, cellCorrectorGrad_const,
    cellCorrectorGrad_const]
  have heq : ∫ y in unitCubeIcc d, c * ⟪ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (unitCubeIcc d))) y,
      η + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y⟫_ℝ =
      ∫ _ in unitCubeIcc d, c * ⟪ξ, η⟫_ℝ := by
    refine integral_congr_ae ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (unitCubeIcc d))).mono fun y hy ↦ ?_)
    have hy' : (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y = 0 := hy
    change c * ⟪ξ + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y,
        η + (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) y⟫_ℝ =
      c * ⟪ξ, η⟫_ℝ
    rw [hy', add_zero, add_zero]
  rw [heq, setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    RCLike.conj_to_real]

private lemma integral_unitCube_one_eq_intervalIntegral (F : ℝ → ℝ) :
    ∫ y in unitCubeIcc 1, F (y 0) = ∫ t in (0 : ℝ)..1, F t := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) 1 = unitCubeIcc 1 := by ext y; simp [e, mem_unitCubeIcc_iff]
  have hcomp : ∫ y in unitCubeIcc 1, F (y 0) = ∫ t in Set.Icc (0 : ℝ) 1, F t := by
    have h0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) = F ∘ e := by ext y; rfl
    rw [h0, ← hpre]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding F (Set.Icc (0 : ℝ) 1)
  rw [hcomp, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

/-- The explicit 1D oscillatory profile $w(y) = 2 + \cos(2\pi y_0)$ is a coercive
$\mathbb{Z}^1$-periodic weight. -/
theorem isCoercivePeriodicWeight_two_add_cos :
    IsCoercivePeriodicWeight
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 + Real.cos (2 * Real.pi * y 0)) := by
  refine IsCoercivePeriodicWeight.of_continuous ?_ ?_ fun y ↦ ?_
  · rw [isZPeriodic_iff]; intro y k; simp only [PiLp.add_apply, mul_add]
    rw [show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · exact continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous))
  · linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)]

/-- **Explicit 1D strictness witness**: for $w(y) = 2 + \cos(2\pi y_0)$ on $\mathbb{R}^1$,
$\langle A_{\mathrm{hom}} e_0, e_0 \rangle < \int_{[0, 1]^1} w(y)\,\mathrm{d}y$, demonstrating
strict homogenized energy depletion below the Voigt arithmetic mean. -/
theorem inner_homogenizedMatrix_two_add_cos_lt_integral :
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y 0)
    ⟪homogenizedMatrix w (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ <
      ∫ y in unitCubeIcc 1, w y := by
  intro w
  have hw : IsCoercivePeriodicWeight w := isCoercivePeriodicWeight_two_add_cos
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hw_avg : ∫ y in unitCubeIcc 1, w y = 2 := by
    have h0 : ∫ y in unitCubeIcc 1, w y =
        ∫ y in unitCubeIcc 1, (fun t ↦ 2 + Real.cos (2 * Real.pi * t)) (y 0) := rfl
    rw [h0, integral_unitCube_one_eq_intervalIntegral (fun t ↦ 2 + Real.cos (2 * Real.pi * t))]
    let G₁ : ℝ → ℝ := fun t ↦ 2 * t + Real.sin (2 * Real.pi * t) / (2 * Real.pi)
    have hd₁ : ∀ t : ℝ, HasDerivAt G₁ (2 + Real.cos (2 * Real.pi * t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * t)) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        simpa [mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)] using
          (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hc |>.div_const (2 * Real.pi)
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd₁ t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [G₁, Real.sin_two_pi]
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -Real.sin (2 * Real.pi * y 0) / (4 * Real.pi)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    ((Real.contDiff_sin.comp (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).neg).div_const (4 * Real.pi)
  have hφ_per : IsZPeriodic φ := by
    rw [isZPeriodic_iff]; intro y k; simp only [φ, PiLp.add_apply, mul_add]
    rw [show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℤ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have hφ_grad : ∀ y : EuclideanSpace ℝ (Fin 1),
      ∇ φ y = (-(1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) • e₀ := fun y ↦ by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) y := by
      have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀ =
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext1 v; rw [InnerProductSpace.toDual_apply_apply]
        simp [e₀, PiLp.inner_apply, EuclideanSpace.single]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have h1d : HasDerivAt (fun t : ℝ ↦ -Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (-(1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) (y 0) := by
      have hc : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul (2 * Real.pi)
      have hs := ((Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp (y 0) hc).neg.div_const
        (4 * Real.pi)
      refine hs.congr_deriv ?_; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    simpa only [Function.comp_def, map_smul] using
      HasDerivAt.comp_hasFDerivAt (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y h1d hproj
  let hLp := memLp_gradient_unitCube (hφ_cd.of_le (by simp))
  have hvar : ⟪homogenizedMatrix w e₀, e₀⟫_ℝ ≤
      ∫ y in unitCubeIcc 1, w y * ‖e₀ + ∇ φ y‖ ^ 2 := by
    have hle := inner_homogenizedMatrix_self_le_of_mem_periodicGradSubmodule hw e₀
      (toLp_gradient_mem_periodicGradSubmodule hφ_cd hφ_per hLp)
    have heq : ∫ y in unitCubeIcc 1, w y * ‖e₀ + (hLp.toLp (∇ φ)) y‖ ^ 2 =
        ∫ y in unitCubeIcc 1, w y * ‖e₀ + ∇ φ y‖ ^ 2 :=
      integral_congr_ae (hLp.coeFn_toLp.mono fun y hy ↦ by
        have hy' : (hLp.toLp (∇ φ)) y = ∇ φ y := hy
        change w y * ‖e₀ + (hLp.toLp (∇ φ)) y‖ ^ 2 = w y * ‖e₀ + ∇ φ y‖ ^ 2; rw [hy'])
    rwa [heq] at hle
  let fTrial : ℝ → ℝ := fun t ↦
    (2 + Real.cos (2 * Real.pi * t)) * (1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t)) ^ 2
  have hrew : ∫ y in unitCubeIcc 1, w y * ‖e₀ + ∇ φ y‖ ^ 2 =
      ∫ y in unitCubeIcc 1, fTrial (y 0) := by
    refine setIntegral_congr_fun (measurableSet_unitCubeIcc 1) fun y _ ↦ ?_
    dsimp [fTrial, w]
    rw [hφ_grad y, show e₀ + (-(1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) • e₀ =
      (1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y 0)) • e₀ by module,
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hrew, integral_unitCube_one_eq_intervalIntegral fTrial] at hvar
  let fMaj : ℝ → ℝ := fun t ↦
    (15 / 8 : ℝ) - Real.cos (2 * Real.pi * t) - (1 / 8 : ℝ) * Real.cos (4 * Real.pi * t)
  have hpt : ∀ t : ℝ, fTrial t ≤ fMaj t := fun t ↦ by
    have hc4 : Real.cos (4 * Real.pi * t) = 2 * Real.cos (2 * Real.pi * t) ^ 2 - 1 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
    dsimp [fTrial, fMaj]; rw [hc4]
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * t)), Real.cos_le_one (2 * Real.pi * t)]
  have hint_le : (∫ t in (0 : ℝ)..1, fTrial t) ≤ ∫ t in (0 : ℝ)..1, fMaj t :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t _ ↦ hpt t
  have hMaj_int : ∫ t in (0 : ℝ)..1, fMaj t = 15 / 8 := by
    let G₂ : ℝ → ℝ := fun t ↦
      (15 / 8 : ℝ) * t - Real.sin (2 * Real.pi * t) / (2 * Real.pi) -
        Real.sin (4 * Real.pi * t) / (32 * Real.pi)
    have hd₂ : ∀ t : ℝ, HasDerivAt G₂ (fMaj t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (15 / 8 : ℝ) * s) (15 / 8) t := by
        simpa using (hasDerivAt_id t).const_mul (15 / 8 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * t)) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        simpa [mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)] using
          (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hc |>.div_const (2 * Real.pi)
      have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin (4 * Real.pi * s) / (32 * Real.pi))
          ((1 / 8 : ℝ) * Real.cos (4 * Real.pi * t)) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
        have hs := ((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t hc).div_const (32 * Real.pi)
        refine hs.congr_deriv ?_; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
      exact (h1.sub h2).sub h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd₂ t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hs4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 * Real.pi : ℝ) = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring]
      simpa using Real.sin_add_int_mul_two_pi 0 2
    simp [G₂, Real.sin_two_pi, hs4]
  rw [hw_avg]; linarith

end HomogenizedMatrix

end PaperLib.PeriodicHomogenization
