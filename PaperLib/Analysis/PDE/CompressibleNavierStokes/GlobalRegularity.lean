module

public import PaperLib.Analysis.CompressibleNavierStokes.BreschDesjardins

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bresch–Desjardins Slab Regularity, Kang–Vasseur Global Existence, and Relative-Entropy Bounds

This module develops the compact-slab Bresch–Desjardins regularity theory of global smooth positive
Cauchy solutions for the one-dimensional barotropic compressible Navier–Stokes system in Lagrangian
mass coordinates, formulates the global Kang–Vasseur degenerate-viscosity regularity property in
the physical regime $\gamma > 1$, $0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$ together
with its specialization eliminators, and establishes whole-line $L^1(\mathbb{R}) \cap
L^2(\mathbb{R})$ integrability, uniform compact-slab bounds, and boundary-free spatial integration
by parts for the Bregman relative potentials, relative mechanical entropy, and relative entropy
flux.

## Main definitions

- `PaperLib.CompressibleNavierStokes.KangVasseurLagrangianGlobalExistenceStatement`: the global
  Kang–Vasseur degenerate-viscosity Lagrangian regularity property across $\gamma > 1$,
  $0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$.

## Main results

Inside `namespace PaperLib.CompressibleNavierStokes`:

- `volume_pos_of_isGlobalSmoothLagrangianNSSolution`,
  `satisfiesBDNavierStokes_of_isGlobalSmoothLagrangianNSSolution`,
  `contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution`,
  `matchesHalfLineLp_two_bdEffectiveVelocity_of_isGlobalSmoothSolution`,
  `memLp_two_deriv_bdEffectiveVelocity_of_isGlobalSmoothSolution`:
  Bresch–Desjardins compact-slab reformulation, boundary smoothness, and $L^2$ gradient bounds.
- `satisfiesBDNavierStokes_of_kangVasseurGlobalExistence`,
  `hasGlobalSmoothSolutionAt_unit_visc_of_kangVasseurGlobalExistence`:
  specialization eliminators under `KangVasseurLagrangianGlobalExistenceStatement`.
- `integrable_relativeMechanicalEntropy_of_isGlobalSmoothSolution`,
  `memLp_two_relativeMechanicalEntropy_of_isGlobalSmoothSolution`,
  `integrable_relativeEntropyFlux_of_isGlobalSmoothSolution`,
  `exists_integral_relativeMechanicalEntropy_le_of_isGlobalSmoothSolution`:
  whole-line $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ relative-entropy integrability and uniform
  compact-slab bounds.
- `contDiff_one_relativeEntropyFlux_of_isGlobalSmoothSolution`,
  `integrable_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution`,
  `integral_mul_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution`,
  `integral_deriv_relativeEntropyFlux_eq_zero_of_isGlobalSmoothSolution`:
  $C^1$ regularity and boundary-free weighted integration by parts for the relative entropy flux.

## References

- A. V. Kazhikhov and V. V. Shelukhin, *Unique global solution with respect to time of
  initial-boundary value problems for one-dimensional equations of a viscous gas*, J. Appl. Math.
  Mech. **41** (1977), 273–282, `doi:10.1016/0021-8928(77)90011-9`.
- P.-L. Lions, *Mathematical Topics in Fluid Mechanics, Vol. 2: Compressible Models*, Oxford
  University Press, Oxford, 1998.
- E. Feireisl, *Dynamics of Viscous Compressible Fluids*, Oxford University Press, Oxford, 2003,
  `doi:10.1093/acprof:oso/9780198528388.001.0001`.
- D. Bresch and B. Desjardins, *Existence of global weak solutions for a 2D viscous shallow water
  equations and convergence to the quasi-geostrophic model*, Comm. Math. Phys. **238** (2003),
  211–223, `doi:10.1007/s00220-003-0859-8`.
- D. Bresch and B. Desjardins, *On the construction of approximate solutions for the 2D viscous
  shallow water model and for compressible Navier–Stokes models*, J. Math. Pures Appl. **86**
  (2006), 362–368, `doi:10.1016/j.matpur.2006.06.005`.
- A. Mellet and A. Vasseur, *On the barotropic compressible Navier–Stokes equations*, Comm. Partial
  Differential Equations **32** (2007), 431–452, `doi:10.1080/03605300600857079`.
- C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer-Verlag, Berlin,
  2009, `doi:10.1007/978-3-642-04048-1`.
-/

public section

namespace PaperLib.CompressibleNavierStokes

open _root_.CompressibleNavierStokes
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section BreschDesjardinsSlabReformulation

variable {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}

/-- Every global smooth positive Cauchy solution has strictly positive specific volume $v(p) > 0$
throughout $\overline{\mathbb{R}_+^2}$ (including at $t = 0$). -/
theorem volume_pos_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {p : ℝ × ℝ} (hp : p ∈ closedUpperHalfPlane) : 0 < v p := by
  have ht : 0 ≤ p.1 := mem_closedUpperHalfPlane_iff.mp hp
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 p.1 ht
  exact lt_of_lt_of_le hc_T (hbd p.1 ⟨ht, le_rfl⟩ p.2).1

/-- Bresch–Desjardins PDE reformulation of a global smooth Cauchy solution: when $\gamma \ne 0$
and $\alpha \ne 0$, $(v, \mathrm{bdEffectiveVelocity}\;\gamma\;\alpha\;\nu\;v\;u)$ solves the
Bresch–Desjardins Navier–Stokes system on $\mathbb{R}_+^2$. -/
theorem satisfiesBDNavierStokes_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) :
    SatisfiesBDNavierStokes γ α ν v (bdEffectiveVelocity γ α ν v u) :=
  (satisfiesLagrangianNavierStokes_iff_satisfiesBDNavierStokes hγ hα v u).mp
    ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.1

/-- Under hyperbolic spacetime rescaling $(\tau, y) = (t / \nu, x / \nu)$ ($\nu > 0$, $\gamma \ne
0$, $\alpha \ne 0$), $(\tau, y) \mapsto (v(\nu \tau, \nu y), h(\nu \tau, \nu y))$ solves the
unit-viscosity Bresch–Desjardins system at $(\gamma, \alpha, 1)$ on $\mathbb{R}_+^2$. -/
theorem satisfiesBDNavierStokes_rescale_unit_visc_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) (hν : 0 < ν) :
    SatisfiesBDNavierStokes γ α 1 (fun p ↦ v (ν * p.1, ν * p.2))
      (fun p ↦ bdEffectiveVelocity γ α ν v u (ν * p.1, ν * p.2)) :=
  (satisfiesBDNavierStokes_rescale_iff hν v (bdEffectiveVelocity γ α ν v u)).mp
    (satisfiesBDNavierStokes_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα)

/-- Pointwise formula $h(t, x) = u(t, x) - \nu \gamma v(t, x)^{-\alpha - 1} \partial_x v(t, x)$
for the Bresch–Desjardins effective velocity on $\overline{\mathbb{R}_+^2}$ ($\gamma \ne 0$,
$\alpha \ne 0$). -/
theorem bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {p : ℝ × ℝ} (hp : p ∈ closedUpperHalfPlane) :
    bdEffectiveVelocity γ α ν v u p =
      u p - ν * γ * v p ^ (-α - 1) * deriv (fun y ↦ v (p.1, y)) p.2 := by
  have ht : 0 ≤ p.1 := mem_closedUpperHalfPlane_iff.mp hp
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  exact bdEffectiveVelocity_eq_sub_rpow_deriv hγ hα u
    (Eventually.of_forall fun y ↦ volume_pos_of_isGlobalSmoothLagrangianNSSolution hsol
      (p := (p.1, y)) (mem_closedUpperHalfPlane_iff.mpr ht))
    ((contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).differentiable (by simp) p.2)

/-- Boundary smoothness: for $\gamma \ne 0$ and $\alpha \ne 0$, the Bresch–Desjardins effective
velocity of any global smooth Cauchy solution belongs to $C^\infty(\overline{\mathbb{R}_+^2})$. -/
theorem contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) :
    ContDiffOn ℝ ∞ (bdEffectiveVelocity γ α ν v u) closedUpperHalfPlane := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  have hfd : ContDiffOn ℝ ∞ (fun p ↦ fderivWithin ℝ v closedUpperHalfPlane p (0, 1))
      closedUpperHalfPlane :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hs.1.fderivWithin uniqueDiffOn_closedUpperHalfPlane (by simp))
  have hd_snd : ContDiffOn ℝ ∞ (fun p ↦ deriv (fun y ↦ v (p.1, y)) p.2) closedUpperHalfPlane := by
    refine hfd.congr fun p hp ↦ ?_
    have hd := (hs.1.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hslice : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hmem : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ closedUpperHalfPlane := Eventually.of_forall fun _ ↦
      mem_closedUpperHalfPlane_iff.mpr (mem_closedUpperHalfPlane_iff.mp hp)
    exact (HasFDerivWithinAt.comp_hasDerivAt p.2 hd hslice hmem).deriv
  have hv_rpow := contDiffOn_rpow_of_pos hs.1
    (fun _ hp ↦ volume_pos_of_isGlobalSmoothLagrangianNSSolution hsol hp) (-α - 1)
  exact (hs.2.1.sub ((contDiffOn_const.mul hv_rpow).mul hd_snd)).congr fun _ hp ↦
    bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα hp

/-- Initial trace of the Bresch–Desjardins effective velocity at $t = 0$ in pressure-power form:
$h(0, x) = u_0(x) + \nu (\gamma / \alpha) \partial_x((p_\gamma(v_0))^{\alpha / \gamma})(x)$. -/
theorem bdEffectiveVelocity_zero_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (x : ℝ) :
    bdEffectiveVelocity γ α ν v u (0, x) =
      u₀ x + ν * (γ / α) * deriv (fun y ↦ (polytropicPressure γ (v₀ y)) ^ (α / γ)) x := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  simp_rw [bdEffectiveVelocity_apply, hs.2.2.2.2.1 x, hs.2.2.2.1]

/-- Initial trace of the Bresch–Desjardins effective velocity at $t = 0$ in power-derivative form
for $\gamma \ne 0$ and $\alpha \ne 0$: $h(0, x) = u_0(x) - \nu \gamma v_0(x)^{-\alpha - 1}
v_0'(x)$. -/
theorem bdEffectiveVelocity_zero_eq_sub_rpow_deriv
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) (x : ℝ) :
    bdEffectiveVelocity γ α ν v u (0, x) =
      u₀ x - ν * γ * v₀ x ^ (-α - 1) * deriv v₀ x := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  rw [bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
    (mem_closedUpperHalfPlane_iff.mpr le_rfl), hs.2.2.2.2.1 x, hs.2.2.2.1 x,
    show (fun y ↦ v (0, y)) = v₀ from funext hs.2.2.2.1]

/-- Uniform pointwise amplitude bound $|h(t, x)| \le B_T$ on compact time slabs $[0, T] \times
\mathbb{R}$ ($T \ge 0$) when $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem exists_abs_bdEffectiveVelocity_le_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ B_T > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |bdEffectiveVelocity γ α ν v u (t, x)| ≤ B_T := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, C_T, _, hbd⟩ := hs.2.2.2.2.2.1 T hT
  obtain ⟨M_T1, hM_T1, hd1⟩ := hs.2.2.2.2.2.2.2 T hT 1 le_rfl
  let K := max (c_T ^ (-α - 1)) (C_T ^ (-α - 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hc_T _) (le_max_left _ _)
  refine ⟨C_T + |ν * γ| * K * M_T1, by positivity, fun t ht x ↦ ?_⟩
  rw [bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
    (mem_closedUpperHalfPlane_iff.mpr ht.1)]
  obtain ⟨hvc, hvC, huC⟩ := hbd t ht x
  obtain ⟨_, _, hdv_sup, _⟩ := hd1 t ht
  rw [sub_eq_add_neg, ← iteratedDeriv_one (f := fun y ↦ v (t, y))]
  refine (abs_add_le _ _).trans (add_le_add huC ?_)
  rw [abs_neg, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hc_T ⟨hvc, hvC⟩ (-α - 1))
    (abs_nonneg _)) (hdv_sup x) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hK_pos.le)

private lemma memLp_two_bdCorrection_slice
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x) 2 volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, C_T, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  obtain ⟨_, _, hd1⟩ := hs.2.2.2.2.2.2.2 t ht 1 le_rfl
  obtain ⟨hdv_2, _⟩ := hd1 t ⟨ht, le_rfl⟩
  let K := max (c_T ^ (-α - 1)) (C_T ^ (-α - 1))
  have hcd := contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
  have hcorr_cont : Continuous (fun x ↦ ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x) :=
    ((contDiff_snd_slice_closedUpperHalfPlane hs.2.1 ht).continuous.sub
      (contDiff_snd_slice_closedUpperHalfPlane hcd ht).continuous).congr fun x ↦ by
      rw [Pi.sub_apply, bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
        (mem_closedUpperHalfPlane_iff.mpr ht)]; ring
  refine (hdv_2.norm.const_mul (|ν * γ| * K)).mono' hcorr_cont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hvc, hvC, _⟩ := hbd t ⟨ht, le_rfl⟩ x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (ν * γ * v (t, x) ^ (-α - 1)), abs_mul (ν * γ),
    ← iteratedDeriv_one (f := fun y ↦ v (t, y))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hc_T ⟨hvc, hvC⟩ (-α - 1)) (abs_nonneg _))
    (abs_nonneg _)

/-- Uniform half-line $L^2$ end-state seminorm bound for the Bresch–Desjardins effective velocity
across $[0, T]$ ($T \ge 0$) when $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem exists_eLpNorm_bdEffectiveVelocity_sub_le_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ H_T > 0, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_minus) 2
          (volume.restrict (Set.Iic 0)) +
        eLpNorm (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_plus) 2
          (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal H_T := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, C_T, _, hbd⟩ := hs.2.2.2.2.2.1 T hT
  obtain ⟨M_T, hM_T, hl2⟩ := hs.2.2.2.2.2.2.1 T hT
  obtain ⟨M_T1, hM_T1, hd1⟩ := hs.2.2.2.2.2.2.2 T hT 1 le_rfl
  let K := max (c_T ^ (-α - 1)) (C_T ^ (-α - 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hc_T _) (le_max_left _ _)
  refine ⟨2 * (M_T + |ν * γ| * K * M_T1), by positivity, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, _, hu_ln, hu_rn⟩ := hl2 t ht
  obtain ⟨_, hdv_2n, _⟩ := hd1 t ht
  have hcorr_meas := (memLp_two_bdCorrection_slice hsol hγ hα ht.1).aestronglyMeasurable
  have hcorr_le : eLpNorm (fun x ↦ ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x)
      2 volume ≤ ENNReal.ofReal (|ν * γ| * K * M_T1) := by
    have hpt : ∀ᵐ x ∂volume, ‖ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x‖ ≤
        ‖((|ν * γ| * K) • iteratedDeriv 1 (fun y ↦ v (t, y))) x‖ :=
      Eventually.of_forall fun x ↦ by
        obtain ⟨hvc, hvC, _⟩ := hbd t ht x
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        rw [abs_mul (ν * γ * v (t, x) ^ (-α - 1)), abs_mul (ν * γ), abs_mul (|ν * γ| * K),
          abs_of_nonneg (mul_nonneg (abs_nonneg _) hK_pos.le),
          ← iteratedDeriv_one (f := fun y ↦ v (t, y))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_le_max_of_mem_Icc hc_T ⟨hvc, hvC⟩ (-α - 1)) (abs_nonneg _)) (abs_nonneg _)
    refine (eLpNorm_mono_ae hcorr_meas hpt).trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) hK_pos.le),
      ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hK_pos.le)]
    exact mul_le_mul' le_rfl hdv_2n
  have hsub_eq (u_end : ℝ) : (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_end) =
      (fun x ↦ u (t, x) - u_end) -
        fun x ↦ ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x := by
    ext x
    rw [Pi.sub_apply, bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
      (mem_closedUpperHalfPlane_iff.mpr ht.1)]; ring
  have hside (u_end : ℝ) (s : Set ℝ)
      (hu_n : eLpNorm (fun x ↦ u (t, x) - u_end) 2 (volume.restrict s) ≤ ENNReal.ofReal M_T) :
      eLpNorm (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_end) 2 (volume.restrict s) ≤
        ENNReal.ofReal (M_T + |ν * γ| * K * M_T1) := by
    rw [hsub_eq u_end, ENNReal.ofReal_add hM_T.le (by positivity)]
    exact (eLpNorm_sub_le one_le_two).trans
      (add_le_add hu_n ((eLpNorm_restrict_le _ 2 volume s).trans hcorr_le))
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hside u_minus (Set.Iic 0) hu_ln) (hside u_plus (Set.Ici 0) hu_rn)

private lemma memLp_bdEffectiveVelocity_sub_restrict
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t u_end : ℝ} (ht : 0 ≤ t) {s : Set ℝ}
    (hu_s : MemLp (fun x ↦ u (t, x) - u_end) 2 (volume.restrict s)) :
    MemLp (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_end) 2 (volume.restrict s) := by
  have heq : (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_end) =
      (fun x ↦ u (t, x) - u_end) -
        fun x ↦ ν * γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x := by
    ext x
    rw [Pi.sub_apply, bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
      (mem_closedUpperHalfPlane_iff.mpr ht)]; ring
  rw [heq]
  exact hu_s.sub ((memLp_two_bdCorrection_slice hsol hγ hα ht).restrict s)

/-- Left half-line $L^2((-\infty, 0])$ integrability of $h(t, \cdot) - u_-$ at every $t \ge 0$
when $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem memLp_bdEffectiveVelocity_sub_left_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_minus) 2
      (volume.restrict (Set.Iic 0)) := by
  obtain ⟨_, _, hl2⟩ :=
    ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2.2.2.2.1 t ht
  exact memLp_bdEffectiveVelocity_sub_restrict hsol hγ hα ht (hl2 t ⟨ht, le_rfl⟩).2.2.2.1.memLp_left

/-- Right half-line $L^2([0, \infty))$ integrability of $h(t, \cdot) - u_+$ at every $t \ge 0$
when $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem memLp_bdEffectiveVelocity_sub_right_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - u_plus) 2
      (volume.restrict (Set.Ici 0)) := by
  obtain ⟨_, _, hl2⟩ :=
    ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2.2.2.2.1 t ht
  exact memLp_bdEffectiveVelocity_sub_restrict hsol hγ hα ht
    (hl2 t ⟨ht, le_rfl⟩).2.2.2.1.memLp_right

/-- Half-line $L^2$ end-state membership $h(t, \cdot) \in \mathcal{E}_2(u_-, u_+)$ of the
Bresch–Desjardins effective velocity at every $t \ge 0$ when $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem matchesHalfLineLp_two_bdEffectiveVelocity_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x)) :=
  (matchesHalfLineLp_iff 2 u_minus u_plus _).mpr
    ⟨memLp_bdEffectiveVelocity_sub_left_of_isGlobalSmoothSolution hsol hγ hα ht,
      memLp_bdEffectiveVelocity_sub_right_of_isGlobalSmoothSolution hsol hγ hα ht⟩

/-- Whole-line $L^2(\mathbb{R})$ integrability of $\partial_x h(t, \cdot)$ at every $t \ge 0$ when
$\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem memLp_two_deriv_bdEffectiveVelocity_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (deriv (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x))) 2 volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, C_T, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  obtain ⟨M_T1, _, hd1⟩ := hs.2.2.2.2.2.2.2 t ht 1 le_rfl
  obtain ⟨_, _, hd2⟩ := hs.2.2.2.2.2.2.2 t ht 2 (by norm_num)
  obtain ⟨hdv1_2, _, hdv1_sup, hdu1_2, _⟩ := hd1 t ⟨ht, le_rfl⟩
  obtain ⟨hdv2_2, _⟩ := hd2 t ⟨ht, le_rfl⟩
  have hv_cd := contDiff_snd_slice_closedUpperHalfPlane hs.1 ht
  have hu_cd := contDiff_snd_slice_closedUpperHalfPlane hs.2.1 ht
  have hh_cd := contDiff_snd_slice_closedUpperHalfPlane
    (contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα) ht
  have hdh_cont : Continuous (deriv (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x))) :=
    (contDiff_infty_iff_deriv.mp hh_cd).2.continuous
  have hd_eq : ∀ x : ℝ, deriv (fun y ↦ bdEffectiveVelocity γ α ν v u (t, y)) x =
      iteratedDeriv 1 (fun y ↦ u (t, y)) x -
        ν * γ * ((-α - 1) * v (t, x) ^ (-α - 2) * (iteratedDeriv 1 (fun y ↦ v (t, y)) x) ^ 2 +
          v (t, x) ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x) := fun x ↦ by
    have hfun : (fun y ↦ bdEffectiveVelocity γ α ν v u (t, y)) = fun y ↦
        u (t, y) - ν * γ * (v (t, y) ^ (-α - 1) * iteratedDeriv 1 (fun z ↦ v (t, z)) y) := by
      ext y
      rw [bdEffectiveVelocity_eq_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα
        (mem_closedUpperHalfPlane_iff.mpr ht), iteratedDeriv_one]; ring
    have hv_pos : 0 < v (t, x) := lt_of_lt_of_le hc_T (hbd t ⟨ht, le_rfl⟩ x).1
    have hlt1 : ((1 : ℕ) : ℕ∞ω) < (∞ : ℕ∞ω) := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1)
    have hv_diff : DifferentiableAt ℝ (fun y ↦ v (t, y)) x := hv_cd.differentiable (by simp) x
    have hu_diff : DifferentiableAt ℝ (fun y ↦ u (t, y)) x := hu_cd.differentiable (by simp) x
    have hr_pt := Real.hasDerivAt_rpow_const (x := v (t, x)) (p := -α - 1) (Or.inl hv_pos.ne')
    have hr_comp := hr_pt.comp x hv_diff.hasDerivAt
    have hr_diff : DifferentiableAt ℝ (fun y ↦ v (t, y) ^ (-α - 1)) x := hr_comp.differentiableAt
    have hr_d : deriv (fun y ↦ v (t, y) ^ (-α - 1)) x =
        (-α - 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 1 (fun z ↦ v (t, z)) x := by
      have hd_raw : deriv (fun y ↦ v (t, y) ^ (-α - 1)) x =
          (-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x := hr_comp.deriv
      rw [hd_raw, show (-α - 1 - 1 : ℝ) = -α - 2 by ring, ← iteratedDeriv_one]
    have hd1_diff : DifferentiableAt ℝ (iteratedDeriv 1 (fun z ↦ v (t, z))) x :=
      hv_cd.differentiable_iteratedDeriv 1 hlt1 x
    rw [hfun, deriv_fun_sub hu_diff ((hr_diff.fun_mul hd1_diff).const_mul (ν * γ)),
      deriv_const_mul (ν * γ) (hr_diff.fun_mul hd1_diff), deriv_fun_mul hr_diff hd1_diff,
      hr_d, ← iteratedDeriv_succ, ← iteratedDeriv_one (f := fun y ↦ u (t, y))]; ring
  let K₁ := max (c_T ^ (-α - 1)) (C_T ^ (-α - 1))
  let K₂ := max (c_T ^ (-α - 2)) (C_T ^ (-α - 2))
  have hdom : MemLp (fun x ↦ |iteratedDeriv 1 (fun y ↦ u (t, y)) x| +
      |ν * γ| * (|-α - 1| * K₂ * M_T1 * |iteratedDeriv 1 (fun y ↦ v (t, y)) x| +
        K₁ * |iteratedDeriv 2 (fun y ↦ v (t, y)) x|)) 2 volume :=
    hdu1_2.norm.add (((hdv1_2.norm.const_mul (|-α - 1| * K₂ * M_T1)).add
      (hdv2_2.norm.const_mul K₁)).const_mul |ν * γ|)
  refine hdom.mono' hdh_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hvc, hvC, _⟩ := hbd t ⟨ht, le_rfl⟩ x
  rw [Real.norm_eq_abs, hd_eq x, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul (ν * γ)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_pow, sq, mul_assoc (|-α - 1| * K₂)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hc_T ⟨hvc, hvC⟩ (-α - 2))
      (abs_nonneg _)) (mul_le_mul_of_nonneg_right (hdv1_sup x) (abs_nonneg _))
      (by positivity) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Icc hc_T ⟨hvc, hvC⟩ (-α - 1))
      (abs_nonneg _)

end BreschDesjardinsSlabReformulation

section KangVasseurGlobalExistence

/-- Global Kang–Vasseur degenerate-viscosity Lagrangian regularity property: for all exponents
$\gamma > 1$ and $0 < \alpha \le \gamma \le \alpha + 1$ and every viscosity $\nu > 0$,
parameterized global Lagrangian regularity (`LagrangianNSGlobalRegularityAt γ α ν`) holds. -/
def KangVasseurLagrangianGlobalExistenceStatement : Prop :=
  ∀ (γ α ν : ℝ), 1 < γ → 0 < α → α ≤ γ → γ ≤ α + 1 → 0 < ν → LagrangianNSGlobalRegularityAt γ α ν

/-- Definitional equality for `KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem kangVasseurLagrangianGlobalExistenceStatement_def :
    KangVasseurLagrangianGlobalExistenceStatement =
      ∀ (γ α ν : ℝ), 1 < γ → 0 < α → α ≤ γ → γ ≤ α + 1 → 0 < ν →
        LagrangianNSGlobalRegularityAt γ α ν := by
  rfl

/-- Logical equivalence unfolding `KangVasseurLagrangianGlobalExistenceStatement` into
parameterized global Lagrangian regularity across all $\gamma > 1$,
$0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$. -/
@[grind =]
theorem kangVasseurLagrangianGlobalExistenceStatement_iff :
    KangVasseurLagrangianGlobalExistenceStatement ↔
      ∀ (γ α ν : ℝ), 1 < γ → 0 < α → α ≤ γ → γ ≤ α + 1 → 0 < ν →
        LagrangianNSGlobalRegularityAt γ α ν := by
  rfl

variable {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}

/-- Specialization of `KangVasseurLagrangianGlobalExistenceStatement` to fixed parameters
$\gamma > 1$, $0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$. -/
theorem KangVasseurLagrangianGlobalExistenceStatement.lagrangianNSGlobalRegularityAt
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ α ν :=
  kangVasseurLagrangianGlobalExistenceStatement_iff.mp hKV γ α ν hγ hα hαγ hγα hν

/-- Unit-viscosity ($\nu = 1$) specialization of `KangVasseurLagrangianGlobalExistenceStatement`
for $\gamma > 1$ and $0 < \alpha \le \gamma \le \alpha + 1$. -/
theorem KangVasseurLagrangianGlobalExistenceStatement.lagrangianNSGlobalRegularityAt_one
    (hKV : KangVasseurLagrangianGlobalExistenceStatement) (hγ : 1 < γ) (hα : 0 < α)
    (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) : LagrangianNSGlobalRegularityAt γ α 1 :=
  hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα zero_lt_one

/-- Direct Cauchy solvability under `KangVasseurLagrangianGlobalExistenceStatement` for any
admissible initial pair $(v_0, u_0)$ in the regime $\gamma > 1$,
$0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$. -/
theorem KangVasseurLagrangianGlobalExistenceStatement.hasGlobalSmoothSolutionAt
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ :=
  (lagrangianNSGlobalRegularityAt_iff γ α ν).mp
    (hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν) v_minus u_minus v_plus u_plus v₀ u₀ hadm

/-- Direct existential global smooth Cauchy solution extraction under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem KangVasseurLagrangianGlobalExistenceStatement.exists_solution
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  (hasGlobalSmoothLagrangianNSSolutionAt_iff γ α ν v_minus u_minus v_plus u_plus v₀ u₀).mp
    (hKV.hasGlobalSmoothSolutionAt hγ hα hαγ hγα hν hadm)

/-- Conditional Bresch–Desjardins solution extraction under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem satisfiesBDNavierStokes_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    SatisfiesBDNavierStokes γ α ν
      ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
      (bdEffectiveVelocity γ α ν
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm)) :=
  satisfiesBDNavierStokes_of_isGlobalSmoothLagrangianNSSolution
    ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).isGlobalSmooth_volumeOf_velocityOf hadm)
    (zero_lt_one.trans hγ).ne' hα.ne'

/-- Conditional unit-viscosity ($\nu = 1$) Cauchy solvability under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem hasGlobalSmoothSolutionAt_unit_visc_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement) (hγ : 1 < γ) (hα : 0 < α)
    (hαγ : α ≤ γ) (hγα : γ ≤ α + 1)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α 1 v_minus u_minus v_plus u_plus v₀ u₀ :=
  hKV.hasGlobalSmoothSolutionAt hγ hα hαγ hγα zero_lt_one hadm

end KangVasseurGlobalExistence

section RelativeEntropyIntegrabilityAndSlabBounds

variable {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}

private lemma memLp_two_of_nonneg_of_le_mul_sq {f g : ℝ → ℝ} {C B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume) (hC : 0 ≤ C)
    (hnonneg : ∀ x : ℝ, 0 ≤ f x) (hle : ∀ x : ℝ, f x ≤ C * g x ^ 2)
    (hgb : ∀ x : ℝ, |g x| ≤ B) : MemLp f 2 volume := by
  refine (hg.norm.const_mul (C * B)).mono' hf_meas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x), Real.norm_eq_abs]
  have hsq : g x ^ 2 ≤ B * |g x| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hgb x) (abs_nonneg _)
  linarith [hle x, mul_le_mul_of_nonneg_left hsq hC]

private lemma aestronglyMeasurable_relativePotential_slice (β : ℝ) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hfg_lp : MemLp (fun x ↦ f x - g x) 2 volume) :
    AEStronglyMeasurable (fun x ↦ relativePotential β (f x) (g x)) volume := by
  have hg_am : AEMeasurable g volume := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hf_cont.aemeasurable.sub hfg_lp.aemeasurable
  simp_rw [relativePotential_apply]
  exact ((((hf_cont.aemeasurable.pow_const (1 - β)).div_const (β - 1)).sub
    ((hg_am.pow_const (1 - β)).div_const (β - 1))).add
    ((hg_am.pow_const (-β)).mul hfg_lp.aemeasurable)).aestronglyMeasurable

/-- Whole-line $L^2(\mathbb{R})$ integrability of $v(t, \cdot) - v_{\mathrm{ref}}$ whenever
$v_{\mathrm{ref}} \in \mathcal{E}_2(v_-, v_+)$. -/
theorem memLp_two_volume_sub_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    MemLp (fun x ↦ v (t, x) - v_ref x) 2 volume := by
  obtain ⟨_, _, hl2⟩ :=
    ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2.2.2.2.1 t ht
  exact memLp_sub_of_matchesHalfLineLp (hl2 t ⟨ht, le_rfl⟩).1 hv_ref

/-- Whole-line $L^2(\mathbb{R})$ integrability of $h(t, \cdot) - h_{\mathrm{ref}}$ whenever
$\gamma \ne 0$, $\alpha \ne 0$, and $h_{\mathrm{ref}} \in \mathcal{E}_2(u_-, u_+)$. -/
theorem memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {h_ref : ℝ → ℝ}
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    MemLp (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - h_ref x) 2 volume :=
  memLp_sub_of_matchesHalfLineLp
    (matchesHalfLineLp_two_bdEffectiveVelocity_of_isGlobalSmoothSolution hsol hγ hα ht) hh_ref

private lemma integrable_relativePotential_exp_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {β : ℝ} (hβ : 1 < β) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    Integrable (fun x ↦ relativePotential β (v (t, x)) (v_ref x)) volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  have ha : 0 < min c_T c_ref := lt_min hc_T hc_ref
  have hv_lp := memLp_two_volume_sub_of_isGlobalSmoothLagrangianNSSolution hsol ht hv_ref
  refine (hv_lp.integrable_sq.const_mul ((1 / 2 : ℝ) * β * min c_T c_ref ^ (-β - 1))).mono'
    (aestronglyMeasurable_relativePotential_slice β
      (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).continuous hv_lp)
    (Eventually.of_forall fun x ↦ ?_)
  have hvx : min c_T c_ref ≤ v (t, x) := (min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1
  have hvrx : min c_T c_ref ≤ v_ref x := (min_le_right _ _).trans (hv_low x)
  rw [Real.norm_eq_abs, abs_of_nonneg (relativePotential_nonneg hβ (ha.trans_le hvx)
    (ha.trans_le hvrx))]
  exact relativePotential_le_quadratic_of_ge hβ ha hvx hvrx

private lemma memLp_two_relativePotential_exp_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {β : ℝ} (hβ : 1 < β) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref C_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_high : ∀ x : ℝ, v_ref x ≤ C_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    MemLp (fun x ↦ relativePotential β (v (t, x)) (v_ref x)) 2 volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, C_T, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  have ha : 0 < min c_T c_ref := lt_min hc_T hc_ref
  have hv_lp := memLp_two_volume_sub_of_isGlobalSmoothLagrangianNSSolution hsol ht hv_ref
  exact memLp_two_of_nonneg_of_le_mul_sq (B := 2 * max C_T C_ref)
    (aestronglyMeasurable_relativePotential_slice β
      (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).continuous hv_lp) hv_lp
    (mul_nonneg (mul_nonneg (by norm_num) (zero_lt_one.trans hβ).le) (Real.rpow_pos_of_pos ha _).le)
    (fun x ↦ relativePotential_nonneg hβ
      (lt_of_lt_of_le ha ((min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1))
      (lt_of_lt_of_le ha ((min_le_right _ _).trans (hv_low x))))
    (fun x ↦ relativePotential_le_quadratic_of_ge hβ ha
      ((min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1) ((min_le_right _ _).trans (hv_low x)))
    (fun x ↦ (abs_sub _ _).trans (by
      rw [abs_of_pos (lt_of_lt_of_le ha ((min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1)),
        abs_of_pos (lt_of_lt_of_le ha ((min_le_right _ _).trans (hv_low x)))]
      linarith [(hbd t ⟨ht, le_rfl⟩ x).2.1.trans (le_max_left C_T C_ref),
        (hv_high x).trans (le_max_right C_T C_ref)]))

/-- Spatial $L^1(\mathbb{R})$ integrability of the Bregman relative potential
$Q_\gamma(v(t, \cdot) \mid v_{\mathrm{ref}})$ at every $t \ge 0$ when $\gamma > 1$,
$v_{\mathrm{ref}} \ge c_{\mathrm{ref}} > 0$, and $v_{\mathrm{ref}} \in \mathcal{E}_2(v_-, v_+)$. -/
theorem integrable_relativePotential_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 1 < γ) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    Integrable (fun x ↦ relativePotential γ (v (t, x)) (v_ref x)) volume :=
  integrable_relativePotential_exp_of_isGlobalSmoothSolution hsol hγ ht hc_ref hv_low hv_ref

/-- Spatial $L^2(\mathbb{R})$ integrability of the Bregman relative potential
$Q_\gamma(v(t, \cdot) \mid v_{\mathrm{ref}})$ at every $t \ge 0$ when $\gamma > 1$,
$0 < c_{\mathrm{ref}} \le v_{\mathrm{ref}} \le C_{\mathrm{ref}}$, and
$v_{\mathrm{ref}} \in \mathcal{E}_2(v_-, v_+)$. -/
theorem memLp_two_relativePotential_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 1 < γ) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref C_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_high : ∀ x : ℝ, v_ref x ≤ C_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    MemLp (fun x ↦ relativePotential γ (v (t, x)) (v_ref x)) 2 volume :=
  memLp_two_relativePotential_exp_of_isGlobalSmoothSolution hsol hγ ht hc_ref hv_low hv_high hv_ref

/-- Spatial $L^1(\mathbb{R})$ integrability of the Bregman relative pressure
$p_\gamma(v(t, \cdot) \mid v_{\mathrm{ref}})$ at every $t \ge 0$ when $\gamma > 0$,
$v_{\mathrm{ref}} \ge c_{\mathrm{ref}} > 0$, and $v_{\mathrm{ref}} \in \mathcal{E}_2(v_-, v_+)$. -/
theorem integrable_relativePressure_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    Integrable (fun x ↦ relativePressure γ (v (t, x)) (v_ref x)) volume := by
  simpa only [relativePressure_eq_mul_relativePotential_add_one hγ.ne'] using
    (integrable_relativePotential_exp_of_isGlobalSmoothSolution hsol (lt_add_of_pos_left 1 hγ) ht
      hc_ref hv_low hv_ref).const_mul γ

/-- Spatial $L^2(\mathbb{R})$ integrability of the Bregman relative pressure
$p_\gamma(v(t, \cdot) \mid v_{\mathrm{ref}})$ at every $t \ge 0$ when $\gamma > 0$,
$0 < c_{\mathrm{ref}} \le v_{\mathrm{ref}} \le C_{\mathrm{ref}}$, and
$v_{\mathrm{ref}} \in \mathcal{E}_2(v_-, v_+)$. -/
theorem memLp_two_relativePressure_of_isGlobalSmoothLagrangianNSSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref C_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_high : ∀ x : ℝ, v_ref x ≤ C_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    MemLp (fun x ↦ relativePressure γ (v (t, x)) (v_ref x)) 2 volume := by
  simpa only [relativePressure_eq_mul_relativePotential_add_one hγ.ne'] using
    (memLp_two_relativePotential_exp_of_isGlobalSmoothSolution hsol (lt_add_of_pos_left 1 hγ) ht
      hc_ref hv_low hv_high hv_ref).const_mul γ

/-- Spatial $L^1(\mathbb{R})$ integrability of the Bresch–Desjardins relative mechanical entropy
$\eta_\gamma((v(t, \cdot), h(t, \cdot)) \mid (v_{\mathrm{ref}}, h_{\mathrm{ref}}))$ at every
$t \ge 0$ for $\gamma > 1$ and $\alpha \ne 0$. -/
theorem integrable_relativeMechanicalEntropy_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 1 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    Integrable (fun x ↦ relativeMechanicalEntropy γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x)) volume := by
  have hh_lp := memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution hsol
    (zero_lt_one.trans hγ).ne' hα ht hh_ref
  have hQ_int := integrable_relativePotential_of_isGlobalSmoothLagrangianNSSolution hsol hγ ht
    hc_ref hv_low hv_ref
  simpa only [relativeMechanicalEntropy_apply, Pi.add_def] using
    (hh_lp.integrable_sq.const_mul (1 / 2)).add hQ_int

/-- Spatial $L^2(\mathbb{R})$ integrability of the Bresch–Desjardins relative mechanical entropy
$\eta_\gamma((v(t, \cdot), h(t, \cdot)) \mid (v_{\mathrm{ref}}, h_{\mathrm{ref}}))$ at every
$t \ge 0$ for $\gamma > 1$ and $\alpha \ne 0$. -/
theorem memLp_two_relativeMechanicalEntropy_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 1 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref C_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_high : ∀ x : ℝ, v_ref x ≤ C_ref) (hh_bdd : ∀ x : ℝ, |h_ref x| ≤ C_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    MemLp (fun x ↦ relativeMechanicalEntropy γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x)) 2 volume := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  obtain ⟨B_T, _, hh_sup⟩ :=
    exists_abs_bdEffectiveVelocity_le_of_isGlobalSmoothSolution hsol hγ0 hα ht
  have hh_lp := memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution hsol hγ0 hα ht hh_ref
  have hkin_lp : MemLp (fun x ↦ (1 / 2 : ℝ) *
      (bdEffectiveVelocity γ α ν v u (t, x) - h_ref x) ^ 2) 2 volume :=
    memLp_two_of_nonneg_of_le_mul_sq (B := B_T + C_ref)
      ((hh_lp.aestronglyMeasurable.pow 2).const_mul (1 / 2)) hh_lp (by norm_num)
      (fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (fun _ ↦ le_rfl)
      (fun x ↦ (abs_sub _ _).trans (add_le_add (hh_sup t ⟨ht, le_rfl⟩ x) (hh_bdd x)))
  have hQ_lp := memLp_two_relativePotential_of_isGlobalSmoothLagrangianNSSolution hsol hγ ht
    hc_ref hv_low hv_high hv_ref
  simpa only [relativeMechanicalEntropy_apply, Pi.add_def] using hkin_lp.add hQ_lp

private lemma memLp_two_polytropicPressure_sub_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref) :
    MemLp (fun x ↦ polytropicPressure γ (v (t, x)) - polytropicPressure γ (v_ref x)) 2 volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  have hv_lp := memLp_two_volume_sub_of_isGlobalSmoothLagrangianNSSolution hsol ht hv_ref
  have hv_cont := (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).continuous
  have hg_am : AEMeasurable v_ref volume := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hv_cont.aemeasurable.sub hv_lp.aemeasurable
  have hp_meas : AEStronglyMeasurable
      (fun x ↦ polytropicPressure γ (v (t, x)) - polytropicPressure γ (v_ref x)) volume := by
    simp_rw [polytropicPressure_apply]
    exact ((hv_cont.aemeasurable.pow_const (-γ)).sub (hg_am.pow_const (-γ))).aestronglyMeasurable
  exact (hv_lp.norm.const_mul (γ * min c_T c_ref ^ (-γ - 1))).mono' hp_meas
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_polytropicPressure_sub_le_of_ge hγ (lt_min hc_T hc_ref)
        ((min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1) ((min_le_right _ _).trans (hv_low x)))

/-- Spatial $L^1(\mathbb{R})$ integrability of the relative entropy flux
$G_\gamma((v(t, \cdot), h(t, \cdot)); (v_{\mathrm{ref}}, h_{\mathrm{ref}}))$ at every $t \ge 0$
for $\gamma > 0$ and $\alpha \ne 0$. -/
theorem integrable_relativeEntropyFlux_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    Integrable (fun x ↦ relativeEntropyFlux γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x)) volume := by
  simp_rw [relativeEntropyFlux_apply]
  exact (memLp_two_polytropicPressure_sub_of_isGlobalSmoothSolution hsol hγ ht hc_ref hv_low
    hv_ref).integrable_mul
    (memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution hsol hγ.ne' hα ht hh_ref)

/-- Uniform compact-slab bound $\int_{\mathbb{R}} \eta_\gamma((v(t, x), h(t, x)) \mid
(v_{\mathrm{ref}}(t, x), h_{\mathrm{ref}}(t, x))) \, dx \le E_T$ across $t \in [0, T]$ ($T \ge 0$)
for $\gamma > 1$ and $\alpha \ne 0$. -/
theorem exists_integral_relativeMechanicalEntropy_le_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 1 < γ) (hα : α ≠ 0) {T : ℝ} (hT : 0 ≤ T) {v_ref h_ref : ℝ × ℝ → ℝ}
    {c_ref M_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, c_ref ≤ v_ref (t, x))
    (hv_ref : ∀ t ∈ Set.Icc 0 T, MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v_ref (t, x)))
    (hv_ln : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ v_ref (t, x) - v_minus) 2
      (volume.restrict (Set.Iic 0)) ≤ ENNReal.ofReal M_ref)
    (hv_rn : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ v_ref (t, x) - v_plus) 2
      (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal M_ref)
    (hh_ref : ∀ t ∈ Set.Icc 0 T, MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ h_ref (t, x)))
    (hh_ln : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ h_ref (t, x) - u_minus) 2
      (volume.restrict (Set.Iic 0)) ≤ ENNReal.ofReal M_ref)
    (hh_rn : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ h_ref (t, x) - u_plus) 2
      (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal M_ref) :
    ∃ E_T > 0, ∀ t ∈ Set.Icc 0 T,
      (∫ x : ℝ, relativeMechanicalEntropy γ (v (t, x))
        (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref (t, x)) (h_ref (t, x))) ≤ E_T := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 T hT
  obtain ⟨M_T, hM_T, hl2⟩ := hs.2.2.2.2.2.2.1 T hT
  obtain ⟨H_T, hH_T, hh_l2⟩ :=
    exists_eLpNorm_bdEffectiveVelocity_sub_le_of_isGlobalSmoothSolution hsol hγ0.ne' hα hT
  let a := min c_T c_ref
  have ha : 0 < a := lt_min hc_T hc_ref
  let K_Q := (1 / 2 : ℝ) * γ * a ^ (-γ - 1)
  have hKQ : 0 < K_Q := mul_pos (mul_pos (by norm_num) hγ0) (Real.rpow_pos_of_pos ha _)
  let M := max M_ref 0
  have hM : 0 ≤ M := le_max_right M_ref 0
  have hM_le : ENNReal.ofReal M_ref ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (le_max_left M_ref 0)
  let V_max := 2 * M_T + 2 * M
  let H_max := H_T + 2 * M
  have hV_nonneg : 0 ≤ V_max :=
    add_nonneg (mul_nonneg zero_le_two hM_T.le) (mul_nonneg zero_le_two hM)
  have hH_nonneg : 0 ≤ H_max := add_nonneg hH_T.le (mul_nonneg zero_le_two hM)
  refine ⟨(1 / 2 : ℝ) * H_max ^ 2 + K_Q * V_max ^ 2 + 1, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨_, hsol_vln, hsol_vrn, _⟩ := hl2 t ht
  have hv_lp := memLp_two_volume_sub_of_isGlobalSmoothLagrangianNSSolution hsol ht.1 (hv_ref t ht)
  have hh_lp := memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution hsol hγ0.ne' hα ht.1
    (hh_ref t ht)
  have hv_sum : eLpNorm (fun x ↦ v (t, x) - v_minus) 2 (volume.restrict (Set.Iic 0)) +
      eLpNorm (fun x ↦ v (t, x) - v_plus) 2 (volume.restrict (Set.Ici 0)) ≤
      ENNReal.ofReal (2 * M_T) := by
    rw [two_mul, ENNReal.ofReal_add hM_T.le hM_T.le]; exact add_le_add hsol_vln hsol_vrn
  have hv_eLp := eLpNorm_two_sub_le_of_halfLine_bounds (mul_nonneg zero_le_two hM_T.le) hM
    hv_sum ((hv_ln t ht).trans hM_le) ((hv_rn t ht).trans hM_le)
  have hh_eLp := eLpNorm_two_sub_le_of_halfLine_bounds hH_T.le hM
    (hh_l2 t ht) ((hh_ln t ht).trans hM_le) ((hh_rn t ht).trans hM_le)
  have hpt : ∀ x : ℝ, relativeMechanicalEntropy γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref (t, x)) (h_ref (t, x)) ≤
      (1 / 2 : ℝ) * (bdEffectiveVelocity γ α ν v u (t, x) - h_ref (t, x)) ^ 2 +
        K_Q * (v (t, x) - v_ref (t, x)) ^ 2 := fun x ↦ by
    rw [relativeMechanicalEntropy_apply]
    exact add_le_add le_rfl (relativePotential_le_quadratic_of_ge hγ ha
      ((min_le_left _ _).trans (hbd t ht x).1) ((min_le_right _ _).trans (hv_low t ht x)))
  have hint_ent := integrable_relativeMechanicalEntropy_of_isGlobalSmoothSolution hsol hγ hα ht.1
    hc_ref (hv_low t ht) (hv_ref t ht) (hh_ref t ht)
  have hint_dom : Integrable (fun x ↦ (1 / 2 : ℝ) *
      (bdEffectiveVelocity γ α ν v u (t, x) - h_ref (t, x)) ^ 2 +
        K_Q * (v (t, x) - v_ref (t, x)) ^ 2) volume :=
    (hh_lp.integrable_sq.const_mul (1 / 2)).add (hv_lp.integrable_sq.const_mul K_Q)
  have hle_int := integral_mono hint_ent hint_dom hpt
  rw [integral_add (hh_lp.integrable_sq.const_mul (1 / 2)) (hv_lp.integrable_sq.const_mul K_Q),
    integral_const_mul, integral_const_mul] at hle_int
  have hkin_b := integral_sq_le_of_eLpNorm_two_le hh_lp hH_nonneg hh_eLp
  have hv_b := integral_sq_le_of_eLpNorm_two_le hv_lp hV_nonneg hv_eLp
  linarith [mul_le_mul_of_nonneg_left hkin_b (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_le_mul_of_nonneg_left hv_b hKQ.le]

/-- Conditional spatial $L^1(\mathbb{R})$ relative-entropy integrability under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem integrable_relativeMechanicalEntropy_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) {t : ℝ}
    (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    Integrable (fun x ↦ relativeMechanicalEntropy γ
      ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm (t, x))
      (bdEffectiveVelocity γ α ν
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm) (t, x))
      (v_ref x) (h_ref x)) volume :=
  integrable_relativeMechanicalEntropy_of_isGlobalSmoothSolution
    ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).isGlobalSmooth_volumeOf_velocityOf hadm)
    hγ hα.ne' ht hc_ref hv_low hv_ref hh_ref

/-- Conditional spatial $L^2(\mathbb{R})$ relative-entropy integrability under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem memLp_two_relativeMechanicalEntropy_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) {t : ℝ}
    (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref C_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_high : ∀ x : ℝ, v_ref x ≤ C_ref)
    (hh_bdd : ∀ x : ℝ, |h_ref x| ≤ C_ref) (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref) :
    MemLp (fun x ↦ relativeMechanicalEntropy γ
      ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm (t, x))
      (bdEffectiveVelocity γ α ν
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm) (t, x))
      (v_ref x) (h_ref x)) 2 volume :=
  memLp_two_relativeMechanicalEntropy_of_isGlobalSmoothSolution
    ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).isGlobalSmooth_volumeOf_velocityOf hadm)
    hγ hα.ne' ht hc_ref hv_low hv_high hh_bdd hv_ref hh_ref

/-- Conditional uniform compact-slab relative-entropy bound across $[0, T]$ under
`KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem exists_integral_relativeMechanicalEntropy_le_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) {T : ℝ}
    (hT : 0 ≤ T) {v_ref h_ref : ℝ × ℝ → ℝ} {c_ref M_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, c_ref ≤ v_ref (t, x))
    (hv_ref : ∀ t ∈ Set.Icc 0 T, MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v_ref (t, x)))
    (hv_ln : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ v_ref (t, x) - v_minus) 2
      (volume.restrict (Set.Iic 0)) ≤ ENNReal.ofReal M_ref)
    (hv_rn : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ v_ref (t, x) - v_plus) 2
      (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal M_ref)
    (hh_ref : ∀ t ∈ Set.Icc 0 T, MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ h_ref (t, x)))
    (hh_ln : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ h_ref (t, x) - u_minus) 2
      (volume.restrict (Set.Iic 0)) ≤ ENNReal.ofReal M_ref)
    (hh_rn : ∀ t ∈ Set.Icc 0 T, eLpNorm (fun x ↦ h_ref (t, x) - u_plus) 2
      (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal M_ref) :
    ∃ E_T > 0, ∀ t ∈ Set.Icc 0 T,
      (∫ x : ℝ, relativeMechanicalEntropy γ
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm (t, x))
        (bdEffectiveVelocity γ α ν
          ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
          ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm) (t, x))
        (v_ref (t, x)) (h_ref (t, x))) ≤ E_T :=
  exists_integral_relativeMechanicalEntropy_le_of_isGlobalSmoothSolution
    ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).isGlobalSmooth_volumeOf_velocityOf hadm)
    hγ hα.ne' hT hc_ref hv_low hv_ref hv_ln hv_rn hh_ref hh_ln hh_rn

end RelativeEntropyIntegrabilityAndSlabBounds

section CompactSlabFluxIntegrationByParts

variable {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}

private lemma contDiff_one_polytropicPressure_sub_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {t : ℝ} (ht : 0 ≤ t) {v_ref : ℝ → ℝ} {c_ref : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_cd : ContDiff ℝ 1 v_ref) :
    ContDiff ℝ 1 (fun x ↦ polytropicPressure γ (v (t, x)) - polytropicPressure γ (v_ref x)) := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  have hle1 : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1))
  have hv_c1 := (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).of_le hle1
  exact ((contDiffOn_polytropicPressure γ).comp_contDiff hv_c1
    fun x ↦ lt_of_lt_of_le hc_T (hbd t ⟨ht, le_rfl⟩ x).1).sub
    ((contDiffOn_polytropicPressure γ).comp_contDiff hv_cd fun x ↦ lt_of_lt_of_le hc_ref (hv_low x))

/-- Spatial $C^1(\mathbb{R})$ regularity of the relative entropy flux slice
$x \mapsto G_\gamma((v(t, x), h(t, x)); (v_{\mathrm{ref}}(x), h_{\mathrm{ref}}(x)))$ at $t \ge 0$
when $\gamma \ne 0$, $\alpha \ne 0$, $v_{\mathrm{ref}} \ge c_{\mathrm{ref}} > 0$, and
$v_{\mathrm{ref}}, h_{\mathrm{ref}} \in C^1(\mathbb{R})$. -/
theorem contDiff_one_relativeEntropyFlux_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : γ ≠ 0) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_cd : ContDiff ℝ 1 v_ref) (hh_cd : ContDiff ℝ 1 h_ref) :
    ContDiff ℝ 1 (fun x ↦ relativeEntropyFlux γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x)) := by
  have hle1 : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1))
  have hh_t_cd := contDiff_snd_slice_closedUpperHalfPlane
    (contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution hsol hγ hα) ht
  simp_rw [relativeEntropyFlux_apply]
  exact (contDiff_one_polytropicPressure_sub_of_isGlobalSmoothSolution hsol ht hc_ref hv_low
    hv_cd).mul ((hh_t_cd.of_le hle1).sub hh_cd)

/-- Whole-line $L^1(\mathbb{R})$ integrability of $\partial_x G_\gamma((v(t, \cdot), h(t, \cdot));
(v_{\mathrm{ref}}, h_{\mathrm{ref}}))$ at every $t \ge 0$ for $\gamma > 0$, $\alpha \ne 0$, and
$C^1$ reference profiles with $v_{\mathrm{ref}}', h_{\mathrm{ref}}' \in L^2(\mathbb{R})$. -/
theorem integrable_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_cd : ContDiff ℝ 1 v_ref) (hh_cd : ContDiff ℝ 1 h_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref)
    (hdv_ref : MemLp (deriv v_ref) 2 volume) (hdh_ref : MemLp (deriv h_ref) 2 volume) :
    Integrable (deriv (fun x ↦ relativeEntropyFlux γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x))) volume := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 t ht
  obtain ⟨_, _, hd1⟩ := hs.2.2.2.2.2.2.2 t ht 1 le_rfl
  obtain ⟨hdv1_2, _⟩ := hd1 t ⟨ht, le_rfl⟩
  have hh_lp := memLp_two_bdEffectiveVelocity_sub_of_isGlobalSmoothSolution hsol hγ.ne' hα ht hh_ref
  have hdh_lp := memLp_two_deriv_bdEffectiveVelocity_of_isGlobalSmoothSolution hsol hγ.ne' hα ht
  have hv_t_cd := contDiff_snd_slice_closedUpperHalfPlane hs.1 ht
  have hh_t_cd := contDiff_snd_slice_closedUpperHalfPlane
    (contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution hsol hγ.ne' hα) ht
  let a := min c_T c_ref
  have ha : 0 < a := lt_min hc_T hc_ref
  let pdiff : ℝ → ℝ := fun x ↦ polytropicPressure γ (v (t, x)) - polytropicPressure γ (v_ref x)
  let hdiff : ℝ → ℝ := fun x ↦ bdEffectiveVelocity γ α ν v u (t, x) - h_ref x
  have hp_cd :=
    contDiff_one_polytropicPressure_sub_of_isGlobalSmoothSolution hsol ht hc_ref hv_low hv_cd
  have hp_lp :=
    memLp_two_polytropicPressure_sub_of_isGlobalSmoothSolution hsol hγ ht hc_ref hv_low hv_ref
  have hdp_lp : MemLp (deriv pdiff) 2 volume := by
    refine ((hdv1_2.norm.add hdv_ref.norm).const_mul (γ * a ^ (-γ - 1))).mono'
      (contDiff_one_iff_deriv.mp hp_cd).2.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hvx : a ≤ v (t, x) := (min_le_left _ _).trans (hbd t ⟨ht, le_rfl⟩ x).1
    have hvrx : a ≤ v_ref x := (min_le_right _ _).trans (hv_low x)
    have hpt_v := hasDerivAt_polytropicPressure γ (lt_of_lt_of_le ha hvx)
    have hc_v := hpt_v.comp x (hv_t_cd.differentiable (by simp) x).hasDerivAt
    have hdv_p : DifferentiableAt ℝ (fun y ↦ polytropicPressure γ (v (t, y))) x :=
      hc_v.differentiableAt
    have hdv_p_eq : deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
        -γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x := hc_v.deriv
    have hpt_vr := hasDerivAt_polytropicPressure γ (lt_of_lt_of_le ha hvrx)
    have hc_vr := hpt_vr.comp x (hv_cd.differentiable one_ne_zero x).hasDerivAt
    have hdvr_p : DifferentiableAt ℝ (fun y ↦ polytropicPressure γ (v_ref y)) x :=
      hc_vr.differentiableAt
    have hdvr_p_eq : deriv (fun y ↦ polytropicPressure γ (v_ref y)) x =
        -γ * v_ref x ^ (-γ - 1) * deriv v_ref x := hc_vr.deriv
    have hdp_eq : deriv pdiff x =
        -γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 1 (fun y ↦ v (t, y)) x -
          (-γ * v_ref x ^ (-γ - 1) * deriv v_ref x) := by
      dsimp only [pdiff]
      rw [deriv_fun_sub hdv_p hdvr_p, hdv_p_eq, hdvr_p_eq,
        ← iteratedDeriv_one (f := fun y ↦ v (t, y))]
    rw [Real.norm_eq_abs, hdp_eq, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    have hmul_rpow {d s : ℝ} (hs_ge : a ≤ s) :
        |-γ * s ^ (-γ - 1) * d| ≤ γ * a ^ (-γ - 1) * |d| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ,
        abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hs_ge) _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hs_ge (by linarith)) hγ.le) (abs_nonneg _)
    exact add_le_add (hmul_rpow hvx) (hmul_rpow hvrx)
  have hdhdiff_lp : MemLp (deriv hdiff) 2 volume := by
    have hd_sub : deriv hdiff =
        deriv (fun x ↦ bdEffectiveVelocity γ α ν v u (t, x)) - deriv h_ref := by
      ext x; dsimp only [hdiff]
      exact deriv_fun_sub (hh_t_cd.differentiable (by simp) x) (hh_cd.differentiable one_ne_zero x)
    rw [hd_sub]; exact hdh_lp.sub hdh_ref
  have hd_prod : deriv (fun x ↦ relativeEntropyFlux γ (v (t, x))
      (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x)) =
      fun x ↦ deriv pdiff x * hdiff x + pdiff x * deriv hdiff x := by
    ext x; simp_rw [relativeEntropyFlux_apply]
    exact deriv_fun_mul (hp_cd.differentiable one_ne_zero x)
      ((hh_t_cd.differentiable (by simp) x).sub (hh_cd.differentiable one_ne_zero x))
  rw [hd_prod]; exact (hdp_lp.integrable_mul hh_lp).add (hp_lp.integrable_mul hdhdiff_lp)

/-- Boundary-free weighted integration by parts for the relative entropy flux over $\mathbb{R}$:
for $\gamma > 0$, $\alpha \ne 0$, and any $w \in C^1(\mathbb{R})$ with $|w|, |w'| \le W$,
$\int_{\mathbb{R}} w \, \partial_x G_\gamma \, dx = -\int_{\mathbb{R}} w' \, G_\gamma \, dx$. -/
theorem integral_mul_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref w : ℝ → ℝ} {c_ref W : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_cd : ContDiff ℝ 1 v_ref) (hh_cd : ContDiff ℝ 1 h_ref) (hw_cd : ContDiff ℝ 1 w)
    (hw_bdd : ∀ x : ℝ, |w x| ≤ W ∧ |deriv w x| ≤ W)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref)
    (hdv_ref : MemLp (deriv v_ref) 2 volume) (hdh_ref : MemLp (deriv h_ref) 2 volume) :
    (∫ x : ℝ, w x * deriv (fun y ↦ relativeEntropyFlux γ (v (t, y))
      (bdEffectiveVelocity γ α ν v u (t, y)) (v_ref y) (h_ref y)) x) =
      -∫ x : ℝ, deriv w x * relativeEntropyFlux γ (v (t, x))
        (bdEffectiveVelocity γ α ν v u (t, x)) (v_ref x) (h_ref x) := by
  have hG_int := integrable_relativeEntropyFlux_of_isGlobalSmoothSolution hsol hγ hα ht
    hc_ref hv_low hv_ref hh_ref
  have hdG_int := integrable_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution hsol hγ hα ht
    hc_ref hv_low hv_cd hh_cd hv_ref hh_ref hdv_ref hdh_ref
  have hG_cd := contDiff_one_relativeEntropyFlux_of_isGlobalSmoothSolution hsol hγ.ne' hα ht
    hc_ref hv_low hv_cd hh_cd
  have hmul_bdd {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Integrable ψ volume)
      (hφW : ∀ x, |φ x| ≤ W) : Integrable (fun x ↦ φ x * ψ x) volume :=
    hψ.bdd_mul hφ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hφW x))
  exact integral_mul_deriv_eq_neg_integral_deriv_mul (hw_cd.differentiable one_ne_zero)
    (hG_cd.differentiable one_ne_zero) (hmul_bdd hw_cd.continuous hG_int fun x ↦ (hw_bdd x).1)
    (hmul_bdd (contDiff_one_iff_deriv.mp hw_cd).2 hG_int fun x ↦ (hw_bdd x).2)
    (hmul_bdd hw_cd.continuous hdG_int fun x ↦ (hw_bdd x).1)

/-- Unweighted flux divergence elimination ($w \equiv 1$): under the hypotheses of
`integral_mul_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution`,
$\int_{\mathbb{R}} \partial_x G_\gamma((v(t, \cdot), h(t, \cdot)); (v_{\mathrm{ref}},
h_{\mathrm{ref}}))(x) \, dx = 0$. -/
theorem integral_deriv_relativeEntropyFlux_eq_zero_of_isGlobalSmoothSolution
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (hγ : 0 < γ) (hα : α ≠ 0) {t : ℝ} (ht : 0 ≤ t) {v_ref h_ref : ℝ → ℝ} {c_ref : ℝ}
    (hc_ref : 0 < c_ref) (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x)
    (hv_cd : ContDiff ℝ 1 v_ref) (hh_cd : ContDiff ℝ 1 h_ref)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref)
    (hdv_ref : MemLp (deriv v_ref) 2 volume) (hdh_ref : MemLp (deriv h_ref) 2 volume) :
    (∫ x : ℝ, deriv (fun y ↦ relativeEntropyFlux γ (v (t, y))
      (bdEffectiveVelocity γ α ν v u (t, y)) (v_ref y) (h_ref y)) x) = 0 := by
  have hibp := integral_mul_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution hsol hγ hα ht
    (w := fun _ ↦ (1 : ℝ)) (W := 1) hc_ref hv_low hv_cd hh_cd contDiff_const (fun _ ↦ by simp)
    hv_ref hh_ref hdv_ref hdh_ref
  simpa only [one_mul, deriv_const, zero_mul, integral_zero, neg_zero] using hibp

/-- Conditional weighted integration-by-parts boundary elimination for the relative entropy flux
under `KangVasseurLagrangianGlobalExistenceStatement`. -/
theorem integral_mul_deriv_relativeEntropyFlux_of_kangVasseurGlobalExistence
    (hKV : KangVasseurLagrangianGlobalExistenceStatement)
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hγα : γ ≤ α + 1) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) {t : ℝ}
    (ht : 0 ≤ t) {v_ref h_ref w : ℝ → ℝ} {c_ref W : ℝ} (hc_ref : 0 < c_ref)
    (hv_low : ∀ x : ℝ, c_ref ≤ v_ref x) (hv_cd : ContDiff ℝ 1 v_ref) (hh_cd : ContDiff ℝ 1 h_ref)
    (hw_cd : ContDiff ℝ 1 w) (hw_bdd : ∀ x : ℝ, |w x| ≤ W ∧ |deriv w x| ≤ W)
    (hv_ref : MatchesHalfLineLp 2 v_minus v_plus v_ref)
    (hh_ref : MatchesHalfLineLp 2 u_minus u_plus h_ref)
    (hdv_ref : MemLp (deriv v_ref) 2 volume) (hdh_ref : MemLp (deriv h_ref) 2 volume) :
    (∫ x : ℝ, w x * deriv (fun y ↦ relativeEntropyFlux γ
      ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm (t, y))
      (bdEffectiveVelocity γ α ν
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm) (t, y))
      (v_ref y) (h_ref y)) x) =
      -∫ x : ℝ, deriv w x * relativeEntropyFlux γ
        ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm (t, x))
        (bdEffectiveVelocity γ α ν
          ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).volumeOf hadm)
          ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).velocityOf hadm) (t, x))
        (v_ref x) (h_ref x) :=
  integral_mul_deriv_relativeEntropyFlux_of_isGlobalSmoothSolution
    ((hKV.lagrangianNSGlobalRegularityAt hγ hα hαγ hγα hν).isGlobalSmooth_volumeOf_velocityOf hadm)
    (zero_lt_one.trans hγ) hα.ne' ht hc_ref hv_low hv_cd hh_cd hw_cd hw_bdd
    hv_ref hh_ref hdv_ref hdh_ref

end CompactSlabFluxIntegrationByParts

end PaperLib.CompressibleNavierStokes
