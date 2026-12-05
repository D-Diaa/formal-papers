module

public import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall
public import PaperLib.Analysis.PrimitiveEquations.PeriodicConvect
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Clamped Spectral Galerkin Approximations and Local Bounds for 3D Periodic Primitive Equations

This module constructs clamped finite-dimensional spectral Galerkin ODE approximations
`peGalerkinSol` for the parity-symmetric periodic 3D viscous primitive equations on
$(0, L_1) \times (0, L_2) \times (-h, h)$ and establishes uniform-in-truncation local $H^3$ and
$L^2(0, \delta; H^4)$ bounds from any Hermitian, even-in-$z$, barotropic divergence-free initial
Fourier sequence `a₀` with $H^3$ bound `≤ M`, over the explicit positive time step
`peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M > 0`.

## Main sections

1. **Clamped finite-dimensional Galerkin PE ODE**: `PEState`, `peGalerkinField`, global Lipschitz
   regularity (`exists_lipschitz_peGalerkinField`), global solutions `peGalerkinSol`, and exact
   invariance of Hermitian, even-in-$z$, and barotropic divergence-free subspaces via
   `ode_comm_invariant` and `ode_ker_invariant` (`peGalerkinSol_symmetries`).
2. **Uniform $H^3$ and $L^2 H^4$ local estimates**: integral $H^3$ energy inequality for the
   clamped Galerkin flow (`peGalerkinSol_h3_integral_ineq`), `quadratic_escape_bound` on
   `[0, peLocalStep]`, automatic unclamping, and uniform $L^2(0, \delta; H^4)$ bound
   (`peGalerkinSol_uniform_bounds`).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Clamped finite-dimensional Galerkin PE ODE and symmetry invariance -/

section PEGalerkinODE

/-- Finite-dimensional spectral Galerkin state space for horizontal velocity on `modeBox N`. -/
abbrev PEState (N : ℕ) := Fin 2 → ModeBoxSub N → ℂ

/-- Zero-padded embedding of a `PEState N` into `Fin 2 → Mode3 → ℂ`. -/
def peEmbed (N : ℕ) (x : PEState N) (i : Fin 2) : Mode3 → ℂ := embedBox N (x i)

/-- Restriction of a horizontal Fourier sequence to `PEState N`. -/
def peTrunc (N : ℕ) (a : Fin 2 → Mode3 → ℂ) : PEState N := fun i ↦ truncBox N (a i)

@[simp] theorem peEmbed_apply_of_mem {N : ℕ} (x : PEState N) (i : Fin 2) {k : Mode3}
    (hk : k ∈ modeBox N) : peEmbed N x i k = x i ⟨k, hk⟩ :=
  embedBox_apply_of_mem (x i) hk

@[simp] theorem peEmbed_apply_of_not_mem {N : ℕ} (x : PEState N) (i : Fin 2) {k : Mode3}
    (hk : k ∉ modeBox N) : peEmbed N x i k = 0 :=
  embedBox_apply_of_not_mem (x i) hk

@[simp] theorem peTrunc_apply {N : ℕ} (a : Fin 2 → Mode3 → ℂ) (i : Fin 2) (k : ModeBoxSub N) :
    peTrunc N a i k = a i k.1 := rfl

@[simp] theorem peTrunc_peEmbed {N : ℕ} (x : PEState N) : peTrunc N (peEmbed N x) = x := by
  ext i ⟨k, hk⟩; exact peEmbed_apply_of_mem x i hk

theorem peEmbed_add {N : ℕ} (x y : PEState N) (i : Fin 2) (k : Mode3) :
    peEmbed N (x + y) i k = peEmbed N x i k + peEmbed N y i k :=
  embedBox_add (x i) (y i) k

theorem peEmbed_neg {N : ℕ} (x : PEState N) (i : Fin 2) (k : Mode3) :
    peEmbed N (-x) i k = -peEmbed N x i k := by
  by_cases hk : k ∈ modeBox N
  · simp [hk]
  · simp [hk]

theorem peEmbed_smul_real {N : ℕ} (r : ℝ) (x : PEState N) (i : Fin 2) (k : Mode3) :
    peEmbed N (r • x) i k = (r : ℂ) * peEmbed N x i k := by
  by_cases hk : k ∈ modeBox N
  · simp [hk, Complex.real_smul]
  · simp [hk]

theorem norm_peEmbed_le_norm {N : ℕ} (x : PEState N) (i : Fin 2) (k : Mode3) :
    ‖peEmbed N x i k‖ ≤ ‖x‖ := by
  by_cases hk : k ∈ modeBox N
  · rw [peEmbed_apply_of_mem x i hk]
    exact (norm_le_pi_norm (x i) ⟨k, hk⟩).trans (norm_le_pi_norm x i)
  · rw [peEmbed_apply_of_not_mem x i hk, norm_zero]; exact norm_nonneg x

/-- Linear part of the Galerkin PE vector field: barotropic-projected viscosity and Coriolis. -/
def peLinear (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (N : ℕ) (x : PEState N) : PEState N :=
  fun i k ↦
    leray2D L₁ L₂ h k.1 (fun j ↦
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
        coriolisCoeff γ (peEmbed N x) j k.1) i

@[simp] theorem peLinear_apply (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (N : ℕ) (x : PEState N) (i : Fin 2)
    (k : ModeBoxSub N) :
    peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x i k =
      leray2D L₁ L₂ h k.1 (fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
          coriolisCoeff γ (peEmbed N x) j k.1) i := rfl

/-- Bilinear projected convection part of the Galerkin PE vector field. -/
def peBilin (L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N) : PEState N :=
  fun i k ↦
    leray2D L₁ L₂ h k.1
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x) (baroclinicCoeff L₁ L₂ h (peEmbed N x))
        (peEmbed N y j) k.1) i

@[simp] theorem peBilin_apply (L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N) (i : Fin 2)
    (k : ModeBoxSub N) :
    peBilin L₁ L₂ h N x y i k =
      leray2D L₁ L₂ h k.1
        (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x) (baroclinicCoeff L₁ L₂ h (peEmbed N x))
          (peEmbed N y j) k.1) i := rfl

/-- Globally Lipschitz clamped Galerkin PE vector field on `PEState N`. -/
def peGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ) (N : ℕ) (x : PEState N) : PEState N :=
  peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x - peBilin L₁ L₂ h N (ballRetract R x) (ballRetract R x)

@[simp] theorem peGalerkinField_def (ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ) (N : ℕ) (x : PEState N) :
    peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N x =
      peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x - peBilin L₁ L₂ h N (ballRetract R x) (ballRetract R x) := rfl

theorem peLinear_add (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N) :
    peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N (x + y) =
      peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x + peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N y := by
  ext i k
  have harg : (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * (x + y) j k -
        coriolisCoeff γ (peEmbed N (x + y)) j k.1) =
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
        coriolisCoeff γ (peEmbed N x) j k.1) +
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * y j k -
        coriolisCoeff γ (peEmbed N y) j k.1) := by
    ext j
    fin_cases j
    · change -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * (x + y) 0 k -
          coriolisCoeff γ (peEmbed N (x + y)) 0 k.1 =
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x 0 k -
          coriolisCoeff γ (peEmbed N x) 0 k.1) +
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * y 0 k -
          coriolisCoeff γ (peEmbed N y) 0 k.1)
      simp only [Pi.add_apply, coriolisCoeff_zero, peEmbed_add]; ring
    · change -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * (x + y) 1 k -
          coriolisCoeff γ (peEmbed N (x + y)) 1 k.1 =
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x 1 k -
          coriolisCoeff γ (peEmbed N x) 1 k.1) +
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * y 1 k -
          coriolisCoeff γ (peEmbed N y) 1 k.1)
      simp only [Pi.add_apply, coriolisCoeff_one, peEmbed_add]; ring
  change leray2D L₁ L₂ h k.1 _ i = _ + _
  rw [harg, leray2D_add]; rfl

private lemma convect3DCoeff_peEmbed_eq_sum (L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N)
    (j : Fin 2) (k : Mode3) :
    convect3DCoeff L₁ L₂ h (peEmbed N x) (baroclinicCoeff L₁ L₂ h (peEmbed N x))
      (peEmbed N y j) k =
    ∑ m ∈ modeBox N,
      (peEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (peEmbed N y j) (k - m) +
       peEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (peEmbed N y j) (k - m) +
       baroclinicCoeff L₁ L₂ h (peEmbed N x) m *
         fourierDerivCoeff L₁ L₂ h 2 (peEmbed N y j) (k - m)) := by
  have hsupp : ∀ (a b : Mode3 → ℂ), (∀ m, m ∉ modeBox N → a m = 0) →
      fourierConv a b k = ∑ m ∈ modeBox N, a m * b (k - m) := fun a b ha ↦ by
    rw [fourierConv_def, tsum_eq_sum_modeBox fun m hm ↦ by simp [ha m hm]]
  have hs0 : ∀ m, m ∉ modeBox N → peEmbed N x 0 m = 0 := fun m hm ↦ peEmbed_apply_of_not_mem x 0 hm
  have hs1 : ∀ m, m ∉ modeBox N → peEmbed N x 1 m = 0 := fun m hm ↦ peEmbed_apply_of_not_mem x 1 hm
  have hs2 : ∀ m, m ∉ modeBox N → baroclinicCoeff L₁ L₂ h (peEmbed N x) m = 0 := fun m hm ↦ by
    rw [baroclinicCoeff_def, hs0 m hm, hs1 m hm]; simp
  rw [convect3DCoeff_def, hsupp _ _ hs0, hsupp _ _ hs1, hsupp _ _ hs2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem peBilin_add_left (L₁ L₂ h : ℝ) (N : ℕ) (x₁ x₂ y : PEState N) :
    peBilin L₁ L₂ h N (x₁ + x₂) y = peBilin L₁ L₂ h N x₁ y + peBilin L₁ L₂ h N x₂ y := by
  ext i k
  have hbc : ∀ m, baroclinicCoeff L₁ L₂ h (peEmbed N (x₁ + x₂)) m =
      baroclinicCoeff L₁ L₂ h (peEmbed N x₁) m + baroclinicCoeff L₁ L₂ h (peEmbed N x₂) m := by
    intro m; simp only [baroclinicCoeff_def, peEmbed_add]; split_ifs <;> ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N (x₁ + x₂))
      (baroclinicCoeff L₁ L₂ h (peEmbed N (x₁ + x₂))) (peEmbed N y j) k.1) =
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x₁)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x₁)) (peEmbed N y j) k.1) +
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x₂)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x₂)) (peEmbed N y j) k.1) := by
    ext j
    simp only [Pi.add_apply, convect3DCoeff_peEmbed_eq_sum, peEmbed_add, hbc,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [peBilin, Pi.add_apply, hconv, leray2D_add]

theorem peBilin_add_right (L₁ L₂ h : ℝ) (N : ℕ) (x y₁ y₂ : PEState N) :
    peBilin L₁ L₂ h N x (y₁ + y₂) = peBilin L₁ L₂ h N x y₁ + peBilin L₁ L₂ h N x y₂ := by
  ext i k
  have hfd : ∀ (j : Fin 3) (r : Fin 2) (m : Mode3),
      fourierDerivCoeff L₁ L₂ h j (peEmbed N (y₁ + y₂) r) m =
      fourierDerivCoeff L₁ L₂ h j (peEmbed N y₁ r) m +
        fourierDerivCoeff L₁ L₂ h j (peEmbed N y₂ r) m := fun j r m ↦ by
    simp only [fourierDerivCoeff_def, peEmbed_add]; ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
      (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N (y₁ + y₂) j) k.1) =
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N y₁ j) k.1) +
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N y₂ j) k.1) := by
    ext j
    simp only [Pi.add_apply, convect3DCoeff_peEmbed_eq_sum, hfd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [peBilin, Pi.add_apply, hconv, leray2D_add]

theorem peBilin_neg_left (L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N) :
    peBilin L₁ L₂ h N (-x) y = -peBilin L₁ L₂ h N x y := by
  ext i k
  have hbc : ∀ m, baroclinicCoeff L₁ L₂ h (peEmbed N (-x)) m =
      -baroclinicCoeff L₁ L₂ h (peEmbed N x) m := fun m ↦ by
    simp only [baroclinicCoeff_def, peEmbed_neg]; split_ifs <;> ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N (-x))
      (baroclinicCoeff L₁ L₂ h (peEmbed N (-x))) (peEmbed N y j) k.1) =
      -(fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N y j) k.1) := by
    ext j
    simp only [Pi.neg_apply, convect3DCoeff_peEmbed_eq_sum, peEmbed_neg, hbc,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [peBilin, Pi.neg_apply, hconv, leray2D_neg]

theorem peBilin_neg_right (L₁ L₂ h : ℝ) (N : ℕ) (x y : PEState N) :
    peBilin L₁ L₂ h N x (-y) = -peBilin L₁ L₂ h N x y := by
  ext i k
  have hfd : ∀ (j : Fin 3) (r : Fin 2) (m : Mode3),
      fourierDerivCoeff L₁ L₂ h j (peEmbed N (-y) r) m =
      -fourierDerivCoeff L₁ L₂ h j (peEmbed N y r) m := fun j r m ↦ by
    simp only [fourierDerivCoeff_def, peEmbed_neg]; ring
  have hconv : (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
      (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N (-y) j) k.1) =
      -(fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N x)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N y j) k.1) := by
    ext j
    simp only [Pi.neg_apply, convect3DCoeff_peEmbed_eq_sum, hfd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [peBilin, Pi.neg_apply, hconv, leray2D_neg]

theorem exists_lipschitz_peGalerkinField {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N) := by
  let Mf : ℝ := ∑ m ∈ modeBox N, (1 + modeFreqSq L₁ L₂ h m)
  have hMf_nn : 0 ≤ Mf := Finset.sum_nonneg fun m _ ↦
    by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]
  have hfreq_le : ∀ m ∈ modeBox N, ∀ j : Fin 3, |modeFreq L₁ L₂ h m j| ≤ Mf := fun m hm j ↦ by
    have h1 : |modeFreq L₁ L₂ h m j| ≤ 1 + modeFreqSq L₁ L₂ h m := by
      have hsq : modeFreq L₁ L₂ h m j ^ 2 ≤ modeFreqSq L₁ L₂ h m := by
        rw [modeFreqSq_def]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_abs (modeFreq L₁ L₂ h m j), sq_nonneg (|modeFreq L₁ L₂ h m j| - 1)]
    exact h1.trans (Finset.single_le_sum (f := fun n ↦ 1 + modeFreqSq L₁ L₂ h n)
      (fun n _ ↦ by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) n]) hm)
  have hleray_le : ∀ (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2),
      ‖leray2D L₁ L₂ h k v i‖ ≤ ‖v 0‖ + ‖v 1‖ := fun k v i ↦ by
    have hsq := leray2D_norm_sq_le L₁ L₂ h k v
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    have hi : ‖leray2D L₁ L₂ h k v i‖ ^ 2 ≤ (‖v 0‖ + ‖v 1‖) ^ 2 := by
      fin_cases i <;>
        (dsimp only [Fin.zero_eta, Fin.mk_one]; nlinarith [sq_nonneg ‖leray2D L₁ L₂ h k v 0‖,
          sq_nonneg ‖leray2D L₁ L₂ h k v 1‖, norm_nonneg (v 0), norm_nonneg (v 1)])
    nlinarith [norm_nonneg (leray2D L₁ L₂ h k v i), norm_nonneg (v 0), norm_nonneg (v 1)]
  let C_lin : ℝ := 2 * ((|ν₁| + |ν₂| + |ν₃|) * Mf + |γ|)
  have hC_lin_nn : 0 ≤ C_lin := by positivity
  have hlip_lin : LipschitzWith ⟨C_lin, hC_lin_nn⟩ (peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x - peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N y =
        peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N (x - y) := by
      have h1 := peLinear_add ν₁ ν₂ ν₃ γ L₁ L₂ h N (x - y) y
      rw [sub_add_cancel] at h1; rw [h1, add_sub_cancel_right]
    rw [hsub]
    set z := x - y
    change ‖peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N z‖ ≤ C_lin * ‖z‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_lin_nn (norm_nonneg z))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_lin_nn (norm_nonneg z))]
    intro k
    have hvisc : |anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1| ≤ (|ν₁| + |ν₂| + |ν₃|) * Mf := by
      have hmfk : modeFreqSq L₁ L₂ h k.1 ≤ Mf :=
        (show modeFreqSq L₁ L₂ h k.1 ≤ 1 + modeFreqSq L₁ L₂ h k.1 by linarith).trans
          (Finset.single_le_sum (f := fun n ↦ 1 + modeFreqSq L₁ L₂ h n) (fun n _ ↦
            by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) n]) k.2)
      rw [anisoViscCoeff_def]
      have hq : ∀ j : Fin 3, modeFreq L₁ L₂ h k.1 j ^ 2 ≤ modeFreqSq L₁ L₂ h k.1 := fun j ↦ by
        rw [modeFreqSq_def]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ j)
      calc |ν₁ * modeFreq L₁ L₂ h k.1 0 ^ 2 + ν₂ * modeFreq L₁ L₂ h k.1 1 ^ 2 +
              ν₃ * modeFreq L₁ L₂ h k.1 2 ^ 2|
          ≤ |ν₁ * modeFreq L₁ L₂ h k.1 0 ^ 2| + |ν₂ * modeFreq L₁ L₂ h k.1 1 ^ 2| +
              |ν₃ * modeFreq L₁ L₂ h k.1 2 ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |ν₁| * modeFreq L₁ L₂ h k.1 0 ^ 2 + |ν₂| * modeFreq L₁ L₂ h k.1 1 ^ 2 +
              |ν₃| * modeFreq L₁ L₂ h k.1 2 ^ 2 := by
            simp only [abs_mul, abs_pow, sq_abs]
        _ ≤ (|ν₁| + |ν₂| + |ν₃|) * Mf := by
            nlinarith [hq 0, hq 1, hq 2, abs_nonneg ν₁, abs_nonneg ν₂, abs_nonneg ν₃]
    have hcomp : ∀ j : Fin 2, ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * z j k -
        coriolisCoeff γ (peEmbed N z) j k.1‖ ≤
        ((|ν₁| + |ν₂| + |ν₃|) * Mf + |γ|) * ‖z‖ := fun j ↦ by
      have hzj : ‖z j k‖ ≤ ‖z‖ := (norm_le_pi_norm (z j) k).trans (norm_le_pi_norm z j)
      have hcj : ‖coriolisCoeff γ (peEmbed N z) j k.1‖ ≤ |γ| * ‖z‖ := by
        fin_cases j
        · change ‖coriolisCoeff γ (peEmbed N z) 0 k.1‖ ≤ |γ| * ‖z‖
          simp only [coriolisCoeff_zero, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_peEmbed_le_norm z 1 k.1) (abs_nonneg γ)
        · change ‖coriolisCoeff γ (peEmbed N z) 1 k.1‖ ≤ |γ| * ‖z‖
          simp only [coriolisCoeff_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_peEmbed_le_norm z 0 k.1) (abs_nonneg γ)
      calc _ ≤ ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * z j k‖ +
                ‖coriolisCoeff γ (peEmbed N z) j k.1‖ := norm_sub_le _ _
        _ = |anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1| * ‖z j k‖ +
              ‖coriolisCoeff γ (peEmbed N z) j k.1‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ((|ν₁| + |ν₂| + |ν₃|) * Mf) * ‖z‖ + |γ| * ‖z‖ :=
            add_le_add (mul_le_mul hvisc hzj (norm_nonneg _) (by positivity)) hcj
        _ = _ := by ring
    exact (hleray_le k.1 _ i).trans (by linarith [hcomp 0, hcomp 1])
  let C_bil : ℝ := 2 * ((modeBox N).card : ℝ) * (2 + 2 * h * Mf) * Mf
  have hC_bil_nn : 0 ≤ C_bil := by positivity
  have hbil_bd : ∀ x y : PEState N, ‖peBilin L₁ L₂ h N x y‖ ≤ C_bil * ‖x‖ * ‖y‖ := by
    intro x y
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hcomp : ∀ j : Fin 2, ‖convect3DCoeff L₁ L₂ h (peEmbed N x)
        (baroclinicCoeff L₁ L₂ h (peEmbed N x)) (peEmbed N y j) k.1‖ ≤
        ((modeBox N).card : ℝ) * (2 + 2 * h * Mf) * Mf * ‖x‖ * ‖y‖ := fun j ↦ by
      rw [convect3DCoeff_peEmbed_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ modeBox N,
          ‖peEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (peEmbed N y j) (k.1 - m) +
           peEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (peEmbed N y j) (k.1 - m) +
           baroclinicCoeff L₁ L₂ h (peEmbed N x) m *
             fourierDerivCoeff L₁ L₂ h 2 (peEmbed N y j) (k.1 - m)‖ ≤
          (2 + 2 * h * Mf) * Mf * ‖x‖ * ‖y‖ := fun m hm ↦ by
        have hdy : ∀ r : Fin 3,
            ‖fourierDerivCoeff L₁ L₂ h r (peEmbed N y j) (k.1 - m)‖ ≤ Mf * ‖y‖ := fun r ↦ by
          by_cases hkm : k.1 - m ∈ modeBox N
          · rw [norm_fourierDerivCoeff]
            exact mul_le_mul (hfreq_le (k.1 - m) hkm r) (norm_peEmbed_le_norm y j (k.1 - m))
              (norm_nonneg _) hMf_nn
          · rw [fourierDerivCoeff_def, peEmbed_apply_of_not_mem y j hkm, mul_zero, norm_zero]
            positivity
        have hbc : ‖baroclinicCoeff L₁ L₂ h (peEmbed N x) m‖ ≤ 2 * h * Mf * ‖x‖ := by
          have hsq := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh (peEmbed N x) m
          have hmfm : modeFreqSq L₁ L₂ h m ≤ Mf ^ 2 := by
            have h2 : 1 + modeFreqSq L₁ L₂ h m ≤ Mf :=
              Finset.single_le_sum (f := fun n ↦ 1 + modeFreqSq L₁ L₂ h n) (fun n _ ↦
                by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) n]) hm
            nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]
          have hxsq : ‖peEmbed N x 0 m‖ ^ 2 + ‖peEmbed N x 1 m‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
            nlinarith [norm_peEmbed_le_norm x 0 m, norm_peEmbed_le_norm x 1 m,
              norm_nonneg (peEmbed N x 0 m), norm_nonneg (peEmbed N x 1 m)]
          have hsq2 : ‖baroclinicCoeff L₁ L₂ h (peEmbed N x) m‖ ^ 2 ≤ (2 * h * Mf * ‖x‖) ^ 2 := by
            calc _ ≤ h ^ 2 * modeFreqSq L₁ L₂ h m *
                      (‖peEmbed N x 0 m‖ ^ 2 + ‖peEmbed N x 1 m‖ ^ 2) := hsq
              _ ≤ h ^ 2 * Mf ^ 2 * (2 * ‖x‖ ^ 2) :=
                  (mul_le_mul_of_nonneg_left hxsq
                    (mul_nonneg (sq_nonneg h) (modeFreqSq_nonneg _))).trans
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmfm (sq_nonneg h)) (by positivity))
              _ ≤ (2 * h * Mf * ‖x‖) ^ 2 := by nlinarith [sq_nonneg (h * Mf * ‖x‖)]
          nlinarith [norm_nonneg (baroclinicCoeff L₁ L₂ h (peEmbed N x) m),
            show 0 ≤ 2 * h * Mf * ‖x‖ by positivity]
        calc _ ≤ ‖peEmbed N x 0 m * fourierDerivCoeff L₁ L₂ h 0 (peEmbed N y j) (k.1 - m)‖ +
                  ‖peEmbed N x 1 m * fourierDerivCoeff L₁ L₂ h 1 (peEmbed N y j) (k.1 - m)‖ +
                  ‖baroclinicCoeff L₁ L₂ h (peEmbed N x) m *
                    fourierDerivCoeff L₁ L₂ h 2 (peEmbed N y j) (k.1 - m)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = ‖peEmbed N x 0 m‖ * ‖fourierDerivCoeff L₁ L₂ h 0 (peEmbed N y j) (k.1 - m)‖ +
              ‖peEmbed N x 1 m‖ * ‖fourierDerivCoeff L₁ L₂ h 1 (peEmbed N y j) (k.1 - m)‖ +
              ‖baroclinicCoeff L₁ L₂ h (peEmbed N x) m‖ *
                ‖fourierDerivCoeff L₁ L₂ h 2 (peEmbed N y j) (k.1 - m)‖ := by simp only [norm_mul]
          _ ≤ ‖x‖ * (Mf * ‖y‖) + ‖x‖ * (Mf * ‖y‖) + (2 * h * Mf * ‖x‖) * (Mf * ‖y‖) := by
              have h0 := mul_le_mul (norm_peEmbed_le_norm x 0 m) (hdy 0) (norm_nonneg _)
                (norm_nonneg x)
              have h1 := mul_le_mul (norm_peEmbed_le_norm x 1 m) (hdy 1) (norm_nonneg _)
                (norm_nonneg x)
              have h2 := mul_le_mul hbc (hdy 2) (norm_nonneg _) (by positivity)
              linarith
          _ = (2 + 2 * h * Mf) * Mf * ‖x‖ * ‖y‖ := by ring
      exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    exact (hleray_le k.1 _ i).trans (by
      have := add_le_add (hcomp 0) (hcomp 1); simp only [C_bil]; linarith)
  have hlip_bil := lipschitzWith_bilinear_comp_ballRetract hC_bil_nn hR
    (peBilin_add_left L₁ L₂ h N) (peBilin_add_right L₁ L₂ h N)
    (peBilin_neg_left L₁ L₂ h N) (peBilin_neg_right L₁ L₂ h N) hbil_bd
  exact ⟨⟨C_lin, hC_lin_nn⟩ + ⟨4 * C_bil * R, by positivity⟩, hlip_lin.sub hlip_bil⟩

/-- Hermitian involution on `PEState N` as a continuous real-linear map. -/
def peHermCLM (N : ℕ) : PEState N →L[ℝ] PEState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i k ↦ starRingEnd ℂ (x i ⟨-k.1, neg_mem_modeBox k.2⟩)
      map_add' := fun x y ↦ by ext i k; simp
      map_smul' := fun r x ↦ by ext i k; simp [Complex.real_smul] }

@[simp] theorem peHermCLM_apply (N : ℕ) (x : PEState N) (i : Fin 2) (k : ModeBoxSub N) :
    peHermCLM N x i k = starRingEnd ℂ (x i ⟨-k.1, neg_mem_modeBox k.2⟩) := rfl

/-- Vertical-reflection (even-in-$z$) involution on `PEState N` as a continuous real-linear map. -/
def peEvenCLM (N : ℕ) : PEState N →L[ℝ] PEState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i k ↦ x i ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩
      map_add' := fun x y ↦ by ext i k; rfl
      map_smul' := fun r x ↦ by ext i k; rfl }

@[simp] theorem peEvenCLM_apply (N : ℕ) (x : PEState N) (i : Fin 2) (k : ModeBoxSub N) :
    peEvenCLM N x i k = x i ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ := rfl

/-- Barotropic horizontal divergence functional on `PEState N` as a continuous real-linear map. -/
def peDivCLM (L₁ L₂ h : ℝ) (N : ℕ) : PEState N →L[ℝ] (ModeBoxSub N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x k ↦
        if k.1 2 = 0 then
          (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k
        else 0
      map_add' := fun x y ↦ by
        ext k; by_cases hk : k.1 2 = 0
        · simp [hk]; ring
        · simp [hk]
      map_smul' := fun r x ↦ by
        ext k; by_cases hk : k.1 2 = 0
        · simp [hk, Complex.real_smul]; ring
        · simp [hk] }

@[simp] theorem peDivCLM_apply (L₁ L₂ h : ℝ) (N : ℕ) (x : PEState N) (k : ModeBoxSub N) :
    peDivCLM L₁ L₂ h N x k =
      if k.1 2 = 0 then
        (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k
      else 0 := rfl

theorem peHermCLM_norm (N : ℕ) (x : PEState N) : ‖peHermCLM N x‖ = ‖x‖ := by
  have hle : ∀ y : PEState N, ‖peHermCLM N y‖ ≤ ‖y‖ := fun y ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro k
    change ‖starRingEnd ℂ (y i ⟨-k.1, neg_mem_modeBox k.2⟩)‖ ≤ ‖y‖
    rw [Complex.norm_conj]
    exact (norm_le_pi_norm (y i) _).trans (norm_le_pi_norm y i)
  have hinvol : peHermCLM N (peHermCLM N x) = x := by
    ext i k; change starRingEnd ℂ (starRingEnd ℂ (x i ⟨- -k.1, _⟩)) = x i k; simp
  exact le_antisymm (hle x) (by simpa [hinvol] using hle (peHermCLM N x))

theorem peEvenCLM_norm (N : ℕ) (x : PEState N) : ‖peEvenCLM N x‖ = ‖x‖ := by
  have hle : ∀ y : PEState N, ‖peEvenCLM N y‖ ≤ ‖y‖ := fun y ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro k
    exact (norm_le_pi_norm (y i) _).trans (norm_le_pi_norm y i)
  have hinvol : peEvenCLM N (peEvenCLM N x) = x := by
    ext i k; change x i ⟨modeVertReflect (modeVertReflect k.1), _⟩ = x i k
    simp [modeVertReflect_invol]
  exact le_antisymm (hle x) (by simpa [hinvol] using hle (peEvenCLM N x))

theorem peEmbed_peHermCLM (N : ℕ) (y : PEState N) (i : Fin 2) (k : Mode3) :
    peEmbed N (peHermCLM N y) i k = starRingEnd ℂ (peEmbed N y i (-k)) := by
  by_cases hk : k ∈ modeBox N
  · rw [peEmbed_apply_of_mem _ i hk, peEmbed_apply_of_mem _ i (neg_mem_modeBox hk)]; rfl
  · have hk' : -k ∉ modeBox N := fun h' ↦ hk (by simpa using neg_mem_modeBox h')
    rw [peEmbed_apply_of_not_mem _ i hk, peEmbed_apply_of_not_mem _ i hk', map_zero]

theorem peEmbed_peEvenCLM (N : ℕ) (y : PEState N) (i : Fin 2) (k : Mode3) :
    peEmbed N (peEvenCLM N y) i k = peEmbed N y i (modeVertReflect k) := by
  by_cases hk : k ∈ modeBox N
  · rw [peEmbed_apply_of_mem _ i hk, peEmbed_apply_of_mem _ i (vertReflect_mem_modeBox hk)]; rfl
  · have hk' : modeVertReflect k ∉ modeBox N :=
      fun h' ↦ hk (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h')
    rw [peEmbed_apply_of_not_mem _ i hk, peEmbed_apply_of_not_mem _ i hk']

theorem peHermCLM_comm_peGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ) (N : ℕ) (x : PEState N) :
    peHermCLM N (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N x) =
      peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (peHermCLM N x) := by
  have hclamp : peHermCLM N (ballRetract R x) = ballRetract R (peHermCLM N x) :=
    ballRetract_comm_norm_preserving (peHermCLM N).toLinearMap (peHermCLM_norm N) R x
  ext i k
  change starRingEnd ℂ (peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x i ⟨-k.1, neg_mem_modeBox k.2⟩ -
      peBilin L₁ L₂ h N (ballRetract R x) (ballRetract R x) i ⟨-k.1, neg_mem_modeBox k.2⟩) =
    peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N (peHermCLM N x) i k -
      peBilin L₁ L₂ h N (ballRetract R (peHermCLM N x)) (ballRetract R (peHermCLM N x)) i k
  rw [map_sub, ← hclamp]
  congr 1
  · simp only [peLinear]
    have h1 := leray2D_conj L₁ L₂ h (-k.1)
      (fun j ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (-k.1) : ℂ) * x j ⟨-k.1, neg_mem_modeBox k.2⟩ -
        coriolisCoeff γ (peEmbed N x) j (-k.1)) i
    rw [neg_neg] at h1
    rw [← h1]
    congr 1; ext j
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, anisoViscCoeff_neg]
    congr 1
    fin_cases j
    · change starRingEnd ℂ (coriolisCoeff γ (peEmbed N x) 0 (-k.1)) =
        coriolisCoeff γ (peEmbed N (peHermCLM N x)) 0 k.1
      simp only [coriolisCoeff_zero, peEmbed_peHermCLM, map_mul, map_neg, Complex.conj_ofReal]
    · change starRingEnd ℂ (coriolisCoeff γ (peEmbed N x) 1 (-k.1)) =
        coriolisCoeff γ (peEmbed N (peHermCLM N x)) 1 k.1
      simp only [coriolisCoeff_one, peEmbed_peHermCLM, map_mul, Complex.conj_ofReal]
  · set c := ballRetract R x
    simp only [peBilin]
    have h1 := leray2D_conj L₁ L₂ h (-k.1)
      (fun j ↦ convect3DCoeff L₁ L₂ h (peEmbed N c) (baroclinicCoeff L₁ L₂ h (peEmbed N c))
        (peEmbed N c j) (-k.1)) i
    rw [neg_neg] at h1
    rw [← h1]
    congr 1; ext j
    have hem : peEmbed N (peHermCLM N c) = fun r m ↦ starRingEnd ℂ (peEmbed N c r (-m)) :=
      funext fun r ↦ funext fun m ↦ peEmbed_peHermCLM N c r m
    have hbc : baroclinicCoeff L₁ L₂ h (peEmbed N (peHermCLM N c)) =
        fun m ↦ starRingEnd ℂ (baroclinicCoeff L₁ L₂ h (peEmbed N c) (-m)) :=
      funext fun m ↦ by rw [hem, baroclinicCoeff_conj_neg]
    rw [hbc, hem, convect3DCoeff_conj_neg]

theorem peEvenCLM_comm_peGalerkinField (ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ) (N : ℕ) (x : PEState N) :
    peEvenCLM N (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N x) =
      peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (peEvenCLM N x) := by
  have hclamp : peEvenCLM N (ballRetract R x) = ballRetract R (peEvenCLM N x) :=
    ballRetract_comm_norm_preserving (peEvenCLM N).toLinearMap (peEvenCLM_norm N) R x
  ext i k
  change peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x i ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ -
      peBilin L₁ L₂ h N (ballRetract R x) (ballRetract R x) i
        ⟨modeVertReflect k.1, vertReflect_mem_modeBox k.2⟩ =
    peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N (peEvenCLM N x) i k -
      peBilin L₁ L₂ h N (ballRetract R (peEvenCLM N x)) (ballRetract R (peEvenCLM N x)) i k
  rw [← hclamp]
  congr 1
  · simp only [peLinear]
    rw [← leray2D_vertReflect L₁ L₂ h k.1]
    congr 1; ext j
    simp only [anisoViscCoeff_vertReflect]
    congr 1
    fin_cases j
    · change coriolisCoeff γ (peEmbed N x) 0 (modeVertReflect k.1) =
        coriolisCoeff γ (peEmbed N (peEvenCLM N x)) 0 k.1
      simp only [coriolisCoeff_zero, peEmbed_peEvenCLM]
    · change coriolisCoeff γ (peEmbed N x) 1 (modeVertReflect k.1) =
        coriolisCoeff γ (peEmbed N (peEvenCLM N x)) 1 k.1
      simp only [coriolisCoeff_one, peEmbed_peEvenCLM]
  · set c := ballRetract R x
    simp only [peBilin]
    rw [← leray2D_vertReflect L₁ L₂ h k.1]
    congr 1; ext j
    have hem : peEmbed N (peEvenCLM N c) = fun r m ↦ peEmbed N c r (modeVertReflect m) :=
      funext fun r ↦ funext fun m ↦ peEmbed_peEvenCLM N c r m
    have hbc : baroclinicCoeff L₁ L₂ h (peEmbed N (peEvenCLM N c)) =
        fun m ↦ -baroclinicCoeff L₁ L₂ h (peEmbed N c) (modeVertReflect m) :=
      funext fun m ↦ by rw [hem, baroclinicCoeff_vertReflect_neg]
    rw [hbc, hem, convect3DCoeff_vertReflect_even]

theorem peDivCLM_peGalerkinField_eq_zero (ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ) (N : ℕ) (x : PEState N) :
    peDivCLM L₁ L₂ h N (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N x) = 0 := by
  ext k
  change (if k.1 2 = 0 then _ else 0) = 0
  split_ifs with hk
  · simp only [peGalerkinField_def, Pi.sub_apply, peLinear, peBilin]
    have h1 := leray2D_barotropic_div_zero L₁ L₂ h hk (fun j ↦
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x j k -
        coriolisCoeff γ (peEmbed N x) j k.1)
    have h2 := leray2D_barotropic_div_zero L₁ L₂ h hk (fun j ↦
      convect3DCoeff L₁ L₂ h (peEmbed N (ballRetract R x))
        (baroclinicCoeff L₁ L₂ h (peEmbed N (ballRetract R x)))
        (peEmbed N (ballRetract R x) j) k.1)
    linear_combination h1 - h2
  · rfl

/-- Global clamped Galerkin ODE solution on `PEState N` starting from `peTrunc N a₀`. -/
def peGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    (a₀ : Fin 2 → Mode3 → ℂ) : ℝ → PEState N :=
  ODE.globalSolution (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N)
    (exists_lipschitz_peGalerkinField hh hR N).choose_spec (peTrunc N a₀)

@[simp] theorem peGalerkinSol_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    (a₀ : Fin 2 → Mode3 → ℂ) :
    peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂) hh hR N a₀ 0 =
      peTrunc N a₀ := by
  unfold peGalerkinSol; exact ODE.globalSolution_zero _ _ _

theorem hasDerivAt_peGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    (a₀ : Fin 2 → Mode3 → ℂ) (t : ℝ) :
    HasDerivAt (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
      hh hR N a₀)
      (peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N
        (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
          hh hR N a₀ t)) t := by
  unfold peGalerkinSol; exact ODE.hasDerivAt_globalSolution _ _ _ t

theorem continuous_peGalerkinSol {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    (a₀ : Fin 2 → Mode3 → ℂ) :
    Continuous (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
      hh hR N a₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_peGalerkinSol hh hR N a₀ t).continuousAt

theorem peGalerkinSol_eq_add_integral {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    (N : ℕ) (a₀ : Fin 2 → Mode3 → ℂ) (i : Fin 2) (k : ModeBoxSub N) {t : ℝ} (ht : 0 ≤ t) :
    peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂) hh hR N a₀ t i
        k =
      a₀ i k.1 + ∫ s in Ioo 0 t,
        peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N
          (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
            hh hR N a₀ s) i k := by
  let sol := peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
    hh hR N a₀
  let f := peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N
  have hlip := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (L₁ := L₁) (L₂ := L₂) (R := R) hh hR N).choose_spec
  have hcont_f : Continuous (fun s ↦ f (sol s) i k) :=
    (continuous_apply_apply i k).comp
      (hlip.continuous.comp (continuous_peGalerkinSol hh hR N a₀))
  let L : PEState N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ sol r i k) (f (sol s) i k) s := fun s _ ↦
    L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_peGalerkinSol hh hR N a₀ s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_f.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo] at hftc
  have h0 : sol 0 i k = a₀ i k.1 := by simp [sol]
  linear_combination -hftc + h0

theorem peGalerkinSol_symmetries {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    (t : ℝ) :
    let u := peEmbed N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁)
      (L₂ := L₂) hh hR N a₀ t)
    (∀ i k, u i (-k) = starRingEnd ℂ (u i k)) ∧
    (∀ i k, u i (modeVertReflect k) = u i k) ∧
    (∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k = 0) := by
  let hv := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (L₁ := L₁) (L₂ := L₂) (R := R) hh hR N).choose_spec
  have hH0 : peHermCLM N (peTrunc N a₀) = peTrunc N a₀ := by
    ext i k; change starRingEnd ℂ (a₀ i (-k.1)) = a₀ i k.1
    rw [h0_herm, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hE0 : peEvenCLM N (peTrunc N a₀) = peTrunc N a₀ := by
    ext i k; change a₀ i (modeVertReflect k.1) = a₀ i k.1; exact h0_even i k.1
  have hD0 : peDivCLM L₁ L₂ h N (peTrunc N a₀) = 0 := by
    ext k; change (if k.1 2 = 0 then _ else 0) = 0; split_ifs with hk
    · exact h0_div k.1 hk
    · rfl
  have hHt : peHermCLM N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁)
      (L₂ := L₂) hh hR N a₀ t) =
      peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
        hh hR N a₀ t :=
    ode_comm_invariant hv (peHermCLM N)
      (peHermCLM_comm_peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (peTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hH0) t
  have hEt : peEvenCLM N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁)
      (L₂ := L₂) hh hR N a₀ t) =
      peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
        hh hR N a₀ t :=
    ode_comm_invariant hv (peEvenCLM N)
      (peEvenCLM_comm_peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (peTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hE0) t
  have hDt : peDivCLM L₁ L₂ h N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) hh hR N a₀ t) = 0 :=
    ode_ker_invariant (peDivCLM L₁ L₂ h N)
      (peDivCLM_peGalerkinField_eq_zero ν₁ ν₂ ν₃ γ L₁ L₂ h R N)
      (fun s ↦ ODE.hasDerivAt_globalSolution _ hv (peTrunc N a₀) s)
      (by simpa [ODE.globalSolution_zero] using hD0) t
  refine ⟨fun i k ↦ ?_, fun i k ↦ ?_, fun k hk ↦ ?_⟩
  · have := peEmbed_peHermCLM N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) hh hR N a₀ t) i (-k)
    rw [hHt, neg_neg] at this; exact this
  · have := peEmbed_peEvenCLM N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) hh hR N a₀ t) i (modeVertReflect k)
    rw [hEt, modeVertReflect_invol] at this; exact this
  · by_cases hkm : k ∈ modeBox N
    · rw [peEmbed_apply_of_mem _ 0 hkm, peEmbed_apply_of_mem _ 1 hkm]
      have hDk := congrFun hDt ⟨k, hkm⟩
      simpa [peDivCLM, hk] using hDk
    · rw [peEmbed_apply_of_not_mem _ 0 hkm, peEmbed_apply_of_not_mem _ 1 hkm]; ring

end PEGalerkinODE

/-! ### 2. Uniform $H^3$ and $L^2(0, \delta; H^4)$ local bounds and automatic unclamping -/

section PEUniformLocalBounds

/-- Quadratic growth constant for the local $H^3$ PE energy differential inequality. -/
def peLocalQuadConst (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) : ℝ :=
  min ν₁ (min ν₂ ν₃) + 192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) / min ν₁ (min ν₂ ν₃)

@[simp] theorem peLocalQuadConst_def (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) :
    peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h =
      min ν₁ (min ν₂ ν₃) + 192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) / min ν₁ (min ν₂ ν₃) := rfl

theorem peLocalQuadConst_pos {ν₁ ν₂ ν₃ L₁ L₂ h : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) :
    0 < peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h := by
  rw [peLocalQuadConst_def]
  have hν : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hsc := sobolevConst_nonneg L₁ L₂ h
  positivity

/-- Explicit positive local existence horizon for PE initial data with $H^3$ norm squared `≤ M`. -/
def peLocalStep (ν₁ ν₂ ν₃ L₁ L₂ h M : ℝ) : ℝ :=
  1 / (8 * peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h * (M + 1))

@[simp] theorem peLocalStep_def (ν₁ ν₂ ν₃ L₁ L₂ h M : ℝ) :
    peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M =
      1 / (8 * peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h * (M + 1)) := rfl

theorem peLocalStep_pos {ν₁ ν₂ ν₃ L₁ L₂ h M : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hM : 0 ≤ M) : 0 < peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M := by
  rw [peLocalStep_def]
  have hc := peLocalQuadConst_pos (L₁ := L₁) (L₂ := L₂) (h := h) hν₁ hν₂ hν₃
  positivity

/-- Weighted spectral $H^s$ norm squared of a finite-dimensional state `x : PEState N`. -/
def peStateEnergy (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) : ℝ :=
  ∑ i : Fin 2, ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2

@[simp] theorem peStateEnergy_def (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    peStateEnergy L₁ L₂ h s N x =
      ∑ i : Fin 2, ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2 := rfl

/-- Weighted spectral dissipation `∑_i ∑_k (1 + |ξ_k|²)^s |ξ_k|² ‖x_i k‖²` on `PEState N`. -/
def peStateDissip (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) : ℝ :=
  ∑ i : Fin 2, ∑ k : ModeBoxSub N,
    modeWeight L₁ L₂ h s k.1 * modeFreqSq L₁ L₂ h k.1 * ‖x i k‖ ^ 2

@[simp] theorem peStateDissip_def (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    peStateDissip L₁ L₂ h s N x =
      ∑ i : Fin 2, ∑ k : ModeBoxSub N,
        modeWeight L₁ L₂ h s k.1 * modeFreqSq L₁ L₂ h k.1 * ‖x i k‖ ^ 2 := rfl

theorem peStateEnergy_nonneg (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    0 ≤ peStateEnergy L₁ L₂ h s N x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (modeWeight_pos s k.1).le (sq_nonneg _)

theorem peStateDissip_nonneg (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    0 ≤ peStateDissip L₁ L₂ h s N x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (modeWeight_pos s k.1).le (modeFreqSq_nonneg k.1)) (sq_nonneg _)

theorem peStateEnergy_succ_eq_add_dissip (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    peStateEnergy L₁ L₂ h (s + 1) N x =
      peStateEnergy L₁ L₂ h s N x + peStateDissip L₁ L₂ h s N x := by
  simp only [peStateEnergy_def, peStateDissip_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [modeWeight_def, modeWeight_def, pow_succ]; ring

theorem peStateEnergy_eq_tsum (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    peStateEnergy L₁ L₂ h s N x =
      ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖peEmbed N x i k‖ ^ 2 := by
  rw [peStateEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk]]
  rw [← Finset.sum_coe_sort (modeBox N)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem peStateEnergy_clampBall_le (L₁ L₂ h : ℝ) {R : ℝ} (hR : 0 ≤ R) (s N : ℕ) (x : PEState N) :
    peStateEnergy L₁ L₂ h s N (ballRetract R x) ≤ peStateEnergy L₁ L₂ h s N x := by
  by_cases hnorm : ‖x‖ ≤ R
  · rw [ballRetract_eq_self hnorm]
  · have hcl : ballRetract R x = (R / ‖x‖) • x := by
      change (if ‖x‖ ≤ R then x else (R / ‖x‖) • x) = _
      simp only [hnorm, ↓reduceIte]
    rw [hcl]
    push Not at hnorm
    have hlam_nn : 0 ≤ R / ‖x‖ := div_nonneg hR (norm_nonneg x)
    have hlam_le : R / ‖x‖ ≤ 1 := (div_le_one (lt_of_le_of_lt hR hnorm)).mpr hnorm.le
    have hlam_sq : (R / ‖x‖) ^ 2 ≤ 1 := by nlinarith
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hpt : ‖((R / ‖x‖) • x) i k‖ ^ 2 ≤ ‖x i k‖ ^ 2 := by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hlam_nn, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hlam_sq
    exact mul_le_mul_of_nonneg_left hpt (modeWeight_pos s k.1).le

theorem norm_sq_le_peStateEnergy (L₁ L₂ h : ℝ) (s N : ℕ) (x : PEState N) :
    ‖x‖ ^ 2 ≤ peStateEnergy L₁ L₂ h s N x := by
  have hnorm_le : ‖x‖ ≤ Real.sqrt (peStateEnergy L₁ L₂ h s N x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have h1 : ‖x i k‖ ^ 2 ≤ modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2 := by
      have hmw : 1 ≤ modeWeight L₁ L₂ h s k.1 := by
        rw [modeWeight_def]
        exact one_le_pow₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k.1])
      nlinarith [sq_nonneg ‖x i k‖]
    have h2 : modeWeight L₁ L₂ h s k.1 * ‖x i k‖ ^ 2 ≤ peStateEnergy L₁ L₂ h s N x := by
      have hk := Finset.single_le_sum
        (f := fun m : ModeBoxSub N ↦ modeWeight L₁ L₂ h s m.1 * ‖x i m‖ ^ 2)
        (fun m _ ↦ mul_nonneg (modeWeight_pos s m.1).le (sq_nonneg _)) (Finset.mem_univ k)
      exact hk.trans (Finset.single_le_sum
        (f := fun j : Fin 2 ↦ ∑ m : ModeBoxSub N, modeWeight L₁ L₂ h s m.1 * ‖x j m‖ ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (modeWeight_pos s m.1).le (sq_nonneg _))
        (Finset.mem_univ i))
    exact (Real.le_sqrt (norm_nonneg _) (peStateEnergy_nonneg L₁ L₂ h s N x)).mpr (h1.trans h2)
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (peStateEnergy L₁ L₂ h s N x)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hnorm_le 2
    _ = peStateEnergy L₁ L₂ h s N x := Real.sq_sqrt (peStateEnergy_nonneg L₁ L₂ h s N x)

theorem peStateEnergy_peTrunc_le (L₁ L₂ h : ℝ) (s N : ℕ) {a₀ : Fin 2 → Mode3 → ℂ}
    (ha₀ : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2) :
    peStateEnergy L₁ L₂ h s N (peTrunc N a₀) ≤
      ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heq : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h s k.1 * ‖peTrunc N a₀ i k‖ ^ 2) =
      ∑ k ∈ modeBox N, modeWeight L₁ L₂ h s k * ‖a₀ i k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (modeBox N)]; rfl
  rw [heq]
  exact (ha₀ i).sum_le_tsum (modeBox N) fun k _ ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)

/-- Integral $H^3$ energy inequality for the clamped Galerkin PE flow. -/
theorem peGalerkinSol_h3_integral_ineq {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hR : 0 ≤ R) (N : ℕ)
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let sol := peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
      hh hR N a₀
    peStateEnergy L₁ L₂ h 3 N (sol t) +
        min ν₁ (min ν₂ ν₃) * ∫ s in Ioo 0 t, peStateDissip L₁ L₂ h 3 N (sol s) ≤
      peStateEnergy L₁ L₂ h 3 N (sol 0) +
        peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h *
          ∫ s in Ioo 0 t, (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2 := by
  intro sol
  let f := peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hlip := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (L₁ := L₁) (L₂ := L₂) (R := R) hh hR N).choose_spec
  have hsol_cont : Continuous sol := continuous_peGalerkinSol hh hR N a₀
  have hf_cont : Continuous (fun s ↦ f (sol s)) := hlip.continuous.comp hsol_cont
  have hmode_id : ∀ (i : Fin 2) (k : ModeBoxSub N),
      ‖sol t i k‖ ^ 2 - ‖sol 0 i k‖ ^ 2 =
        2 * ∫ s in Ioo 0 t, (f (sol s) i k * starRingEnd ℂ (sol s i k)).re := fun i k ↦ by
    have hint : IntegrableOn (fun s ↦ f (sol s) i k) (Icc 0 t) volume :=
      ((continuous_apply_apply i k).comp hf_cont).continuousOn.integrableOn_Icc
    exact norm_sq_sub_eq_two_integral_complex (a := fun r ↦ sol r i k) hint
      (fun r hr ↦ by
        have h0 : sol 0 i k = a₀ i k.1 := by simp [sol]
        rw [h0]; exact peGalerkinSol_eq_add_integral hh hR N a₀ i k hr.1) t ⟨ht, le_rfl⟩
  have hre_cont : ∀ (i : Fin 2) (k : ModeBoxSub N),
      Continuous (fun s ↦ modeWeight L₁ L₂ h 3 k.1 *
        (2 * (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) := fun i k ↦
    continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp <|
      ((continuous_apply_apply i k).comp hf_cont).mul
      (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hsol_cont))))
  have henergy_id : peStateEnergy L₁ L₂ h 3 N (sol t) - peStateEnergy L₁ L₂ h 3 N (sol 0) =
      ∫ s in Ioo 0 t, ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
        (2 * ∑ i : Fin 2, (f (sol s) i k * starRingEnd ℂ (sol s i k)).re) := by
    have h1 : peStateEnergy L₁ L₂ h 3 N (sol t) - peStateEnergy L₁ L₂ h 3 N (sol 0) =
        ∑ i : Fin 2, ∑ k : ModeBoxSub N,
          ∫ s in Ioo 0 t, modeWeight L₁ L₂ h 3 k.1 *
            (2 * (f (sol s) i k * starRingEnd ℂ (sol s i k)).re) := by
      simp only [peStateEnergy_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, hmode_id i k, integral_const_mul, integral_const_mul]
    rw [h1]
    have hint_ik : ∀ (i : Fin 2) (k : ModeBoxSub N),
        IntegrableOn (fun s ↦ modeWeight L₁ L₂ h 3 k.1 *
          (2 * (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) (Ioo 0 t) volume := fun i k ↦
      (hre_cont i k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hinner : ∀ i : Fin 2,
        (∑ k : ModeBoxSub N, ∫ s in Ioo 0 t, modeWeight L₁ L₂ h 3 k.1 *
          (2 * (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) =
        ∫ s in Ioo 0 t, ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
          (2 * (f (sol s) i k * starRingEnd ℂ (sol s i k)).re) := fun i ↦
      (integral_finsetSum _ fun k _ ↦ hint_ik i k).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hpt : ∀ s : ℝ,
      (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
        (2 * ∑ i : Fin 2, (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) +
      νmin * peStateDissip L₁ L₂ h 3 N (sol s) ≤
      peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h * (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2 := by
    intro s
    set x := sol s
    set c := ballRetract R x
    have hdiv_s : ∀ k : Mode3, k 2 = 0 →
        (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed N x 0 k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed N x 1 k = 0 :=
      (peGalerkinSol_symmetries hh hR N h0_herm h0_even h0_div s).2.2
    let Nconv : Fin 2 → Mode3 → ℂ := fun i k ↦
      convect3DCoeff L₁ L₂ h (peEmbed N c) (baroclinicCoeff L₁ L₂ h (peEmbed N c))
        (peEmbed N c i) k
    have hmode_bd : ∀ k : ModeBoxSub N,
        modeWeight L₁ L₂ h 3 k.1 *
          (2 * ∑ i : Fin 2, (f x i k * starRingEnd ℂ (x i k)).re) ≤
        -νmin * modeWeight L₁ L₂ h 3 k.1 * modeFreqSq L₁ L₂ h k.1 *
            (∑ i : Fin 2, ‖x i k‖ ^ 2) +
          νmin * modeWeight L₁ L₂ h 3 k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) +
          νmin⁻¹ * modeWeight L₁ L₂ h 2 k.1 * (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2) := by
      intro k
      have hdiv_k : k.1 2 = 0 →
          (modeFreq L₁ L₂ h k.1 0 : ℂ) * x 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * x 1 k = 0 := by
        intro hk2
        have h := hdiv_s k.1 hk2
        rwa [peEmbed_apply_of_mem x 0 k.2, peEmbed_apply_of_mem x 1 k.2] at h
      have hinner_eq : ∑ i : Fin 2, f x i k * starRingEnd ℂ (x i k) =
          (∑ i : Fin 2, (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k -
            coriolisCoeff γ (peEmbed N x) i k.1) * starRingEnd ℂ (x i k)) -
          ∑ i : Fin 2, Nconv i k.1 * starRingEnd ℂ (x i k) := by
        have hsub : ∀ i : Fin 2, f x i k * starRingEnd ℂ (x i k) =
            peLinear ν₁ ν₂ ν₃ γ L₁ L₂ h N x i k * starRingEnd ℂ (x i k) -
              peBilin L₁ L₂ h N c c i k * starRingEnd ℂ (x i k) := fun i ↦ by
          simp only [f, peGalerkinField_def, Pi.sub_apply, c]; ring
        simp_rw [hsub, Finset.sum_sub_distrib]
        congr 1
        · exact leray2D_inner_eq L₁ L₂ h k.1 _ (fun j ↦ x j k) hdiv_k
        · exact leray2D_inner_eq L₁ L₂ h k.1 _ (fun j ↦ x j k) hdiv_k
      have hre_eq : ∑ i : Fin 2, (f x i k * starRingEnd ℂ (x i k)).re =
          -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) -
            ∑ i : Fin 2, (Nconv i k.1 * starRingEnd ℂ (x i k)).re := by
        have h1 := congrArg Complex.re hinner_eq
        simp only [Complex.re_sum, Complex.sub_re] at h1
        rw [h1]
        congr 1
        have hcor := coriolisCoeff_inner_re_eq_zero γ (peEmbed N x) k.1
        have hcor' : ∑ i : Fin 2, (coriolisCoeff γ (peEmbed N x) i k.1 *
            starRingEnd ℂ (x i k)).re = 0 := by
          simpa [peEmbed_apply_of_mem x _ k.2] using hcor
        have hvisc_sum : ∑ i : Fin 2, ((-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k -
            coriolisCoeff γ (peEmbed N x) i k.1) * starRingEnd ℂ (x i k)).re =
            -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) -
            ∑ i : Fin 2, (coriolisCoeff γ (peEmbed N x) i k.1 * starRingEnd ℂ (x i k)).re := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_mul, Complex.sub_re]
          congr 1
          have hmul : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * x i k *
              starRingEnd ℂ (x i k)).re =
              -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖x i k‖ ^ 2 := by
            rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            norm_cast
          exact hmul
        rw [hvisc_sum, hcor', sub_zero]
      have hvisc_lb : νmin * modeFreqSq L₁ L₂ h k.1 ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 :=
        min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k.1
      have hsum_nn : 0 ≤ ∑ i : Fin 2, ‖x i k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hyoung : -2 * modeWeight L₁ L₂ h 3 k.1 *
            (∑ i : Fin 2, (Nconv i k.1 * starRingEnd ℂ (x i k)).re) ≤
          νmin⁻¹ * modeWeight L₁ L₂ h 2 k.1 * (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2) +
            νmin * modeWeight L₁ L₂ h 4 k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hre_le : -(Nconv i k.1 * starRingEnd ℂ (x i k)).re ≤ ‖Nconv i k.1‖ * ‖x i k‖ := by
          have h := Complex.neg_re (Nconv i k.1 * starRingEnd ℂ (x i k))
          rw [← h]
          exact (Complex.re_le_norm _).trans_eq (by rw [norm_neg, norm_mul, Complex.norm_conj])
        have hmw1_sq : modeWeight L₁ L₂ h 1 k.1 ^ 2 = modeWeight L₁ L₂ h 2 k.1 := by
          simp only [modeWeight_def]; ring
        have hmw2_sq : modeWeight L₁ L₂ h 2 k.1 ^ 2 = modeWeight L₁ L₂ h 4 k.1 := by
          simp only [modeWeight_def]; ring
        have hmw3_fac : modeWeight L₁ L₂ h 3 k.1 =
            modeWeight L₁ L₂ h 1 k.1 * modeWeight L₁ L₂ h 2 k.1 := by
          simp only [modeWeight_def]; ring
        have hsq : 0 ≤ (modeWeight L₁ L₂ h 1 k.1 * ‖Nconv i k.1‖ -
            νmin * modeWeight L₁ L₂ h 2 k.1 * ‖x i k‖) ^ 2 := sq_nonneg _
        have hscaled : 2 * modeWeight L₁ L₂ h 3 k.1 * (‖Nconv i k.1‖ * ‖x i k‖) ≤
            νmin⁻¹ * modeWeight L₁ L₂ h 2 k.1 * ‖Nconv i k.1‖ ^ 2 +
              νmin * modeWeight L₁ L₂ h 4 k.1 * ‖x i k‖ ^ 2 := by
          have h1 : 2 * νmin * modeWeight L₁ L₂ h 3 k.1 * (‖Nconv i k.1‖ * ‖x i k‖) ≤
              modeWeight L₁ L₂ h 2 k.1 * ‖Nconv i k.1‖ ^ 2 +
                νmin ^ 2 * modeWeight L₁ L₂ h 4 k.1 * ‖x i k‖ ^ 2 := by
            have hexp : (modeWeight L₁ L₂ h 1 k.1 * ‖Nconv i k.1‖ -
                νmin * modeWeight L₁ L₂ h 2 k.1 * ‖x i k‖) ^ 2 =
                modeWeight L₁ L₂ h 2 k.1 * ‖Nconv i k.1‖ ^ 2 +
                  νmin ^ 2 * modeWeight L₁ L₂ h 4 k.1 * ‖x i k‖ ^ 2 -
                  2 * νmin * modeWeight L₁ L₂ h 3 k.1 * (‖Nconv i k.1‖ * ‖x i k‖) := by
              simp only [modeWeight_def]; ring
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν_pos.le)
          have hinv : νmin⁻¹ * νmin = 1 := inv_mul_cancel₀ hν_pos.ne'
          have hL : νmin⁻¹ * (2 * νmin * modeWeight L₁ L₂ h 3 k.1 * (‖Nconv i k.1‖ * ‖x i k‖)) =
              2 * modeWeight L₁ L₂ h 3 k.1 * (‖Nconv i k.1‖ * ‖x i k‖) := by
            field_simp [hν_pos.ne']
          have hR : νmin⁻¹ * (modeWeight L₁ L₂ h 2 k.1 * ‖Nconv i k.1‖ ^ 2 +
                νmin ^ 2 * modeWeight L₁ L₂ h 4 k.1 * ‖x i k‖ ^ 2) =
              νmin⁻¹ * modeWeight L₁ L₂ h 2 k.1 * ‖Nconv i k.1‖ ^ 2 +
                νmin * modeWeight L₁ L₂ h 4 k.1 * ‖x i k‖ ^ 2 := by
            field_simp [hν_pos.ne']
          linarith
        have hmw3_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k.1).le
        have hre_mul := mul_le_mul_of_nonneg_left hre_le
          (show 0 ≤ 2 * modeWeight L₁ L₂ h 3 k.1 by linarith)
        nlinarith
      have hmw4 : modeWeight L₁ L₂ h 4 k.1 =
          modeWeight L₁ L₂ h 3 k.1 + modeWeight L₁ L₂ h 3 k.1 * modeFreqSq L₁ L₂ h k.1 := by
        simp only [modeWeight_def]; ring
      rw [hre_eq]
      have hmw3_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k.1).le
      have hv_term : -2 * modeWeight L₁ L₂ h 3 k.1 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
            (∑ i : Fin 2, ‖x i k‖ ^ 2) ≤
          -2 * νmin * modeWeight L₁ L₂ h 3 k.1 * modeFreqSq L₁ L₂ h k.1 *
            (∑ i : Fin 2, ‖x i k‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hvisc_lb hsum_nn]
      have hmw4_mul : νmin * modeWeight L₁ L₂ h 4 k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) =
          νmin * modeWeight L₁ L₂ h 3 k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) +
            νmin * modeWeight L₁ L₂ h 3 k.1 * modeFreqSq L₁ L₂ h k.1 *
              (∑ i : Fin 2, ‖x i k‖ ^ 2) := by
        rw [hmw4]; ring
      have hlhs_eq : modeWeight L₁ L₂ h 3 k.1 *
          (2 * (-anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) -
            ∑ i : Fin 2, (Nconv i k.1 * starRingEnd ℂ (x i k)).re)) =
          -2 * modeWeight L₁ L₂ h 3 k.1 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
            (∑ i : Fin 2, ‖x i k‖ ^ 2) +
          (-2 * modeWeight L₁ L₂ h 3 k.1 *
            ∑ i : Fin 2, (Nconv i k.1 * starRingEnd ℂ (x i k)).re) := by ring
      linarith
    have hsum_bd := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmode_bd k
    have hc_summ : ∀ (r : ℕ) (i : Fin 2),
        Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h r k * ‖peEmbed N c i k‖ ^ 2 := fun r i ↦
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk]
    have hw_summ : Summable fun k : Mode3 ↦
        modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (peEmbed N c) k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
        simp [baroclinicCoeff_def, peEmbed_apply_of_not_mem _ _ hk]
    have hw_le : (∑' k : Mode3,
        modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (peEmbed N c) k‖ ^ 2) ≤
        h ^ 2 * peStateEnergy L₁ L₂ h 3 N c := by
      have hpt_w : ∀ k : Mode3,
          modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (peEmbed N c) k‖ ^ 2 ≤
          h ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 0 k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 1 k‖ ^ 2) := fun k ↦ by
        have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh (peEmbed N c) k
        have hmw3 : modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
          have heq : modeWeight L₁ L₂ h 3 k =
              modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
            rw [modeWeight_def, modeWeight_def, pow_succ]
          nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k]
        have h1 := mul_le_mul_of_nonneg_left hb
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        have h2 := mul_le_mul_of_nonneg_right hmw3
          (show 0 ≤ ‖peEmbed N c 0 k‖ ^ 2 + ‖peEmbed N c 1 k‖ ^ 2 by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
        calc modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (peEmbed N c) k‖ ^ 2
            ≤ modeWeight L₁ L₂ h 2 k *
                (h ^ 2 * modeFreqSq L₁ L₂ h k *
                  (‖peEmbed N c 0 k‖ ^ 2 + ‖peEmbed N c 1 k‖ ^ 2)) := h1
          _ = h ^ 2 * (modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k *
                (‖peEmbed N c 0 k‖ ^ 2 + ‖peEmbed N c 1 k‖ ^ 2)) := by ring
          _ ≤ h ^ 2 * (modeWeight L₁ L₂ h 3 k *
                (‖peEmbed N c 0 k‖ ^ 2 + ‖peEmbed N c 1 k‖ ^ 2)) := h3
          _ = h ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 0 k‖ ^ 2 +
                modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 1 k‖ ^ 2) := by ring
      have hdom := ((hc_summ 3 0).add (hc_summ 3 1)).mul_left (h ^ 2)
      calc _ ≤ ∑' k : Mode3, h ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 0 k‖ ^ 2 +
              modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 1 k‖ ^ 2) :=
            hw_summ.tsum_le_tsum hpt_w hdom
        _ = h ^ 2 * ((∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 0 k‖ ^ 2) +
              (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 1 k‖ ^ 2)) := by
            rw [tsum_mul_left, (hc_summ 3 0).tsum_add (hc_summ 3 1)]
        _ = h ^ 2 * peStateEnergy L₁ L₂ h 3 N c := by
            rw [peStateEnergy_eq_tsum, Fin.sum_univ_two]
    have h2_le_3 : ∀ i : Fin 2,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peEmbed N c i k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c i k‖ ^ 2 := fun i ↦
      (hc_summ 2 i).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (modeWeight_mono_order (by decide : 2 ≤ 3) k) (sq_nonneg _)) (hc_summ 3 i)
    have hN_bd : ∀ i : Fin 2,
        Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2) ≤
          192 * sobolevConst L₁ L₂ h * ((1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c i k‖ ^ 2) := fun i ↦ by
      obtain ⟨hs_i, hb_i⟩ := convect3DCoeff_h2_bound hL₁ hL₂ hh (hc_summ 2) hw_summ (hc_summ 3 i)
      refine ⟨hs_i, hb_i.trans ?_⟩
      have hsc := sobolevConst_nonneg L₁ L₂ h
      have hsum_c : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peEmbed N c 0 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peEmbed N c 1 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (peEmbed N c) k‖ ^ 2) ≤
          (1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c := by
        have he3 := peStateEnergy_eq_tsum L₁ L₂ h 3 N c
        rw [Fin.sum_univ_two] at he3
        linarith [h2_le_3 0, h2_le_3 1, hw_le]
      have hg3_nn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c i k‖ ^ 2 :=
        tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_c (by positivity)) hg3_nn
    have hN_fin_le : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
          (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2)) ≤
        192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N x ^ 2 := by
      have hsw : (∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 2 k.1 *
            (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2)) =
          ∑ i : Fin 2, ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort (modeBox N)]
      rw [hsw]
      have hle_tsum : (∑ i : Fin 2, ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2) ≤
          ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hN_bd i).1.sum_le_tsum (modeBox N) fun k _ ↦
          mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
      have htsum_le : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖Nconv i k‖ ^ 2) ≤
          192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c ^ 2 := by
        have h0 := (hN_bd 0).2
        have h1 := (hN_bd 1).2
        have he3 := peStateEnergy_eq_tsum L₁ L₂ h 3 N c
        rw [Fin.sum_univ_two] at he3 ⊢
        have hfac : 192 * sobolevConst L₁ L₂ h * ((1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 0 k‖ ^ 2) +
            192 * sobolevConst L₁ L₂ h * ((1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c) *
              (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖peEmbed N c 1 k‖ ^ 2) =
            192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * peStateEnergy L₁ L₂ h 3 N c ^ 2 := by
          rw [← mul_add, ← he3]; ring
        linarith
      have hcl := peStateEnergy_clampBall_le L₁ L₂ h hR 3 N x
      have hcl_sq : peStateEnergy L₁ L₂ h 3 N c ^ 2 ≤ peStateEnergy L₁ L₂ h 3 N x ^ 2 :=
        pow_le_pow_left₀ (peStateEnergy_nonneg L₁ L₂ h 3 N c) hcl 2
      have hsc := sobolevConst_nonneg L₁ L₂ h
      exact (hle_tsum.trans htsum_le).trans (mul_le_mul_of_nonneg_left hcl_sq (by positivity))
    have hD_rew : ∑ k : ModeBoxSub N,
        -νmin * modeWeight L₁ L₂ h 3 k.1 * modeFreqSq L₁ L₂ h k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) =
        -νmin * peStateDissip L₁ L₂ h 3 N x := by
      rw [peStateDissip_def, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hE_rew : ∑ k : ModeBoxSub N,
        νmin * modeWeight L₁ L₂ h 3 k.1 * (∑ i : Fin 2, ‖x i k‖ ^ 2) =
        νmin * peStateEnergy L₁ L₂ h 3 N x := by
      rw [peStateEnergy_def, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hN_rew : ∑ k : ModeBoxSub N,
        νmin⁻¹ * modeWeight L₁ L₂ h 2 k.1 * (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2) =
        νmin⁻¹ * ∑ k : ModeBoxSub N,
          modeWeight L₁ L₂ h 2 k.1 * (∑ i : Fin 2, ‖Nconv i k.1‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [Finset.sum_add_distrib, hD_rew, hE_rew, hN_rew] at hsum_bd
    have hN_scaled := mul_le_mul_of_nonneg_left hN_fin_le (inv_nonneg.mpr hν_pos.le)
    have hE_nn := peStateEnergy_nonneg L₁ L₂ h 3 N x
    have hsc := sobolevConst_nonneg L₁ L₂ h
    have hdiv_rew : νmin⁻¹ * (192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) *
        peStateEnergy L₁ L₂ h 3 N x ^ 2) =
        (192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) / νmin) * peStateEnergy L₁ L₂ h 3 N x ^ 2 := by
      ring
    rw [peLocalQuadConst_def]
    have h1 : peStateEnergy L₁ L₂ h 3 N x ≤ (1 + peStateEnergy L₁ L₂ h 3 N x) ^ 2 := by nlinarith
    have h2 : peStateEnergy L₁ L₂ h 3 N x ^ 2 ≤ (1 + peStateEnergy L₁ L₂ h 3 N x) ^ 2 := by
      nlinarith
    have hc2_nn : 0 ≤ 192 * sobolevConst L₁ L₂ h * (1 + h ^ 2) / νmin := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hν_pos.le, mul_le_mul_of_nonneg_left h2 hc2_nn]
  have hcont_E : Continuous (fun s ↦ peStateEnergy L₁ L₂ h 3 N (sol s)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2)
  have hcont_D : Continuous (fun s ↦ peStateDissip L₁ L₂ h 3 N (sol s)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hsol_cont).norm.pow 2)
  have hcont_L : Continuous (fun s ↦ ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
      (2 * ∑ i : Fin 2, (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ Complex.continuous_re.comp <|
        ((continuous_apply_apply i k).comp hf_cont).mul
        (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hsol_cont))))
  have hint_L : IntegrableOn (fun s ↦ ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 3 k.1 *
      (2 * ∑ i : Fin 2, (f (sol s) i k * starRingEnd ℂ (sol s i k)).re)) (Ioo 0 t) volume :=
    hcont_L.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_D : IntegrableOn (fun s ↦ νmin * peStateDissip L₁ L₂ h 3 N (sol s))
      (Ioo 0 t) volume :=
    (hcont_D.const_mul νmin).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_R : IntegrableOn
      (fun s ↦ peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h * (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2)
      (Ioo 0 t) volume :=
    (((continuous_const.add hcont_E).pow 2).const_mul
      (peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hint_mono := setIntegral_mono_on (hint_L.add hint_D) hint_R measurableSet_Ioo
    fun s _ ↦ hpt s
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hint_L hint_D, integral_const_mul, integral_const_mul] at hint_mono
  dsimp only [νmin] at hint_mono
  linarith

/-- Uniform-in-`N` local $H^3$ bound, automatic unclamping, and $L^2(0, \delta; H^4)$ bound for
the Galerkin PE approximations on `[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]`. -/
theorem peGalerkinSol_uniform_bounds {ν₁ ν₂ ν₃ γ L₁ L₂ h M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM : 0 ≤ M)
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    (h0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2)
    (h0_le : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2) ≤ M) (N : ℕ) :
    let δ := peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M
    let R := Real.sqrt (2 * M + 1)
    let sol := peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
      (R := R) hh (Real.sqrt_nonneg (2 * M + 1)) N a₀
    (∀ t ∈ Icc 0 δ, peStateEnergy L₁ L₂ h 3 N (sol t) ≤ 2 * M + 1) ∧
    (∀ t ∈ Icc 0 δ, ballRetract R (sol t) = sol t) ∧
    ∫ s in Icc 0 δ, peStateEnergy L₁ L₂ h 4 N (sol s) ≤
      (δ + (min ν₁ (min ν₂ ν₃))⁻¹) * (2 * M + 1) := by
  intro δ R sol
  have hν_pos : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hC_pos : 0 < peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h := peLocalQuadConst_pos hν₁ hν₂ hν₃
  have hδ_pos : 0 < δ := peLocalStep_pos hν₁ hν₂ hν₃ hM
  have hE_cont : Continuous (fun t ↦ peStateEnergy L₁ L₂ h 3 N (sol t)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul
        (((continuous_apply_apply i k).comp
          (continuous_peGalerkinSol hh (Real.sqrt_nonneg (2 * M + 1)) N a₀)).norm.pow 2)
  have hE0 : peStateEnergy L₁ L₂ h 3 N (sol 0) ≤ M := by
    rw [show sol 0 = peTrunc N a₀ from
      peGalerkinSol_zero hh (Real.sqrt_nonneg (2 * M + 1)) N a₀]
    exact (peStateEnergy_peTrunc_le L₁ L₂ h 3 N h0_h3).trans h0_le
  have hE_le : ∀ t ∈ Icc 0 δ, peStateEnergy L₁ L₂ h 3 N (sol t) ≤ 2 * M + 1 := by
    refine quadratic_escape_bound hM hC_pos le_rfl hE_cont.continuousOn
      (fun t _ ↦ peStateEnergy_nonneg L₁ L₂ h 3 N (sol t)) hE0 fun t ht ↦ ?_
    have hineq := peGalerkinSol_h3_integral_ineq (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh
      (Real.sqrt_nonneg (2 * M + 1)) N h0_herm h0_even h0_div ht.1
    have hd_nn : 0 ≤ ∫ s in Ioo 0 t, peStateDissip L₁ L₂ h 3 N (sol s) :=
      setIntegral_nonneg measurableSet_Ioo fun s _ ↦ peStateDissip_nonneg L₁ L₂ h 3 N (sol s)
    nlinarith
  have hunclamp : ∀ t ∈ Icc 0 δ, ballRetract R (sol t) = sol t := fun t ht ↦ by
    refine ballRetract_eq_self ?_
    have hsq := (norm_sq_le_peStateEnergy L₁ L₂ h 3 N (sol t)).trans (hE_le t ht)
    exact (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr hsq
  refine ⟨hE_le, hunclamp, ?_⟩
  have hineqδ := peGalerkinSol_h3_integral_ineq (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh
    (Real.sqrt_nonneg (2 * M + 1)) N h0_herm h0_even h0_div hδ_pos.le
  have hsq_le : (∫ s in Ioo 0 δ, (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2) ≤
      δ * (2 * M + 2) ^ 2 := by
    have hint_sq : IntegrableOn (fun s ↦ (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2)
        (Ioo 0 δ) volume :=
      ((continuous_const.add hE_cont).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    calc ∫ s in Ioo 0 δ, (1 + peStateEnergy L₁ L₂ h 3 N (sol s)) ^ 2
        ≤ ∫ _ in Ioo 0 δ, (2 * M + 2) ^ 2 := by
          refine setIntegral_mono_on hint_sq (integrableOn_const (hs := by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun s hs ↦ ?_
          exact pow_le_pow_left₀ (by linarith [peStateEnergy_nonneg L₁ L₂ h 3 N (sol s)])
            (by linarith [hE_le s ⟨hs.1.le, hs.2.le⟩]) 2
      _ = δ * (2 * M + 2) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul]
  have hCδ : peLocalQuadConst ν₁ ν₂ ν₃ L₁ L₂ h * (δ * (2 * M + 2) ^ 2) = (M + 1) / 2 := by
    dsimp only [δ, peLocalStep]
    field_simp [hC_pos.ne', (show (0 : ℝ) < M + 1 by linarith).ne']
    ring
  have hD_int_le : (∫ s in Ioo 0 δ, peStateDissip L₁ L₂ h 3 N (sol s)) ≤
      (min ν₁ (min ν₂ ν₃))⁻¹ * (2 * M + 1) := by
    have hEδ_nn := peStateEnergy_nonneg L₁ L₂ h 3 N (sol δ)
    have h1 : min ν₁ (min ν₂ ν₃) * ∫ s in Ioo 0 δ, peStateDissip L₁ L₂ h 3 N (sol s) ≤
        2 * M + 1 := by
      have := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul] at h2
    exact h2
  have hE_int_le : (∫ s in Ioo 0 δ, peStateEnergy L₁ L₂ h 3 N (sol s)) ≤ δ * (2 * M + 1) := by
    calc ∫ s in Ioo 0 δ, peStateEnergy L₁ L₂ h 3 N (sol s)
        ≤ ∫ _ in Ioo 0 δ, (2 * M + 1) := by
          refine setIntegral_mono_on (hE_cont.continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) (integrableOn_const (hs := by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun s hs ↦ hE_le s ⟨hs.1.le, hs.2.le⟩
      _ = δ * (2 * M + 1) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ_pos.le, smul_eq_mul]
  have hD_cont : Continuous (fun t ↦ peStateDissip L₁ L₂ h 3 N (sol t)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul
        (((continuous_apply_apply i k).comp
          (continuous_peGalerkinSol hh (Real.sqrt_nonneg (2 * M + 1)) N a₀)).norm.pow 2)
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hrew : (fun s ↦ peStateEnergy L₁ L₂ h 4 N (sol s)) =
      fun s ↦ peStateEnergy L₁ L₂ h 3 N (sol s) + peStateDissip L₁ L₂ h 3 N (sol s) :=
    funext fun s ↦ peStateEnergy_succ_eq_add_dissip L₁ L₂ h 3 N (sol s)
  rw [hrew, integral_add (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hD_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  linarith

end PEUniformLocalBounds

end TauCeti.PDE
