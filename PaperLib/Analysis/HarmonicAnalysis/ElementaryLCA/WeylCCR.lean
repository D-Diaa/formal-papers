/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ElementaryLCA.PhaseSpace
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Weyl Displacement Operators and Canonical Commutation Relations

This module constructs shift, modulation, and Weyl displacement operators on the elementary
configuration group $M = \mathbb{R}^p \times \mathbb{Z}^q \times F_c$ across pointwise
functions, the Schwartz–Bruhat space `ConfigSchwartz p q c`, the Hilbert space `ConfigL2 p q c`,
and the continuous antilinear dual `ConfigTemperedDual p q c`, together with their canonical
commutation relations and compatibility with finite-dimensional qudit Pauli operators.

## Main declarations

- `ElementaryLCA.ConfigSchwartz`, `ElementaryLCA.ConfigTemperedDual`, `ElementaryLCA.ConfigL2`:
  Schwartz space $\mathscr{S}(M)$, continuous antidual $\mathscr{S}'(M)$, and $L^2(M)$.
- `ElementaryLCA.configShiftFun`, `ElementaryLCA.configModulateFun`, `ElementaryLCA.weylDispFun`:
  pointwise translation, modulation, and Weyl displacement operators with CCR identities.
- `ElementaryLCA.configShiftCLM`, `ElementaryLCA.configModulateCLM`, `ElementaryLCA.weylDispCLM`:
  continuous $\mathbb{C}$-linear operators on $\mathscr{S}(M)$ satisfying the projective Weyl law.
- `ElementaryLCA.shiftUnit`, `ElementaryLCA.modulateUnit`, `ElementaryLCA.weylDispUnit`:
  unitary linear isometries on $L^2(M)$ with adjoint formula
  `weylDispUnit_symm`.
- `ElementaryLCA.weylDispAdjCLM`, `ElementaryLCA.weylDispDual`,
  `ElementaryLCA.phaseWeylDispCLM`: formal adjoint, transposed action on $\mathscr{S}'(M)$, and
  phase-adjusted Weyl operators.
- `ElementaryLCA.finiteQuditDisp_eq_matrix_mulVec`: compatibility of $D(a, b)$ on $\mathbb{Z}/d$
  with `Matrix.quditPhase` and `Matrix.quditShift`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix Real

namespace ElementaryLCA

/-! ### Schwartz space, antilinear tempered dual, and L² space on configuration groups -/

section Spaces

/-- Schwartz–Bruhat space $\mathscr{S}(M)$ on `ConfigGroup p q c`. -/
abbrev ConfigSchwartz (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] : Type :=
  SchwartzBruhat.ElemLieSchwartz p 0 q (FiniteCyclicProd c)

/-- Continuous antilinear dual $\mathscr{S}'(M)$ on `ConfigSchwartz p q c`. -/
abbrev ConfigTemperedDual (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] : Type :=
  ConfigSchwartz p q c →L⋆[ℂ] ℂ

/-- Hilbert space $L^2(M)$ with respect to `configHaarMeasure p q c`. -/
abbrev ConfigL2 (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (configHaarMeasure p q c)

end Spaces

/-! ### Pointwise translation, modulation, and Weyl displacement operators -/

section PointwiseCCR

/-- Translation operator $(T_m \psi)(r) = \psi(r + m)$ on functions $M \to \mathbb{C}$. -/
def configShiftFun {p q k : ℕ} {c : Fin k → ℕ} (m : ConfigGroup p q c)
    (ψ : ConfigGroup p q c → ℂ) (r : ConfigGroup p q c) : ℂ :=
  ψ (r + m)

/-- Definitional unfolding of `ElementaryLCA.configShiftFun`. -/
theorem configShiftFun_def {p q k : ℕ} {c : Fin k → ℕ} (m : ConfigGroup p q c)
    (ψ : ConfigGroup p q c → ℂ) :
    configShiftFun m ψ = fun r ↦ ψ (r + m) := by rfl

@[simp]
theorem configShiftFun_apply {p q k : ℕ} {c : Fin k → ℕ} (m : ConfigGroup p q c)
    (ψ : ConfigGroup p q c → ℂ) (r : ConfigGroup p q c) :
    configShiftFun m ψ r = ψ (r + m) := by rfl

@[simp]
theorem configShiftFun_zero {p q k : ℕ} {c : Fin k → ℕ} (ψ : ConfigGroup p q c → ℂ) :
    configShiftFun (0 : ConfigGroup p q c) ψ = ψ := by
  ext r; simp [configShiftFun]

theorem configShiftFun_add {p q k : ℕ} {c : Fin k → ℕ} (m₁ m₂ : ConfigGroup p q c)
    (ψ : ConfigGroup p q c → ℂ) :
    configShiftFun m₁ (configShiftFun m₂ ψ) = configShiftFun (m₁ + m₂) ψ := by
  ext r; simp [configShiftFun, add_assoc, add_comm m₁ m₂]

/-- Modulation operator $(M_s \psi)(r) = \langle r, s \rangle \psi(r)$ on $M \to \mathbb{C}$. -/
def configModulateFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) (r : ConfigGroup p q c) : ℂ :=
  (configPairing r s : ℂ) * ψ r

/-- Definitional unfolding of `ElementaryLCA.configModulateFun`. -/
theorem configModulateFun_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) :
    configModulateFun s ψ = fun r ↦ (configPairing r s : ℂ) * ψ r := by rfl

@[simp]
theorem configModulateFun_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) (r : ConfigGroup p q c) :
    configModulateFun s ψ r = (configPairing r s : ℂ) * ψ r := by rfl

@[simp]
theorem configModulateFun_zero {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (ψ : ConfigGroup p q c → ℂ) :
    configModulateFun (0 : DualConfigGroup p q c) ψ = ψ := by
  ext r; simp [configModulateFun]

theorem configModulateFun_add {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s₁ s₂ : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) :
    configModulateFun s₁ (configModulateFun s₂ ψ) = configModulateFun (s₁ + s₂) ψ := by
  ext r
  simp only [configModulateFun_apply, configPairing_add_right, Circle.coe_mul]
  ring

/-- Weyl displacement operator $D(m, s) = M_s T_m$ on functions $M \to \mathbb{C}$. -/
def weylDispFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (ψ : ConfigGroup p q c → ℂ) : ConfigGroup p q c → ℂ :=
  configModulateFun z.2 (configShiftFun z.1 ψ)

/-- Definitional unfolding of `ElementaryLCA.weylDispFun`. -/
theorem weylDispFun_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (ψ : ConfigGroup p q c → ℂ) :
    weylDispFun z ψ = configModulateFun z.2 (configShiftFun z.1 ψ) := by rfl

@[simp]
theorem weylDispFun_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (ψ : ConfigGroup p q c → ℂ) (r : ConfigGroup p q c) :
    weylDispFun z ψ r = (configPairing r z.2 : ℂ) * ψ (r + z.1) := by rfl

theorem configShiftFun_comp_configModulateFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) :
    configShiftFun m (configModulateFun s ψ) =
      (configPairing m s : ℂ) • configModulateFun s (configShiftFun m ψ) := by
  ext r
  simp only [configShiftFun_apply, configModulateFun_apply, Pi.smul_apply, smul_eq_mul,
    configPairing_add_left, Circle.coe_mul]
  ring

theorem configModulateFun_comp_configShiftFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) (ψ : ConfigGroup p q c → ℂ) :
    configModulateFun s (configShiftFun m ψ) =
      star (configPairing m s : ℂ) • configShiftFun m (configModulateFun s ψ) := by
  ext r
  have hinv : star (configPairing m s : ℂ) * (configPairing m s : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [Pi.smul_apply, smul_eq_mul, configShiftFun_comp_configModulateFun]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hinv, one_mul]

@[simp]
theorem weylDispFun_zero {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (ψ : ConfigGroup p q c → ℂ) :
    weylDispFun (0 : PhaseSpace p q c) ψ = ψ := by
  simp [weylDispFun]

theorem weylDispFun_comp {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) (ψ : ConfigGroup p q c → ℂ) :
    weylDispFun u (weylDispFun v ψ) =
      (phaseCocycle u v : ℂ) • weylDispFun (u + v) ψ := by
  ext r
  simp only [weylDispFun_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    phaseCocycle_def, configPairing_add_left, configPairing_add_right, Circle.coe_mul, add_assoc]
  ring

theorem weylDispFun_comm {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) (ψ : ConfigGroup p q c → ℂ) :
    weylDispFun u (weylDispFun v ψ) =
      (symplecticBicharacter u v : ℂ) • weylDispFun v (weylDispFun u ψ) := by
  rw [weylDispFun_comp u v ψ, weylDispFun_comp v u ψ, add_comm u v]
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, symplecticBicharacter_def, Circle.coe_mul,
    Circle.coe_inv_eq_conj]
  have hunit : (phaseCocycle v u : ℂ) * star (phaseCocycle v u : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  calc (phaseCocycle u v : ℂ) * weylDispFun (v + u) ψ r
      = ((phaseCocycle u v : ℂ) *
          ((phaseCocycle v u : ℂ) * star (phaseCocycle v u : ℂ))) *
            weylDispFun (v + u) ψ r := by rw [hunit, mul_one]
    _ = (phaseCocycle u v : ℂ) * star (phaseCocycle v u : ℂ) *
          ((phaseCocycle v u : ℂ) * weylDispFun (v + u) ψ r) := by ring

end PointwiseCCR

/-! ### Continuous linear Weyl operators on Schwartz space $\mathscr{S}(M)$ -/

section SchwartzCCR

private lemma toContElem_add_config {p q k : ℕ} {c : Fin k → ℕ}
    (q0 : SchwartzBruhat.ContPart p 0) (z : Fin q → ℤ) (a : FiniteCyclicProd c)
    (m : ConfigGroup p q c) :
    SchwartzBruhat.toContElem q0 z a + m =
      SchwartzBruhat.toContElem (q0 + (m.1, 0)) (z + m.2.2.1) (a + m.2.2.2) := by
  ext <;> simp [SchwartzBruhat.toContElem_def]

private lemma elemWeight_le_mul_add {n r : ℕ}
    (x x0 : EuclideanSpace ℝ (Fin n)) (z z0 : Fin r → ℤ) :
    SchwartzBruhat.elemWeight x z ≤
      SchwartzBruhat.elemWeight x0 z0 * SchwartzBruhat.elemWeight (x + x0) (z + z0) := by
  have hx : ‖x‖ ≤ ‖x + x0‖ + ‖x0‖ := by
    calc ‖x‖ = ‖(x + x0) - x0‖ := by simp
      _ ≤ ‖x + x0‖ + ‖x0‖ := norm_sub_le _ _
  have hz : ∑ i : Fin r, |(z i : ℝ)| ≤
      (∑ i : Fin r, |((z + z0) i : ℝ)|) + ∑ i : Fin r, |(z0 i : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (z i : ℝ) = ((z + z0) i : ℝ) - (z0 i : ℝ) := by simp
    rw [hi]; exact abs_sub _ _
  have hw1 : 1 ≤ SchwartzBruhat.elemWeight (x + x0) (z + z0) :=
    SchwartzBruhat.one_le_elemWeight _ _
  have h1 : SchwartzBruhat.elemWeight x z ≤
      SchwartzBruhat.elemWeight (x + x0) (z + z0) + (‖x0‖ + ∑ i : Fin r, |(z0 i : ℝ)|) := by
    simp only [SchwartzBruhat.elemWeight_def]
    linarith
  have h2 : SchwartzBruhat.elemWeight (x + x0) (z + z0) +
      (‖x0‖ + ∑ i : Fin r, |(z0 i : ℝ)|) ≤
      (1 + ‖x0‖ + ∑ i : Fin r, |(z0 i : ℝ)|) *
        SchwartzBruhat.elemWeight (x + x0) (z + z0) := by
    nlinarith [norm_nonneg x0,
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z0 i : ℝ))]
  exact h1.trans (h2.trans_eq (by simp_rw [SchwartzBruhat.elemWeight_def]))

/-- Translation operator $T_m : \mathscr{S}(M) \to_L \mathscr{S}(M)$. -/
def configShiftCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) : ConfigSchwartz p q c →L[ℂ] ConfigSchwartz p q c :=
  SchwartzBruhat.ElemLieSchwartz.mkCLM
    (fun f ↦ configShiftFun m f)
    (fun f g r ↦ by simp [configShiftFun])
    (fun c0 f r ↦ by simp [configShiftFun])
    (fun f z a ↦ by
      have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          configShiftFun m f (SchwartzBruhat.toContElem q0 z a)) =
          (f.lift (z + m.2.2.1) (a + m.2.2.2)) ∘ (fun q0 ↦ q0 + (m.1, 0)) := by
        funext q0; simp [configShiftFun, toContElem_add_config]
      rw [heq]
      exact (f.smooth_lift _ _).comp (contDiff_id.add contDiff_const))
    (fun ⟨k0, p0⟩ ↦
      ⟨{(k0, p0)}, SchwartzBruhat.elemWeight m.1 m.2.2.1 ^ k0,
        pow_nonneg (SchwartzBruhat.elemWeight_nonneg _ _) k0,
        fun f x θ z a ↦ by
          have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
              configShiftFun m f (SchwartzBruhat.toContElem q0 z a)) =
              (fun q0 ↦ f.lift (z + m.2.2.1) (a + m.2.2.2) (q0 + (m.1, 0))) := by
            funext q0; simp [configShiftFun, toContElem_add_config]
          rw [heq, iteratedFDeriv_comp_add_right]
          have hθ : (θ : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim θ 0
          have hw := pow_le_pow_left₀ (SchwartzBruhat.elemWeight_nonneg x z)
            (elemWeight_le_mul_add x m.1 z m.2.2.1) k0
          rw [mul_pow] at hw
          have hsem := f.le_seminorm k0 p0 (x + m.1) (θ + 0) (z + m.2.2.1) (a + m.2.2.2)
          have hle : SchwartzBruhat.elemWeight (x + m.1) (z + m.2.2.1) ^ k0 *
              ‖iteratedFDeriv ℝ p0 (f.lift (z + m.2.2.1) (a + m.2.2.2)) ((x, θ) + (m.1, 0))‖ ≤
              f.cSeminorm k0 p0 := by
            simpa [Prod.fst_add, Prod.snd_add] using hsem
          have hnonneg : 0 ≤ ‖iteratedFDeriv ℝ p0 (f.lift (z + m.2.2.1) (a + m.2.2.2))
              ((x, θ) + (m.1, 0))‖ := norm_nonneg _
          calc SchwartzBruhat.elemWeight x z ^ k0 *
                ‖iteratedFDeriv ℝ p0 (f.lift (z + m.2.2.1) (a + m.2.2.2))
                  ((x, θ) + (m.1, 0))‖
              ≤ (SchwartzBruhat.elemWeight m.1 m.2.2.1 ^ k0 *
                  SchwartzBruhat.elemWeight (x + m.1) (z + m.2.2.1) ^ k0) *
                ‖iteratedFDeriv ℝ p0 (f.lift (z + m.2.2.1) (a + m.2.2.2))
                  ((x, θ) + (m.1, 0))‖ := mul_le_mul_of_nonneg_right hw hnonneg
            _ = SchwartzBruhat.elemWeight m.1 m.2.2.1 ^ k0 *
                (SchwartzBruhat.elemWeight (x + m.1) (z + m.2.2.1) ^ k0 *
                  ‖iteratedFDeriv ℝ p0 (f.lift (z + m.2.2.1) (a + m.2.2.2))
                    ((x, θ) + (m.1, 0))‖) := by ring
            _ ≤ SchwartzBruhat.elemWeight m.1 m.2.2.1 ^ k0 * f.cSeminorm k0 p0 :=
                mul_le_mul_of_nonneg_left hle
                  (pow_nonneg (SchwartzBruhat.elemWeight_nonneg _ _) k0)
            _ = SchwartzBruhat.elemWeight m.1 m.2.2.1 ^ k0 *
                  (({(k0, p0)} : Finset (ℕ × ℕ)).sup
                    (SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c)) f) := by
                simp only [Finset.sup_singleton, SchwartzBruhat.elemSchwartzSeminorm_apply]⟩)

@[simp]
theorem configShiftCLM_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (f : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    configShiftCLM m f r = configShiftFun m f r := by rfl

private noncomputable def contPhaseLin {p : ℕ} (ξ : EuclideanSpace ℝ (Fin p)) :
    SchwartzBruhat.ContPart p 0 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.smulRight (2 * Real.pi * Complex.I)).comp
    ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ _ _))

private lemma contPhaseLin_apply {p : ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (q0 : SchwartzBruhat.ContPart p 0) :
    Complex.exp (contPhaseLin ξ q0) =
      (Circle.exp (2 * Real.pi * ⟪q0.1, ξ⟫_ℝ) : ℂ) := by
  simp only [contPhaseLin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, real_inner_comm ξ q0.1, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma contPhaseLin_norm_le {p : ℕ} (ξ : EuclideanSpace ℝ (Fin p)) :
    ‖contPhaseLin ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [contPhaseLin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  calc |⟪ξ, v.1⟫_ℝ| * (2 * Real.pi)
      ≤ (‖ξ‖ * ‖v.1‖) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ v.1) (by positivity)
    _ ≤ (‖ξ‖ * ‖v‖) * (2 * Real.pi) := by gcongr; exact norm_fst_le v
    _ = 2 * Real.pi * ‖ξ‖ * ‖v‖ := by ring

private lemma norm_iteratedFDeriv_contPhase_le {p : ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (m : ℕ) (q0 : SchwartzBruhat.ContPart p 0) :
    ‖iteratedFDeriv ℝ m (fun w : SchwartzBruhat.ContPart p 0 ↦
      (Circle.exp (2 * Real.pi * ⟪w.1, ξ⟫_ℝ) : ℂ)) q0‖ ≤ (2 * Real.pi * ‖ξ‖) ^ m := by
  have hfun : (fun w : SchwartzBruhat.ContPart p 0 ↦
      (Circle.exp (2 * Real.pi * ⟪w.1, ξ⟫_ℝ) : ℂ)) =
      fun w ↦ Complex.exp (contPhaseLin ξ w) :=
    funext fun w ↦ (contPhaseLin_apply ξ w).symm
  rw [hfun]
  have hsmooth : ContDiff ℝ ∞ (fun w : SchwartzBruhat.ContPart p 0 ↦
      Complex.exp (contPhaseLin ξ w)) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp
      (contPhaseLin ξ).contDiff
  have hnorm : ∀ r : ℕ, ∀ z : SchwartzBruhat.ContPart p 0,
      ‖iteratedFDeriv ℝ r (fun w ↦ Complex.exp (contPhaseLin ξ w)) z‖ ≤
        ‖contPhaseLin ξ‖ ^ r := by
    intro r
    induction r with
    | zero =>
      intro z
      rw [norm_iteratedFDeriv_zero, pow_zero]
      have hre : (contPhaseLin ξ z).re = 0 := by simp [contPhaseLin]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    | succ k ih =>
      intro z
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      have hfd : ∀ w : SchwartzBruhat.ContPart p 0,
          fderiv ℝ (fun u ↦ Complex.exp (contPhaseLin ξ u)) w =
            Complex.exp (contPhaseLin ξ w) • contPhaseLin ξ := fun w ↦ by
        have h1 := (Complex.hasDerivAt_exp (contPhaseLin ξ w)).hasFDerivAt
        have h2 := (h1.restrictScalars ℝ).comp w (contPhaseLin ξ).hasFDerivAt
        have h3 : ((ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp (contPhaseLin ξ w))).restrictScalars ℝ).comp (contPhaseLin ξ) =
            Complex.exp (contPhaseLin ξ w) • contPhaseLin ξ := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
        rw [h3] at h2
        exact h2.fderiv
      let B : ℂ →L[ℝ] (SchwartzBruhat.ContPart p 0 →L[ℝ] ℂ) :=
        { toFun := fun c0 ↦ c0 • contPhaseLin ξ
          map_add' := fun c₁ c₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp; ring
          map_smul' := fun r c0 ↦ ContinuousLinearMap.ext fun v ↦ by simp [mul_assoc]
          cont := continuous_id.smul continuous_const }
      have hcomp_eq : (fun w : SchwartzBruhat.ContPart p 0 ↦
          fderiv ℝ (fun u ↦ Complex.exp (contPhaseLin ξ u)) w) =
          B ∘ (fun w ↦ Complex.exp (contPhaseLin ξ w)) := funext fun w ↦ by simp [B, hfd w]
      have hnormB : ‖B‖ ≤ ‖contPhaseLin ξ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c0 ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖c0 • contPhaseLin ξ v‖ ≤ ‖contPhaseLin ξ‖ * ‖c0‖ * ‖v‖
        rw [norm_smul]
        calc ‖c0‖ * ‖contPhaseLin ξ v‖ ≤ ‖c0‖ * (‖contPhaseLin ξ‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((contPhaseLin ξ).le_opNorm v) (norm_nonneg c0)
          _ = ‖contPhaseLin ξ‖ * ‖c0‖ * ‖v‖ := by ring
      have hBcomp : iteratedFDeriv ℝ k
          (B ∘ fun w : SchwartzBruhat.ContPart p 0 ↦ Complex.exp (contPhaseLin ξ w)) z =
          B.compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (fun w ↦ Complex.exp (contPhaseLin ξ w)) z) :=
        B.iteratedFDeriv_comp_left hsmooth.contDiffAt (by simp)
      rw [hcomp_eq, hBcomp, LinearIsometryEquiv.norm_map]
      calc ‖B.compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fun w ↦ Complex.exp (contPhaseLin ξ w)) z)‖
          ≤ ‖B‖ * ‖iteratedFDeriv ℝ k (fun w ↦ Complex.exp (contPhaseLin ξ w)) z‖ :=
            B.norm_compContinuousMultilinearMap_le _
        _ ≤ ‖contPhaseLin ξ‖ * ‖contPhaseLin ξ‖ ^ k :=
            mul_le_mul hnormB (ih z) (norm_nonneg _) (norm_nonneg _)
        _ = ‖contPhaseLin ξ‖ ^ (k + 1) := by rw [pow_succ']
  exact (hnorm m q0).trans (pow_le_pow_left₀ (norm_nonneg _) (contPhaseLin_norm_le ξ) m)

/-- Modulation operator $M_s : \mathscr{S}(M) \to_L \mathscr{S}(M)$. -/
def configModulateCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) : ConfigSchwartz p q c →L[ℂ] ConfigSchwartz p q c :=
  let discChar (z : Fin q → ℤ) (a : FiniteCyclicProd c) : ℂ :=
    ((∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ z j) * finiteCyclicChar c s.2.2.2 a : Circle)
  SchwartzBruhat.ElemLieSchwartz.mkCLM
    (fun f ↦ configModulateFun s f)
    (fun f g r ↦ by simp [configModulateFun, mul_add])
    (fun c0 f r ↦ by simp [configModulateFun]; ring)
    (fun f z a ↦ by
      have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          configModulateFun s f (SchwartzBruhat.toContElem q0 z a)) =
          fun q0 ↦ discChar z a • ((Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ) •
            f.lift z a q0) := by
        funext q0
        rw [configModulateFun_apply, ← SchwartzBruhat.ElemLieSchwartz.lift_apply f z a q0]
        simp only [configPairing_def, SchwartzBruhat.toContElem_def, discChar, smul_eq_mul,
          Circle.coe_mul]
        ring
      rw [heq]
      have hc : ContDiff ℝ ∞ (fun q0 : SchwartzBruhat.ContPart p 0 ↦
          (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) := by
        have hf : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
            (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) =
            fun q0 ↦ Complex.exp (contPhaseLin s.1 q0) :=
          funext fun q0 ↦ (contPhaseLin_apply s.1 q0).symm
        rw [hf]
        exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp
          (contPhaseLin s.1).contDiff
      exact ((hc.smul (f.smooth_lift z a)).const_smul (discChar z a)))
    (fun ⟨k0, p0⟩ ↦
      let C := ∑ j ∈ Finset.range (p0 + 1),
        (p0.choose j : ℝ) * (2 * Real.pi * ‖s.1‖) ^ j
      ⟨(Finset.range (p0 + 1)).image (fun j ↦ (k0, p0 - j)), C,
        Finset.sum_nonneg (fun j _ ↦ by positivity),
        fun f x θ z a ↦ by
          have heq : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
              configModulateFun s f (SchwartzBruhat.toContElem q0 z a)) =
              fun q0 ↦ (discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) •
                f.lift z a q0 := by
            funext q0
            rw [configModulateFun_apply, ← SchwartzBruhat.ElemLieSchwartz.lift_apply f z a q0]
            simp only [configPairing_def, SchwartzBruhat.toContElem_def, discChar, smul_eq_mul,
              Circle.coe_mul]
            ring
          have hc : ContDiff ℝ ∞ (fun q0 : SchwartzBruhat.ContPart p 0 ↦
              discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) := by
            have hf : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) =
                fun q0 ↦ discChar z a * Complex.exp (contPhaseLin s.1 q0) := by
              funext q0; rw [contPhaseLin_apply]
            rw [hf]
            exact contDiff_const.mul
              (((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp
                (contPhaseLin s.1).contDiff)
          rw [heq]
          have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := p0) hc (f.smooth_lift z a)
            (x, θ) (by simp)
          have hmul : SchwartzBruhat.elemWeight x z ^ k0 *
              ‖iteratedFDeriv ℝ p0 (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                (discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) •
                  f.lift z a q0) (x, θ)‖ ≤
              ∑ j ∈ Finset.range (p0 + 1), (p0.choose j : ℝ) *
                ‖iteratedFDeriv ℝ j (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                  discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ)‖ *
                (SchwartzBruhat.elemWeight x z ^ k0 *
                  ‖iteratedFDeriv ℝ (p0 - j) (f.lift z a) (x, θ)‖) := by
            calc _ ≤ SchwartzBruhat.elemWeight x z ^ k0 * ∑ j ∈ Finset.range (p0 + 1),
                  (p0.choose j : ℝ) *
                    ‖iteratedFDeriv ℝ j (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                      discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ)‖ *
                    ‖iteratedFDeriv ℝ (p0 - j) (f.lift z a) (x, θ)‖ :=
                  mul_le_mul_of_nonneg_left hleib
                    (pow_nonneg (SchwartzBruhat.elemWeight_nonneg _ _) _)
              _ = _ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hsmulDeriv (j : ℕ) :
              ‖iteratedFDeriv ℝ j (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ)‖ ≤
              (2 * Real.pi * ‖s.1‖) ^ j := by
            have hc' : ContDiff ℝ ∞ (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) := by
              have hf : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                  (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) =
                  fun q0 ↦ Complex.exp (contPhaseLin s.1 q0) :=
                funext fun q0 ↦ (contPhaseLin_apply s.1 q0).symm
              rw [hf]
              exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp
                (contPhaseLin s.1).contDiff
            have hsm : (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) =
                (discChar z a) • fun q0 : SchwartzBruhat.ContPart p 0 ↦
                  (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ) := by rfl
            have hconst : iteratedFDeriv ℝ j ((discChar z a) •
                fun q0 : SchwartzBruhat.ContPart p 0 ↦
                  (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ) =
                discChar z a • iteratedFDeriv ℝ j (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                  (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ) :=
              iteratedFDeriv_const_smul_apply (hc'.contDiffAt.of_le (mod_cast le_top))
            rw [hsm, hconst, norm_smul]
            have hunit : ‖discChar z a‖ = 1 := by simp [discChar]
            rw [hunit, one_mul]
            exact norm_iteratedFDeriv_contPhase_le s.1 j (x, θ)
          have hsum_le : ∑ j ∈ Finset.range (p0 + 1), (p0.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun q0 : SchwartzBruhat.ContPart p 0 ↦
                discChar z a * (Circle.exp (2 * Real.pi * ⟪q0.1, s.1⟫_ℝ) : ℂ)) (x, θ)‖ *
              (SchwartzBruhat.elemWeight x z ^ k0 *
                ‖iteratedFDeriv ℝ (p0 - j) (f.lift z a) (x, θ)‖) ≤
              ∑ j ∈ Finset.range (p0 + 1), (p0.choose j : ℝ) * (2 * Real.pi * ‖s.1‖) ^ j *
                ((Finset.range (p0 + 1)).image (fun j ↦ (k0, p0 - j))).sup
                  (SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c)) f := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hsup : SchwartzBruhat.elemWeight x z ^ k0 *
                ‖iteratedFDeriv ℝ (p0 - j) (f.lift z a) (x, θ)‖ ≤
                ((Finset.range (p0 + 1)).image (fun j ↦ (k0, p0 - j))).sup
                  (SchwartzBruhat.elemSchwartzSeminorm p 0 q (FiniteCyclicProd c)) f := by
              refine (f.le_seminorm k0 (p0 - j) x θ z a).trans ?_
              have hmem : (k0, p0 - j) ∈
                  (Finset.range (p0 + 1)).image (fun j ↦ (k0, p0 - j)) :=
                Finset.mem_image_of_mem _ hj
              exact Finset.le_sup (f := SchwartzBruhat.elemSchwartzSeminorm p 0 q
                (FiniteCyclicProd c)) hmem f
            gcongr
            · exact mul_nonneg (pow_nonneg (SchwartzBruhat.elemWeight_nonneg _ _) _)
                (norm_nonneg _)
            · exact hsmulDeriv j
          refine hmul.trans (hsum_le.trans_eq ?_)
          rw [← Finset.sum_mul]⟩)

@[simp]
theorem configModulateCLM_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (f : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    configModulateCLM s f r = configModulateFun s f r := by rfl

/-- Weyl displacement operator $D(z) = M_s T_m : \mathscr{S}(M) \to_L \mathscr{S}(M)$. -/
def weylDispCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) : ConfigSchwartz p q c →L[ℂ] ConfigSchwartz p q c :=
  (configModulateCLM z.2).comp (configShiftCLM z.1)

/-- Definitional unfolding of `ElementaryLCA.weylDispCLM`. -/
theorem weylDispCLM_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) :
    weylDispCLM z = (configModulateCLM z.2).comp (configShiftCLM z.1) := by rfl

@[simp]
theorem weylDispCLM_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (f : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    weylDispCLM z f r = weylDispFun z f r := by rfl

@[simp]
theorem weylDispCLM_zero {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    weylDispCLM (0 : PhaseSpace p q c) = ContinuousLinearMap.id ℂ (ConfigSchwartz p q c) := by
  ext f r; simp [weylDispFun]

theorem weylDispCLM_comp {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    (weylDispCLM u).comp (weylDispCLM v) =
      (phaseCocycle u v : ℂ) • weylDispCLM (u + v) := by
  ext f r
  change weylDispFun u (weylDispFun v f) r = (phaseCocycle u v : ℂ) * weylDispFun (u + v) f r
  rw [weylDispFun_comp]
  rfl

theorem weylDispCLM_comm {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    (weylDispCLM u).comp (weylDispCLM v) =
      (symplecticBicharacter u v : ℂ) • ((weylDispCLM v).comp (weylDispCLM u)) := by
  ext f r
  change weylDispFun u (weylDispFun v f) r =
    (symplecticBicharacter u v : ℂ) * weylDispFun v (weylDispFun u f) r
  rw [weylDispFun_comm]
  rfl

end SchwartzCCR

/-! ### Unitary Weyl operators on $L^2(M)$, transposed dual action, and qudit match -/

section UnitaryAndDualCCR

private lemma measurableAdd_configGroup (p q k : ℕ) (c : Fin k → ℕ) :
    MeasurableAdd (ConfigGroup p q c) := by
  have : MeasurableAdd (EuclideanSpace ℝ (Fin p)) := ContinuousAdd.measurableAdd
  have : MeasurableAdd (Fin q → ℤ) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd (FiniteCyclicProd c) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd ((Fin q → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  have : MeasurableAdd (UnitAddTorus (Fin 0) × (Fin q → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  exact ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩

private lemma measurePreserving_add_config {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) :
    MeasurePreserving (fun r : ConfigGroup p q c ↦ r + m)
      (configHaarMeasure p q c) (configHaarMeasure p q c) := by
  let : MeasurableAdd (ConfigGroup p q c) := measurableAdd_configGroup p q k c
  have h1 : (fun r : ConfigGroup p q c ↦ r + m) = (fun r ↦ m + r) := by
    funext r; exact add_comm r m
  rw [h1]
  exact measurePreserving_add_left (configHaarMeasure p q c) m

/-- Unitary translation linear isometry equivalence $T_m : L^2(M) \simeq_{\ell i} L^2(M)$. -/
def shiftUnit {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) : ConfigL2 p q c ≃ₗᵢ[ℂ] ConfigL2 p q c :=
  { toLinearEquiv :=
      { toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ (fun r ↦ r + m)
          (measurePreserving_add_config m)).toLinearMap
        invFun := Lp.compMeasurePreserving (fun r ↦ r + (-m)) (measurePreserving_add_config (-m))
        left_inv := fun f ↦ by
          ext1
          refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_config (-m))).trans ?_
          filter_upwards [(measurePreserving_add_config (-m)).quasiMeasurePreserving.ae
            (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_config m))] with r hr
          simp only [Function.comp_apply] at hr ⊢
          change ⇑(Lp.compMeasurePreserving (fun r ↦ r + m) (measurePreserving_add_config m) f)
            (r + -m) = f r
          rw [hr]
          simp
        right_inv := fun f ↦ by
          ext1
          refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_config m)).trans ?_
          filter_upwards [(measurePreserving_add_config m).quasiMeasurePreserving.ae
            (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_config (-m)))] with r hr
          simp only [Function.comp_apply] at hr ⊢
          rw [hr]
          simp }
    norm_map' := fun f ↦
      Lp.norm_compMeasurePreserving f (measurePreserving_add_config m) }

@[simp]
theorem shiftUnit_coe_ae {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (f : ConfigL2 p q c) :
    shiftUnit m f =ᵐ[configHaarMeasure p q c] fun r ↦ f (r + m) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_config m)

private lemma memLp_modulate {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (f : ConfigL2 p q c) :
    MemLp (fun r ↦ (configPairing r s : ℂ) * f r) 2 (configHaarMeasure p q c) := by
  have hmeas : AEStronglyMeasurable (fun r : ConfigGroup p q c ↦ (configPairing r s : ℂ))
      (configHaarMeasure p q c) :=
    (continuous_subtype_val.comp (continuous_configPairing.comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  exact (memLp_top_of_bound hmeas 1 (ae_of_all _ fun r ↦ by simp)).mul (Lp.memLp f)

private def modulateL2Fun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (f : ConfigL2 p q c) : ConfigL2 p q c :=
  (memLp_modulate s f).toLp (fun r ↦ (configPairing r s : ℂ) * f r)

private lemma modulateL2Fun_ae {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (f : ConfigL2 p q c) :
    modulateL2Fun s f =ᵐ[configHaarMeasure p q c] fun r ↦ (configPairing r s : ℂ) * f r :=
  MemLp.coeFn_toLp _

/-- Unitary modulation linear isometry equivalence $M_s : L^2(M) \simeq_{\ell i} L^2(M)$. -/
def modulateUnit {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) : ConfigL2 p q c ≃ₗᵢ[ℂ] ConfigL2 p q c where
  toFun := modulateL2Fun s
  invFun := modulateL2Fun (-s)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [modulateL2Fun_ae s (f + g), modulateL2Fun_ae s f, modulateL2Fun_ae s g,
      Lp.coeFn_add f g, Lp.coeFn_add (modulateL2Fun s f) (modulateL2Fun s g)]
      with r hfg hf hg hadd1 hadd2
    rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd1, Pi.add_apply]
    ring
  map_smul' c0 f := by
    apply Lp.ext
    filter_upwards [modulateL2Fun_ae s (c0 • f), modulateL2Fun_ae s f,
      Lp.coeFn_smul c0 f, Lp.coeFn_smul c0 (modulateL2Fun s f)]
      with r hcf hf hs1 hs2
    simp only [RingHom.id_apply]
    rw [hcf, hs2, Pi.smul_apply, hf, hs1, Pi.smul_apply]
    simp [smul_eq_mul]; ring
  left_inv f := by
    apply Lp.ext
    filter_upwards [modulateL2Fun_ae (-s) (modulateL2Fun s f), modulateL2Fun_ae s f] with r h1 h2
    rw [h1, h2, configPairing_neg_right, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [modulateL2Fun_ae s (modulateL2Fun (-s) f), modulateL2Fun_ae (-s) f] with r h1 h2
    rw [h1, h2, configPairing_neg_right, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, one_mul]
  norm_map' f := by
    simp only [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [modulateL2Fun_ae s f] with r hr
    change ‖(modulateL2Fun s f : ConfigGroup p q c → ℂ) r‖ = ‖(f : ConfigGroup p q c → ℂ) r‖
    rw [hr, norm_mul]
    simp

@[simp]
theorem modulateUnit_coe_ae {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) (f : ConfigL2 p q c) :
    modulateUnit s f =ᵐ[configHaarMeasure p q c] fun r ↦ (configPairing r s : ℂ) * f r :=
  modulateL2Fun_ae s f

/-- Unitary Weyl displacement operator $D(z) : L^2(M) \simeq_{\ell i} L^2(M)$. -/
def weylDispUnit {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) : ConfigL2 p q c ≃ₗᵢ[ℂ] ConfigL2 p q c :=
  (shiftUnit z.1).trans (modulateUnit z.2)

/-- Definitional unfolding of `ElementaryLCA.weylDispUnit`. -/
theorem weylDispUnit_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) :
    weylDispUnit z = (shiftUnit z.1).trans (modulateUnit z.2) := by rfl

@[simp]
theorem weylDispUnit_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (f : ConfigL2 p q c) :
    weylDispUnit z f = modulateUnit z.2 (shiftUnit z.1 f) := by rfl

theorem weylDispUnit_coe_ae {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (f : ConfigL2 p q c) :
    weylDispUnit z f =ᵐ[configHaarMeasure p q c]
      fun r ↦ (configPairing r z.2 : ℂ) * f (r + z.1) := by
  filter_upwards [modulateUnit_coe_ae z.2 (shiftUnit z.1 f),
    shiftUnit_coe_ae z.1 f] with r hm hs
  rw [weylDispUnit_apply, hm, hs]

theorem weylDispUnit_comp {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) (f : ConfigL2 p q c) :
    weylDispUnit u (weylDispUnit v f) = (phaseCocycle u v : ℂ) • weylDispUnit (u + v) f := by
  apply Lp.ext
  filter_upwards [weylDispUnit_coe_ae u (weylDispUnit v f),
    (measurePreserving_add_config u.1).quasiMeasurePreserving.ae (weylDispUnit_coe_ae v f),
    Lp.coeFn_smul (phaseCocycle u v : ℂ) (weylDispUnit (u + v) f),
    weylDispUnit_coe_ae (u + v) f] with r hu hv hsm huv
  rw [hu, hv, hsm, Pi.smul_apply, huv]
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, phaseCocycle_def, configPairing_add_left,
    configPairing_add_right, Circle.coe_mul, add_assoc]
  ring

theorem weylDispUnit_comm {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) (f : ConfigL2 p q c) :
    weylDispUnit u (weylDispUnit v f) =
      (symplecticBicharacter u v : ℂ) • weylDispUnit v (weylDispUnit u f) := by
  rw [weylDispUnit_comp, weylDispUnit_comp, add_comm u v, smul_smul, symplecticBicharacter_def]
  congr 1
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hunit : (phaseCocycle v u : ℂ) * star (phaseCocycle v u : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  calc (phaseCocycle u v : ℂ)
      = (phaseCocycle u v : ℂ) * ((phaseCocycle v u : ℂ) * star (phaseCocycle v u : ℂ)) := by
          rw [hunit, mul_one]
    _ = ((phaseCocycle u v : ℂ) * star (phaseCocycle v u : ℂ)) * (phaseCocycle v u : ℂ) := by
          ring

theorem weylDispUnit_symm {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (f : ConfigL2 p q c) :
    (weylDispUnit z).symm f = (configPairing z.1 z.2 : ℂ) • weylDispUnit (-z) f := by
  apply (weylDispUnit z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, weylDispUnit_comp, add_neg_cancel, smul_smul]
  have hzero : weylDispUnit (0 : PhaseSpace p q c) f = f := by
    apply Lp.ext
    filter_upwards [weylDispUnit_coe_ae (0 : PhaseSpace p q c) f] with r hr
    simpa using hr
  rw [hzero]
  have hcoef : (configPairing z.1 z.2 : ℂ) * (phaseCocycle z (-z) : ℂ) = 1 := by
    rw [phaseCocycle_def, Prod.snd_neg, configPairing_neg_right, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  rw [hcoef, one_smul]

/-- Formal adjoint $D^*(m, s) = \langle m, s \rangle\,D(-m, -s)$ on $\mathscr{S}(M)$. -/
def weylDispAdjCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) : ConfigSchwartz p q c →L[ℂ] ConfigSchwartz p q c :=
  (configPairing z.1 z.2 : ℂ) • weylDispCLM (-z)

/-- Definitional unfolding of `ElementaryLCA.weylDispAdjCLM`. -/
theorem weylDispAdjCLM_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) :
    weylDispAdjCLM z = (configPairing z.1 z.2 : ℂ) • weylDispCLM (-z) := by rfl

@[simp]
theorem weylDispAdjCLM_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (φ : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    weylDispAdjCLM z φ r =
      (configPairing z.1 z.2 : ℂ) * weylDispFun (-z) φ r := by rfl

/-- Transposed Weyl displacement operator on $\mathscr{S}'(M)$ given by
$\langle D(z)u, \varphi \rangle = \langle u, D^*(z)\varphi \rangle$. -/
def weylDispDual {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) : ConfigTemperedDual p q c →L[ℂ] ConfigTemperedDual p q c :=
  ContinuousLinearMap.precomp ℂ (weylDispAdjCLM z)

/-- Definitional unfolding of `ElementaryLCA.weylDispDual`. -/
theorem weylDispDual_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) :
    weylDispDual z = ContinuousLinearMap.precomp ℂ (weylDispAdjCLM z) := by rfl

@[simp]
theorem weylDispDual_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) (u : ConfigTemperedDual p q c) (φ : ConfigSchwartz p q c) :
    weylDispDual z u φ = u (weylDispAdjCLM z φ) := by rfl

/-- Phase-adjusted Weyl displacement operator $\widetilde{D}_f(z) = f(z)\,D(z)$ on
$\mathscr{S}(M)$. -/
def phaseWeylDispCLM {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (f : PhaseSpace p q c → Circle) (z : PhaseSpace p q c) :
    ConfigSchwartz p q c →L[ℂ] ConfigSchwartz p q c :=
  (f z : ℂ) • weylDispCLM z

/-- Definitional unfolding of `ElementaryLCA.phaseWeylDispCLM`. -/
theorem phaseWeylDispCLM_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (f : PhaseSpace p q c → Circle) (z : PhaseSpace p q c) :
    phaseWeylDispCLM f z = (f z : ℂ) • weylDispCLM z := by rfl

@[simp]
theorem phaseWeylDispCLM_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (f : PhaseSpace p q c → Circle) (z : PhaseSpace p q c)
    (φ : ConfigSchwartz p q c) (r : ConfigGroup p q c) :
    phaseWeylDispCLM f z φ r = (f z : ℂ) * weylDispFun z φ r := by rfl

/-- Compatibility of `weylDispFun` for a single qudit (`p = 0, q = 0, k = 1`) with the finite
matrix action $Z^{b} X^{-a}$ built from `Matrix.quditPhase` and `Matrix.quditShift`. -/
theorem finiteQuditDisp_eq_matrix_mulVec {d : ℕ} [NeZero d] (a b j : ZMod d)
    (ψ : ZMod d → ℂ) :
    weylDispFun (p := 0) (q := 0) (c := fun _ : Fin 1 ↦ d)
      (mkConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ a⟩,
       mkDualConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ b⟩)
      (fun r ↦ ψ (r.2.2.2 0)) (mkConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ j⟩) =
      ((Matrix.quditPhase d ^ b.val * Matrix.quditShift d ^ (-a).val) *ᵥ ψ) j := by
  have hc0 : (Circle.exp (2 * Real.pi * ((b.val : ℝ) * (j.val : ℝ) / (d : ℝ))) : ℂ) =
      WeylHeisenberg.rootOfUnity (b * j) := by
    rw [Circle.coe_exp, WeylHeisenberg.rootOfUnity_def]
    have hb : (b : ZMod d) = (((b.val : ℤ) : ZMod d)) := by simp
    have hj : (j : ZMod d) = (((j.val : ℤ) : ZMod d)) := by simp
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have he : ((b.val * j.val : ℕ) : ZMod d) = b * j := by push_cast; simp
    have hdiv : ((b * j).val : ℤ) ≡ (b.val : ℤ) * (j.val : ℤ) [ZMOD d] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
    obtain ⟨q0, hq0⟩ := Int.modEq_iff_add_fac.mp hdiv
    have hqC : ((b * j).val : ℂ) = (b.val : ℂ) * (j.val : ℂ) - (d : ℂ) * (q0 : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) hq0
      push_cast at this ⊢
      linear_combination -this
    rw [hqC, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨q0, ?_⟩
    push_cast
    field_simp [hd]
    ring
  have hlhs : weylDispFun (p := 0) (q := 0) (c := fun _ : Fin 1 ↦ d)
      (mkConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ a⟩,
       mkDualConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ b⟩)
      (fun r ↦ ψ (r.2.2.2 0)) (mkConfig (p := 0) (q := 0) 0 0 ⟨fun _ ↦ j⟩) =
      WeylHeisenberg.rootOfUnity (b * j) * ψ (j + a) := by
    simp only [weylDispFun_apply, configPairing_def, mkConfig_fst, mkDualConfig_fst,
      inner_zero_left, mul_zero, Circle.exp_zero, mkConfig_snd_snd_fst, mkDualConfig_snd_fst,
      Fin.prod_univ_zero, one_mul, mkDualConfig_snd_snd_snd, mkConfig_snd_snd_snd,
      finiteCyclicChar_apply_coord, Fin.sum_univ_one, Fin.isValue, mkConfig_add,
      add_zero, FiniteCyclicProd.add_apply]
    rw [hc0]
  have hrhs : ((Matrix.quditPhase d ^ b.val * Matrix.quditShift d ^ (-a).val) *ᵥ ψ) j =
      WeylHeisenberg.rootOfUnity (b * j) * ψ (j + a) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.quditPhase_pow_apply, ZMod.natCast_zmod_val]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single (j + a)]
      · rw [Matrix.quditShift_pow_apply, ZMod.natCast_zmod_val]
        simp only [eq_true (by ring : j = j + a + -a), ↓reduceIte, one_mul]
      · intro y _ hy
        rw [Matrix.quditShift_pow_apply, ZMod.natCast_zmod_val]
        have hne : j ≠ y + -a := fun h ↦ hy (by linear_combination -h)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      rw [Matrix.quditPhase_pow_apply]
      simp only [hx.symm, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, hrhs]

end UnitaryAndDualCCR

end ElementaryLCA
