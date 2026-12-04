/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.RecursiveSymmDiff.CentralThird
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric Polarization of Iterated Fréchet Derivatives and Sharpness Witnesses

Proves total permutation symmetry `ContDiff.ContDiffAt.iteratedFDeriv_comp_perm` for finite `C^n`
functions, symmetric bilinear (`1 / 4` and `1 / 2`) and trilinear (`7`-term and `4`-term)
polarization identities for multilinear maps and `iteratedFDeriv`, the polarized seven-term
four-point third-order central difference stencil `ContDiff.polarizedCentralThirdDiff4` with
$\mathcal{O}(\varepsilon^2)$ convergence to `iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]`, and concrete
constant-sharpness and `EuclideanSpace ℝ (Fin 2)` separation witnesses.

## Main declarations

* `ContDiff.ContDiffAt.iteratedFDeriv_comp_perm`, `ContDiff.symm_bilinear_polarization`,
  `ContDiff.symm_bilinear_polarization_add`, `ContDiff.symm_trilinear_polarization`,
  `ContDiff.symm_trilinear_polarization_four`, `ContDiff.iteratedFDeriv_two_polarization`,
  `ContDiff.iteratedFDeriv_two_polarization_add`, `ContDiff.iteratedFDeriv_three_polarization`,
  `ContDiff.iteratedFDeriv_three_polarization_four`, `ContDiff.polarizedCentralThirdDiff4`,
  `ContDiff.norm_polarizedCentralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall`,
  `ContDiff.norm_polarizedCentralThirdDiff4_sub_iteratedFDeriv_le`.
* `ContDiff.symmDirDiff_sq_exact`, `ContDiff.recSymmDiffOp_pow_add_two_exact`,
  `ContDiff.abs_recSymmDiffOp_pow_add_two_sub_iteratedFDeriv_zero`,
  `ContDiff.centralThirdDiff4_quintic_zero_error`,
  `ContDiff.recSymmDiffOp_euclidean_mixed_cubic_exact`,
  `ContDiff.recSymmDiffOp_euclidean_quartic_error`,
  `ContDiff.centralThirdDiff4_euclidean_quintic_error`.
-/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace ContDiff

/-! ### 1. Finite-`C^n` iterated Fréchet symmetry and symmetric polarization -/

section SymmetryAndPolarization

section PermutationSymmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_comp_perm_fixZero {n : ℕ}
    (ih : ∀ {f : E → F} {x : E}, ContDiffAt ℝ n f x →
      ∀ (v : Fin n → E) (τ : Equiv.Perm (Fin n)),
        iteratedFDeriv ℝ n f x (v ∘ τ) = iteratedFDeriv ℝ n f x v)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (v : Fin (n + 1) → E) {σ : Equiv.Perm (Fin (n + 1))} (hσ0 : σ 0 = 0) :
    iteratedFDeriv ℝ (n + 1) f x (v ∘ σ) = iteratedFDeriv ℝ (n + 1) f x v := by
  have hσ_ne : ∀ i : Fin n, σ i.succ ≠ 0 := fun i hi ↦
    Fin.succ_ne_zero i (σ.injective (hi.trans hσ0.symm))
  have hσ_symm0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ0.symm
  have hσ_symm_ne : ∀ i : Fin n, σ.symm i.succ ≠ 0 := fun i hi ↦
    Fin.succ_ne_zero i (σ.symm.injective (hi.trans hσ_symm0.symm))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ (σ i.succ).pred (hσ_ne i)
      invFun := fun i ↦ (σ.symm i.succ).pred (hσ_symm_ne i)
      left_inv := fun i ↦ Fin.ext (by simp [σ.symm_apply_apply])
      right_inv := fun i ↦ Fin.ext (by simp [σ.apply_symm_apply]) }
  let L : (E [×n]→L[ℝ] F) →L[ℝ] (E [×n]→L[ℝ] F) :=
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E F τ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y :=
    (hf.of_le (by norm_cast; omega)).eventually (by simp)
  have hev : (fun y ↦ L (iteratedFDeriv ℝ n f y)) =ᶠ[𝓝 x] iteratedFDeriv ℝ n f := by
    filter_upwards [hf_ev] with y hy
    ext w
    exact ih hy w τ
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    hf.differentiableAt_iteratedFDeriv (by norm_cast; omega)
  have hfderiv_eq : fderiv ℝ (fun y ↦ L (iteratedFDeriv ℝ n f y)) x =
      fderiv ℝ (iteratedFDeriv ℝ n f) x := hev.fderiv_eq
  have hcomp : fderiv ℝ (fun y ↦ L (iteratedFDeriv ℝ n f y)) x =
      L.comp (fderiv ℝ (iteratedFDeriv ℝ n f) x) :=
    (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hL_fderiv : L (fderiv ℝ (iteratedFDeriv ℝ n f) x (v 0)) =
      fderiv ℝ (iteratedFDeriv ℝ n f) x (v 0) := by
    have h0 := congr_fun (congr_arg DFunLike.coe (hcomp.symm.trans hfderiv_eq)) (v 0)
    exact h0
  have htail : Fin.tail (v ∘ σ) = Fin.tail v ∘ τ := by
    ext i
    simp [Fin.tail, τ, Fin.succ_pred]
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, Function.comp_apply,
    hσ0, htail]
  have happ := congr_arg (fun M : E [×n]→L[ℝ] F ↦ M (Fin.tail v)) hL_fderiv
  exact happ

private lemma iteratedFDeriv_swap_zero_one {m : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (m + 2 : ℕ) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) =
      iteratedFDeriv ℝ (m + 2) f x v := by
  let G : E → (E [×m]→L[ℝ] F) := iteratedFDeriv ℝ m f
  have hG : ContDiffAt ℝ 2 G x :=
    hf.iteratedFDeriv_right (i := m) (m := 2) (by norm_cast; omega)
  have hG1 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  let e : (E →L[ℝ] (E [×m]→L[ℝ] F)) →L[ℝ] (E [×m + 1]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hiter_eq : iteratedFDeriv ℝ (m + 1) f = fun y ↦ e (fderiv ℝ G y) := by
    ext y w
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x =
      e.comp (fderiv ℝ (fderiv ℝ G) x) := by
    rw [hiter_eq]
    exact (e.hasFDerivAt.comp x hG1.hasFDerivAt).fderiv
  have heval : ∀ w : Fin (m + 2) → E,
      iteratedFDeriv ℝ (m + 2) f x w =
        fderiv ℝ (fderiv ℝ G) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := fun w ↦ by
    rw [iteratedFDeriv_succ_apply_left, hfd_eq, ContinuousLinearMap.comp_apply]
    simp only [e, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change (fderiv ℝ (fderiv ℝ G) x (w 0)) (Fin.tail w 0) (Fin.tail (Fin.tail w)) = _
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ G) x (v 1) (v 0) = fderiv ℝ (fderiv ℝ G) x (v 0) (v 1) :=
    (hG.isSymmSndFDerivAt (by simp)).eq (v 1) (v 0)
  have hv0 : (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) 0 = v 1 := by simp
  have hv1 : (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) 1 = v 0 := by simp
  have hvtail : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (m + 2)) 1)) =
      Fin.tail (Fin.tail v) := by
    ext i
    simp only [Function.comp_apply, Fin.tail]
    have hne0 : (Fin.succ i).succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hne1 : (Fin.succ i).succ ≠ (1 : Fin (m + 2)) := by
      intro h
      rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ from rfl] at h
      exact Fin.succ_ne_zero i (Fin.succ_inj.mp h)
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  rw [heval, heval, hv0, hv1, hvtail, hsymm]

/-- **Total permutation symmetry of finite-order `iteratedFDeriv`**: if `f : E → F` is `C^n` at
`x`, then `iteratedFDeriv ℝ n f x` is invariant under every permutation `σ : Equiv.Perm (Fin n)`.
-/
public theorem ContDiffAt.iteratedFDeriv_comp_perm {f : E → F} {n : ℕ} {x : E}
    (hf : ContDiffAt ℝ n f x) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing f x with
  | zero =>
    rw [Subsingleton.elim σ 1]
    rfl
  | succ n ih =>
    rcases n with _ | m
    · have h1 : σ = 1 := Equiv.ext fun i ↦ Fin.ext (by
        have hσi := (σ i).isLt
        have h1i := ((1 : Equiv.Perm (Fin (0 + 1))) i).isLt
        omega)
      rw [h1]
      rfl
    · by_cases hσ0 : σ 0 = 0
      · exact iteratedFDeriv_comp_perm_fixZero ih hf v hσ0
      · let κ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) (σ 0)
        let ρ : Equiv.Perm (Fin (m + 2)) := (κ * Equiv.swap (0 : Fin (m + 2)) 1)⁻¹ * σ
        have hκ0 : κ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm hσ0)
        have hρ0 : ρ 0 = 0 := by
          simp only [ρ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
            Equiv.symm_apply_eq]
          simp [κ]
        have hfac : σ = κ * Equiv.swap (0 : Fin (m + 2)) 1 * ρ := by
          simp [ρ, mul_assoc]
        rw [hfac]
        have h1 := iteratedFDeriv_comp_perm_fixZero ih hf
          (v ∘ ⇑(κ * Equiv.swap (0 : Fin (m + 2)) 1)) hρ0
        have h2 := iteratedFDeriv_swap_zero_one hf (v ∘ κ)
        have h3 := iteratedFDeriv_comp_perm_fixZero ih hf v hκ0
        change iteratedFDeriv ℝ (m + 2) f x
            ((v ∘ ⇑(κ * Equiv.swap (0 : Fin (m + 2)) 1)) ∘ ρ) = _
        rw [h1]
        change iteratedFDeriv ℝ (m + 2) f x ((v ∘ κ) ∘ Equiv.swap (0 : Fin (m + 2)) 1) = _
        rw [h2, h3]

end PermutationSymmetry

section PolarizationAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma bilinear_map_add (B : (Fin 2 → E) →ₘₗ[ℝ] F) (a b c d : E) :
    B ![a + b, c + d] = B ![a, c] + B ![a, d] + B ![b, c] + B ![b, d] := by
  have h1 : B ![a + b, c + d] = B ![a, c + d] + B ![b, c + d] := by
    have ha := B.map_update_add ![0, c + d] 0 a b
    have hu0 : Function.update ![0, c + d] 0 (a + b) = ![a + b, c + d] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![0, c + d] 0 a = ![a, c + d] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![0, c + d] 0 b = ![b, c + d] := by ext i; fin_cases i <;> rfl
    rwa [hu0, hu1, hu2] at ha
  have h2 : B ![a, c + d] = B ![a, c] + B ![a, d] := by
    have hc := B.map_update_add ![a, 0] 1 c d
    have hu0 : Function.update ![a, 0] 1 (c + d) = ![a, c + d] := by ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![a, 0] 1 c = ![a, c] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![a, 0] 1 d = ![a, d] := by ext i; fin_cases i <;> rfl
    rwa [hu0, hu1, hu2] at hc
  have h3 : B ![b, c + d] = B ![b, c] + B ![b, d] := by
    have hc := B.map_update_add ![b, 0] 1 c d
    have hu0 : Function.update ![b, 0] 1 (c + d) = ![b, c + d] := by ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![b, 0] 1 c = ![b, c] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![b, 0] 1 d = ![b, d] := by ext i; fin_cases i <;> rfl
    rwa [hu0, hu1, hu2] at hc
  rw [h1, h2, h3]
  module

private lemma bilinear_map_neg (B : (Fin 2 → E) →ₘₗ[ℝ] F) (a b : E) :
    B ![a, -b] = -B ![a, b] ∧ B ![-a, b] = -B ![a, b] := by
  refine ⟨?_, ?_⟩
  · have h := B.map_update_neg ![a, b] 1 b
    have hu : Function.update ![a, b] 1 (-b) = ![a, -b] := by ext i; fin_cases i <;> rfl
    have hu0 : Function.update ![a, b] 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
    rwa [hu, hu0] at h
  · have h := B.map_update_neg ![a, b] 0 a
    have hu : Function.update ![a, b] 0 (-a) = ![-a, b] := by ext i; fin_cases i <;> rfl
    have hu0 : Function.update ![a, b] 0 a = ![a, b] := by ext i; fin_cases i <;> rfl
    rwa [hu, hu0] at h

/-- **Symmetric bilinear polarization** (`1 / 4` difference form):
`B ![v, w] = (1 / 4) • (B ![v + w, v + w] - B ![v - w, v - w])`. -/
public theorem symm_bilinear_polarization (B : (Fin 2 → E) →ₘₗ[ℝ] F)
    (hB : ∀ v w : E, B ![v, w] = B ![w, v]) (v w : E) :
    B ![v, w] = (1 / 4 : ℝ) • (B ![v + w, v + w] - B ![v - w, v - w]) := by
  have hp := bilinear_map_add B v w v w
  have hm : B ![v - w, v - w] = B ![v, v] - B ![v, w] - B ![w, v] + B ![w, w] := by
    rw [sub_eq_add_neg v w, bilinear_map_add B v (-w) v (-w), (bilinear_map_neg B v w).1,
      (bilinear_map_neg B w v).2, (bilinear_map_neg B (-w) w).1,
      (bilinear_map_neg B w w).2, neg_neg]
    module
  rw [hp, hm, hB w v]
  have h4 : B ![v, v] + B ![v, w] + B ![v, w] + B ![w, w] -
      (B ![v, v] - B ![v, w] - B ![v, w] + B ![w, w]) = (4 : ℝ) • B ![v, w] := by
    module
  rw [h4, smul_smul]
  norm_num

/-- **Symmetric bilinear polarization** (`1 / 2` additive form):
`B ![v, w] = (1 / 2) • (B ![v + w, v + w] - B ![v, v] - B ![w, w])`. -/
public theorem symm_bilinear_polarization_add (B : (Fin 2 → E) →ₘₗ[ℝ] F)
    (hB : ∀ v w : E, B ![v, w] = B ![w, v]) (v w : E) :
    B ![v, w] = (1 / 2 : ℝ) • (B ![v + w, v + w] - B ![v, v] - B ![w, w]) := by
  rw [bilinear_map_add B v w v w, hB w v]
  have h2 : B ![v, v] + B ![v, w] + B ![v, w] + B ![w, w] - B ![v, v] - B ![w, w] =
      (2 : ℝ) • B ![v, w] := by
    module
  rw [h2, smul_smul]
  norm_num

private lemma trilinear_add₀ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (a b y z : E) :
    T ![a + b, y, z] = T ![a, y, z] + T ![b, y, z] := by
  have h := T.map_update_add ![0, y, z] 0 a b
  have hu0 : Function.update ![0, y, z] 0 (a + b) = ![a + b, y, z] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![0, y, z] 0 a = ![a, y, z] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![0, y, z] 0 b = ![b, y, z] := by ext i; fin_cases i <;> rfl
  rwa [hu0, hu1, hu2] at h

private lemma trilinear_add₁ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (x a b z : E) :
    T ![x, a + b, z] = T ![x, a, z] + T ![x, b, z] := by
  have h := T.map_update_add ![x, 0, z] 1 a b
  have hu0 : Function.update ![x, 0, z] 1 (a + b) = ![x, a + b, z] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![x, 0, z] 1 a = ![x, a, z] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![x, 0, z] 1 b = ![x, b, z] := by ext i; fin_cases i <;> rfl
  rwa [hu0, hu1, hu2] at h

private lemma trilinear_add₂ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (x y a b : E) :
    T ![x, y, a + b] = T ![x, y, a] + T ![x, y, b] := by
  have h := T.map_update_add ![x, y, 0] 2 a b
  have hu0 : Function.update ![x, y, 0] 2 (a + b) = ![x, y, a + b] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![x, y, 0] 2 a = ![x, y, a] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![x, y, 0] 2 b = ![x, y, b] := by ext i; fin_cases i <;> rfl
  rwa [hu0, hu1, hu2] at h

private lemma trilinear_neg₀ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (a y z : E) :
    T ![-a, y, z] = -T ![a, y, z] := by
  have h := T.map_update_neg ![a, y, z] 0 a
  have hu : Function.update ![a, y, z] 0 (-a) = ![-a, y, z] := by ext i; fin_cases i <;> rfl
  have hu0 : Function.update ![a, y, z] 0 a = ![a, y, z] := by ext i; fin_cases i <;> rfl
  rwa [hu, hu0] at h

private lemma trilinear_neg₁ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (x a z : E) :
    T ![x, -a, z] = -T ![x, a, z] := by
  have h := T.map_update_neg ![x, a, z] 1 a
  have hu : Function.update ![x, a, z] 1 (-a) = ![x, -a, z] := by ext i; fin_cases i <;> rfl
  have hu0 : Function.update ![x, a, z] 1 a = ![x, a, z] := by ext i; fin_cases i <;> rfl
  rwa [hu, hu0] at h

private lemma trilinear_neg₂ (T : (Fin 3 → E) →ₘₗ[ℝ] F) (x y a : E) :
    T ![x, y, -a] = -T ![x, y, a] := by
  have h := T.map_update_neg ![x, y, a] 2 a
  have hu : Function.update ![x, y, a] 2 (-a) = ![x, y, -a] := by ext i; fin_cases i <;> rfl
  have hu0 : Function.update ![x, y, a] 2 a = ![x, y, a] := by ext i; fin_cases i <;> rfl
  rwa [hu, hu0] at h

private lemma trilinear_diag_eq (T : (Fin 3 → E) →ₘₗ[ℝ] F) (w : E) :
    T (fun _ ↦ w) = T ![w, w, w] := by
  congr 1; ext i; fin_cases i <;> rfl

private lemma trilinear_diag_add (T : (Fin 3 → E) →ₘₗ[ℝ] F)
    (hT : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → E), T (w ∘ σ) = T w) (a b : E) :
    T (fun _ ↦ a + b) =
      T (fun _ ↦ a) + (3 : ℝ) • T ![a, a, b] + (3 : ℝ) • T ![a, b, b] + T (fun _ ↦ b) := by
  rw [trilinear_diag_eq, trilinear_add₀, trilinear_add₁, trilinear_add₁, trilinear_add₂,
    trilinear_add₂, trilinear_add₂, trilinear_add₂]
  have hs1 : T ![a, b, a] = T ![a, a, b] := by
    convert hT (Equiv.swap (1 : Fin 3) 2) ![a, a, b] using 1
    congr 1; ext i; fin_cases i <;> rfl
  have hs2 : T ![b, a, a] = T ![a, a, b] := by
    convert hT (Equiv.swap (0 : Fin 3) 2) ![a, a, b] using 1
    congr 1; ext i; fin_cases i <;> rfl
  have hs3 : T ![b, a, b] = T ![a, b, b] := by
    convert hT (Equiv.swap (0 : Fin 3) 1) ![a, b, b] using 1
    congr 1; ext i; fin_cases i <;> rfl
  have hs4 : T ![b, b, a] = T ![a, b, b] := by
    convert hT (Equiv.swap (0 : Fin 3) 2) ![a, b, b] using 1
    congr 1; ext i; fin_cases i <;> rfl
  rw [hs1, hs2, hs3, hs4, ← trilinear_diag_eq T a, ← trilinear_diag_eq T b]
  module

private lemma trilinear_diag_neg (T : (Fin 3 → E) →ₘₗ[ℝ] F) (w : E) :
    T (fun _ ↦ -w) = -T (fun _ ↦ w) := by
  have h := T.map_smul_univ (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ w)
  have harg : (fun _ : Fin 3 ↦ (-1 : ℝ) • w) = fun _ ↦ -w := by ext; simp
  rw [harg] at h
  rw [h]
  norm_num [RingHom.id_apply]

/-- **Symmetric trilinear polarization (7-term formula)**: expresses `T ![v₁, v₂, v₃]` in terms
of diagonal evaluations `T (fun _ ↦ w)` on sums of subsets of `{v₁, v₂, v₃}`. -/
public theorem symm_trilinear_polarization (T : (Fin 3 → E) →ₘₗ[ℝ] F)
    (hT : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → E), T (w ∘ σ) = T w)
    (v₁ v₂ v₃ : E) :
    T ![v₁, v₂, v₃] =
      (1 / 6 : ℝ) •
        (T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂) - T (fun _ ↦ v₁ + v₃) -
          T (fun _ ↦ v₂ + v₃) + T (fun _ ↦ v₁) + T (fun _ ↦ v₂) + T (fun _ ↦ v₃)) := by
  have h123 : T (fun _ ↦ v₁ + v₂ + v₃) =
      T (fun _ ↦ v₁ + v₂) + (3 : ℝ) • T ![v₁ + v₂, v₁ + v₂, v₃] +
        (3 : ℝ) • T ![v₁ + v₂, v₃, v₃] + T (fun _ ↦ v₃) :=
    trilinear_diag_add T hT (v₁ + v₂) v₃
  have h_aab : T ![v₁ + v₂, v₁ + v₂, v₃] =
      T ![v₁, v₁, v₃] + (2 : ℝ) • T ![v₁, v₂, v₃] + T ![v₂, v₂, v₃] := by
    rw [trilinear_add₀, trilinear_add₁, trilinear_add₁]
    have hswap : T ![v₂, v₁, v₃] = T ![v₁, v₂, v₃] := by
      convert hT (Equiv.swap (0 : Fin 3) 1) ![v₁, v₂, v₃] using 1
      congr 1; ext i; fin_cases i <;> rfl
    rw [hswap]
    module
  have h_abb : T ![v₁ + v₂, v₃, v₃] = T ![v₁, v₃, v₃] + T ![v₂, v₃, v₃] :=
    trilinear_add₀ T v₁ v₂ v₃ v₃
  rw [h123, h_aab, h_abb, trilinear_diag_add T hT v₁ v₃, trilinear_diag_add T hT v₂ v₃]
  have h6 : T (fun _ ↦ v₁ + v₂) +
      (3 : ℝ) • (T ![v₁, v₁, v₃] + (2 : ℝ) • T ![v₁, v₂, v₃] + T ![v₂, v₂, v₃]) +
      (3 : ℝ) • (T ![v₁, v₃, v₃] + T ![v₂, v₃, v₃]) + T (fun _ ↦ v₃) -
      T (fun _ ↦ v₁ + v₂) -
      (T (fun _ ↦ v₁) + (3 : ℝ) • T ![v₁, v₁, v₃] + (3 : ℝ) • T ![v₁, v₃, v₃] +
        T (fun _ ↦ v₃)) -
      (T (fun _ ↦ v₂) + (3 : ℝ) • T ![v₂, v₂, v₃] + (3 : ℝ) • T ![v₂, v₃, v₃] +
        T (fun _ ↦ v₃)) +
      T (fun _ ↦ v₁) + T (fun _ ↦ v₂) + T (fun _ ↦ v₃) = (6 : ℝ) • T ![v₁, v₂, v₃] := by
    module
  rw [h6, smul_smul]
  norm_num

/-- **Symmetric trilinear polarization (4-term formula)**:
expresses `T ![v₁, v₂, v₃]` via four signed combinations
`v₁ + v₂ + v₃`, `v₁ + v₂ - v₃`, `v₁ - v₂ + v₃`, and `-v₁ + v₂ + v₃`. -/
public theorem symm_trilinear_polarization_four (T : (Fin 3 → E) →ₘₗ[ℝ] F)
    (hT : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → E), T (w ∘ σ) = T w)
    (v₁ v₂ v₃ : E) :
    T ![v₁, v₂, v₃] =
      (1 / 24 : ℝ) •
        (T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂ - v₃) - T (fun _ ↦ v₁ - v₂ + v₃) -
          T (fun _ ↦ -v₁ + v₂ + v₃)) := by
  have hneg_add : ∀ a b : E,
      T (fun _ ↦ a + b) - T (fun _ ↦ a - b) =
        (6 : ℝ) • T ![a, a, b] + (2 : ℝ) • T (fun _ ↦ b) := fun a b ↦ by
    have hnb : T (fun _ ↦ a - b) =
        T (fun _ ↦ a) - (3 : ℝ) • T ![a, a, b] + (3 : ℝ) • T ![a, b, b] - T (fun _ ↦ b) := by
      have haa_neg : T ![a, a, -b] = -T ![a, a, b] := trilinear_neg₂ T a a b
      have ha_neg_neg : T ![a, -b, -b] = T ![a, b, b] := by
        rw [trilinear_neg₁, trilinear_neg₂, neg_neg]
      rw [sub_eq_add_neg a b, trilinear_diag_add T hT a (-b), haa_neg, ha_neg_neg,
        trilinear_diag_neg]
      module
    rw [trilinear_diag_add T hT a b, hnb]
    module
  have hpair1 : T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂ - v₃) =
      (6 : ℝ) • T ![v₁ + v₂, v₁ + v₂, v₃] + (2 : ℝ) • T (fun _ ↦ v₃) :=
    hneg_add (v₁ + v₂) v₃
  have hpair2 : T (fun _ ↦ v₁ - v₂ + v₃) + T (fun _ ↦ -v₁ + v₂ + v₃) =
      T (fun _ ↦ (v₁ - v₂) + v₃) - T (fun _ ↦ (v₁ - v₂) - v₃) := by
    have h1 : T (fun _ ↦ v₁ - v₂ + v₃) = T (fun _ ↦ (v₁ - v₂) + v₃) := rfl
    have h2 : T (fun _ ↦ -v₁ + v₂ + v₃) = -T (fun _ ↦ (v₁ - v₂) - v₃) := by
      rw [← trilinear_diag_neg T ((v₁ - v₂) - v₃)]
      exact congrArg T (funext fun _ ↦ by abel)
    rw [h1, h2]
    exact (sub_eq_add_neg _ _).symm
  have hsub_aab : T ![v₁ + v₂, v₁ + v₂, v₃] - T ![v₁ - v₂, v₁ - v₂, v₃] =
      (4 : ℝ) • T ![v₁, v₂, v₃] := by
    have hswap : T ![v₂, v₁, v₃] = T ![v₁, v₂, v₃] := by
      convert hT (Equiv.swap (0 : Fin 3) 1) ![v₁, v₂, v₃] using 1
      congr 1; ext i; fin_cases i <;> rfl
    have hp : T ![v₁ + v₂, v₁ + v₂, v₃] =
        T ![v₁, v₁, v₃] + (2 : ℝ) • T ![v₁, v₂, v₃] + T ![v₂, v₂, v₃] := by
      rw [trilinear_add₀, trilinear_add₁, trilinear_add₁, hswap]; module
    have hm : T ![v₁ - v₂, v₁ - v₂, v₃] =
        T ![v₁, v₁, v₃] - (2 : ℝ) • T ![v₁, v₂, v₃] + T ![v₂, v₂, v₃] := by
      have ha1 : T ![-v₂, v₁, v₃] = -T ![v₂, v₁, v₃] := trilinear_neg₀ T v₂ v₁ v₃
      have ha2 : T ![v₁, -v₂, v₃] = -T ![v₁, v₂, v₃] := trilinear_neg₁ T v₁ v₂ v₃
      have ha3 : T ![-v₂, -v₂, v₃] = T ![v₂, v₂, v₃] := by
        rw [trilinear_neg₀, trilinear_neg₁, neg_neg]
      rw [sub_eq_add_neg v₁ v₂, trilinear_add₀, trilinear_add₁, trilinear_add₁, ha1, ha2, ha3,
        hswap]
      module
    rw [hp, hm]; module
  have hsub_all : T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂ - v₃) -
      T (fun _ ↦ v₁ - v₂ + v₃) - T (fun _ ↦ -v₁ + v₂ + v₃) = (24 : ℝ) • T ![v₁, v₂, v₃] := by
    calc T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂ - v₃) -
          T (fun _ ↦ v₁ - v₂ + v₃) - T (fun _ ↦ -v₁ + v₂ + v₃)
        = (T (fun _ ↦ v₁ + v₂ + v₃) - T (fun _ ↦ v₁ + v₂ - v₃)) -
            (T (fun _ ↦ v₁ - v₂ + v₃) + T (fun _ ↦ -v₁ + v₂ + v₃)) := by module
      _ = ((6 : ℝ) • T ![v₁ + v₂, v₁ + v₂, v₃] + (2 : ℝ) • T (fun _ ↦ v₃)) -
            ((6 : ℝ) • T ![v₁ - v₂, v₁ - v₂, v₃] + (2 : ℝ) • T (fun _ ↦ v₃)) := by
          rw [hpair1, hpair2, hneg_add (v₁ - v₂) v₃]
      _ = (6 : ℝ) • (T ![v₁ + v₂, v₁ + v₂, v₃] - T ![v₁ - v₂, v₁ - v₂, v₃]) := by module
      _ = (6 : ℝ) • ((4 : ℝ) • T ![v₁, v₂, v₃]) := by rw [hsub_aab]
      _ = (24 : ℝ) • T ![v₁, v₂, v₃] := by rw [smul_smul]; norm_num
  rw [hsub_all, smul_smul]
  norm_num

end PolarizationAlgebra

section PolarizedStencilAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Polarized 7-term four-point third-order central stencil approximating
`iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]`. -/
@[expose] public def polarizedCentralThirdDiff4 (f : E → F) (ε : ℝ) (v₁ v₂ v₃ u : E) : F :=
  (1 / 6 : ℝ) •
    (centralThirdDiff4 f ε (v₁ + v₂ + v₃) u -
      centralThirdDiff4 f ε (v₁ + v₂) u -
      centralThirdDiff4 f ε (v₁ + v₃) u -
      centralThirdDiff4 f ε (v₂ + v₃) u +
      centralThirdDiff4 f ε v₁ u +
      centralThirdDiff4 f ε v₂ u +
      centralThirdDiff4 f ε v₃ u)

public theorem polarizedCentralThirdDiff4_def (f : E → F) (ε : ℝ) (v₁ v₂ v₃ u : E) :
    polarizedCentralThirdDiff4 f ε v₁ v₂ v₃ u =
      (1 / 6 : ℝ) •
        (centralThirdDiff4 f ε (v₁ + v₂ + v₃) u -
          centralThirdDiff4 f ε (v₁ + v₂) u -
          centralThirdDiff4 f ε (v₁ + v₃) u -
          centralThirdDiff4 f ε (v₂ + v₃) u +
          centralThirdDiff4 f ε v₁ u +
          centralThirdDiff4 f ε v₂ u +
          centralThirdDiff4 f ε v₃ u) := rfl

public theorem polarizedCentralThirdDiff4_apply (f : E → F) (ε : ℝ) (v₁ v₂ v₃ u : E) :
    polarizedCentralThirdDiff4 f ε v₁ v₂ v₃ u =
      (1 / 6 : ℝ) •
        (centralThirdDiff4 f ε (v₁ + v₂ + v₃) u -
          centralThirdDiff4 f ε (v₁ + v₂) u -
          centralThirdDiff4 f ε (v₁ + v₃) u -
          centralThirdDiff4 f ε (v₂ + v₃) u +
          centralThirdDiff4 f ε v₁ u +
          centralThirdDiff4 f ε v₂ u +
          centralThirdDiff4 f ε v₃ u) := rfl

end PolarizedStencilAlgebra

section PolarizationContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bilinear polarization (`1 / 4` difference form) of `iteratedFDeriv ℝ 2 f u`** for `C²` maps.
-/
public theorem iteratedFDeriv_two_polarization {f : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u)
    (v w : E) :
    iteratedFDeriv ℝ 2 f u ![v, w] =
      (1 / 4 : ℝ) •
        (iteratedFDeriv ℝ 2 f u ![v + w, v + w] - iteratedFDeriv ℝ 2 f u ![v - w, v - w]) :=
  symm_bilinear_polarization (iteratedFDeriv ℝ 2 f u).toMultilinearMap
    (fun a b ↦ by
      have hswap := ContDiffAt.iteratedFDeriv_comp_perm (n := 2) hf ![a, b]
        (Equiv.swap (0 : Fin 2) 1)
      have heq : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
        ext i; fin_cases i <;> rfl
      rw [heq] at hswap
      exact hswap.symm) v w

/-- **Bilinear polarization (`1 / 2` additive form) of `iteratedFDeriv ℝ 2 f u`** for `C²` maps.
-/
public theorem iteratedFDeriv_two_polarization_add {f : E → F} {u : E} (hf : ContDiffAt ℝ 2 f u)
    (v w : E) :
    iteratedFDeriv ℝ 2 f u ![v, w] =
      (1 / 2 : ℝ) •
        (iteratedFDeriv ℝ 2 f u ![v + w, v + w] - iteratedFDeriv ℝ 2 f u ![v, v] -
          iteratedFDeriv ℝ 2 f u ![w, w]) :=
  symm_bilinear_polarization_add (iteratedFDeriv ℝ 2 f u).toMultilinearMap
    (fun a b ↦ by
      have hswap := ContDiffAt.iteratedFDeriv_comp_perm (n := 2) hf ![a, b]
        (Equiv.swap (0 : Fin 2) 1)
      have heq : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
        ext i; fin_cases i <;> rfl
      rw [heq] at hswap
      exact hswap.symm) v w

/-- **Trilinear 7-term polarization of `iteratedFDeriv ℝ 3 f u`** for `C³` maps. -/
public theorem iteratedFDeriv_three_polarization {f : E → F} {u : E} (hf : ContDiffAt ℝ 3 f u)
    (v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃] =
      (1 / 6 : ℝ) •
        (iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₂ + v₃) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₂) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₃)) :=
  symm_trilinear_polarization (iteratedFDeriv ℝ 3 f u).toMultilinearMap
    (fun σ w ↦ ContDiffAt.iteratedFDeriv_comp_perm (n := 3) hf w σ) v₁ v₂ v₃

/-- **Trilinear 4-term polarization of `iteratedFDeriv ℝ 3 f u`** for `C³` maps. -/
public theorem iteratedFDeriv_three_polarization_four {f : E → F} {u : E}
    (hf : ContDiffAt ℝ 3 f u) (v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃] =
      (1 / 24 : ℝ) •
        (iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂ - v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ - v₂ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ -v₁ + v₂ + v₃)) :=
  symm_trilinear_polarization_four (iteratedFDeriv ℝ 3 f u).toMultilinearMap
    (fun σ w ↦ ContDiffAt.iteratedFDeriv_comp_perm (n := 3) hf w σ) v₁ v₂ v₃

/-- **Local $\mathcal{O}(\varepsilon^2)$ convergence of `polarizedCentralThirdDiff4`** to the mixed
third Fréchet derivative `iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]` on a closed ball. -/
public theorem norm_polarizedCentralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    [CompleteSpace F] {f : E → F} {u v₁ v₂ v₃ : E} {R M ε : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 5 f z)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    (hε : ε ≠ 0) (hR : 2 * |ε| * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ≤ R) :
    ‖polarizedCentralThirdDiff4 f ε v₁ v₂ v₃ u - iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]‖ ≤
      (7 / 24 : ℝ) * M * ε ^ 2 * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 5 := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hu : u ∈ Metric.closedBall u R := Metric.mem_closedBall_self hR0
  have hf3 : ContDiffAt ℝ 3 f u := (hf u hu).of_le (by norm_num)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM u hu)
  have hbd : ∀ {w : E}, ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ →
      ‖centralThirdDiff4 f ε w u - iteratedFDeriv ℝ 3 f u (fun _ ↦ w)‖ ≤
        (1 / 4 : ℝ) * M * ε ^ 2 * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 5 := fun {w} hw ↦ by
    have hRw : 2 * |ε| * ‖w‖ ≤ R :=
      (mul_le_mul_of_nonneg_left hw (by positivity)).trans hR
    refine (norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
      hf hM hε hRw).trans ?_
    gcongr
  have b123 := hbd (w := v₁ + v₂ + v₃)
    (by linarith [norm_add_le v₁ v₂, norm_add_le (v₁ + v₂) v₃])
  have b12 := hbd (w := v₁ + v₂)
    (by linarith [norm_add_le v₁ v₂, norm_nonneg v₃])
  have b13 := hbd (w := v₁ + v₃)
    (by linarith [norm_add_le v₁ v₃, norm_nonneg v₂])
  have b23 := hbd (w := v₂ + v₃)
    (by linarith [norm_add_le v₂ v₃, norm_nonneg v₁])
  have b1 := hbd (w := v₁) (by linarith [norm_nonneg v₂, norm_nonneg v₃])
  have b2 := hbd (w := v₂) (by linarith [norm_nonneg v₁, norm_nonneg v₃])
  have b3 := hbd (w := v₃) (by linarith [norm_nonneg v₁, norm_nonneg v₂])
  rw [polarizedCentralThirdDiff4_def, iteratedFDeriv_three_polarization hf3, ← smul_sub]
  let D : E → F := fun w ↦ centralThirdDiff4 f ε w u - iteratedFDeriv ℝ 3 f u (fun _ ↦ w)
  have hreorg :
      (centralThirdDiff4 f ε (v₁ + v₂ + v₃) u - centralThirdDiff4 f ε (v₁ + v₂) u -
          centralThirdDiff4 f ε (v₁ + v₃) u - centralThirdDiff4 f ε (v₂ + v₃) u +
          centralThirdDiff4 f ε v₁ u + centralThirdDiff4 f ε v₂ u +
          centralThirdDiff4 f ε v₃ u) -
        (iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₂) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁ + v₃) -
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₂ + v₃) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₁) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₂) +
          iteratedFDeriv ℝ 3 f u (fun _ ↦ v₃)) =
        D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁ + D v₂ + D v₃ := by
    simp only [D]; module
  rw [hreorg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  have htri :
      ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁ + D v₂ + D v₃‖ ≤
        ‖D (v₁ + v₂ + v₃)‖ + ‖D (v₁ + v₂)‖ + ‖D (v₁ + v₃)‖ + ‖D (v₂ + v₃)‖ +
          ‖D v₁‖ + ‖D v₂‖ + ‖D v₃‖ := by
    calc ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁ + D v₂ + D v₃‖
        ≤ ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁ + D v₂‖ +
            ‖D v₃‖ := norm_add_le _ _
      _ ≤ ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁‖ + ‖D v₂‖ +
            ‖D v₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃)‖ + ‖D v₁‖ + ‖D v₂‖ +
            ‖D v₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃)‖ + ‖D (v₂ + v₃)‖ + ‖D v₁‖ + ‖D v₂‖ +
            ‖D v₃‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂)‖ + ‖D (v₁ + v₃)‖ + ‖D (v₂ + v₃)‖ + ‖D v₁‖ + ‖D v₂‖ +
            ‖D v₃‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖D (v₁ + v₂ + v₃)‖ + ‖D (v₁ + v₂)‖ + ‖D (v₁ + v₃)‖ + ‖D (v₂ + v₃)‖ + ‖D v₁‖ +
            ‖D v₂‖ + ‖D v₃‖ := by gcongr; exact norm_sub_le _ _
  calc (1 / 6 : ℝ) *
        ‖D (v₁ + v₂ + v₃) - D (v₁ + v₂) - D (v₁ + v₃) - D (v₂ + v₃) + D v₁ + D v₂ + D v₃‖
      ≤ (1 / 6 : ℝ) * (7 * ((1 / 4 : ℝ) * M * ε ^ 2 * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 5)) := by
          gcongr
          linarith [htri, b123, b12, b13, b23, b1, b2, b3]
    _ = (7 / 24 : ℝ) * M * ε ^ 2 * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 5 := by ring

/-- **Global $\mathcal{O}(\varepsilon^2)$ convergence of `polarizedCentralThirdDiff4`** to the mixed
third Fréchet derivative `iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]` for `C⁵` maps with uniformly
bounded fifth Fréchet derivative `‖D⁵f‖ ≤ M`. -/
public theorem norm_polarizedCentralThirdDiff4_sub_iteratedFDeriv_le [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 5 f) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    {ε : ℝ} (hε : ε ≠ 0) (v₁ v₂ v₃ u : E) :
    ‖polarizedCentralThirdDiff4 f ε v₁ v₂ v₃ u - iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]‖ ≤
      (7 / 24 : ℝ) * M * ε ^ 2 * (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 5 :=
  norm_polarizedCentralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    (fun _ _ ↦ hf.contDiffAt) (fun z _ ↦ hM z) hε le_rfl

end PolarizationContDiff

end SymmetryAndPolarization

/-! ### 2. Constant Sharpness and Multivariate Separation Witnesses -/

section Witnesses

/-- Exact quadratic recovery of `symmDirDiff` on `t ↦ t ^ 2` (`ε ≠ 0`). -/
public theorem symmDirDiff_sq_exact {ε : ℝ} (hε : ε ≠ 0) (v u : ℝ) :
    symmDirDiff (fun t : ℝ ↦ t ^ 2) ε v u = 2 * u * v := by
  rw [symmDirDiff_def, smul_eq_mul, smul_eq_mul]
  field_simp [hε]
  ring

/-- **All-order univariate sharpness formula on `t ↦ t ^ (n + 2)`**:
`recSymmDiffOp (fun t ↦ t ^ (n + 2)) n ε (fun _ ↦ 1) u =`
`((n + 2)! / 2) u² + ((n + 2)! / 6) ∑ i, εᵢ²`.
-/
public theorem recSymmDiffOp_pow_add_two_exact (n : ℕ) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i ≠ 0) (u : ℝ) :
    recSymmDiffOp (fun t : ℝ ↦ t ^ (n + 2)) n ε (fun _ ↦ 1) u =
      ((Nat.factorial (n + 2) : ℝ) / 2) * u ^ 2 +
        ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, ε i ^ 2 := by
  induction n generalizing u with
  | zero =>
    rw [recSymmDiffOp_zero]
    simp [Nat.factorial]
  | succ n ih =>
    have hR : ∑ i : Fin (n + 1), |ε i| * ‖(1 : ℝ)‖ ≤ ∑ i : Fin (n + 1), |ε i| * ‖(1 : ℝ)‖ :=
      le_rfl
    have hf : ∀ z ∈ Metric.closedBall u (∑ i : Fin (n + 1), |ε i| * ‖(1 : ℝ)‖),
        ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (n + 3)) z :=
      fun _ _ ↦ (contDiff_id.pow (n + 3)).contDiffAt
    rw [recSymmDiffOp_eq_integral_succ hf (hε (Fin.last n)) (fun _ ↦ 1) hR]
    have hderiv : ∀ z : ℝ, fderiv ℝ (fun t : ℝ ↦ t ^ (n + 3)) z (1 : ℝ) =
        ((n + 3 : ℕ) : ℝ) * z ^ (n + 2) := fun z ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (n + 3)) (((n + 3 : ℕ) : ℝ) * z ^ (n + 2)) z := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 3) z
      rw [hd.hasFDerivAt.fderiv]
      simp
    have heval : ∀ s : ℝ,
        recSymmDiffOp (fun z ↦ fderiv ℝ (fun t : ℝ ↦ t ^ (n + 3)) z 1) n
            (Fin.init ε) (Fin.init (fun _ : Fin (n + 1) ↦ (1 : ℝ)))
            (u + (s * ε (Fin.last n)) • (1 : ℝ)) =
          ((n + 3 : ℕ) : ℝ) *
            (((Nat.factorial (n + 2) : ℝ) / 2) * (u + s * ε (Fin.last n)) ^ 2 +
              ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, (Fin.init ε i) ^ 2) :=
      fun s ↦ by
        simp_rw [hderiv]
        have hfn : (fun z : ℝ ↦ ((n + 3 : ℕ) : ℝ) * z ^ (n + 2)) =
            fun z : ℝ ↦ ((n + 3 : ℕ) : ℝ) • z ^ (n + 2) := rfl
        rw [hfn, recSymmDiffOp_smul]
        have hih := ih (fun i ↦ hε i.castSucc) (u + s * ε (Fin.last n))
        change ((n + 3 : ℕ) : ℝ) •
            recSymmDiffOp (fun z ↦ z ^ (n + 2)) n (Fin.init ε)
              (Fin.init (fun _ : Fin (n + 1) ↦ (1 : ℝ))) (u + (s * ε (Fin.last n)) • (1 : ℝ)) =
          _
        have hinit : Fin.init ε = fun i ↦ ε i.castSucc := rfl
        rw [show (Fin.init (fun _ : Fin (n + 1) ↦ (1 : ℝ))) = (fun _ : Fin n ↦ (1 : ℝ)) from rfl,
          hinit, smul_eq_mul (s * ε (Fin.last n)) (1 : ℝ), mul_one, hih, smul_eq_mul]
    simp_rw [heval]
    have hint :
        ∫ s in (-1 : ℝ)..1, ((n + 3 : ℕ) : ℝ) *
            (((Nat.factorial (n + 2) : ℝ) / 2) * (u + s * ε (Fin.last n)) ^ 2 +
              ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, (Fin.init ε i) ^ 2) =
          (2 : ℝ) * (((Nat.factorial (n + 3) : ℝ) / 2) * u ^ 2 +
            ((Nat.factorial (n + 3) : ℝ) / 6) * (ε (Fin.last n)) ^ 2 +
            ((Nat.factorial (n + 3) : ℝ) / 6) * ∑ i : Fin n, (Fin.init ε i) ^ 2) := by
      let c := ((n + 3 : ℕ) : ℝ) * ((Nat.factorial (n + 2) : ℝ) / 6) *
        ∑ i : Fin n, (Fin.init ε i) ^ 2
      let a := ((n + 3 : ℕ) : ℝ) * ((Nat.factorial (n + 2) : ℝ) / 2)
      have hexp : ∀ s : ℝ,
          ((n + 3 : ℕ) : ℝ) *
              (((Nat.factorial (n + 2) : ℝ) / 2) * (u + s * ε (Fin.last n)) ^ 2 +
                ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, (Fin.init ε i) ^ 2) =
            (a * u ^ 2 + c) + (2 * a * u * ε (Fin.last n)) * s +
              (a * (ε (Fin.last n)) ^ 2) * s ^ 2 := fun s ↦ by
        simp only [a, c]; ring
      simp_rw [hexp]
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ a * u ^ 2 + c) volume (-1) 1 :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun s : ℝ ↦ (2 * a * u * ε (Fin.last n)) * s)
          volume (-1) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun s : ℝ ↦ (a * (ε (Fin.last n)) ^ 2) * s ^ 2)
          volume (-1) 1 :=
        (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      have hfac : ((n + 3 : ℕ) : ℝ) * (Nat.factorial (n + 2) : ℝ) =
          (Nat.factorial (n + 3) : ℝ) := by
        rw [Nat.factorial_succ (n + 2)]
        push_cast
        ring
      simp only [a, c, smul_eq_mul]
      norm_num
      have hfac' : ((n : ℝ) + 3) * (Nat.factorial (n + 2) : ℝ) =
          (Nat.factorial (n + 3) : ℝ) := by
        calc ((n : ℝ) + 3) * (Nat.factorial (n + 2) : ℝ)
            = ((n + 3 : ℕ) : ℝ) * (Nat.factorial (n + 2) : ℝ) := by push_cast; ring
          _ = (Nat.factorial (n + 3) : ℝ) := hfac
      linear_combination
        (u ^ 2 + (ε (Fin.last n)) ^ 2 / 3) * hfac' +
          ((1 / 3 : ℝ) * ∑ i : Fin n, (Fin.init ε i) ^ 2) * hfac'
    rw [hint, smul_eq_mul, Fin.sum_univ_castSucc]
    have hinit_sum : ∑ i : Fin n, (Fin.init ε i) ^ 2 = ∑ i : Fin n, (ε i.castSucc) ^ 2 := rfl
    rw [hinit_sum]
    ring

/-- **Sharpness of the `1 / 6` constant at all orders `n`**: `t ↦ t ^ (n + 2)` at `u = 0` achieves
exact equality in `ContDiff.norm_recSymmDiffOp_sub_iteratedFDeriv_le`. -/
public theorem abs_recSymmDiffOp_pow_add_two_sub_iteratedFDeriv_zero (n : ℕ)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    ‖recSymmDiffOp (fun t : ℝ ↦ t ^ (n + 2)) n ε (fun _ ↦ 1) 0 -
        iteratedFDeriv ℝ n (fun t : ℝ ↦ t ^ (n + 2)) 0 (fun _ ↦ 1)‖ =
      ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, (ε i * ‖(1 : ℝ)‖) ^ 2 := by
  have hit : iteratedFDeriv ℝ n (fun t : ℝ ↦ t ^ (n + 2)) 0 (fun _ ↦ 1) = 0 := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pow]
    simp
  rw [hit, sub_zero, recSymmDiffOp_pow_add_two_exact n hε 0]
  have hnonneg : 0 ≤ ((Nat.factorial (n + 2) : ℝ) / 6) * ∑ i : Fin n, ε i ^ 2 := by
    positivity
  simp only [Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, abs_of_nonneg hnonneg, norm_one, mul_one]

/-- **Sharpness of the `1 / 4` constant for `centralThirdDiff4`**: on `t ↦ t ^ 5` at `u = 0`, the
truncation error equals `30 * ε ^ 2 = (5! / 4) * ε ^ 2`. -/
public theorem centralThirdDiff4_quintic_zero_error {ε : ℝ} (hε : ε ≠ 0) :
    centralThirdDiff4 (fun t : ℝ ↦ t ^ 5) ε 1 0 -
        iteratedFDeriv ℝ 3 (fun t : ℝ ↦ t ^ 5) 0 (fun _ ↦ 1) =
      30 * ε ^ 2 := by
  have hit : iteratedFDeriv ℝ 3 (fun t : ℝ ↦ t ^ 5) 0 (fun _ ↦ 1) = 0 := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pow]
    simp
  rw [hit, sub_zero, centralThirdDiff4_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [hε]
  ring

private lemma line_iteratedDeriv_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) (x w : EuclideanSpace ℝ (Fin d)) :
    ∀ {m : ℕ}, m ≤ n → ∀ t : ℝ,
      iteratedDeriv m (fun s : ℝ ↦ f (x + s • w)) t =
        iteratedFDeriv ℝ m f (x + t • w) (fun _ ↦ w) := by
  intro m hm t
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hfun : iteratedDeriv m (fun s : ℝ ↦ f (x + s • w)) =
        fun s ↦ iteratedFDeriv ℝ m f (x + s • w) (fun _ ↦ w) :=
      funext fun s ↦ ih (Nat.le_of_succ_le hm) s
    rw [iteratedDeriv_succ, hfun]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (x + t • w) :=
      (hf.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_of_succ_le hm)) _
    have heval : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ m f y (fun _ ↦ w))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (fun _ ↦ w)).comp (fderiv ℝ (iteratedFDeriv ℝ m f) (x + t • w))) (x + t • w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ
        (fun _ ↦ w)).hasFDerivAt.comp (x + t • w) hdiff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
      simpa only [one_smul] using h1.const_add x
    have hd : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m f (x + s • w) (fun _ ↦ w))
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (fun _ ↦ w)).comp (fderiv ℝ (iteratedFDeriv ℝ m f) (x + t • w))) w) t :=
      heval.comp_hasDerivAt_of_eq t hline rfl
    rw [hd.deriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma contDiff_mixedCubic :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 * x 1) :=
  (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).mul
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)

/-- **Euclidean $\mathbb{R}^2$ mixed-cubic exactness witness**: on `f(x₀, x₁) = x₀² x₁`, both
`recSymmDiffOp` and `iteratedFDeriv ℝ 3 f u ![e₀, e₀, e₁]` equal `2` identically for all `u` and
nonzero steps `ε`. -/
public theorem recSymmDiffOp_euclidean_mixed_cubic_exact
    {ε : Fin 3 → ℝ} (hε : ∀ i, ε i ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 * x 1
    recSymmDiffOp f 3 ε ![e₀, e₀, e₁] u = 2 ∧
      iteratedFDeriv ℝ 3 f u ![e₀, e₀, e₁] = 2 := by
  intro e₀ e₁ f
  refine ⟨?_, ?_⟩
  · rw [recSymmDiffOp_three]
    simp only [f, e₀, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : ε 0 ≠ 0 := hε 0
    have h1 : ε 1 ≠ 0 := hε 1
    have h2 : ε 2 ≠ 0 := hε 2
    norm_num
    field_simp [h0, h1, h2]
    ring
  · have hf : ContDiff ℝ 3 f := contDiff_mixedCubic
    have hpol := iteratedFDeriv_three_polarization (f := f) (u := u) hf.contDiffAt e₀ e₀ e₁
    have hline : ∀ w : EuclideanSpace ℝ (Fin 2),
        iteratedFDeriv ℝ 3 f u (fun _ ↦ w) = 6 * w 0 ^ 2 * w 1 := fun w ↦ by
      have h0 := line_iteratedDeriv_eq hf u w le_rfl 0
      simp only [zero_smul, add_zero] at h0
      rw [← h0]
      let c0 : ℝ := u 0 ^ 2 * u 1
      let c1 : ℝ := 2 * u 0 * w 0 * u 1 + u 0 ^ 2 * w 1
      let c2 : ℝ := w 0 ^ 2 * u 1 + 2 * u 0 * w 0 * w 1
      let c3 : ℝ := w 0 ^ 2 * w 1
      have heq : (fun s : ℝ ↦ f (u + s • w)) =
          fun s : ℝ ↦ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 := by
        ext s
        simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c0, c1, c2, c3]
        ring
      have hd1 : deriv (fun s : ℝ ↦ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) =
          fun s : ℝ ↦ c1 + 2 * c2 * s + 3 * c3 * s ^ 2 := by
        ext s
        have hd : HasDerivAt (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
            (0 + c1 * 1 + c2 * (2 * s ^ 1) + c3 * (3 * s ^ 2)) s := by
          exact (((hasDerivAt_const s c0).add ((hasDerivAt_id s).const_mul c1)).add
            ((hasDerivAt_pow 2 s).const_mul c2)).add ((hasDerivAt_pow 3 s).const_mul c3)
        rw [hd.deriv]
        ring
      have hd2 : deriv (fun s : ℝ ↦ c1 + 2 * c2 * s + 3 * c3 * s ^ 2) =
          fun s : ℝ ↦ 2 * c2 + 6 * c3 * s := by
        ext s
        have hd : HasDerivAt (fun t : ℝ ↦ c1 + 2 * c2 * t + 3 * c3 * t ^ 2)
            (0 + (2 * c2) * 1 + (3 * c3) * (2 * s ^ 1)) s := by
          exact ((hasDerivAt_const s c1).add ((hasDerivAt_id s).const_mul (2 * c2))).add
            ((hasDerivAt_pow 2 s).const_mul (3 * c3))
        rw [hd.deriv]
        ring
      have hd3 : deriv (fun s : ℝ ↦ 2 * c2 + 6 * c3 * s) 0 = 6 * c3 := by
        have hd : HasDerivAt (fun t : ℝ ↦ 2 * c2 + 6 * c3 * t) (0 + (6 * c3) * 1) 0 :=
          (hasDerivAt_const 0 (2 * c2)).add ((hasDerivAt_id 0).const_mul (6 * c3))
        rw [hd.deriv]
        ring
      rw [heq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        hd1, hd2, hd3]
      simp only [c3]; ring
    rw [hpol]
    simp_rw [hline]
    simp only [e₀, e₁, PiLp.add_apply, PiLp.single_apply]
    norm_num

/-- **Euclidean $\mathbb{R}^2$ quartic $\Theta(\varepsilon^2)$ error witness**: on
`g(x₀, x₁) = x₀³ x₁` at `0`, `recSymmDiffOp g 2 ![ε₀, ε₁] ![e₀, e₁] 0 - D²g(0)(e₀, e₁) = ε₀²`. -/
public theorem recSymmDiffOp_euclidean_quartic_error
    {ε₀ ε₁ : ℝ} (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3 * x 1
    recSymmDiffOp g 2 ![ε₀, ε₁] ![e₀, e₁] 0 - iteratedFDeriv ℝ 2 g 0 ![e₀, e₁] = ε₀ ^ 2 := by
  intro e₀ e₁ g
  have hg : ContDiff ℝ 2 g :=
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 3).mul
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hpol := iteratedFDeriv_two_polarization (f := g) (u := 0) hg.contDiffAt e₀ e₁
  have hdir0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 2 g 0 ![w, w] = 0 := fun w ↦ by
    have heq : (![w, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ w := by
      ext i; fin_cases i <;> rfl
    have hline0 := line_iteratedDeriv_eq hg 0 w le_rfl 0
    simp only [zero_smul, add_zero] at hline0
    rw [heq, ← hline0]
    have hline : (fun s : ℝ ↦ g (0 + s • w)) = fun s : ℝ ↦ (w 0 ^ 3 * w 1) * s ^ 4 := by
      ext s
      simp only [g, zero_add, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hline, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp
  rw [hpol, hdir0 (e₀ + e₁), hdir0 (e₀ - e₁), sub_zero, smul_zero, sub_zero,
    recSymmDiffOp_two_vec]
  simp only [g, e₀, e₁, zero_add, zero_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  field_simp [hε₀, hε₁]
  ring

/-- **Euclidean $\mathbb{R}^2$ quintic $\Theta(\varepsilon^2)$ error witness** for
`centralThirdDiff4`: on `p(x₀, x₁) = x₀³ x₁²` at `0`,
`centralThirdDiff4 p ε (e₀ + e₁) 0 - D³p(0)(e₀ + e₁)³ = 30 * ε²`. -/
public theorem centralThirdDiff4_euclidean_quintic_error {ε : ℝ} (hε : ε ≠ 0) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3 * x 1 ^ 2
    centralThirdDiff4 p ε (e₀ + e₁) 0 - iteratedFDeriv ℝ 3 p 0 (fun _ ↦ e₀ + e₁) = 30 * ε ^ 2 := by
  intro e₀ e₁ p
  have hp : ContDiff ℝ 3 p :=
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 3).mul
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2))
  have hline : (fun s : ℝ ↦ p (0 + s • (e₀ + e₁))) = fun s : ℝ ↦ s ^ 5 := by
    ext s
    simp only [p, e₀, e₁, zero_add, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul]
    norm_num
    ring
  have hd3 : iteratedFDeriv ℝ 3 p 0 (fun _ ↦ e₀ + e₁) = 0 := by
    have h0 := line_iteratedDeriv_eq hp 0 (e₀ + e₁) le_rfl 0
    simp only [zero_smul, add_zero] at h0
    rw [← h0, hline, iteratedDeriv_pow]
    simp
  rw [hd3, sub_zero, centralThirdDiff4_def]
  simp only [p, e₀, e₁, zero_sub, zero_add, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.single_apply, smul_eq_mul]
  norm_num
  field_simp [hε]
  ring

end Witnesses

end ContDiff
