/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Bifurcation.Codimension
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.ODE.Chetaev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Complexified Higher Derivatives, Kuznetsov First Lyapunov Coefficient, and Hopf Normal-Form Setup

Reusable Banach-space and finite-dimensional normal-form setup for the Andronov–Hopf bifurcation:

1. **Complexification of continuous bilinear and trilinear maps**: `Bifurcation.complexifyBilinear`
   and `Bifurcation.complexifyTrilinear` extend real continuous `2`- and `3`-multilinear maps
   `E [×2]→L[ℝ] F` and `E [×3]→L[ℝ] F` to `ℂ`-multilinear continuous maps on
   `TauCeti.Complexification E`, preserving real vectors, conjugation, and symmetry.
2. **Harmonic resolvents and Kuznetsov's first Lyapunov coefficient**:
   `Bifurcation.hopfLinearResolvent`, `Bifurcation.hopfZeroHarmonic`,
   `Bifurcation.hopfSecondHarmonic`, `Bifurcation.hopfG21`, and `Bifurcation.firstLyapunovCoeff`,
   together with exact linear-system evaluation lemmas, resolvent invertibility from spectral
   non-resonance, and scaling/gauge invariance across all choices of simple eigenpairs `(q, p)`.
3. **Moving-equilibrium transversality coefficient**: `Bifurcation.hopfTransversalityCoeff`, proven
   equal to `Re(λ'(μ₀))` for any differentiable perturbed eigenpair curve via
   `Bifurcation.transversality_eq_of_eigenpair_curve`.
4. **Periodic trajectories, orbital asymptotic stability, and generic Hopf hypotheses**:
   `Bifurcation.IsPeriodicTrajectoryIn`, `Bifurcation.IsOrbitallyAsymptoticallyStableIn`, and
   `Bifurcation.IsHopfBifurcationAt`.

## Main declarations

- `Bifurcation.complexifyBilinear`, `Bifurcation.complexifyTrilinear`
- `Bifurcation.hopfLinearResolvent`, `Bifurcation.hopfZeroHarmonic`,
  `Bifurcation.hopfSecondHarmonic`, `Bifurcation.hopfG21`, `Bifurcation.firstLyapunovCoeff`
- `Bifurcation.hopfTransversalityCoeff`
- `Bifurcation.IsPeriodicTrajectoryIn`, `Bifurcation.IsOrbitallyAsymptoticallyStableIn`,
  `Bifurcation.IsHopfBifurcationAt`
-/

public section

open Filter Metric Set Topology
open TauCeti

namespace Bifurcation

/-! ### 1. Complexified Continuous Bilinear and Trilinear Maps -/

section ComplexifyMultilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma update_pair_zero {α : Type*} (a b x : α) :
    Function.update ![a, b] 0 x = ![x, b] := by
  funext j; fin_cases j <;> rfl

private lemma update_pair_one {α : Type*} (a b x : α) :
    Function.update ![a, b] 1 x = ![a, x] := by
  funext j; fin_cases j <;> rfl

private lemma cbi_add0 (B : E [×2]→L[ℝ] F) (a b v : E) :
    B ![a + b, v] = B ![a, v] + B ![b, v] := by
  simpa only [update_pair_zero] using B.map_update_add ![a, v] 0 a b

private lemma cbi_add1 (B : E [×2]→L[ℝ] F) (u a b : E) :
    B ![u, a + b] = B ![u, a] + B ![u, b] := by
  simpa only [update_pair_one] using B.map_update_add ![u, a] 1 a b

private lemma cbi_sub0 (B : E [×2]→L[ℝ] F) (a b v : E) :
    B ![a - b, v] = B ![a, v] - B ![b, v] := by
  simpa only [update_pair_zero] using B.map_update_sub ![a, v] 0 a b

private lemma cbi_sub1 (B : E [×2]→L[ℝ] F) (u a b : E) :
    B ![u, a - b] = B ![u, a] - B ![u, b] := by
  simpa only [update_pair_one] using B.map_update_sub ![u, a] 1 a b

private lemma cbi_smul0 (B : E [×2]→L[ℝ] F) (r : ℝ) (a v : E) :
    B ![r • a, v] = r • B ![a, v] := by
  simpa only [update_pair_zero] using B.map_update_smul ![a, v] 0 r a

private lemma cbi_smul1 (B : E [×2]→L[ℝ] F) (r : ℝ) (u a : E) :
    B ![u, r • a] = r • B ![u, a] := by
  simpa only [update_pair_one] using B.map_update_smul ![u, a] 1 r a

private lemma cbi_zero0 (B : E [×2]→L[ℝ] F) (v : E) : B ![0, v] = 0 := by
  simpa using cbi_smul0 B 0 0 v

private lemma cbi_zero1 (B : E [×2]→L[ℝ] F) (u : E) : B ![u, 0] = 0 := by
  simpa using cbi_smul1 B 0 u 0

private noncomputable def complexifyBilinearFun (B : E [×2]→L[ℝ] F)
    (m : Fin 2 → Complexification E) : Complexification F :=
  ⟨B ![(m 0).re, (m 1).re] - B ![(m 0).im, (m 1).im],
    B ![(m 0).re, (m 1).im] + B ![(m 0).im, (m 1).re]⟩

private lemma complexifyBilinearFun_add (B : E [×2]→L[ℝ] F) {dec : DecidableEq (Fin 2)}
    (m : Fin 2 → Complexification E) (i : Fin 2) (z w : Complexification E) :
    complexifyBilinearFun B (@Function.update _ _ dec m i (z + w)) =
      complexifyBilinearFun B (@Function.update _ _ dec m i z) +
        complexifyBilinearFun B (@Function.update _ _ dec m i w) := by
  obtain rfl := Subsingleton.elim dec (instDecidableEqFin 2)
  fin_cases i <;>
  · ext <;> simp [complexifyBilinearFun, cbi_add0, cbi_add1] <;> abel

private lemma complexifyBilinearFun_smul (B : E [×2]→L[ℝ] F) {dec : DecidableEq (Fin 2)}
    (m : Fin 2 → Complexification E) (i : Fin 2) (c : ℂ) (z : Complexification E) :
    complexifyBilinearFun B (@Function.update _ _ dec m i (c • z)) =
      c • complexifyBilinearFun B (@Function.update _ _ dec m i z) := by
  obtain rfl := Subsingleton.elim dec (instDecidableEqFin 2)
  fin_cases i <;>
  · ext <;>
      simp [complexifyBilinearFun, cbi_add0, cbi_add1, cbi_sub0, cbi_sub1, cbi_smul0, cbi_smul1,
        smul_sub, smul_add] <;>
      module

private lemma norm_complexifyBilinearFun_le (B : E [×2]→L[ℝ] F) (m : Fin 2 → Complexification E) :
    ‖complexifyBilinearFun B m‖ ≤ (4 * ‖B‖) * ∏ i : Fin 2, ‖m i‖ := by
  have hb : ∀ u v : E, ‖u‖ ≤ ‖m 0‖ → ‖v‖ ≤ ‖m 1‖ →
      ‖B ![u, v]‖ ≤ ‖B‖ * (‖m 0‖ * ‖m 1‖) := fun u v hu hv ↦ by
    calc ‖B ![u, v]‖ ≤ ‖B‖ * ∏ i : Fin 2, ‖![u, v] i‖ := B.le_opNorm _
      _ = ‖B‖ * (‖u‖ * ‖v‖) := by simp [Fin.prod_univ_two]
      _ ≤ ‖B‖ * (‖m 0‖ * ‖m 1‖) := by gcongr
  have h1 := hb (m 0).re (m 1).re (Complexification.norm_re_le _) (Complexification.norm_re_le _)
  have h2 := hb (m 0).im (m 1).im (Complexification.norm_im_le _) (Complexification.norm_im_le _)
  have h3 := hb (m 0).re (m 1).im (Complexification.norm_re_le _) (Complexification.norm_im_le _)
  have h4 := hb (m 0).im (m 1).re (Complexification.norm_im_le _) (Complexification.norm_re_le _)
  calc ‖complexifyBilinearFun B m‖
      ≤ ‖(complexifyBilinearFun B m).re‖ + ‖(complexifyBilinearFun B m).im‖ :=
        Complexification.norm_le_norm_re_add_norm_im _
    _ ≤ (‖B ![(m 0).re, (m 1).re]‖ + ‖B ![(m 0).im, (m 1).im]‖) +
          (‖B ![(m 0).re, (m 1).im]‖ + ‖B ![(m 0).im, (m 1).re]‖) :=
        add_le_add (norm_sub_le _ _) (norm_add_le _ _)
    _ ≤ 4 * (‖B‖ * (‖m 0‖ * ‖m 1‖)) := by linarith
    _ = (4 * ‖B‖) * ∏ i : Fin 2, ‖m i‖ := by simp [Fin.prod_univ_two]; ring

/-- Complexification of a continuous real bilinear map `B : E [×2]→L[ℝ] F` as a continuous
`ℂ`-bilinear map on `TauCeti.Complexification E`. -/
noncomputable def complexifyBilinear (B : E [×2]→L[ℝ] F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ Complexification E) (Complexification F) :=
  MultilinearMap.mkContinuous
    { toFun := complexifyBilinearFun B
      map_update_add' := fun m i x y ↦ complexifyBilinearFun_add B m i x y
      map_update_smul' := fun m i c x ↦ complexifyBilinearFun_smul B m i c x }
    (4 * ‖B‖) (norm_complexifyBilinearFun_le B)

theorem complexifyBilinear_def (B : E [×2]→L[ℝ] F) (m : Fin 2 → Complexification E) :
    complexifyBilinear B m =
      ⟨B ![(m 0).re, (m 1).re] - B ![(m 0).im, (m 1).im],
        B ![(m 0).re, (m 1).im] + B ![(m 0).im, (m 1).re]⟩ := by rfl

@[simp, grind =]
theorem complexifyBilinear_apply_re (B : E [×2]→L[ℝ] F) (m : Fin 2 → Complexification E) :
    (complexifyBilinear B m).re = B ![(m 0).re, (m 1).re] - B ![(m 0).im, (m 1).im] := by rfl

@[simp, grind =]
theorem complexifyBilinear_apply_im (B : E [×2]→L[ℝ] F) (m : Fin 2 → Complexification E) :
    (complexifyBilinear B m).im = B ![(m 0).re, (m 1).im] + B ![(m 0).im, (m 1).re] := by rfl

@[simp]
theorem complexifyBilinear_ofReal (B : E [×2]→L[ℝ] F) (x y : E) :
    complexifyBilinear B ![Complexification.ofReal x, Complexification.ofReal y] =
      Complexification.ofReal (B ![x, y]) := by
  ext <;> simp [cbi_zero0, cbi_zero1]

@[simp]
theorem complexifyBilinear_conj (B : E [×2]→L[ℝ] F) (z w : Complexification E) :
    complexifyBilinear B ![Complexification.conj E z, Complexification.conj E w] =
      Complexification.conj F (complexifyBilinear B ![z, w]) := by
  have hz : ∀ x y : E, B ![-x, y] = -B ![x, y] := fun x y ↦ by
    simpa using cbi_smul0 B (-1) x y
  have hw : ∀ x y : E, B ![x, -y] = -B ![x, y] := fun x y ↦ by
    simpa using cbi_smul1 B (-1) x y
  ext <;> simp [hz, hw]; abel

theorem complexifyBilinear_smul_left (B : E [×2]→L[ℝ] F) (c : ℂ) (z w : Complexification E) :
    complexifyBilinear B ![c • z, w] = c • complexifyBilinear B ![z, w] := by
  have h := (complexifyBilinear B).map_update_smul ![z, w] 0 c z
  simpa only [update_pair_zero] using h

theorem complexifyBilinear_smul_right (B : E [×2]→L[ℝ] F) (c : ℂ) (z w : Complexification E) :
    complexifyBilinear B ![z, c • w] = c • complexifyBilinear B ![z, w] := by
  have h := (complexifyBilinear B).map_update_smul ![z, w] 1 c w
  simpa only [update_pair_one] using h

theorem complexifyBilinear_smul_smul (B : E [×2]→L[ℝ] F) (a b : ℂ) (z w : Complexification E) :
    complexifyBilinear B ![a • z, b • w] = (a * b) • complexifyBilinear B ![z, w] := by
  rw [complexifyBilinear_smul_left, complexifyBilinear_smul_right, smul_smul]

@[simp]
theorem complexifyBilinear_zero : complexifyBilinear (0 : E [×2]→L[ℝ] F) = 0 := by
  ext m <;> simp

theorem complexifyBilinear_add (B₁ B₂ : E [×2]→L[ℝ] F) :
    complexifyBilinear (B₁ + B₂) = complexifyBilinear B₁ + complexifyBilinear B₂ := by
  ext m <;> simp <;> abel

theorem complexifyBilinear_smul (r : ℝ) (B : E [×2]→L[ℝ] F) :
    complexifyBilinear (r • B) = (r : ℂ) • complexifyBilinear B := by
  ext m <;> simp [smul_sub, smul_add]

/-- Symmetry of a real bilinear map passes to its complexification. -/
theorem complexifyBilinear_symmetric {B : E [×2]→L[ℝ] F}
    (hB : ∀ x y : E, B ![x, y] = B ![y, x]) (z w : Complexification E) :
    complexifyBilinear B ![z, w] = complexifyBilinear B ![w, z] := by
  ext <;> simp [hB]; abel

/-- Complexification of the second Fréchet derivative of a `C²` map is symmetric. -/
theorem complexifyBilinear_iteratedFDeriv_symm {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ 2 f x₀) (z w : Complexification E) :
    complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![z, w] =
      complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![w, z] := by
  refine complexifyBilinear_symmetric (fun x y ↦ ?_) z w
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) (E := E) (F := F)
    f x₀
  have hx : continuousMultilinearCurryFin2 ℝ E F (iteratedFDeriv ℝ 2 f x₀) x y =
      iteratedFDeriv ℝ 2 f x₀ ![x, y] := by simp
  have hy : continuousMultilinearCurryFin2 ℝ E F (iteratedFDeriv ℝ 2 f x₀) y x =
      iteratedFDeriv ℝ 2 f x₀ ![y, x] := by simp
  rw [← hx, ← hy, hc]
  exact hs.eq x y

private lemma update_triple_zero {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by
  funext j; fin_cases j <;> rfl

private lemma update_triple_one {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by
  funext j; fin_cases j <;> rfl

private lemma update_triple_two {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by
  funext j; fin_cases j <;> rfl

private noncomputable def complexifyTrilinearFun (C : E [×3]→L[ℝ] F)
    (m : Fin 3 → Complexification E) : Complexification F :=
  ⟨C ![(m 0).re, (m 1).re, (m 2).re] - C ![(m 0).re, (m 1).im, (m 2).im] -
      C ![(m 0).im, (m 1).re, (m 2).im] - C ![(m 0).im, (m 1).im, (m 2).re],
    C ![(m 0).re, (m 1).re, (m 2).im] + C ![(m 0).re, (m 1).im, (m 2).re] +
      C ![(m 0).im, (m 1).re, (m 2).re] - C ![(m 0).im, (m 1).im, (m 2).im]⟩

private lemma ctri_add0 (C : E [×3]→L[ℝ] F) (a b u v : E) :
    C ![a + b, u, v] = C ![a, u, v] + C ![b, u, v] := by
  simpa only [update_triple_zero] using C.map_update_add ![a, u, v] 0 a b

private lemma ctri_add1 (C : E [×3]→L[ℝ] F) (u a b v : E) :
    C ![u, a + b, v] = C ![u, a, v] + C ![u, b, v] := by
  simpa only [update_triple_one] using C.map_update_add ![u, a, v] 1 a b

private lemma ctri_add2 (C : E [×3]→L[ℝ] F) (u v a b : E) :
    C ![u, v, a + b] = C ![u, v, a] + C ![u, v, b] := by
  simpa only [update_triple_two] using C.map_update_add ![u, v, a] 2 a b

private lemma ctri_sub0 (C : E [×3]→L[ℝ] F) (a b u v : E) :
    C ![a - b, u, v] = C ![a, u, v] - C ![b, u, v] := by
  simpa only [update_triple_zero] using C.map_update_sub ![a, u, v] 0 a b

private lemma ctri_sub1 (C : E [×3]→L[ℝ] F) (u a b v : E) :
    C ![u, a - b, v] = C ![u, a, v] - C ![u, b, v] := by
  simpa only [update_triple_one] using C.map_update_sub ![u, a, v] 1 a b

private lemma ctri_sub2 (C : E [×3]→L[ℝ] F) (u v a b : E) :
    C ![u, v, a - b] = C ![u, v, a] - C ![u, v, b] := by
  simpa only [update_triple_two] using C.map_update_sub ![u, v, a] 2 a b

private lemma ctri_smul0 (C : E [×3]→L[ℝ] F) (r : ℝ) (a u v : E) :
    C ![r • a, u, v] = r • C ![a, u, v] := by
  simpa only [update_triple_zero] using C.map_update_smul ![a, u, v] 0 r a

private lemma ctri_smul1 (C : E [×3]→L[ℝ] F) (r : ℝ) (u a v : E) :
    C ![u, r • a, v] = r • C ![u, a, v] := by
  simpa only [update_triple_one] using C.map_update_smul ![u, a, v] 1 r a

private lemma ctri_smul2 (C : E [×3]→L[ℝ] F) (r : ℝ) (u v a : E) :
    C ![u, v, r • a] = r • C ![u, v, a] := by
  simpa only [update_triple_two] using C.map_update_smul ![u, v, a] 2 r a

private lemma ctri_zero0 (C : E [×3]→L[ℝ] F) (u v : E) : C ![0, u, v] = 0 := by
  simpa using ctri_smul0 C 0 0 u v

private lemma ctri_zero1 (C : E [×3]→L[ℝ] F) (u v : E) : C ![u, 0, v] = 0 := by
  simpa using ctri_smul1 C 0 u 0 v

private lemma ctri_zero2 (C : E [×3]→L[ℝ] F) (u v : E) : C ![u, v, 0] = 0 := by
  simpa using ctri_smul2 C 0 u v 0

private lemma complexifyTrilinearFun_add (C : E [×3]→L[ℝ] F) {dec : DecidableEq (Fin 3)}
    (m : Fin 3 → Complexification E) (i : Fin 3) (z w : Complexification E) :
    complexifyTrilinearFun C (@Function.update _ _ dec m i (z + w)) =
      complexifyTrilinearFun C (@Function.update _ _ dec m i z) +
        complexifyTrilinearFun C (@Function.update _ _ dec m i w) := by
  obtain rfl := Subsingleton.elim dec (instDecidableEqFin 3)
  fin_cases i <;>
  · ext <;>
      simp [complexifyTrilinearFun, ctri_add0, ctri_add1, ctri_add2] <;>
      abel

private lemma complexifyTrilinearFun_smul (C : E [×3]→L[ℝ] F) {dec : DecidableEq (Fin 3)}
    (m : Fin 3 → Complexification E) (i : Fin 3) (c : ℂ) (z : Complexification E) :
    complexifyTrilinearFun C (@Function.update _ _ dec m i (c • z)) =
      c • complexifyTrilinearFun C (@Function.update _ _ dec m i z) := by
  obtain rfl := Subsingleton.elim dec (instDecidableEqFin 3)
  fin_cases i <;>
  · ext <;>
      simp [complexifyTrilinearFun, ctri_add0, ctri_add1, ctri_add2, ctri_sub0, ctri_sub1,
        ctri_sub2, ctri_smul0, ctri_smul1, ctri_smul2, smul_add, smul_sub] <;>
      module

private lemma norm_complexifyTrilinearFun_le (C : E [×3]→L[ℝ] F)
    (m : Fin 3 → Complexification E) :
    ‖complexifyTrilinearFun C m‖ ≤ (8 * ‖C‖) * ∏ i : Fin 3, ‖m i‖ := by
  have hc : ∀ u v w : E, ‖u‖ ≤ ‖m 0‖ → ‖v‖ ≤ ‖m 1‖ → ‖w‖ ≤ ‖m 2‖ →
      ‖C ![u, v, w]‖ ≤ ‖C‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := fun u v w hu hv hw ↦ by
    calc ‖C ![u, v, w]‖ ≤ ‖C‖ * ∏ i : Fin 3, ‖![u, v, w] i‖ := C.le_opNorm _
      _ = ‖C‖ * (‖u‖ * ‖v‖ * ‖w‖) := by simp [Fin.prod_univ_three, mul_assoc]
      _ ≤ ‖C‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by gcongr
  have h1 := hc (m 0).re (m 1).re (m 2).re
    (Complexification.norm_re_le _) (Complexification.norm_re_le _) (Complexification.norm_re_le _)
  have h2 := hc (m 0).re (m 1).im (m 2).im
    (Complexification.norm_re_le _) (Complexification.norm_im_le _) (Complexification.norm_im_le _)
  have h3 := hc (m 0).im (m 1).re (m 2).im
    (Complexification.norm_im_le _) (Complexification.norm_re_le _) (Complexification.norm_im_le _)
  have h4 := hc (m 0).im (m 1).im (m 2).re
    (Complexification.norm_im_le _) (Complexification.norm_im_le _) (Complexification.norm_re_le _)
  have h5 := hc (m 0).re (m 1).re (m 2).im
    (Complexification.norm_re_le _) (Complexification.norm_re_le _) (Complexification.norm_im_le _)
  have h6 := hc (m 0).re (m 1).im (m 2).re
    (Complexification.norm_re_le _) (Complexification.norm_im_le _) (Complexification.norm_re_le _)
  have h7 := hc (m 0).im (m 1).re (m 2).re
    (Complexification.norm_im_le _) (Complexification.norm_re_le _) (Complexification.norm_re_le _)
  have h8 := hc (m 0).im (m 1).im (m 2).im
    (Complexification.norm_im_le _) (Complexification.norm_im_le _) (Complexification.norm_im_le _)
  have hre : ‖(complexifyTrilinearFun C m).re‖ ≤ 4 * (‖C‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖)) := by
    have ht1 := norm_sub_le
      (C ![(m 0).re, (m 1).re, (m 2).re] - C ![(m 0).re, (m 1).im, (m 2).im] -
        C ![(m 0).im, (m 1).re, (m 2).im])
      (C ![(m 0).im, (m 1).im, (m 2).re])
    have ht2 := norm_sub_le
      (C ![(m 0).re, (m 1).re, (m 2).re] - C ![(m 0).re, (m 1).im, (m 2).im])
      (C ![(m 0).im, (m 1).re, (m 2).im])
    have ht3 := norm_sub_le
      (C ![(m 0).re, (m 1).re, (m 2).re]) (C ![(m 0).re, (m 1).im, (m 2).im])
    dsimp only [complexifyTrilinearFun]
    linarith
  have him : ‖(complexifyTrilinearFun C m).im‖ ≤ 4 * (‖C‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖)) := by
    have ht1 := norm_sub_le
      (C ![(m 0).re, (m 1).re, (m 2).im] + C ![(m 0).re, (m 1).im, (m 2).re] +
        C ![(m 0).im, (m 1).re, (m 2).re])
      (C ![(m 0).im, (m 1).im, (m 2).im])
    have ht2 := norm_add_le
      (C ![(m 0).re, (m 1).re, (m 2).im] + C ![(m 0).re, (m 1).im, (m 2).re])
      (C ![(m 0).im, (m 1).re, (m 2).re])
    have ht3 := norm_add_le
      (C ![(m 0).re, (m 1).re, (m 2).im]) (C ![(m 0).re, (m 1).im, (m 2).re])
    dsimp only [complexifyTrilinearFun]
    linarith
  calc ‖complexifyTrilinearFun C m‖
      ≤ ‖(complexifyTrilinearFun C m).re‖ + ‖(complexifyTrilinearFun C m).im‖ :=
        Complexification.norm_le_norm_re_add_norm_im _
    _ ≤ 8 * (‖C‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖)) := by linarith
    _ = (8 * ‖C‖) * ∏ i : Fin 3, ‖m i‖ := by simp [Fin.prod_univ_three]; ring

/-- Complexification of a continuous real trilinear map `C : E [×3]→L[ℝ] F` as a continuous
`ℂ`-trilinear map on `TauCeti.Complexification E`. -/
noncomputable def complexifyTrilinear (C : E [×3]→L[ℝ] F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 ↦ Complexification E) (Complexification F) :=
  MultilinearMap.mkContinuous
    { toFun := complexifyTrilinearFun C
      map_update_add' := fun m i x y ↦ complexifyTrilinearFun_add C m i x y
      map_update_smul' := fun m i c x ↦ complexifyTrilinearFun_smul C m i c x }
    (8 * ‖C‖) (norm_complexifyTrilinearFun_le C)

theorem complexifyTrilinear_def (C : E [×3]→L[ℝ] F) (m : Fin 3 → Complexification E) :
    complexifyTrilinear C m =
      ⟨C ![(m 0).re, (m 1).re, (m 2).re] - C ![(m 0).re, (m 1).im, (m 2).im] -
          C ![(m 0).im, (m 1).re, (m 2).im] - C ![(m 0).im, (m 1).im, (m 2).re],
        C ![(m 0).re, (m 1).re, (m 2).im] + C ![(m 0).re, (m 1).im, (m 2).re] +
          C ![(m 0).im, (m 1).re, (m 2).re] - C ![(m 0).im, (m 1).im, (m 2).im]⟩ := by rfl

@[simp, grind =]
theorem complexifyTrilinear_apply_re (C : E [×3]→L[ℝ] F) (m : Fin 3 → Complexification E) :
    (complexifyTrilinear C m).re =
      C ![(m 0).re, (m 1).re, (m 2).re] - C ![(m 0).re, (m 1).im, (m 2).im] -
        C ![(m 0).im, (m 1).re, (m 2).im] - C ![(m 0).im, (m 1).im, (m 2).re] := by rfl

@[simp, grind =]
theorem complexifyTrilinear_apply_im (C : E [×3]→L[ℝ] F) (m : Fin 3 → Complexification E) :
    (complexifyTrilinear C m).im =
      C ![(m 0).re, (m 1).re, (m 2).im] + C ![(m 0).re, (m 1).im, (m 2).re] +
        C ![(m 0).im, (m 1).re, (m 2).re] - C ![(m 0).im, (m 1).im, (m 2).im] := by rfl

@[simp]
theorem complexifyTrilinear_ofReal (C : E [×3]→L[ℝ] F) (x y z : E) :
    complexifyTrilinear C
        ![Complexification.ofReal x, Complexification.ofReal y, Complexification.ofReal z] =
      Complexification.ofReal (C ![x, y, z]) := by
  ext <;> simp [ctri_zero0, ctri_zero1, ctri_zero2]

theorem complexifyTrilinear_smul_triple (C : E [×3]→L[ℝ] F) (a b c : ℂ)
    (u v w : Complexification E) :
    complexifyTrilinear C ![a • u, b • v, c • w] =
      (a * b * c) • complexifyTrilinear C ![u, v, w] := by
  have h0 : complexifyTrilinear C ![a • u, b • v, c • w] =
      a • complexifyTrilinear C ![u, b • v, c • w] := by
    simpa only [update_triple_zero] using
      (complexifyTrilinear C).map_update_smul ![u, b • v, c • w] 0 a u
  have h1 : complexifyTrilinear C ![u, b • v, c • w] =
      b • complexifyTrilinear C ![u, v, c • w] := by
    simpa only [update_triple_one] using
      (complexifyTrilinear C).map_update_smul ![u, v, c • w] 1 b v
  have h2 : complexifyTrilinear C ![u, v, c • w] =
      c • complexifyTrilinear C ![u, v, w] := by
    simpa only [update_triple_two] using
      (complexifyTrilinear C).map_update_smul ![u, v, w] 2 c w
  rw [h0, h1, h2, smul_smul, smul_smul]

@[simp]
theorem complexifyTrilinear_zero : complexifyTrilinear (0 : E [×3]→L[ℝ] F) = 0 := by
  ext m <;> simp

theorem complexifyTrilinear_add (C₁ C₂ : E [×3]→L[ℝ] F) :
    complexifyTrilinear (C₁ + C₂) = complexifyTrilinear C₁ + complexifyTrilinear C₂ := by
  ext m <;> simp <;> abel

theorem complexifyTrilinear_smul (r : ℝ) (C : E [×3]→L[ℝ] F) :
    complexifyTrilinear (r • C) = (r : ℂ) • complexifyTrilinear C := by
  ext m <;> simp [smul_sub, smul_add]

end ComplexifyMultilinear

/-! ### 2. Harmonic Resolvents and Kuznetsov First Lyapunov Coefficient -/

section FirstLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Resolvent `(z I - T)⁻¹ w` when `z I - T` is invertible in the Banach algebra of bounded
complex-linear endomorphisms of `TauCeti.Complexification E` (and `0` off the resolvent set). -/
noncomputable def hopfLinearResolvent
    (T : Complexification E →L[ℂ] Complexification E) (z : ℂ)
    (w : Complexification E) : Complexification E := by
  classical
  exact if h : IsUnit (z • (1 : Complexification E →L[ℂ] Complexification E) - T) then
    h.unit⁻¹.val w
  else 0

theorem hopfLinearResolvent_def (T : Complexification E →L[ℂ] Complexification E) (z : ℂ)
    (w : Complexification E) :
    hopfLinearResolvent T z w =
      @dite _ (IsUnit (z • (1 : Complexification E →L[ℂ] Complexification E) - T))
        (Classical.propDecidable _) (fun h ↦ h.unit⁻¹.val w) (fun _ ↦ 0) := by rfl

@[simp]
theorem hopfLinearResolvent_zero (T : Complexification E →L[ℂ] Complexification E) (z : ℂ) :
    hopfLinearResolvent T z 0 = 0 := by
  classical
  rw [hopfLinearResolvent_def]
  split_ifs <;> simp

theorem hopfLinearResolvent_add (T : Complexification E →L[ℂ] Complexification E) (z : ℂ)
    (w₁ w₂ : Complexification E) :
    hopfLinearResolvent T z (w₁ + w₂) =
      hopfLinearResolvent T z w₁ + hopfLinearResolvent T z w₂ := by
  classical
  simp only [hopfLinearResolvent_def]
  split_ifs
  · exact map_add _ w₁ w₂
  · simp

theorem hopfLinearResolvent_smul (T : Complexification E →L[ℂ] Complexification E) (z c : ℂ)
    (w : Complexification E) :
    hopfLinearResolvent T z (c • w) = c • hopfLinearResolvent T z w := by
  classical
  simp only [hopfLinearResolvent_def]
  split_ifs
  · exact map_smul _ c w
  · simp

theorem isUnit_zero_sub_of_imag_spectrum {T : Complexification E →L[ℂ] Complexification E}
    {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hspec : ∀ z ∈ spectrum ℂ T, z.re = 0 → z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) :
    IsUnit ((0 : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - T) := by
  by_contra hnot
  have hmem : (0 : ℂ) ∈ spectrum ℂ T := (spectrum.mem_iff).mpr hnot
  rcases hspec 0 hmem (by simp) with h | h
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith

theorem isUnit_two_mul_I_sub_of_imag_spectrum {T : Complexification E →L[ℂ] Complexification E}
    {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hspec : ∀ z ∈ spectrum ℂ T, z.re = 0 → z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) :
    IsUnit (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) - T) := by
  by_contra hnot
  have hmem : ((2 * ω₀ : ℝ) * Complex.I) ∈ spectrum ℂ T := (spectrum.mem_iff).mpr hnot
  rcases hspec ((2 * ω₀ : ℝ) * Complex.I) hmem (by simp) with h | h
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith

theorem apply_sub_hopfLinearResolvent_of_isUnit
    {T : Complexification E →L[ℂ] Complexification E} {z : ℂ}
    (hz : IsUnit (z • (1 : Complexification E →L[ℂ] Complexification E) - T))
    (w : Complexification E) :
    (z • (1 : Complexification E →L[ℂ] Complexification E) - T)
      (hopfLinearResolvent T z w) = w := by
  classical
  dsimp only [hopfLinearResolvent]
  split
  · next h =>
    have hmul : (h.unit : Complexification E →L[ℂ] Complexification E) * h.unit⁻¹.val = 1 :=
      Units.mul_inv h.unit
    rw [IsUnit.unit_spec] at hmul
    change ((z • (1 : Complexification E →L[ℂ] Complexification E) - T) * h.unit⁻¹.val) w = w
    rw [hmul]
    rfl
  · next h => exact absurd hz h

theorem hopfLinearResolvent_apply_sub_of_isUnit
    {T : Complexification E →L[ℂ] Complexification E} {z : ℂ}
    (hz : IsUnit (z • (1 : Complexification E →L[ℂ] Complexification E) - T))
    (v : Complexification E) :
    hopfLinearResolvent T z
      ((z • (1 : Complexification E →L[ℂ] Complexification E) - T) v) = v := by
  classical
  dsimp only [hopfLinearResolvent]
  split
  · next h =>
    have hmul : h.unit⁻¹.val * (h.unit : Complexification E →L[ℂ] Complexification E) = 1 :=
      Units.inv_mul h.unit
    rw [IsUnit.unit_spec] at hmul
    change (h.unit⁻¹.val * (z • (1 : Complexification E →L[ℂ] Complexification E) - T)) v = v
    rw [hmul]
    rfl
  · next h => exact absurd hz h

theorem hopfLinearResolvent_eq_of_eq {T : Complexification E →L[ℂ] Complexification E} {z : ℂ}
    {v w : Complexification E}
    (hz : IsUnit (z • (1 : Complexification E →L[ℂ] Complexification E) - T))
    (hv : (z • (1 : Complexification E →L[ℂ] Complexification E) - T) v = w) :
    hopfLinearResolvent T z w = v := by
  rw [← hv]
  exact hopfLinearResolvent_apply_sub_of_isUnit hz v

/-- Zero-harmonic quadratic corrector `w₁₁ = (-A)⁻¹ B(q, q̄)` in the Hopf center-manifold
reduction at `x₀`. -/
noncomputable def hopfZeroHarmonic (f : E → E) (x₀ : E) (q : Complexification E) :
    Complexification E :=
  hopfLinearResolvent (fderiv ℝ f x₀).complexify 0
    (complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, Complexification.conj E q])

theorem hopfZeroHarmonic_def (f : E → E) (x₀ : E) (q : Complexification E) :
    hopfZeroHarmonic f x₀ q = hopfLinearResolvent (fderiv ℝ f x₀).complexify 0
      (complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, Complexification.conj E q]) := by rfl

/-- Second-harmonic quadratic corrector `w₂₀ = (2iω₀ I - A)⁻¹ B(q, q)` in the Hopf
center-manifold reduction at `x₀`. -/
noncomputable def hopfSecondHarmonic (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E) :
    Complexification E :=
  hopfLinearResolvent (fderiv ℝ f x₀).complexify ((2 * ω₀ : ℝ) * Complex.I)
    (complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, q])

theorem hopfSecondHarmonic_def (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E) :
    hopfSecondHarmonic f x₀ ω₀ q =
      hopfLinearResolvent (fderiv ℝ f x₀).complexify ((2 * ω₀ : ℝ) * Complex.I)
        (complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, q]) := by rfl

theorem hopfZeroHarmonic_eq_of_eq {f : E → E} {x₀ : E} {q v₀ : Complexification E}
    (hz : IsUnit (-(fderiv ℝ f x₀).complexify))
    (hv₀ : -(fderiv ℝ f x₀).complexify v₀ =
      complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, Complexification.conj E q]) :
    hopfZeroHarmonic f x₀ q = v₀ :=
  hopfLinearResolvent_eq_of_eq (by simpa using hz) (by simpa using hv₀)

theorem hopfSecondHarmonic_eq_of_eq {f : E → E} {x₀ : E} {ω₀ : ℝ} {q v₂ : Complexification E}
    (hz : IsUnit (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) - (fderiv ℝ f x₀).complexify))
    (hv₂ : (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) - (fderiv ℝ f x₀).complexify) v₂ =
      complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, q]) :
    hopfSecondHarmonic f x₀ ω₀ q = v₂ :=
  hopfLinearResolvent_eq_of_eq hz hv₂

/-- Kuznetsov normal-form cubic coefficient
`g₂₁ = p(C(q, q, q̄) + 2 B(q, w₁₁) + B(q̄, w₂₀))`. -/
noncomputable def hopfG21 (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E)
    (p : Complexification E →L[ℂ] ℂ) : ℂ :=
  p (complexifyTrilinear (iteratedFDeriv ℝ 3 f x₀) ![q, q, Complexification.conj E q] +
    (2 : ℂ) • complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, hopfZeroHarmonic f x₀ q] +
    complexifyBilinear (iteratedFDeriv ℝ 2 f x₀)
      ![Complexification.conj E q, hopfSecondHarmonic f x₀ ω₀ q])

theorem hopfG21_def (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E)
    (p : Complexification E →L[ℂ] ℂ) :
    hopfG21 f x₀ ω₀ q p =
      p (complexifyTrilinear (iteratedFDeriv ℝ 3 f x₀) ![q, q, Complexification.conj E q] +
        (2 : ℂ) • complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, hopfZeroHarmonic f x₀ q] +
        complexifyBilinear (iteratedFDeriv ℝ 2 f x₀)
          ![Complexification.conj E q, hopfSecondHarmonic f x₀ ω₀ q]) := by rfl

/-- First Lyapunov coefficient `l₁ = Re(g₂₁) / (2 ω₀)` governing Hopf bifurcation direction and
orbital stability of the bifurcating limit cycle (`l₁ < 0` supercritical, `l₁ > 0` subcritical). -/
noncomputable def firstLyapunovCoeff (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E)
    (p : Complexification E →L[ℂ] ℂ) : ℝ :=
  (hopfG21 f x₀ ω₀ q p).re / (2 * ω₀)

theorem firstLyapunovCoeff_def (f : E → E) (x₀ : E) (ω₀ : ℝ) (q : Complexification E)
    (p : Complexification E →L[ℂ] ℂ) :
    firstLyapunovCoeff f x₀ ω₀ q p = (hopfG21 f x₀ ω₀ q p).re / (2 * ω₀) := by rfl

/-- Direct evaluation of `hopfG21` from solved zero- and second-harmonic linear systems. -/
theorem hopfG21_eq_of_solutions {f : E → E} {x₀ : E} {ω₀ : ℝ} {q v₀ v₂ : Complexification E}
    {p : Complexification E →L[ℂ] ℂ}
    (hz₀ : IsUnit (-(fderiv ℝ f x₀).complexify))
    (hz₂ : IsUnit (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) - (fderiv ℝ f x₀).complexify))
    (hv₀ : -(fderiv ℝ f x₀).complexify v₀ =
      complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, Complexification.conj E q])
    (hv₂ : (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) - (fderiv ℝ f x₀).complexify) v₂ =
      complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, q]) :
    hopfG21 f x₀ ω₀ q p =
      p (complexifyTrilinear (iteratedFDeriv ℝ 3 f x₀) ![q, q, Complexification.conj E q] +
        (2 : ℂ) • complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, v₀] +
        complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![Complexification.conj E q, v₂]) := by
  rw [hopfG21_def, hopfZeroHarmonic_eq_of_eq hz₀ hv₀, hopfSecondHarmonic_eq_of_eq hz₂ hv₂]

private lemma conj_smul_eq (c : ℂ) (q : Complexification E) :
    Complexification.conj E (c • q) = starRingEnd ℂ c • Complexification.conj E q :=
  (Complexification.conj E).map_smulₛₗ c q

theorem hopfZeroHarmonic_smul (f : E → E) (x₀ : E) (c : ℂ) (q : Complexification E) :
    hopfZeroHarmonic f x₀ (c • q) = (c * starRingEnd ℂ c) • hopfZeroHarmonic f x₀ q := by
  rw [hopfZeroHarmonic_def, conj_smul_eq, complexifyBilinear_smul_smul, hopfLinearResolvent_smul,
    hopfZeroHarmonic_def]

theorem hopfSecondHarmonic_smul (f : E → E) (x₀ : E) (ω₀ : ℝ) (c : ℂ)
    (q : Complexification E) :
    hopfSecondHarmonic f x₀ ω₀ (c • q) = (c * c) • hopfSecondHarmonic f x₀ ω₀ q := by
  rw [hopfSecondHarmonic_def, complexifyBilinear_smul_smul, hopfLinearResolvent_smul,
    hopfSecondHarmonic_def]

/-- Scaling covariance of `hopfG21` under simultaneous gauge rescaling `q ↦ c • q`, `p ↦ c⁻¹ • p`
(`c ≠ 0`): `hopfG21 ... (c • q) (c⁻¹ • p) = ‖c‖² * hopfG21 ... q p`. -/
theorem hopfG21_smul (f : E → E) (x₀ : E) (ω₀ : ℝ) {c : ℂ} (hc : c ≠ 0)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    hopfG21 f x₀ ω₀ (c • q) (c⁻¹ • p) = ((‖c‖ ^ 2 : ℝ) : ℂ) * hopfG21 f x₀ ω₀ q p := by
  have hc_normSq : (c * starRingEnd ℂ c) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h1 : complexifyTrilinear (iteratedFDeriv ℝ 3 f x₀)
      ![c • q, c • q, Complexification.conj E (c • q)] =
      (c * ((‖c‖ ^ 2 : ℝ) : ℂ)) •
        complexifyTrilinear (iteratedFDeriv ℝ 3 f x₀) ![q, q, Complexification.conj E q] := by
    rw [conj_smul_eq, complexifyTrilinear_smul_triple, mul_assoc, hc_normSq]
  have h2 : (2 : ℂ) • complexifyBilinear (iteratedFDeriv ℝ 2 f x₀)
      ![c • q, hopfZeroHarmonic f x₀ (c • q)] =
      (c * ((‖c‖ ^ 2 : ℝ) : ℂ)) •
        ((2 : ℂ) •
          complexifyBilinear (iteratedFDeriv ℝ 2 f x₀) ![q, hopfZeroHarmonic f x₀ q]) := by
    rw [hopfZeroHarmonic_smul, complexifyBilinear_smul_smul, hc_normSq, smul_smul, smul_smul]
    congr 1; ring
  have h3 : complexifyBilinear (iteratedFDeriv ℝ 2 f x₀)
      ![Complexification.conj E (c • q), hopfSecondHarmonic f x₀ ω₀ (c • q)] =
      (c * ((‖c‖ ^ 2 : ℝ) : ℂ)) •
        complexifyBilinear (iteratedFDeriv ℝ 2 f x₀)
          ![Complexification.conj E q, hopfSecondHarmonic f x₀ ω₀ q] := by
    rw [conj_smul_eq, hopfSecondHarmonic_smul, complexifyBilinear_smul_smul]
    congr 1
    calc starRingEnd ℂ c * (c * c) = c * (c * starRingEnd ℂ c) := by ring
      _ = c * ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [hc_normSq]
  rw [hopfG21_def, h1, h2, h3, ← smul_add, ← smul_add, smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← hopfG21_def]
  calc c⁻¹ * ((c * ((‖c‖ ^ 2 : ℝ) : ℂ)) * hopfG21 f x₀ ω₀ q p)
      = (c⁻¹ * c) * ((‖c‖ ^ 2 : ℝ) : ℂ) * hopfG21 f x₀ ω₀ q p := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * hopfG21 f x₀ ω₀ q p := by rw [inv_mul_cancel₀ hc, one_mul]

theorem firstLyapunovCoeff_smul (f : E → E) (x₀ : E) (ω₀ : ℝ) {c : ℂ} (hc : c ≠ 0)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    firstLyapunovCoeff f x₀ ω₀ (c • q) (c⁻¹ • p) = ‖c‖ ^ 2 * firstLyapunovCoeff f x₀ ω₀ q p := by
  rw [firstLyapunovCoeff_def, hopfG21_smul _ _ _ hc, Complex.re_ofReal_mul,
    firstLyapunovCoeff_def, mul_div_assoc]

/-- **Gauge invariance of the first Lyapunov coefficient**: any two simple eigenpairs `(q, p)` and
`(q', p')` at eigenvalue `iω₀` satisfy `q' = c • q` and `p' = c⁻¹ • p` for some `c ≠ 0`, so
`firstLyapunovCoeff f x₀ ω₀ q' p' = ‖c‖² * firstLyapunovCoeff f x₀ ω₀ q p` (preserving sign and
vanishing). -/
theorem firstLyapunovCoeff_eq_of_simpleEigenpair (f : E → E) (x₀ : E) (ω₀ : ℝ)
    {q q' : Complexification E} {p p' : Complexification E →L[ℂ] ℂ}
    (hq : IsSimpleRelativeEigenpair 1 (fderiv ℝ f x₀).complexify (ω₀ * Complex.I) q)
    (hp : p q = 1) (hpA : p.comp (fderiv ℝ f x₀).complexify = (ω₀ * Complex.I) • p)
    (hq' : IsSimpleRelativeEigenpair 1 (fderiv ℝ f x₀).complexify (ω₀ * Complex.I) q')
    (hp' : p' q' = 1) (hp'A : p'.comp (fderiv ℝ f x₀).complexify = (ω₀ * Complex.I) • p') :
    ∃ c : ℂ, c ≠ 0 ∧ q' = c • q ∧ p' = c⁻¹ • p ∧
      firstLyapunovCoeff f x₀ ω₀ q' p' = ‖c‖ ^ 2 * firstLyapunovCoeff f x₀ ω₀ q p := by
  rw [isSimpleRelativeEigenpair_iff] at hq hq'
  have hker' : q' ∈ LinearMap.ker
      (((ω₀ * Complex.I) • (1 : Complexification E →L[ℂ] Complexification E) -
        (fderiv ℝ f x₀).complexify).toLinearMap) := by
    rw [LinearMap.mem_ker]
    change ((ω₀ * Complex.I) • (1 : Complexification E →L[ℂ] Complexification E) -
      (fderiv ℝ f x₀).complexify) q' = 0
    simp [hq'.2.2.1]
  rw [hq.2.2.2.1] at hker'
  obtain ⟨c, hcq⟩ := Submodule.mem_span_singleton.mp hker'
  have hc : c ≠ 0 := fun hc0 ↦ hq'.1 (by rw [← hcq, hc0, zero_smul])
  have hp_eq : p' = c⁻¹ • p := by
    ext w
    have hw_top : w ∈ LinearMap.range
        (((ω₀ * Complex.I) • (1 : Complexification E →L[ℂ] Complexification E) -
          (fderiv ℝ f x₀).complexify).toLinearMap) ⊔
          Submodule.span ℂ {(1 : Complexification E →L[ℂ] Complexification E) q} := by
      rw [hq.2.2.2.2.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨w₁, ⟨u, hu⟩, w₂, hw₂, hw⟩ := Submodule.mem_sup.mp hw_top
    rw [ContinuousLinearMap.coe_coe] at hu
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw₂
    have ha' : w₂ = a • q := by simpa using ha.symm
    have hkill : ∀ r : Complexification E →L[ℂ] ℂ,
        r.comp (fderiv ℝ f x₀).complexify = (ω₀ * Complex.I) • r →
        r (((ω₀ * Complex.I) • (1 : Complexification E →L[ℂ] Complexification E) -
          (fderiv ℝ f x₀).complexify) u) = 0 := fun r hr ↦ by
      have hr' := congrArg (fun φ : Complexification E →L[ℂ] ℂ ↦ φ u) hr
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at hr'
      simp [hr']
    rw [← hw, ← hu, ha', map_add, hkill p' hp'A, zero_add, smul_apply, map_add, hkill p hpA,
      zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hp'q : p' q = c⁻¹ := by
      have h1 := congrArg p' hcq
      rw [map_smul, smul_eq_mul, hp'] at h1
      calc p' q = c⁻¹ * (c * p' q) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = c⁻¹ * 1 := by rw [h1]
        _ = c⁻¹ := mul_one _
    rw [hp, hp'q, mul_one, mul_comm c⁻¹ a]
  refine ⟨c, hc, hcq.symm, hp_eq, ?_⟩
  rw [← hcq, hp_eq]
  exact firstLyapunovCoeff_smul f x₀ ω₀ hc q p

end FirstLyapunov

/-! ### 3. Transversality Coefficient Along a Moving Equilibrium Branch -/

section Transversality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transversality coefficient `Re(p (T'(μ₀) q))` where
`T(μ) = (D_x v(μ, x*(μ)))_ℂ` is the complexified Jacobian along the equilibrium branch `x*`. -/
noncomputable def hopfTransversalityCoeff (v : ℝ × E → E) (xStar : ℝ → E) (μ₀ : ℝ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) : ℝ :=
  (p ((deriv (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) μ₀) q)).re

theorem hopfTransversalityCoeff_def (v : ℝ × E → E) (xStar : ℝ → E) (μ₀ : ℝ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    hopfTransversalityCoeff v xStar μ₀ q p =
      (p ((deriv (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) μ₀) q)).re := by rfl

/-- Along any differentiable eigenpair curve `(lamCurve, qCurve)` through `(ω₀ i, q)` at `μ₀` for a
simple relative eigenpair, `Re(lamCurve'(μ₀))` equals `Bifurcation.hopfTransversalityCoeff`. -/
theorem hopfTransversalityCoeff_eq_deriv_eigenvalue
    {v : ℝ × E → E} {xStar : ℝ → E} {μ₀ : ℝ} {ω₀ : ℂ}
    {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    {lamCurve : ℝ → ℂ} {qCurve : ℝ → Complexification E}
    (hT : DifferentiableAt ℝ
      (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) μ₀)
    (hp : p q = 1)
    (hpA : p.comp (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify = ω₀ • p)
    (hlam : DifferentiableAt ℝ lamCurve μ₀) (hq : DifferentiableAt ℝ qCurve μ₀)
    (hlam0 : lamCurve μ₀ = ω₀) (hq0 : qCurve μ₀ = q)
    (heig : ∀ᶠ μ in 𝓝 μ₀,
      (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify (qCurve μ) = lamCurve μ • qCurve μ) :
    (deriv lamCurve μ₀).re = hopfTransversalityCoeff v xStar μ₀ q p := by
  let T : ℝ → Complexification E →L[ℂ] Complexification E :=
    fun s ↦ (fderiv ℝ (fun x ↦ v (μ₀ + s, x)) (xStar (μ₀ + s))).complexify
  have hadd : HasDerivAt (fun s : ℝ ↦ μ₀ + s) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add μ₀
  have hTd : HasDerivAt
      (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify)
      (deriv (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) μ₀)
      (μ₀ + (0 : ℝ)) := by
    simpa only [add_zero] using hT.hasDerivAt
  have hlamd : HasDerivAt lamCurve (deriv lamCurve μ₀) (μ₀ + (0 : ℝ)) := by
    simpa only [add_zero] using hlam.hasDerivAt
  have hqd : HasDerivAt qCurve (deriv qCurve μ₀) (μ₀ + (0 : ℝ)) := by
    simpa only [add_zero] using hq.hasDerivAt
  have hshiftT : DifferentiableAt ℝ T (0 : ℝ) := by
    simpa [T, Function.comp_def] using (hTd.scomp (0 : ℝ) hadd).differentiableAt
  have hshiftlam : DifferentiableAt ℝ (fun s ↦ lamCurve (μ₀ + s)) (0 : ℝ) := by
    simpa [Function.comp_def] using (hlamd.scomp (0 : ℝ) hadd).differentiableAt
  have hshiftq : DifferentiableAt ℝ (fun s ↦ qCurve (μ₀ + s)) (0 : ℝ) := by
    simpa [Function.comp_def] using (hqd.scomp (0 : ℝ) hadd).differentiableAt
  have heig' : ∀ᶠ s in 𝓝 (0 : ℝ),
      T s (qCurve (μ₀ + s)) =
        lamCurve (μ₀ + s) •
          (1 : Complexification E →L[ℂ] Complexification E) (qCurve (μ₀ + s)) := by
    have htend : Tendsto (fun s : ℝ ↦ μ₀ + s) (𝓝 (0 : ℝ)) (𝓝 μ₀) := by
      simpa only [add_zero] using hadd.continuousAt.tendsto
    exact (htend.eventually heig).mono fun s hs ↦ by simpa using hs
  have htrans := transversality_eq_of_eigenpair_curve
    (ι := (1 : Complexification E →L[ℂ] Complexification E)) hshiftT hshiftlam hshiftq
    (by simpa using hlam0) (by simpa using hq0) heig'
  have hp_trans := congrArg p htrans
  have hkill : p ((ω₀ • (1 : Complexification E →L[ℂ] Complexification E) - T 0)
      (deriv (fun s ↦ qCurve (μ₀ + s)) 0)) = 0 := by
    have hpA' := congrArg (fun φ : Complexification E →L[ℂ] ℂ ↦
      φ (deriv (fun s ↦ qCurve (μ₀ + s)) 0)) hpA
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at hpA'
    simp [T, hpA']
  have hdlam : deriv (fun s ↦ lamCurve (μ₀ + s)) (0 : ℝ) = deriv lamCurve μ₀ := by
    simpa [Function.comp_def] using (hlamd.scomp (0 : ℝ) hadd).deriv
  have hdT : deriv T (0 : ℝ) =
      deriv (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) μ₀ := by
    simpa [T, Function.comp_def] using (hTd.scomp (0 : ℝ) hadd).deriv
  have hone : (1 : Complexification E →L[ℂ] Complexification E) q = q := rfl
  rw [map_add, hkill, add_zero, hdlam, hdT, map_smul, hone, smul_eq_mul, hp, mul_one] at hp_trans
  simpa [hopfTransversalityCoeff_def] using congrArg Complex.re hp_trans

/-- Evaluation of `Bifurcation.hopfTransversalityCoeff` from a local formula `A(μ)` for the
spatial Jacobian along `xStar(μ)` and its parameter derivative `A'` at `μ₀`. -/
theorem hopfTransversalityCoeff_of_deriv
    {v : ℝ × E → E} {xStar : ℝ → E} {μ₀ : ℝ}
    {A : ℝ → (E →L[ℝ] E)} {A' : E →L[ℝ] E}
    (hA : HasDerivAt A A' μ₀)
    (heq : ∀ᶠ μ in 𝓝 μ₀, fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ) = A μ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    hopfTransversalityCoeff v xStar μ₀ q p = (p (A'.complexify q)).re := by
  have hcomp : HasDerivAt (fun μ ↦ (A μ).complexify) A'.complexify μ₀ := by
    have hL := (ContinuousLinearMap.complexifyₗᵢ E E).toContinuousLinearMap.hasFDerivAt (x := A μ₀)
    simpa [Function.comp_def] using hL.comp_hasDerivAt μ₀ hA
  have heq' : (fun μ ↦ (fderiv ℝ (fun x ↦ v (μ, x)) (xStar μ)).complexify) =ᶠ[𝓝 μ₀]
      fun μ ↦ (A μ).complexify := heq.mono fun μ hμ ↦ congrArg ContinuousLinearMap.complexify hμ
  rw [hopfTransversalityCoeff_def, heq'.deriv_eq, hcomp.deriv]

end Transversality

/-! ### 4. Periodic Trajectories, Orbital Asymptotic Stability, and Hopf Bifurcation -/

section HopfPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsPeriodicTrajectoryIn f Ω φ T` states that `φ : ℝ → E` is a non-constant `T`-periodic
trajectory of minimal period `T > 0` lying in `Ω` for the autonomous ODE `φ'(t) = f(φ(t))`. -/
def IsPeriodicTrajectoryIn (f : E → E) (Ω : Set E) (φ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic φ T ∧ (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (f (φ t)) t) ∧
    (∀ t ∈ Ioo 0 T, φ t ≠ φ 0)

theorem isPeriodicTrajectoryIn_def (f : E → E) (Ω : Set E) (φ : ℝ → E) (T : ℝ) :
    IsPeriodicTrajectoryIn f Ω φ T =
      (0 < T ∧ Function.Periodic φ T ∧ (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (f (φ t)) t) ∧
        (∀ t ∈ Ioo 0 T, φ t ≠ φ 0)) := by rfl

@[simp, grind =]
theorem isPeriodicTrajectoryIn_iff (f : E → E) (Ω : Set E) (φ : ℝ → E) (T : ℝ) :
    IsPeriodicTrajectoryIn f Ω φ T ↔
      0 < T ∧ Function.Periodic φ T ∧ (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (f (φ t)) t) ∧
        (∀ t ∈ Ioo 0 T, φ t ≠ φ 0) := by rfl

theorem IsPeriodicTrajectoryIn.period_pos {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) : 0 < T := h.1

theorem IsPeriodicTrajectoryIn.periodic {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) : Function.Periodic φ T := h.2.1

theorem IsPeriodicTrajectoryIn.mem_domain {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) (t : ℝ) : φ t ∈ Ω := h.2.2.1 t

theorem IsPeriodicTrajectoryIn.hasDerivAt {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) (t : ℝ) : HasDerivAt φ (f (φ t)) t := h.2.2.2.1 t

theorem IsPeriodicTrajectoryIn.ne_zero_of_mem_Ioo {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) {t : ℝ} (ht : t ∈ Ioo 0 T) : φ t ≠ φ 0 :=
  h.2.2.2.2 t ht

theorem IsPeriodicTrajectoryIn.isGlobalForwardODESol {f : E → E} {Ω : Set E} {φ : ℝ → E} {T : ℝ}
    (h : IsPeriodicTrajectoryIn f Ω φ T) : ODE.IsGlobalForwardODESol f Ω (φ 0) φ :=
  ⟨rfl, fun t _ ↦ h.mem_domain t, fun t _ ↦ (h.hasDerivAt t).hasDerivWithinAt⟩

/-- A global forward trajectory `γ : ℝ → E` in `Ω` is **orbitally asymptotically stable in `S`
inside `Ω`** for `f` if it is orbitally stable in `S` inside `Ω` and attracts every global
forward trajectory in `Ω` starting in `S` sufficiently close to `Set.range γ`. -/
def IsOrbitallyAsymptoticallyStableIn (f : E → E) (S Ω : Set E) (γ : ℝ → E) : Prop :=
  ODE.IsOrbitallyStableIn f S Ω γ ∧ ∃ δ > 0, ∀ x : ℝ → E,
    ODE.IsGlobalForwardODESol f Ω (x 0) x → x 0 ∈ S →
    Metric.infDist (x 0) (Set.range γ) < δ →
    Tendsto (fun t ↦ Metric.infDist (x t) (Set.range γ)) atTop (𝓝 0)

theorem isOrbitallyAsymptoticallyStableIn_def (f : E → E) (S Ω : Set E) (γ : ℝ → E) :
    IsOrbitallyAsymptoticallyStableIn f S Ω γ =
      (ODE.IsOrbitallyStableIn f S Ω γ ∧ ∃ δ > 0, ∀ x : ℝ → E,
        ODE.IsGlobalForwardODESol f Ω (x 0) x → x 0 ∈ S →
        Metric.infDist (x 0) (Set.range γ) < δ →
        Tendsto (fun t ↦ Metric.infDist (x t) (Set.range γ)) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isOrbitallyAsymptoticallyStableIn_iff (f : E → E) (S Ω : Set E) (γ : ℝ → E) :
    IsOrbitallyAsymptoticallyStableIn f S Ω γ ↔
      ODE.IsOrbitallyStableIn f S Ω γ ∧ ∃ δ > 0, ∀ x : ℝ → E,
        ODE.IsGlobalForwardODESol f Ω (x 0) x → x 0 ∈ S →
        Metric.infDist (x 0) (Set.range γ) < δ →
        Tendsto (fun t ↦ Metric.infDist (x t) (Set.range γ)) atTop (𝓝 0) := by rfl

theorem IsOrbitallyAsymptoticallyStableIn.isOrbitallyStableIn
    {f : E → E} {S Ω : Set E} {γ : ℝ → E}
    (h : IsOrbitallyAsymptoticallyStableIn f S Ω γ) : ODE.IsOrbitallyStableIn f S Ω γ := h.1

theorem IsOrbitallyAsymptoticallyStableIn.mono_set
    {f : E → E} {S₁ S₂ Ω : Set E} {γ : ℝ → E}
    (hsub : S₁ ⊆ S₂) (hγ₀ : γ 0 ∈ S₁)
    (h : IsOrbitallyAsymptoticallyStableIn f S₂ Ω γ) :
    IsOrbitallyAsymptoticallyStableIn f S₁ Ω γ :=
  ⟨h.1.mono_set hsub hγ₀,
    let ⟨δ, hδ, hattr⟩ := h.2
    ⟨δ, hδ, fun x hx hxS₁ hinf ↦ hattr x hx (hsub hxS₁) hinf⟩⟩

/-- Nondegenerate Andronov–Hopf bifurcation data at `(μ₀, xStar μ₀)` for a `C⁵` vector field
`v : ℝ × E → E` on an open domain `U`: simple purely imaginary eigenvalues `± i ω₀` (`ω₀ > 0`)
with normalized right/left eigenvectors `(q, p)`, no other purely imaginary spectrum, nonzero
transversality `hopfTransversalityCoeff ≠ 0`, and nonzero first Lyapunov coefficient
`firstLyapunovCoeff ≠ 0`. -/
def IsHopfBifurcationAt (v : ℝ × E → E) (U : Set (ℝ × E)) (xStar : ℝ → E) (μ₀ ω₀ : ℝ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) : Prop :=
  IsOpen U ∧ (μ₀, xStar μ₀) ∈ U ∧ ContDiffOn ℝ 5 v U ∧ ContDiffAt ℝ 4 xStar μ₀ ∧
    (∀ᶠ μ in 𝓝 μ₀, v (μ, xStar μ) = 0) ∧ 0 < ω₀ ∧
    IsSimpleRelativeEigenpair 1 (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify
      (ω₀ * Complex.I) q ∧
    p q = 1 ∧
    p.comp (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify = (ω₀ * Complex.I) • p ∧
    (∀ z ∈ spectrum ℂ (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify,
      z.re = 0 → z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) ∧
    hopfTransversalityCoeff v xStar μ₀ q p ≠ 0 ∧
    firstLyapunovCoeff (fun x ↦ v (μ₀, x)) (xStar μ₀) ω₀ q p ≠ 0

theorem isHopfBifurcationAt_def (v : ℝ × E → E) (U : Set (ℝ × E)) (xStar : ℝ → E) (μ₀ ω₀ : ℝ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    IsHopfBifurcationAt v U xStar μ₀ ω₀ q p =
      (IsOpen U ∧ (μ₀, xStar μ₀) ∈ U ∧ ContDiffOn ℝ 5 v U ∧ ContDiffAt ℝ 4 xStar μ₀ ∧
        (∀ᶠ μ in 𝓝 μ₀, v (μ, xStar μ) = 0) ∧ 0 < ω₀ ∧
        IsSimpleRelativeEigenpair 1 (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify
          (ω₀ * Complex.I) q ∧
        p q = 1 ∧
        p.comp (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify = (ω₀ * Complex.I) • p ∧
        (∀ z ∈ spectrum ℂ (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify,
          z.re = 0 → z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) ∧
        hopfTransversalityCoeff v xStar μ₀ q p ≠ 0 ∧
        firstLyapunovCoeff (fun x ↦ v (μ₀, x)) (xStar μ₀) ω₀ q p ≠ 0) := by rfl

@[simp, grind =]
theorem isHopfBifurcationAt_iff (v : ℝ × E → E) (U : Set (ℝ × E)) (xStar : ℝ → E) (μ₀ ω₀ : ℝ)
    (q : Complexification E) (p : Complexification E →L[ℂ] ℂ) :
    IsHopfBifurcationAt v U xStar μ₀ ω₀ q p ↔
      IsOpen U ∧ (μ₀, xStar μ₀) ∈ U ∧ ContDiffOn ℝ 5 v U ∧ ContDiffAt ℝ 4 xStar μ₀ ∧
        (∀ᶠ μ in 𝓝 μ₀, v (μ, xStar μ) = 0) ∧ 0 < ω₀ ∧
        IsSimpleRelativeEigenpair 1 (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify
          (ω₀ * Complex.I) q ∧
        p q = 1 ∧
        p.comp (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify = (ω₀ * Complex.I) • p ∧
        (∀ z ∈ spectrum ℂ (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify,
          z.re = 0 → z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) ∧
        hopfTransversalityCoeff v xStar μ₀ q p ≠ 0 ∧
        firstLyapunovCoeff (fun x ↦ v (μ₀, x)) (xStar μ₀) ω₀ q p ≠ 0 := by rfl

theorem IsHopfBifurcationAt.isOpen {v : ℝ × E → E} {U : Set (ℝ × E)} {xStar : ℝ → E}
    {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) : IsOpen U := h.1

theorem IsHopfBifurcationAt.mem {v : ℝ × E → E} {U : Set (ℝ × E)} {xStar : ℝ → E}
    {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) : (μ₀, xStar μ₀) ∈ U := h.2.1

theorem IsHopfBifurcationAt.omega_pos {v : ℝ × E → E} {U : Set (ℝ × E)} {xStar : ℝ → E}
    {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) : 0 < ω₀ := h.2.2.2.2.2.1

theorem IsHopfBifurcationAt.isSimpleRelativeEigenpair {v : ℝ × E → E} {U : Set (ℝ × E)}
    {xStar : ℝ → E} {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) :
    IsSimpleRelativeEigenpair 1 (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify
      (ω₀ * Complex.I) q := h.2.2.2.2.2.2.1

theorem IsHopfBifurcationAt.transversality_ne_zero {v : ℝ × E → E} {U : Set (ℝ × E)}
    {xStar : ℝ → E} {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) :
    hopfTransversalityCoeff v xStar μ₀ q p ≠ 0 := h.2.2.2.2.2.2.2.2.2.2.1

theorem IsHopfBifurcationAt.firstLyapunovCoeff_ne_zero {v : ℝ × E → E} {U : Set (ℝ × E)}
    {xStar : ℝ → E} {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) :
    firstLyapunovCoeff (fun x ↦ v (μ₀, x)) (xStar μ₀) ω₀ q p ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2

theorem IsHopfBifurcationAt.isUnit_zero_harmonic {v : ℝ × E → E} {U : Set (ℝ × E)}
    {xStar : ℝ → E} {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) :
    IsUnit (-(fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify) := by
  simpa using isUnit_zero_sub_of_imag_spectrum h.omega_pos h.2.2.2.2.2.2.2.2.2.1

theorem IsHopfBifurcationAt.isUnit_second_harmonic {v : ℝ × E → E} {U : Set (ℝ × E)}
    {xStar : ℝ → E} {μ₀ ω₀ : ℝ} {q : Complexification E} {p : Complexification E →L[ℂ] ℂ}
    (h : IsHopfBifurcationAt v U xStar μ₀ ω₀ q p) :
    IsUnit (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification E →L[ℂ] Complexification E) -
      (fderiv ℝ (fun x ↦ v (μ₀, x)) (xStar μ₀)).complexify) :=
  isUnit_two_mul_I_sub_of_imag_spectrum h.omega_pos h.2.2.2.2.2.2.2.2.2.1

end HopfPredicates

end Bifurcation
