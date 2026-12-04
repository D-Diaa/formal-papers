/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HirotaBilinear.Logarithmic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Benchmark Positive and Negative Witnesses for Hirota Bilinear Calculus

Explicit benchmark tau-functions and sharpness counterexamples verifying the hypotheses and
conclusions of the finite-order Hirota bilinear calculus (`HirotaBilinear.hirota`,
`HirotaBilinear.hirotaCoord`) and its logarithmic–Bell identities:

1. **Soliton exponential witness (`solitonTau`)**: `ξ(x, t) = 1 + exp(k x + ω t) > 0` on `ℝ²`,
   verifying `D_{t, x}(ξ · ξ) = 2 ω k exp(k x + ω t)` via the exponential dispersion law and
   evaluating `D_{t, x}(ln ξ)` at general `(x, t)` and `(0, 0)` with `k = ω = 1`.
2. **Rational lump polynomial witness (`lumpTau`)**: `ξ(x, y) = 1 + x^2 + y^2 > 0` on `ℝ²`,
   exhibiting the cancellation `D_{u, u, u, v}(ξ · ξ)(1, 1) = 0` from opposing non-zero Bell
   terms `±16 / 27` along standard axes and the non-zero oblique evaluation
   `D_{u', u', u', v'}(ξ · ξ)(0) = 48` along `(1, 1)` and `(1, 0)`.
3. **Positivity and `C^2` commutation counterexamples**: the zero-crossing linear map `x ↦ x`,
   the strictly negative `negQuadTau x = -(1 + x^2)` separating `D_{1, 1}(ξ · ξ)/(2 ξ^2) = 2`
   from zero-totalized logarithms, and the globally positive `C^1` witness `nonCommutingWitness`
   whose mixed second-order slice derivatives at `0` fail to commute (`-1 ≠ 1`), breaking both
   Hirota permutation invariance and the cross-directional logarithmic identity.

## Main declarations

* `HirotaBilinear.solitonTau`, `HirotaBilinear.solitonTau_pos`,
  `HirotaBilinear.contDiff_solitonTau`,
  `HirotaBilinear.hirotaCoord_solitonTau`, `HirotaBilinear.hirotaCoord_solitonTau_div_eq_log`,
  `HirotaBilinear.solitonTau_one_one_zero`:
  soliton exponential witness and coordinate logarithmic evaluation.
* `HirotaBilinear.lumpTau`, `HirotaBilinear.lumpTau_pos`, `HirotaBilinear.contDiff_lumpTau`,
  `HirotaBilinear.lumpTau_hirota_uuuv_at_one_one`,
  `HirotaBilinear.lumpTau_hirota_uuuv_at_zero_oblique`:
  rational lump polynomial witness along orthogonal and oblique directions.
* `HirotaBilinear.linearZeroCrossing_hirota_witness`,
  `HirotaBilinear.negQuadTau`, `HirotaBilinear.negQuadTau_neg`,
  `HirotaBilinear.negQuadTau_hirota_div_zero`, `HirotaBilinear.negQuadTau_zeroTotalized_log_ne`,
  `HirotaBilinear.negQuadTau_zeroTotalized_log_ne_hirota`:
  positivity sharpness witnesses on `ℝ`.
* `HirotaBilinear.nonCommutingWitness`, `HirotaBilinear.nonCommutingWitness_ge_two`,
  `HirotaBilinear.nonCommutingWitness_pos`, `HirotaBilinear.contDiff_one_nonCommutingWitness`,
  `HirotaBilinear.lineDeriv_nonCommutingWitness_zero`,
  `HirotaBilinear.lineDeriv_nonCommutingWitness_axes`,
  `HirotaBilinear.nonCommutingWitness_secondOrder_lineDifferentiableAt`,
  `HirotaBilinear.nonCommutingWitness_mixed_derivs_ne`,
  `HirotaBilinear.nonCommutingWitness_hirota_log_mismatch`:
  globally positive `C^1` non-commuting second-order slice witness on `ℝ²`.
-/

@[expose] public section

noncomputable section

namespace HirotaBilinear

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Soliton Exponential Witness -/

section SolitonWitness

/-- One-soliton exponential tau-function `ξ(x, t) = 1 + exp(k x + ω t)` on `ℝ²`. -/
def solitonTau (k ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + Real.exp (k * p 0 + ω * p 1)

theorem solitonTau_def (k ω : ℝ) :
    solitonTau k ω = fun p : EuclideanSpace ℝ (Fin 2) ↦
      1 + Real.exp (k * p 0 + ω * p 1) := rfl

@[simp, grind =]
theorem solitonTau_apply (k ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    solitonTau k ω p = 1 + Real.exp (k * p 0 + ω * p 1) := rfl

/-- Positivity of `solitonTau k ω` everywhere on `ℝ²`. -/
theorem solitonTau_pos (k ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : 0 < solitonTau k ω p := by
  rw [solitonTau_apply]
  positivity

/-- Smoothness (`C^∞`) of `solitonTau k ω` on `ℝ²`. -/
theorem contDiff_solitonTau (k ω : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (solitonTau k ω) := by
  rw [solitonTau_def]
  exact contDiff_const.add
    (((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2)).contDiff)).exp)

/-- Evaluation of `D_{1, 0}(solitonTau k ω · solitonTau k ω)` via bilinearity, constant
annihilation, and the inner-product exponential dispersion law. -/
theorem hirotaCoord_solitonTau (k ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hirotaCoord [1, 0] (solitonTau k ω) (solitonTau k ω) p =
      2 * ω * k * Real.exp (k * p 0 + ω * p 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let kvec : EuclideanSpace ℝ (Fin 2) := k • e₀ + ω • e₁
  let L : List (EuclideanSpace ℝ (Fin 2)) := [e₁, e₀]
  let oneFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let expFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (⟪kvec, q⟫ + 0)
  have hinner : ∀ q : EuclideanSpace ℝ (Fin 2), ⟪kvec, q⟫ = k * q 0 + ω * q 1 := by
    intro q
    simp only [kvec, e₀, e₁, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, starRingEnd_apply, star_id_of_comm]
  have hke1 : ⟪kvec, e₁⟫ = ω := by
    rw [hinner]
    simp [e₁]
  have hke0 : ⟪kvec, e₀⟫ = k := by
    rw [hinner]
    simp [e₀]
  have htau : solitonTau k ω = fun q ↦ oneFn q + expFn q := by
    ext q
    simp only [solitonTau_apply, oneFn, expFn, hinner, add_zero]
  have honeCD : ContDiffOn ℝ L.length oneFn univ :=
    (contDiff_const : ContDiff ℝ L.length oneFn).contDiffOn
  have hexpCD : ContDiffOn ℝ L.length expFn univ := by
    have hcd : ContDiff ℝ L.length (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (k * q 0 + ω * q 1)) :=
      ((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
        (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2)).contDiff)).exp
    have hfun : expFn = fun q ↦ Real.exp (k * q 0 + ω * q 1) := by
      ext q
      simp [expFn, hinner]
    simpa [hfun] using hcd.contDiffOn
  have h1SD : SliceDiffAt L oneFn p := SliceDiffAt.of_contDiffOn isOpen_univ honeCD (mem_univ p)
  have heSD : SliceDiffAt L expFn p := SliceDiffAt.of_contDiffOn isOpen_univ hexpCD (mem_univ p)
  have h11 : hirota L oneFn oneFn p = 0 := hirota_const_eq_zero (by simp [L]) 1 1 p
  have hee : hirota L expFn expFn p = 0 := by
    have h := hirota_exp_inner L kvec kvec 0 0 p
    have hdisp : hirotaDispersionPoly L (kvec - kvec) = 0 := by
      simp [L, hirotaDispersionPoly_def]
    rw [hdisp, zero_mul] at h
    simpa [expFn] using h
  have he1 : hirota L expFn oneFn p = ω * k * Real.exp (k * p 0 + ω * p 1) := by
    have h := hirota_exp_inner L kvec 0 0 0 p
    have honeExp :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (⟪(0 : _), x⟫ + 0)) = oneFn := by
      ext x
      simp [oneFn]
    have hdisp : hirotaDispersionPoly L (kvec - 0) = ω * k := by
      simp [L, hirotaDispersionPoly_def, hke1, hke0]
    rw [honeExp, hdisp] at h
    simpa [expFn, hinner] using h
  have h1e : hirota L oneFn expFn p = ω * k * Real.exp (k * p 0 + ω * p 1) := by
    have hsw := hirota_swap L expFn oneFn p
    have hlen : (-1 : ℝ) ^ L.length = 1 := by simp [L]
    rw [hlen, one_mul] at hsw
    rw [hsw, he1]
  rw [hirotaCoord_def]
  change hirota L (solitonTau k ω) (solitonTau k ω) p = _
  rw [htau, hirota_add_left L (fun q ↦ oneFn q + expFn q) h1SD heSD,
    hirota_add_right L oneFn h1SD heSD,
    hirota_add_right L expFn h1SD heSD,
    h11, h1e, he1, hee]
  ring

/-- Second-order logarithmic identity evaluated on `solitonTau k ω`. -/
theorem hirotaCoord_solitonTau_div_eq_log (k ω : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hirotaCoord [1, 0] (solitonTau k ω) (solitonTau k ω) p / (2 * (solitonTau k ω p) ^ 2) =
        coordSliceDeriv [1, 0] (fun q ↦ Real.log (solitonTau k ω q)) p ∧
      coordSliceDeriv [1, 0] (fun q ↦ Real.log (solitonTau k ω q)) p =
        ω * k * Real.exp (k * p 0 + ω * p 1) / (1 + Real.exp (k * p 0 + ω * p 1)) ^ 2 := by
  have hcd : ContDiffOn ℝ 2 (solitonTau k ω) univ :=
    (contDiff_solitonTau k ω).contDiffOn.of_le (by simp)
  have hlog :
      hirotaCoord [1, 0] (solitonTau k ω) (solitonTau k ω) p / (2 * (solitonTau k ω p) ^ 2) =
        coordSliceDeriv [1, 0] (fun q ↦ Real.log (solitonTau k ω q)) p :=
    hirotaCoord_pair_div_eq_log_of_contDiffOn isOpen_univ hcd
      (fun q _ ↦ solitonTau_pos k ω q) (mem_univ p) 1 0
  refine ⟨hlog, ?_⟩
  rw [← hlog, hirotaCoord_solitonTau, solitonTau_apply]
  have hpos : 0 < 1 + Real.exp (k * p 0 + ω * p 1) := by positivity
  field_simp [hpos.ne']

/-- Pointwise benchmark evaluation of `solitonTau 1 1` at `0`. -/
theorem solitonTau_one_one_zero :
    solitonTau 1 1 0 = 2 ∧
      hirotaCoord [1, 0] (solitonTau 1 1) (solitonTau 1 1) 0 = 2 ∧
        coordSliceDeriv [1, 0] (fun q ↦ Real.log (solitonTau 1 1 q)) 0 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [solitonTau_apply, PiLp.zero_apply, mul_zero, add_zero, Real.exp_zero]
    norm_num
  · rw [hirotaCoord_solitonTau]
    simp only [PiLp.zero_apply, mul_zero, add_zero, Real.exp_zero]
    norm_num
  · rw [(hirotaCoord_solitonTau_div_eq_log 1 1 0).2]
    simp only [PiLp.zero_apply, mul_zero, add_zero, Real.exp_zero]
    norm_num

end SolitonWitness

/-! ### 2. Rational Lump Polynomial Witness -/

section LumpWitness

/-- Rational lump polynomial tau-function `ξ(x, y) = 1 + x^2 + y^2` on `ℝ²`. -/
def lumpTau (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (p 0) ^ 2 + (p 1) ^ 2

theorem lumpTau_def :
    lumpTau = fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 + (p 0) ^ 2 + (p 1) ^ 2 := rfl

@[simp, grind =]
theorem lumpTau_apply (p : EuclideanSpace ℝ (Fin 2)) :
    lumpTau p = 1 + (p 0) ^ 2 + (p 1) ^ 2 := rfl

/-- Positivity of `lumpTau` everywhere on `ℝ²`. -/
theorem lumpTau_pos (p : EuclideanSpace ℝ (Fin 2)) : 0 < lumpTau p := by
  rw [lumpTau_apply]
  positivity

private lemma contDiff_coord (i : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).contDiff

/-- Smoothness (`C^∞`) of `lumpTau` on `ℝ²`. -/
theorem contDiff_lumpTau : ContDiff ℝ (⊤ : ℕ∞) lumpTau := by
  rw [lumpTau_def]
  exact (contDiff_const.add ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2)

private lemma lineDeriv_lumpTau (q d : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ lumpTau q d = 2 * (q 0 * d 0 + q 1 * d 1) := by
  have hfn : (fun t : ℝ ↦ lumpTau (q + t • d)) =
      fun t : ℝ ↦ 1 + (q 0 + t * d 0) ^ 2 + (q 1 + t * d 1) ^ 2 := by
    ext t
    simp [lumpTau_apply]
  have h0 : HasDerivAt (fun t : ℝ ↦ q 0 + t * d 0) (d 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d 0)).const_add (q 0)
  have h1 : HasDerivAt (fun t : ℝ ↦ q 1 + t * d 1) (d 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d 1)).const_add (q 1)
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + (q 0 + t * d 0) ^ 2 + (q 1 + t * d 1) ^ 2)
      (2 * (q 0 * d 0 + q 1 * d 1)) 0 := by
    have hd' := ((h0.pow 2).const_add (1 : ℝ)).add (h1.pow 2)
    convert hd' using 1
    simp only [zero_mul, add_zero]
    ring
  rw [lineDeriv, hfn, hd.deriv]

private lemma iterSliceDeriv_two_lumpTau (q d₁ d₂ : EuclideanSpace ℝ (Fin 2)) :
    iterSliceDeriv [d₁, d₂] lumpTau q = 2 * (d₂ 0 * d₁ 0 + d₂ 1 * d₁ 1) := by
  have h1 : (fun r ↦ lineDeriv ℝ lumpTau r d₁) = fun r ↦ 2 * (r 0 * d₁ 0 + r 1 * d₁ 1) :=
    funext fun r ↦ lineDeriv_lumpTau r d₁
  rw [iterSliceDeriv_cons, iterSliceDeriv_singleton, h1]
  have hfn : (fun t : ℝ ↦ 2 * ((q + t • d₂) 0 * d₁ 0 + (q + t • d₂) 1 * d₁ 1)) =
      fun t : ℝ ↦ 2 * ((q 0 + t * d₂ 0) * d₁ 0 + (q 1 + t * d₂ 1) * d₁ 1) := by
    ext t
    simp
  have h0 : HasDerivAt (fun t : ℝ ↦ (q 0 + t * d₂ 0) * d₁ 0) (d₂ 0 * d₁ 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d₂ 0)).const_add (q 0)).mul_const (d₁ 0)
  have h1d : HasDerivAt (fun t : ℝ ↦ (q 1 + t * d₂ 1) * d₁ 1) (d₂ 1 * d₁ 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d₂ 1)).const_add (q 1)).mul_const (d₁ 1)
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * ((q 0 + t * d₂ 0) * d₁ 0 + (q 1 + t * d₂ 1) * d₁ 1))
      (2 * (d₂ 0 * d₁ 0 + d₂ 1 * d₁ 1)) 0 :=
    (h0.fun_add h1d).const_mul 2
  rw [lineDeriv, hfn, hd.deriv]

private lemma iterSliceDeriv_three_lumpTau (q d₁ d₂ d₃ : EuclideanSpace ℝ (Fin 2)) :
    iterSliceDeriv [d₁, d₂, d₃] lumpTau q = 0 := by
  rw [iterSliceDeriv_cons, iterSliceDeriv_cons, iterSliceDeriv_singleton]
  have hconst : (fun r ↦ lineDeriv ℝ (fun s ↦ lineDeriv ℝ lumpTau s d₁) r d₂) =
      fun _ ↦ 2 * (d₂ 0 * d₁ 0 + d₂ 1 * d₁ 1) :=
    funext fun r ↦ iterSliceDeriv_two_lumpTau r d₁ d₂
  rw [hconst, lineDeriv, deriv_const]

private lemma iterSliceDeriv_four_lumpTau (q d₁ d₂ d₃ d₄ : EuclideanSpace ℝ (Fin 2)) :
    iterSliceDeriv [d₁, d₂, d₃, d₄] lumpTau q = 0 := by
  have h3 : iterSliceDeriv [d₁, d₂, d₃] lumpTau = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ iterSliceDeriv_three_lumpTau r d₁ d₂ d₃
  change iterSliceDeriv ([d₁, d₂, d₃] ++ [d₄]) lumpTau q = 0
  rw [iterSliceDeriv_concat, h3, lineDeriv, deriv_const]

private lemma hirota_four_uuuv_lumpTau (p a b : EuclideanSpace ℝ (Fin 2)) :
    hirota [a, a, a, b] lumpTau lumpTau p =
      24 * (a 0 ^ 2 + a 1 ^ 2) * (a 0 * b 0 + a 1 * b 1) := by
  rw [hirota_four_uuuv_self, iterSliceDeriv_four_lumpTau, iterSliceDeriv_three_lumpTau,
    iterSliceDeriv_three_lumpTau, iterSliceDeriv_two_lumpTau, iterSliceDeriv_two_lumpTau]
  ring

private lemma hirota_pair_lumpTau (p a b : EuclideanSpace ℝ (Fin 2)) :
    hirota [a, b] lumpTau lumpTau p =
      2 * (lumpTau p * (2 * (b 0 * a 0 + b 1 * a 1)) -
        (2 * (p 0 * a 0 + p 1 * a 1)) * (2 * (p 0 * b 0 + p 1 * b 1))) := by
  rw [hirota_pair_self, iterSliceDeriv_two_lumpTau, lineDeriv_lumpTau, lineDeriv_lumpTau]

private lemma lumpTau_log_pair (p a b : EuclideanSpace ℝ (Fin 2)) :
    iterSliceDeriv [a, b] (fun q ↦ Real.log (lumpTau q)) p =
      hirota [a, b] lumpTau lumpTau p / (2 * (lumpTau p) ^ 2) := by
  have hcd : ContDiffOn ℝ 2 lumpTau univ := contDiff_lumpTau.contDiffOn.of_le (by simp)
  exact (hirota_pair_div_eq_log_of_contDiffOn isOpen_univ hcd
    (fun q _ ↦ lumpTau_pos q) (mem_univ p) a b).symm

private lemma lumpTau_log_four (p a b : EuclideanSpace ℝ (Fin 2)) :
    hirota [a, a, a, b] lumpTau lumpTau p / (2 * (lumpTau p) ^ 2) =
      iterSliceDeriv [a, a, a, b] (fun q ↦ Real.log (lumpTau q)) p +
        6 * iterSliceDeriv [a, a] (fun q ↦ Real.log (lumpTau q)) p *
          iterSliceDeriv [a, b] (fun q ↦ Real.log (lumpTau q)) p := by
  have hcd : ContDiffOn ℝ 4 lumpTau univ := contDiff_lumpTau.contDiffOn.of_le (by simp)
  exact hirota_four_uuuv_div_eq_log_of_contDiffOn isOpen_univ hcd
    (fun q _ ↦ lumpTau_pos q) (mem_univ p) a b

/-- Orthogonal fourth-order witness on `lumpTau` at `(1, 1)`: the Hirota bilinear form
vanishes (`0`) while the logarithmic and Bell quadratic terms equal `16 / 27` and `-16 / 27`. -/
theorem lumpTau_hirota_uuuv_at_one_one :
    let p₁₁ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    hirota [u, u, u, v] lumpTau lumpTau p₁₁ = 0 ∧
      iterSliceDeriv [u, u, u, v] (fun q ↦ Real.log (lumpTau q)) p₁₁ = 16 / 27 ∧
      6 * iterSliceDeriv [u, u] (fun q ↦ Real.log (lumpTau q)) p₁₁ *
        iterSliceDeriv [u, v] (fun q ↦ Real.log (lumpTau q)) p₁₁ = -(16 / 27) := by
  intro p₁₁ u v
  have hp0 : p₁₁ 0 = 1 := by simp [p₁₁]
  have hp1 : p₁₁ 1 = 1 := by simp [p₁₁]
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hL : lumpTau p₁₁ = 3 := by
    simp only [lumpTau_apply, hp0, hp1]
    norm_num
  have hhirota : hirota [u, u, u, v] lumpTau lumpTau p₁₁ = 0 := by
    rw [hirota_four_uuuv_lumpTau, hu0, hu1, hv0, hv1]
    norm_num
  have huu : iterSliceDeriv [u, u] (fun q ↦ Real.log (lumpTau q)) p₁₁ = 2 / 9 := by
    rw [lumpTau_log_pair, hirota_pair_lumpTau, hL, hp0, hp1, hu0, hu1]
    norm_num
  have huv : iterSliceDeriv [u, v] (fun q ↦ Real.log (lumpTau q)) p₁₁ = -(4 / 9) := by
    rw [lumpTau_log_pair, hirota_pair_lumpTau, hL, hp0, hp1, hu0, hu1, hv0, hv1]
    norm_num
  have hbell : 6 * iterSliceDeriv [u, u] (fun q ↦ Real.log (lumpTau q)) p₁₁ *
      iterSliceDeriv [u, v] (fun q ↦ Real.log (lumpTau q)) p₁₁ = -(16 / 27) := by
    rw [huu, huv]
    norm_num
  have h4 := lumpTau_log_four p₁₁ u v
  rw [hhirota, zero_div, hbell] at h4
  refine ⟨hhirota, by linarith, hbell⟩

/-- Oblique fourth-order witness on `lumpTau` at `0` along `u' = (1, 1)` and `v' = (1, 0)`:
`D_{u', u', u', v'}(lumpTau · lumpTau)(0) = 48` and `24 = -24 + 48`. -/
theorem lumpTau_hirota_uuuv_at_zero_oblique :
    let u' : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let v' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    hirota [u', u', u', v'] lumpTau lumpTau 0 = 48 ∧
      iterSliceDeriv [u', u', u', v'] (fun q ↦ Real.log (lumpTau q)) 0 = -24 ∧
      6 * iterSliceDeriv [u', u'] (fun q ↦ Real.log (lumpTau q)) 0 *
        iterSliceDeriv [u', v'] (fun q ↦ Real.log (lumpTau q)) 0 = 48 ∧
      hirota [u', u', u', v'] lumpTau lumpTau 0 / (2 * (lumpTau 0) ^ 2) = 24 := by
  intro u' v'
  have hu0 : u' 0 = 1 := by simp [u']
  have hu1 : u' 1 = 1 := by simp [u']
  have hv0 : v' 0 = 1 := by simp [v']
  have hv1 : v' 1 = 0 := by simp [v']
  have hL0 : lumpTau 0 = 1 := by
    simp only [lumpTau_apply, PiLp.zero_apply]
    norm_num
  have hhirota : hirota [u', u', u', v'] lumpTau lumpTau 0 = 48 := by
    rw [hirota_four_uuuv_lumpTau, hu0, hu1, hv0, hv1]
    norm_num
  have hdiv : hirota [u', u', u', v'] lumpTau lumpTau 0 / (2 * (lumpTau 0) ^ 2) = 24 := by
    rw [hhirota, hL0]
    norm_num
  have huu : iterSliceDeriv [u', u'] (fun q ↦ Real.log (lumpTau q)) 0 = 4 := by
    rw [lumpTau_log_pair, hirota_pair_lumpTau, hL0, hu0, hu1]
    simp only [PiLp.zero_apply, zero_mul, add_zero, mul_zero, sub_zero]
    norm_num
  have huv : iterSliceDeriv [u', v'] (fun q ↦ Real.log (lumpTau q)) 0 = 2 := by
    rw [lumpTau_log_pair, hirota_pair_lumpTau, hL0, hu0, hu1, hv0, hv1]
    simp only [PiLp.zero_apply, zero_mul, add_zero, mul_zero, sub_zero]
    norm_num
  have hbell : 6 * iterSliceDeriv [u', u'] (fun q ↦ Real.log (lumpTau q)) 0 *
      iterSliceDeriv [u', v'] (fun q ↦ Real.log (lumpTau q)) 0 = 48 := by
    rw [huu, huv]
    norm_num
  have h4 := lumpTau_log_four 0 u' v'
  rw [hdiv, hbell] at h4
  refine ⟨hhirota, by linarith, hbell, hdiv⟩

end LumpWitness

/-! ### 3. Necessity of Positivity and `C^2` Commutation -/

section SharpnessWitnesses

/-- Zero-crossing linear witness `ξ(x) = x` on `ℝ`: `D_{1, 1}(ξ · ξ)(0) = -2 ≠ 0` while `ξ(0) = 0`,
placing `ln ξ(0)` and `D_{1, 1}(ξ · ξ)(0) / (2 ξ(0)^2)` outside the positivity domain. -/
theorem linearZeroCrossing_hirota_witness :
    hirota [(1 : ℝ), 1] (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) 0 = -2 ∧ (id (0 : ℝ) = 0) := by
  have hld : ∀ q : ℝ, lineDeriv ℝ (fun x : ℝ ↦ x) q 1 = 1 := by
    intro q
    have hd : HasDerivAt (fun t : ℝ ↦ q + t • (1 : ℝ)) 1 0 := by
      simpa [smul_eq_mul] using (hasDerivAt_id (0 : ℝ)).const_add q
    rw [lineDeriv, hd.deriv]
  have h2 : iterSliceDeriv [(1 : ℝ), 1] (fun x : ℝ ↦ x) 0 = 0 := by
    rw [iterSliceDeriv_cons, iterSliceDeriv_singleton, funext hld, lineDeriv, deriv_const]
  refine ⟨?_, rfl⟩
  rw [hirota_sq_self, h2, hld 0]
  norm_num

/-- Strictly negative quadratic tau-function `ξ(x) = -(1 + x^2)` on `ℝ`. -/
def negQuadTau (x : ℝ) : ℝ := -(1 + x ^ 2)

theorem negQuadTau_def : negQuadTau = fun x : ℝ ↦ -(1 + x ^ 2) := rfl

@[simp, grind =]
theorem negQuadTau_apply (x : ℝ) : negQuadTau x = -(1 + x ^ 2) := rfl

/-- Strict negativity of `negQuadTau` everywhere on `ℝ`. -/
theorem negQuadTau_neg : ∀ x : ℝ, negQuadTau x < 0 := by
  intro x
  rw [negQuadTau_apply]
  nlinarith [sq_nonneg x]

/-- Normalized order-2 Hirota quotient of `negQuadTau` at `0` equals `2`. -/
theorem negQuadTau_hirota_div_zero :
    hirota [(1 : ℝ), 1] negQuadTau negQuadTau 0 / (2 * (negQuadTau 0) ^ 2) = 2 := by
  have hld : ∀ q : ℝ, lineDeriv ℝ negQuadTau q 1 = -(2 * q) := by
    intro q
    have hfn : (fun t : ℝ ↦ negQuadTau (q + t • (1 : ℝ))) =
        fun t : ℝ ↦ -(1 + (q + t) ^ 2) := by
      ext t
      simp [negQuadTau_apply]
    have hq : HasDerivAt (fun t : ℝ ↦ q + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add q
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 + (q + t) ^ 2)) (-(2 * q)) 0 := by
      have hd' := ((hq.pow 2).const_add (1 : ℝ)).neg
      convert hd' using 1
      ring
    rw [lineDeriv, hfn, hd.deriv]
  have h2 : iterSliceDeriv [(1 : ℝ), 1] negQuadTau 0 = -2 := by
    rw [iterSliceDeriv_cons, iterSliceDeriv_singleton, funext hld]
    have hfn : (fun t : ℝ ↦ -(2 * (0 + t • (1 : ℝ)))) = fun t : ℝ ↦ -(2 * t) := by
      ext t
      simp
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 0 := by
      have h2' := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      exact h2'.congr_deriv (by simp)
    have hd : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) 0 := h2.fun_neg
    rw [lineDeriv, hfn, hd.deriv]
  rw [hirota_sq_self, h2, hld 0, negQuadTau_apply]
  norm_num

/-- Any totalization `L : ℝ → ℝ` vanishing on `(-∞, 0]` gives `D_{1, 1}(L ∘ negQuadTau)(0) = 0`
(in contrast with `2`, whereas Mathlib's `Real.log (negQuadTau 0) = 0` via even totalization
even though `negQuadTau 0 = -1 < 0` fails positivity). -/
theorem negQuadTau_zeroTotalized_log_ne (L : ℝ → ℝ) (hL : ∀ y ≤ 0, L y = 0) :
    iterSliceDeriv [(1 : ℝ), 1] (fun x ↦ L (negQuadTau x)) 0 = 0 := by
  have hzero : (fun x : ℝ ↦ L (negQuadTau x)) = (0 : ℝ → ℝ) := by
    ext x
    exact hL (negQuadTau x) (negQuadTau_neg x).le
  rw [hzero, iterSliceDeriv_zero]

/-- Explicit mismatch `0 ≠ 2` between any nonpositive-zero-totalized logarithm and the normalized
Hirota quotient of `negQuadTau` at `0`. -/
theorem negQuadTau_zeroTotalized_log_ne_hirota (L : ℝ → ℝ) (hL : ∀ y ≤ 0, L y = 0) :
    iterSliceDeriv [(1 : ℝ), 1] (fun x ↦ L (negQuadTau x)) 0 ≠
      hirota [(1 : ℝ), 1] negQuadTau negQuadTau 0 / (2 * (negQuadTau 0) ^ 2) := by
  rw [negQuadTau_zeroTotalized_log_ne L hL, negQuadTau_hirota_div_zero]
  norm_num

private def skewQuot (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p = 0 then 0 else
    p 0 * p 1 * ((p 0) ^ 2 - (p 1) ^ 2) / ((p 0) ^ 2 + (p 1) ^ 2)

/-- Globally positive `C^1` witness on `ℝ²` whose mixed second-order slice derivatives at `0`
along `(1, 0)` and `(0, 1)` fail to commute. -/
def nonCommutingWitness (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 + (p 0) ^ 2 + (p 1) ^ 2 +
    if p = 0 then 0 else p 0 * p 1 * ((p 0) ^ 2 - (p 1) ^ 2) / ((p 0) ^ 2 + (p 1) ^ 2)

theorem nonCommutingWitness_def :
    nonCommutingWitness = fun p : EuclideanSpace ℝ (Fin 2) ↦
      2 + (p 0) ^ 2 + (p 1) ^ 2 +
        if p = 0 then 0 else p 0 * p 1 * ((p 0) ^ 2 - (p 1) ^ 2) / ((p 0) ^ 2 + (p 1) ^ 2) :=
  rfl

@[simp, grind =]
theorem nonCommutingWitness_apply (p : EuclideanSpace ℝ (Fin 2)) :
    nonCommutingWitness p =
      2 + (p 0) ^ 2 + (p 1) ^ 2 +
        if p = 0 then 0 else p 0 * p 1 * ((p 0) ^ 2 - (p 1) ^ 2) / ((p 0) ^ 2 + (p 1) ^ 2) :=
  rfl

private lemma norm_sq_finTwo (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma coord_sum_sq_pos_iff (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (p 0) ^ 2 + (p 1) ^ 2 ↔ p ≠ 0 := by
  rw [← norm_sq_finTwo]
  constructor
  · intro h hp
    simp [hp] at h
  · intro hp
    exact sq_pos_of_pos (norm_pos_iff.mpr hp)

private lemma abs_skewNum_le (x y : ℝ) :
    |x * y * (x ^ 2 - y ^ 2)| ≤ (1 / 4 : ℝ) * (x ^ 2 + y ^ 2) ^ 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x ^ 2 - y ^ 2 + 2 * x * y),
    sq_nonneg (x ^ 2 - y ^ 2 - 2 * x * y)]

private lemma norm_skewQuot_le (p : EuclideanSpace ℝ (Fin 2)) :
    ‖skewQuot p‖ ≤ (1 / 4 : ℝ) * ‖p‖ ^ 2 := by
  by_cases hp : p = 0
  · simp [skewQuot, hp]
  · have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := (coord_sum_sq_pos_iff p).mpr hp
    have hle := abs_skewNum_le (p 0) (p 1)
    simp only [skewQuot, hp, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    rw [norm_sq_finTwo, div_le_iff₀ hpos]
    calc
      |p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2)| ≤ (1 / 4 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) ^ 2 := hle
      _ = (1 / 4 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring

/-- Lower bound `nonCommutingWitness p ≥ 2` everywhere on `ℝ²`. -/
theorem nonCommutingWitness_ge_two (p : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ nonCommutingWitness p := by
  rw [nonCommutingWitness_apply]
  by_cases hp : p = 0
  · simp [hp]
  · have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := (coord_sum_sq_pos_iff p).mpr hp
    have hle : -(p 0 ^ 2 + p 1 ^ 2) ^ 2 ≤ p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) := by
      have h := (abs_le.mp (abs_skewNum_le (p 0) (p 1))).1
      nlinarith [sq_nonneg (p 0 ^ 2 + p 1 ^ 2)]
    simp only [hp, ↓reduceIte]
    have hdiv : -(p 0 ^ 2 + p 1 ^ 2) ≤
        p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith

/-- Strict global positivity `0 < nonCommutingWitness p` on `ℝ²`. -/
theorem nonCommutingWitness_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < nonCommutingWitness p :=
  lt_of_lt_of_le (by norm_num) (nonCommutingWitness_ge_two p)

private def skewGrad (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if p = 0 then 0 else
    ((p 0 ^ 4 * p 1 + 4 * p 0 ^ 2 * p 1 ^ 3 - p 1 ^ 5) / (p 0 ^ 2 + p 1 ^ 2) ^ 2) •
        EuclideanSpace.proj (0 : Fin 2) +
      ((p 0 ^ 5 - 4 * p 0 ^ 3 * p 1 ^ 2 - p 0 * p 1 ^ 4) / (p 0 ^ 2 + p 1 ^ 2) ^ 2) •
        EuclideanSpace.proj (1 : Fin 2)

private lemma hasFDerivAt_skewQuot (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt skewQuot (skewGrad p) p := by
  by_cases hp : p = 0
  · subst hp
    simp only [skewGrad, ↓reduceIte]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (mul_pos (by norm_num : (0 : ℝ) < 4) hc)] with q hq
    rw [mem_ball_zero_iff] at hq
    have h0 : skewQuot 0 = 0 := by simp [skewQuot]
    rw [zero_add, h0, zero_apply, sub_zero, sub_zero]
    calc
      ‖skewQuot q‖ ≤ (1 / 4 : ℝ) * ‖q‖ ^ 2 := norm_skewQuot_le q
      _ = ((1 / 4 : ℝ) * ‖q‖) * ‖q‖ := by ring
      _ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
  · have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := (coord_sum_sq_pos_iff p).mpr hp
    let p0 := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
    let p1 := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
    have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p0 p :=
      p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p1 p :=
      p1.hasFDerivAt
    have hsq0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0) ^ 2)
        ((2 * p 0) • p0) p := by
      refine (hp0.pow 2).congr_fderiv ?_
      ext x
      simp only [two_smul, smul_apply, smul_eq_mul]
      ring
    have hsq1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1) ^ 2)
        ((2 * p 1) • p1) p := by
      refine (hp1.pow 2).congr_fderiv ?_
      ext x
      simp only [two_smul, smul_apply, smul_eq_mul]
      ring
    have hnum : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 * q 1 * ((q 0) ^ 2 - (q 1) ^ 2))
        (((p 0 * p 1) • ((2 * p 0) • p0 - (2 * p 1) • p1)) +
          ((p 0 ^ 2 - p 1 ^ 2) • (p 0 • p1 + p 1 • p0))) p :=
      (hp0.fun_mul hp1).fun_mul (hsq0.fun_sub hsq1)
    have hden : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0) ^ 2 + (q 1) ^ 2)
        ((2 * p 0) • p0 + (2 * p 1) • p1) p :=
      hsq0.fun_add hsq1
    have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ((q 0) ^ 2 + (q 1) ^ 2)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((p 0 ^ 2 + p 1 ^ 2) ^ 2)⁻¹)).comp
          ((2 * p 0) • p0 + (2 * p 1) • p1)) p :=
      (hasFDerivAt_inv hpos.ne').comp p hden
    have hprod := hnum.fun_mul hinv
    have hfnDiv : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (q 0 * q 1 * ((q 0) ^ 2 - (q 1) ^ 2)) * ((q 0) ^ 2 + (q 1) ^ 2)⁻¹) =ᶠ[𝓝 p]
        skewQuot := by
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      simp only [skewQuot, hq, ↓reduceIte, div_eq_mul_inv]
    have hskewDiv : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          (q 0 * q 1 * ((q 0) ^ 2 - (q 1) ^ 2)) * ((q 0) ^ 2 + (q 1) ^ 2)⁻¹)
        (skewGrad p) p := by
      refine hprod.congr_fderiv ?_
      ext x
      simp only [skewGrad, hp, ↓reduceIte, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        p0, p1, EuclideanSpace.coe_proj]
      field_simp [hpos.ne']
      ring
    exact hskewDiv.congr_of_eventuallyEq hfnDiv.symm

private lemma abs_coord_le_norm (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  have h := PiLp.norm_apply_le p i
  simpa [Real.norm_eq_abs] using h

private lemma norm_proj_le_one (i : Fin 2) : ‖EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [Real.norm_eq_abs, one_mul] using abs_coord_le_norm p i

private lemma continuous_skewGrad : Continuous skewGrad := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    have h0 : skewGrad 0 = 0 := by simp [skewGrad]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ q : EuclideanSpace ℝ (Fin 2), ‖skewGrad q‖ ≤ 12 * ‖q‖ := by
      intro q
      by_cases hq : q = 0
      · simp [skewGrad, hq]
      · have hpos : 0 < (q 0) ^ 2 + (q 1) ^ 2 := (coord_sum_sq_pos_iff q).mpr hq
        have h0 : |q 0| ≤ ‖q‖ := abs_coord_le_norm q 0
        have h1 : |q 1| ≤ ‖q‖ := abs_coord_le_norm q 1
        have hnorm4 : (q 0 ^ 2 + q 1 ^ 2) ^ 2 = ‖q‖ ^ 4 := by
          calc
            (q 0 ^ 2 + q 1 ^ 2) ^ 2 = (‖q‖ ^ 2) ^ 2 := by rw [norm_sq_finTwo]
            _ = ‖q‖ ^ 4 := by ring
        have hc0 : |(q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5) /
            (q 0 ^ 2 + q 1 ^ 2) ^ 2| ≤ 6 * ‖q‖ := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hpos), hnorm4, div_le_iff₀ (by positivity)]
          have hnum : |q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5| ≤ 6 * ‖q‖ ^ 5 := by
            calc
              |q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5|
                  ≤ |q 0 ^ 4 * q 1| + |4 * q 0 ^ 2 * q 1 ^ 3| + |q 1 ^ 5| := by
                exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
              _ = |q 0| ^ 4 * |q 1| + 4 * |q 0| ^ 2 * |q 1| ^ 3 + |q 1| ^ 5 := by
                simp only [abs_mul, abs_pow, Nat.abs_ofNat]
              _ ≤ ‖q‖ ^ 4 * ‖q‖ + 4 * ‖q‖ ^ 2 * ‖q‖ ^ 3 + ‖q‖ ^ 5 := by
                gcongr
              _ = 6 * ‖q‖ ^ 5 := by ring
          linarith [show (6 * ‖q‖) * ‖q‖ ^ 4 = 6 * ‖q‖ ^ 5 by ring]
        have hc1 : |(q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4) /
            (q 0 ^ 2 + q 1 ^ 2) ^ 2| ≤ 6 * ‖q‖ := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hpos), hnorm4, div_le_iff₀ (by positivity)]
          have hnum : |q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4| ≤ 6 * ‖q‖ ^ 5 := by
            calc
              |q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4|
                  ≤ |q 0 ^ 5| + |4 * q 0 ^ 3 * q 1 ^ 2| + |q 0 * q 1 ^ 4| := by
                exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
              _ = |q 0| ^ 5 + 4 * |q 0| ^ 3 * |q 1| ^ 2 + |q 0| * |q 1| ^ 4 := by
                simp only [abs_mul, abs_pow, Nat.abs_ofNat]
              _ ≤ ‖q‖ ^ 5 + 4 * ‖q‖ ^ 3 * ‖q‖ ^ 2 + ‖q‖ * ‖q‖ ^ 4 := by
                gcongr
              _ = 6 * ‖q‖ ^ 5 := by ring
          linarith [show (6 * ‖q‖) * ‖q‖ ^ 4 = 6 * ‖q‖ ^ 5 by ring]
        simp only [skewGrad, hq, ↓reduceIte]
        refine (norm_add_le _ _).trans ?_
        have hn0 : ‖((q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5) /
              (q 0 ^ 2 + q 1 ^ 2) ^ 2) •
              EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0‖ ≤ 6 * ‖q‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |(q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5) / (q 0 ^ 2 + q 1 ^ 2) ^ 2| *
                ‖EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0‖
                ≤ (6 * ‖q‖) * 1 := mul_le_mul hc0 (norm_proj_le_one 0) (norm_nonneg _)
                  (by positivity)
            _ = 6 * ‖q‖ := mul_one _
        have hn1 : ‖((q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4) /
              (q 0 ^ 2 + q 1 ^ 2) ^ 2) •
              EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1‖ ≤ 6 * ‖q‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |(q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4) / (q 0 ^ 2 + q 1 ^ 2) ^ 2| *
                ‖EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1‖
                ≤ (6 * ‖q‖) * 1 := mul_le_mul hc1 (norm_proj_le_one 1) (norm_nonneg _)
                  (by positivity)
            _ = 6 * ‖q‖ := mul_one _
        linarith
    have hlim : Tendsto (fun q : EuclideanSpace ℝ (Fin 2) ↦ 12 * ‖q‖) (𝓝 0) (𝓝 0) := by
      have hct : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ (12 : ℝ) * ‖q‖) := by fun_prop
      simpa using hct.tendsto (0 : EuclideanSpace ℝ (Fin 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun q ↦ norm_nonneg (skewGrad q)) hbound
  · let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun q ↦
      ((q 0 ^ 4 * q 1 + 4 * q 0 ^ 2 * q 1 ^ 3 - q 1 ^ 5) / (q 0 ^ 2 + q 1 ^ 2) ^ 2) •
          EuclideanSpace.proj (0 : Fin 2) +
        ((q 0 ^ 5 - 4 * q 0 ^ 3 * q 1 ^ 2 - q 0 * q 1 ^ 4) / (q 0 ^ 2 + q 1 ^ 2) ^ 2) •
          EuclideanSpace.proj (1 : Fin 2)
    have hden0 : ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 ≠ 0 :=
      (sq_pos_of_pos ((coord_sum_sq_pos_iff p).mpr hp)).ne'
    have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.continuousAt
    have hc1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.continuousAt
    have hg : ContinuousAt g p := by
      refine ContinuousAt.add ?_ ?_
      · exact (((((hc0.pow 4).mul hc1).add (((continuousAt_const.mul (hc0.pow 2)).mul
          (hc1.pow 3)))).sub (hc1.pow 5)).div (((hc0.pow 2).add (hc1.pow 2)).pow 2)
          hden0).smul_const _
      · exact (((((hc0.pow 5).sub ((continuousAt_const.mul (hc0.pow 3)).mul
          (hc1.pow 2))).sub (hc0.mul (hc1.pow 4))).div
            (((hc0.pow 2).add (hc1.pow 2)).pow 2) hden0)).smul_const _
    have hev : g =ᶠ[𝓝 p] skewGrad := by
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      simp [g, skewGrad, hq]
    exact hg.congr hev

/-- Global `C^1` regularity of `nonCommutingWitness` on `ℝ²`. -/
theorem contDiff_one_nonCommutingWitness : ContDiff ℝ 1 nonCommutingWitness := by
  have hfn : nonCommutingWitness = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (2 + (p 0) ^ 2 + (p 1) ^ 2) + skewQuot p := by
    ext p
    simp [nonCommutingWitness_apply, skewQuot]
  rw [hfn]
  have hquad : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 + (p 0) ^ 2 + (p 1) ^ 2) :=
    (contDiff_const.add ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2)
  have hskew : ContDiff ℝ 1 skewQuot := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hasFDerivAt_skewQuot p).differentiableAt, ?_⟩
    have hf : fderiv ℝ skewQuot = skewGrad := funext fun p ↦ (hasFDerivAt_skewQuot p).fderiv
    rw [hf]
    exact continuous_skewGrad
  exact hquad.add hskew

private lemma nonCommutingWitness_along_u_zero (t : ℝ) :
    nonCommutingWitness (0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 + t ^ 2 := by
  rw [nonCommutingWitness_apply, zero_add]
  have h0 : (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t := by simp
  have h1 : (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  by_cases hp : t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0
  · have ht : t = 0 := by simpa [hp] using h0.symm
    simp [ht]
  · simp [hp, h1, h0]

private lemma nonCommutingWitness_along_v_zero (t : ℝ) :
    nonCommutingWitness (0 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 2 + t ^ 2 := by
  rw [nonCommutingWitness_apply, zero_add]
  have h0 : (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have h1 : (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t := by simp
  by_cases hp : t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0
  · have ht : t = 0 := by simpa [hp] using h1.symm
    simp [ht]
  · simp [hp, h0, h1]

private lemma hasLineDerivAt_nonCommutingWitness_zero_u :
    HasLineDerivAt ℝ nonCommutingWitness 0 0 (EuclideanSpace.single 0 1) := by
  rw [HasLineDerivAt, show (fun t : ℝ ↦ nonCommutingWitness (0 + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ 2 + t ^ 2 from funext nonCommutingWitness_along_u_zero]
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (2 : ℝ)

private lemma hasLineDerivAt_nonCommutingWitness_zero_v :
    HasLineDerivAt ℝ nonCommutingWitness 0 0 (EuclideanSpace.single 1 1) := by
  rw [HasLineDerivAt, show (fun t : ℝ ↦ nonCommutingWitness (0 + t • EuclideanSpace.single 1 1)) =
      fun t : ℝ ↦ 2 + t ^ 2 from funext nonCommutingWitness_along_v_zero]
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (2 : ℝ)

/-- Vanishing of first-order coordinate slice derivatives of `nonCommutingWitness` at `0`. -/
theorem lineDeriv_nonCommutingWitness_zero :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    lineDeriv ℝ nonCommutingWitness 0 u = 0 ∧
      lineDeriv ℝ nonCommutingWitness 0 v = 0 :=
  ⟨hasLineDerivAt_nonCommutingWitness_zero_u.lineDeriv,
    hasLineDerivAt_nonCommutingWitness_zero_v.lineDeriv⟩

private lemma hasLineDerivAt_nonCommutingWitness_y_v (y : ℝ) :
    HasLineDerivAt ℝ nonCommutingWitness (-y)
      (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  by_cases hy : y = 0
  · subst hy
    simpa using hasLineDerivAt_nonCommutingWitness_zero_u
  · rw [HasLineDerivAt]
    have hfn : (fun t : ℝ ↦ nonCommutingWitness
        (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ 2 + t ^ 2 + y ^ 2 + t * (y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2)) := by
      ext t
      have h0 : (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t := by simp
      have h1 : (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = y := by simp
      have hne : y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
        intro hzero
        have : y = 0 := by simpa [hzero] using h1.symm
        exact hy this
      simp only [nonCommutingWitness_apply, hne, ↓reduceIte, h0, h1]
      ring
    rw [hfn]
    have hg : HasDerivAt (fun t : ℝ ↦ y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2)) 0 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ y * (t ^ 2 - y ^ 2)) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (y ^ 2)).const_mul y)
      have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (y ^ 2)
      have hdiv := hnum.fun_div hden (by positivity : (0 : ℝ) ^ 2 + y ^ 2 ≠ 0)
      simpa using hdiv
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have hprod := hid.fun_mul hg
    have hquad : HasDerivAt (fun t : ℝ ↦ 2 + t ^ 2 + y ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (2 : ℝ)).add_const (y ^ 2)
    have hsum := hquad.fun_add hprod
    refine hsum.congr_deriv ?_
    field_simp [hy]
    ring

private lemma hasLineDerivAt_nonCommutingWitness_x_u (x : ℝ) :
    HasLineDerivAt ℝ nonCommutingWitness x
      (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    simpa using hasLineDerivAt_nonCommutingWitness_zero_v
  · rw [HasLineDerivAt]
    have hfn : (fun t : ℝ ↦ nonCommutingWitness
        (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ 2 + x ^ 2 + t ^ 2 + t * (x * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2)) := by
      ext t
      have h0 : (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x := by simp
      have h1 : (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t := by simp
      have hne : x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
        intro hzero
        have : x = 0 := by simpa [hzero] using h0.symm
        exact hx this
      simp only [nonCommutingWitness_apply, hne, ↓reduceIte, h0, h1]
      ring
    rw [hfn]
    have hg : HasDerivAt (fun t : ℝ ↦ x * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2)) 0 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ x * (x ^ 2 - t ^ 2)) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub (x ^ 2)).const_mul x)
      have hden : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (x ^ 2)
      have hdiv := hnum.fun_div hden (by positivity : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
      simpa using hdiv
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have hprod := hid.fun_mul hg
    have hquad : HasDerivAt (fun t : ℝ ↦ 2 + x ^ 2 + t ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (2 + x ^ 2))
    have hsum := hquad.fun_add hprod
    refine hsum.congr_deriv ?_
    field_simp [hx]
    ring

/-- Axis evaluations of the first-order coordinate slice derivatives of `nonCommutingWitness`:
`D_u ξ̃(0, y) = -y` and `D_v ξ̃(x, 0) = x` for all `x, y ∈ ℝ`. -/
theorem lineDeriv_nonCommutingWitness_axes :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (∀ y : ℝ, lineDeriv ℝ nonCommutingWitness (y • v) u = -y) ∧
      (∀ x : ℝ, lineDeriv ℝ nonCommutingWitness (x • u) v = x) :=
  ⟨fun y ↦ (hasLineDerivAt_nonCommutingWitness_y_v y).lineDeriv,
    fun x ↦ (hasLineDerivAt_nonCommutingWitness_x_u x).lineDeriv⟩

private lemma hasLineDerivAt_lineDeriv_u_at_zero_v :
    HasLineDerivAt ℝ (fun q ↦ lineDeriv ℝ nonCommutingWitness q (EuclideanSpace.single 0 1))
      (-1) 0 (EuclideanSpace.single 1 1) := by
  rw [HasLineDerivAt]
  have hfn : (fun y : ℝ ↦
      lineDeriv ℝ nonCommutingWitness (0 + y • EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1)) = fun y : ℝ ↦ -y := by
    ext y
    rw [zero_add]
    exact lineDeriv_nonCommutingWitness_axes.1 y
  rw [hfn]
  exact (hasDerivAt_id (0 : ℝ)).fun_neg

private lemma hasLineDerivAt_lineDeriv_v_at_zero_u :
    HasLineDerivAt ℝ (fun q ↦ lineDeriv ℝ nonCommutingWitness q (EuclideanSpace.single 1 1))
      1 0 (EuclideanSpace.single 0 1) := by
  rw [HasLineDerivAt]
  have hfn : (fun x : ℝ ↦
      lineDeriv ℝ nonCommutingWitness (0 + x • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1)) = fun x : ℝ ↦ x := by
    ext x
    rw [zero_add]
    exact lineDeriv_nonCommutingWitness_axes.2 x
  rw [hfn]
  exact hasDerivAt_id (0 : ℝ)

private lemma hasLineDerivAt_logQuot_v_at_zero_u :
    HasLineDerivAt ℝ
      (fun q ↦ lineDeriv ℝ nonCommutingWitness q (EuclideanSpace.single 1 1) /
        nonCommutingWitness q)
      (1 / 2) 0 (EuclideanSpace.single 0 1) := by
  rw [HasLineDerivAt]
  have hfn : (fun x : ℝ ↦
      lineDeriv ℝ nonCommutingWitness (0 + x • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) /
        nonCommutingWitness (0 + x • EuclideanSpace.single 0 1)) =
      fun x : ℝ ↦ x / (2 + x ^ 2) := by
    ext x
    rw [nonCommutingWitness_along_u_zero, zero_add, lineDeriv_nonCommutingWitness_axes.2 x]
  rw [hfn]
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id 0
  have hden : HasDerivAt (fun x : ℝ ↦ 2 + x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (2 : ℝ)
  have hd := hid.fun_div hden (by norm_num : (2 : ℝ) + 0 ^ 2 ≠ 0)
  refine hd.congr_deriv ?_
  norm_num

/-- Genuine slice-differentiability of `nonCommutingWitness` at `0` for first-order slices,
mixed second-order slices, and the logarithmic quotient `D_v ξ̃ / ξ̃` along `u`. -/
theorem nonCommutingWitness_secondOrder_lineDifferentiableAt :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    LineDifferentiableAt ℝ nonCommutingWitness 0 u ∧
      LineDifferentiableAt ℝ nonCommutingWitness 0 v ∧
      LineDifferentiableAt ℝ (fun q ↦ lineDeriv ℝ nonCommutingWitness q u) 0 v ∧
      LineDifferentiableAt ℝ (fun q ↦ lineDeriv ℝ nonCommutingWitness q v) 0 u ∧
      LineDifferentiableAt ℝ
        (fun q ↦ lineDeriv ℝ nonCommutingWitness q v / nonCommutingWitness q) 0 u :=
  ⟨hasLineDerivAt_nonCommutingWitness_zero_u.lineDifferentiableAt,
    hasLineDerivAt_nonCommutingWitness_zero_v.lineDifferentiableAt,
    hasLineDerivAt_lineDeriv_u_at_zero_v.lineDifferentiableAt,
    hasLineDerivAt_lineDeriv_v_at_zero_u.lineDifferentiableAt,
    hasLineDerivAt_logQuot_v_at_zero_u.lineDifferentiableAt⟩

/-- Non-commutativity of the mixed second-order slice derivatives of `nonCommutingWitness` at `0`:
`D_{u, v} ξ̃(0) = -1` whereas `D_{v, u} ξ̃(0) = 1`. -/
theorem nonCommutingWitness_mixed_derivs_ne :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    iterSliceDeriv [u, v] nonCommutingWitness 0 = -1 ∧
      iterSliceDeriv [v, u] nonCommutingWitness 0 = 1 :=
  ⟨by
      rw [iterSliceDeriv_cons, iterSliceDeriv_singleton]
      exact hasLineDerivAt_lineDeriv_u_at_zero_v.lineDeriv,
    by
      rw [iterSliceDeriv_cons, iterSliceDeriv_singleton]
      exact hasLineDerivAt_lineDeriv_v_at_zero_u.lineDeriv⟩

/-- Failure of both Hirota permutation invariance and the cross-directional logarithmic identity
for `nonCommutingWitness` at `0`. -/
theorem nonCommutingWitness_hirota_log_mismatch :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    hirota [u, v] nonCommutingWitness nonCommutingWitness 0 /
        (2 * (nonCommutingWitness 0) ^ 2) = -(1 / 2) ∧
      hirota [v, u] nonCommutingWitness nonCommutingWitness 0 /
        (2 * (nonCommutingWitness 0) ^ 2) = 1 / 2 ∧
      lineDeriv ℝ (fun q ↦ lineDeriv ℝ nonCommutingWitness q v / nonCommutingWitness q) 0 u =
        1 / 2 := by
  intro u v
  have h0 : nonCommutingWitness 0 = 2 := by simp [nonCommutingWitness_apply]
  have hmixed := nonCommutingWitness_mixed_derivs_ne
  have hfirst := lineDeriv_nonCommutingWitness_zero
  refine ⟨?_, ?_, hasLineDerivAt_logQuot_v_at_zero_u.lineDeriv⟩
  · rw [hirota_pair_self, h0, hmixed.1, hfirst.1, hfirst.2]
    norm_num
  · rw [hirota_pair_self, h0, hmixed.2, hfirst.2, hfirst.1]
    norm_num

end SharpnessWitnesses

end HirotaBilinear
