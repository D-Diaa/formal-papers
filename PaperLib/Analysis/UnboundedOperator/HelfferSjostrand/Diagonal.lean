/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Representation
public import PaperLib.Analysis.UnboundedOperator.PositiveDiagonal

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Helffer–Sjöstrand Functional Calculus for Unbounded Diagonal Operators on `ℓ²`

This module evaluates the operator Helffer–Sjöstrand functional calculus
`PaperLib.LinearPMap.helfferSjostrandOp` and its higher-order resolvent-power integrals
`PaperLib.LinearPMap.helfferSjostrandPowOp` on any bounded-below unbounded real-diagonal operator
`LinearPMap.lpRealDiagOp (𝕜 := ℂ) d` acting on `lp (fun _ : ι ↦ ℂ) 2`.

## Main declarations

* `PaperLib.LinearPMap.helfferSjostrandPowOp_lpRealDiagOp_single`,
  `PaperLib.LinearPMap.helfferSjostrandOp_lpRealDiagOp_single`: explicit action on coordinate
  vectors `lp.single 2 i a`.
* `PaperLib.LinearPMap.helfferSjostrandPowOp_lpRealDiagOp_apply`,
  `PaperLib.LinearPMap.helfferSjostrandOp_lpRealDiagOp_apply`: coordinatewise evaluation for all
  `x : lp (fun _ : ι ↦ ℂ) 2`.
* `PaperLib.LinearPMap.helfferSjostrandPowOp_lpRealDiagOp_eq_lpDiagCLM`,
  `PaperLib.LinearPMap.helfferSjostrandOp_lpRealDiagOp_eq_lpDiagCLM`: identification with the
  bounded diagonal multiplication operator `LinearPMap.lpDiagCLM`.

## References

* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace LinearPMap ENNReal

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section DiagonalCalculus

variable {ι : Type*}

private lemma inner_lp_single_one_left [DecidableEq ι] (i : ι)
    (y : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 i 1, y⟫_ℂ = y i := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · simp [lp.single_apply]
  · intro j hj
    simp [lp.single_apply, hj]

/-- Action of `helfferSjostrandPowOp` for a bounded-below real diagonal operator
`lpRealDiagOp (𝕜 := ℂ) d` on any coordinate vector `lp.single 2 i a`. -/
theorem helfferSjostrandPowOp_lpRealDiagOp_single [DecidableEq ι] (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) (i : ι) (a : ℂ) :
    helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) p
        (lp.single (E := fun _ : ι ↦ ℂ) 2 i a) =
      (((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f (d i) : ℝ) : ℂ) •
        lp.single (E := fun _ : ι ↦ ℂ) 2 i a :=
  helfferSjostrandPowOp_apply_of_apply_eq_smul (isSelfAdjoint_lpRealDiagOp d hbd) hf hρ hχ hp
    ⟨lp.single (E := fun _ : ι ↦ ℂ) 2 i a, lp_single_mem_lpRealDiagOp_domain d i a⟩
    (lpRealDiagOp_apply_single d i a)

/-- Action of `helfferSjostrandOp` for a bounded-below real diagonal operator
`lpRealDiagOp (𝕜 := ℂ) d` on any coordinate vector `lp.single 2 i a`. -/
theorem helfferSjostrandOp_lpRealDiagOp_single [DecidableEq ι] (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) (i : ι) (a : ℂ) :
    helfferSjostrandOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1)
        (lp.single (E := fun _ : ι ↦ ℂ) 2 i a) =
      ((f (d i) : ℝ) : ℂ) • lp.single (E := fun _ : ι ↦ ℂ) 2 i a := by
  simpa using helfferSjostrandPowOp_lpRealDiagOp_single d hbd hf hρ hχ (p := 0) hn i a

/-- Coordinatewise action of `helfferSjostrandPowOp` for a bounded-below real diagonal operator
`lpRealDiagOp (𝕜 := ℂ) d` on every vector `x : lp (fun _ : ι ↦ ℂ) 2`. -/
theorem helfferSjostrandPowOp_lpRealDiagOp_apply (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) p x i =
      (((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f (d i) : ℝ) : ℂ) * x i := by
  classical
  set T := helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) p
  have hT : (T : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_helfferSjostrandPowOp (isSelfAdjoint_lpRealDiagOp d hbd) hf hρ hχ hp)
  have hsym : ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 i 1, T x⟫_ℂ =
      ⟪T (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1), x⟫_ℂ :=
    (hT (lp.single (E := fun _ : ι ↦ ℂ) 2 i 1) x).symm
  rw [← inner_lp_single_one_left i, hsym,
    helfferSjostrandPowOp_lpRealDiagOp_single d hbd hf hρ hχ hp i 1,
    inner_smul_left, inner_lp_single_one_left i x, Complex.conj_ofReal]

/-- Coordinatewise action of `helfferSjostrandOp` for a bounded-below real diagonal operator
`lpRealDiagOp (𝕜 := ℂ) d` on every vector `x : lp (fun _ : ι ↦ ℂ) 2`. -/
theorem helfferSjostrandOp_lpRealDiagOp_apply (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    helfferSjostrandOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) x i =
      ((f (d i) : ℝ) : ℂ) * x i := by
  simpa using helfferSjostrandPowOp_lpRealDiagOp_apply d hbd hf hρ hχ (p := 0) hn x i

/-- Identification of `helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d)` with the bounded diagonal
multiplication operator `lpDiagCLM` with multiplier `i ↦ (p!)⁻¹ * f^(p)(d i)`. -/
theorem helfferSjostrandPowOp_lpRealDiagOp_eq_lpDiagCLM (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ C : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n)
    (hC : ∀ i, |(Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f (d i)| ≤ C) :
    helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) p =
      lpDiagCLM (𝕜 := ℂ) (fun i ↦ (Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f (d i)) hC := by
  ext x i
  exact (helfferSjostrandPowOp_lpRealDiagOp_apply d hbd hf hρ hχ hp x i).trans
    (lpDiagCLM_apply _ hC x i).symm

/-- Identification of `helfferSjostrandOp (lpRealDiagOp (𝕜 := ℂ) d)` with the bounded diagonal
multiplication operator `lpDiagCLM (fun i ↦ f (d i))`. -/
theorem helfferSjostrandOp_lpRealDiagOp_eq_lpDiagCLM (d : ι → ℝ) {α : ℝ}
    (hbd : ∀ i, α ≤ d i) {f χ : ℝ → ℝ} {ρ C : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) (hC : ∀ i, |f (d i)| ≤ C) :
    helfferSjostrandOp (lpRealDiagOp (𝕜 := ℂ) d) f χ (n - 1) =
      lpDiagCLM (𝕜 := ℂ) (fun i ↦ f (d i)) hC := by
  ext x i
  exact (helfferSjostrandOp_lpRealDiagOp_apply d hbd hf hρ hn hχ x i).trans
    (lpDiagCLM_apply _ hC x i).symm

-- Non-vacuity check on the strictly unbounded diagonal operator `d n = n + 1` on `ℓ²(ℕ, ℂ)` with
-- the Cauchy symbol `invOneAddSqSymbol` at `p = 0` and `p = 1`.
example (k : ℕ) :
    let d : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
    (lpRealDiagOp (𝕜 := ℂ) d).domain < ⊤ ∧
      helfferSjostrandOp (lpRealDiagOp (𝕜 := ℂ) d) invOneAddSqSymbol
          stdHelfferSjostrandCutoff 1 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1) =
        (((1 + ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 ∧
      helfferSjostrandPowOp (lpRealDiagOp (𝕜 := ℂ) d) invOneAddSqSymbol
          stdHelfferSjostrandCutoff 2 1 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1) =
        ((-2 * ((k + 1 : ℕ) : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 : ℝ) : ℂ) •
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 := by
  dsimp only
  have hbd : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n ↦ by exact_mod_cast Nat.succ_pos n
  have hdom : (lpRealDiagOp (𝕜 := ℂ) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))).domain < ⊤ :=
    (nat_succ_lpRealDiagOp_strict_domain_separation (𝕜 := ℂ)).1.trans
      (nat_succ_lpRealDiagOp_strict_domain_separation (𝕜 := ℂ)).2
  have h0 := helfferSjostrandOp_lpRealDiagOp_single (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) hbd
    (isHelfferSjostrandSymbol_invOneAddSqSymbol 2) (by norm_num) le_rfl
    isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff k 1
  have h1 := helfferSjostrandPowOp_lpRealDiagOp_single (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) hbd
    (isHelfferSjostrandSymbol_invOneAddSqSymbol 3) (by norm_num)
    isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff (p := 1) le_rfl k 1
  have hd : iteratedDeriv 1 invOneAddSqSymbol ((k + 1 : ℕ) : ℝ) =
      -2 * ((k + 1 : ℕ) : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
    have hb : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
      simpa using (hasDerivAt_pow 2 ((k + 1 : ℕ) : ℝ)).const_add (1 : ℝ)
    rw [iteratedDeriv_one, funext invOneAddSqSymbol_def,
      (hb.fun_inv (by positivity : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 ≠ 0)).deriv]
    ring
  rw [hd] at h1
  exact ⟨hdom, by simpa [invOneAddSqSymbol_def] using h0, by simpa using h1⟩

end DiagonalCalculus

end PaperLib.LinearPMap

end
